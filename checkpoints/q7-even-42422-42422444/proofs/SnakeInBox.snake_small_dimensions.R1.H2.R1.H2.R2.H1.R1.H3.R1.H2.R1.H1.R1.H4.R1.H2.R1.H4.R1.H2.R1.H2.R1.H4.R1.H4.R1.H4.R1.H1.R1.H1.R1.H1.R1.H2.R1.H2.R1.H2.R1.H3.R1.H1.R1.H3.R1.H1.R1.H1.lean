import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s32805 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 981886979388538938) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128323) (lf 936836692818788364) (lf 46734412128323) (lf 46734412128323)) (node (lf 1925227) (lf 882806693175001126) (lf 1925227) (lf 1925227))) (node (node (lf 79790579942186610048679940) (lf 14630871130) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 819750800901554310) (lf 101165137092630) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 7453232284685629177876) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712016057) (lf 122059750834270) (lf 16712016057) (lf 16712016057))) (node (node (lf 2214731789) (lf 15301640216) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 6272523563778688778248) (lf 7449468967) (lf 7449468967)) (node (lf 14967005383) (lf 891813891356016662) (lf 14967005383) (lf 14967005383)) (lf 3375389)) (node (node (lf 32437539397651) (lf 136350985551916) (lf 32437539397651) (lf 32437539397651)) (node (lf 855787295844221098) (lf 828759097586614280) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321377) (lf 7305676353091263610912) (lf 15101321377) (lf 15101321377)) (lf 3490125))) (node (node (node (lf 1597573) (lf 119856096296984) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 1117004865827602504) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276964839618) (lf 127555697999884) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449960527) (lf 8781559997477323096102) (lf 7449960527) (lf 7449960527))) (node (node (lf 1269899) (lf 1008906381418037302) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 134702523777060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 8191237155624174780436) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 999913479639646276) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 128653330300956) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 8191020976244990836744) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610379350219) (lf 8191264178321450680342) (lf 122610379350219) (lf 122610379350219)) (lf 3408169)) (node (node (lf 6862900449933387776138) (lf 12482838586) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732412989545260630046) (lf 7453367386077380771848) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 7305793446681575456800) (lf 15369789603) (lf 15369789603)) (lf 3440993))) (node (node (node (lf 1409392645) (lf 327691) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 9150639015030982262860) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 7305586274501646270484) (lf 40136939708425) (lf 40136939708425)) (node (lf 958547) (lf 855785096081817648) (lf 958547) (lf 958547))) (node (node (lf 112711552835717) (lf 126452897726536) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 134705745051690) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 936833394954944534) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 15301640232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 828747002958528520) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101304989) (lf 7305658335394219212826) (lf 15101304989) (lf 15101304989)) (lf 3424567)) (node (node (lf 86322065875085) (lf 116561923440716) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819341473) (lf 6051198665889813790732) (lf 12819341473) (lf 12819341473)) (node (lf 1099005867797004452) (lf 7453232293481722200100) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391851))) (node (node (node (lf 7231862348606289805445) (lf 837764098019508268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 1103463281961631756) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314800843) (lf 828750302298767380) (lf 129207314800843) (lf 129207314800843)) (node (lf 1728691) (lf 8781560002974881234992) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 1117021359777448042) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 1103492972534120516) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 936838892513165334) (lf 1744981) (lf 1744981)) (lf 3178773)) (node (node (lf 30238650343447) (lf 128649974579240) (lf 30238650343447) (lf 30238650343447)) (node (lf 855785096552431766) (lf 6493992579054663139336) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15101321375) (lf 7453376403172240179226) (lf 15101321375) (lf 15101321375)) (lf 3342661)) (node (node (lf 8117414157133615890572) (lf 125359358771296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033746499) (lf 6272568601973985820684) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 7453340379872779288612) (lf 131407143526599) (lf 131407143526599)) (lf 3252619)))) (node (node (node (node (lf 548871) (lf 9060024344) (lf 548871) (lf 548871)) (node (lf 14966579351) (lf 8043699252721969889338) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 828753600296828940) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355992209000575352874) (lf 999900283486847014) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 79791760605869320014209030) (lf 15436144742) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486322024707295297670) (lf 1103472078994309146) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301325) (lf 6494019607249497178132) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007675) (lf 7453367415764194721854) (lf 1007675) (lf 1007675))) (node (node (lf 3288604689) (lf 981886979388424216) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 7453115184498247565320) (lf 12819243183) (lf 12819243183)) (node (lf 1843413) (lf 127555698081814) (lf 1843413) (lf 1843413)) (lf 3211553)) (node (node (lf 50031738740763) (lf 1026915279751938092) (lf 50031738740763) (lf 50031738740763)) (node (lf 855786745484361882) (lf 1044931879700398088) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709890896033) (lf 7305703374689027883040) (lf 123709890896033) (lf 123709890896033)) (lf 3473749))) (node (node (node (lf 1204363) (lf 774704907143184412) (lf 1204363) (lf 1204363)) (node (lf 1008894837821505680) (lf 1035944469373550664) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172895966150788) (lf 7453376395475658784780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943847) (lf 1044931881982099498) (lf 16040943847) (lf 16040943847))) (node (node (lf 42334217805837) (lf 1116992772475125814) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 134702523793446) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 936859783100186644) (lf 14966989007) (lf 14966989007)) (node (lf 3227907) (lf 999913480042299466) (lf 3227907) (lf 3227907))) (node (node (lf 3422740499) (lf 11543085096) (lf 3422740499) (lf 3422740499)) (node (lf 1466419) (lf 6051207670890045292552) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 6272613645666841002010) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 8043618172539877081226) (lf 123157785346106) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564859) (lf 936857583271591944) (lf 1564859) (lf 1564859)) (node (lf 15772442819) (lf 1044942876427452448) (lf 15772442819) (lf 15772442819)) (lf 3539297))) (node (node (node (lf 4630683653) (lf 102263909990440) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 16443572347) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 1044917586854330388) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 114361558761520) (lf 974899) (lf 974899))) (node (node (lf 7527046280383705464964) (lf 981901276328181844) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 134703463465030) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 828750302432985110) (lf 6107603027) (lf 6107603027)) (lf 3178765)) (node (node (lf 83418980732527781374738436) (lf 954863182198259752) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 1044919785072312328) (lf 101717107957927) (lf 101717107957927)) (node (lf 8265136760400524181660) (lf 8781397861293667696666) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3440955)) (node (node (lf 88521223348365) (lf 128656551526476) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685090993) (lf 828743704692031500) (lf 12685090993) (lf 12685090993)) (node (lf 56631493189671) (lf 7453250307880231714852) (lf 56631493189671) (lf 56631493189671)) (lf 3539307))) (node (node (node (lf 319495) (lf 12214255623) (lf 319495) (lf 319495)) (node (lf 25841275035683) (lf 909804098395127820) (lf 25841275035683) (lf 25841275035683)) (node (lf 8634058124478226456714) (lf 936836693355659284) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 958549) (lf 127556101013566) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 327704) (lf 1302667) (lf 1302667)) (node (lf 846773498580123788) (lf 127556905771082) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916741) (lf 7305658333195195957270) (lf 14295916741) (lf 14295916741)) (lf 3162391)) (node (node (lf 10256632915856606773254) (lf 1026937269984591912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1531963) (lf 936838891573641224) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 127557308727322) (lf 14967070927) (lf 14967070927)) (lf 3260743)) (node (node (lf 4228128799) (lf 136354743648356) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 7453160222693544607756) (lf 13624713411) (lf 13624713411)) (node (lf 1071984270166999238) (lf 936859784173928484) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 1105944) (lf 286739) (lf 286739)) (node (lf 53328528777241) (lf 8634058113476532584506) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681079912863791333380) (lf 7453250294686092181516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407411765419) (lf 7453367402570055188518) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9195012228) (lf 16643981323) (lf 9195012228) (lf 9195012228)) (node (lf 26940786647049) (lf 909811794976522266) (lf 26940786647049) (lf 26940786647049)) (node (lf 990906280989769868) (lf 936845489448812564) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1810621) (lf 936857586895470654) (lf 1810621) (lf 1810621))) (node (node (lf 14026940557) (lf 10469310492) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 5903624711100845686792) (lf 16040452267) (lf 16040452267)) (node (lf 16644833492) (lf 7453367393773962166294) (lf 16644833492) (lf 16644833492)) (lf 3227941)) (node (node (lf 85232590957989897477251082) (lf 112162400469046) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1548461) (lf 909828288926007304) (lf 1548461) (lf 1548461)) (node (lf 6913040483) (lf 882806692772347936) (lf 6913040483) (lf 6913040483)) (lf 3440987))) (node (node (node (lf 1597587) (lf 954848891969896476) (lf 1597587) (lf 1597587)) (node (lf 3422855203) (lf 1035947767908483144) (lf 3422855203) (lf 3422855203)) (node (lf 56630151028807) (lf 127557308612620) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911023) (lf 7453340383171314171946) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017453136398098442) (lf 1116994971498381370) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129205167038635) (lf 909818392448942118) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 999913476418420756) (lf 16040714443) (lf 16040714443)) (lf 3293443)) (node (node (lf 10403094675) (lf 1053936877918584872) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 828744803935240200) (lf 12282388627) (lf 12282388627)) (node (lf 990912328639266970) (lf 6272631660065350516762) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457325)) (node (node (lf 15944730714125) (lf 13690830920) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 1044946173351772168) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603345245797105732) (lf 8191264183819008819232) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3457381))) (node (node (node (lf 11074084997) (lf 125353654517800) (lf 11074084997) (lf 11074084997)) (node (lf 55528357437477) (lf 134702523547656) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 7305604288900155785236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 7453367408067613327408) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 1008926172627337306) (lf 253969) (lf 253969)) (node (lf 1351106279510409228) (lf 13960151157) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698586323) (lf 7453205264187376533526) (lf 14698586323) (lf 14698586323)) (lf 3293453)) (node (node (lf 85771907383428) (lf 918836583665713192) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107859607) (lf 828750301493461000) (lf 101717107859607) (lf 101717107859607)) (node (lf 1576312652513787934) (lf 7453277323980437848090) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3162431)) (node (node (lf 121506840682637) (lf 125358553464916) (lf 121506840682637) (lf 121506840682637)) (node (lf 104466222612656) (lf 7453151215494289850380) (lf 104466222612656) (lf 104466222612656)) (node (lf 13208400242012121219110) (lf 7305703376888051138596) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441009))) (node (node (node (lf 1368199) (lf 12483387450) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 114358605537292) (lf 56628003266595) (lf 56628003266595)) (node (lf 42336231399437) (lf 6272631656766815633428) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 127556503666756) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 11543085080) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 16443572432) (lf 3288719403) (lf 3288719403)) (node (lf 14295802005) (lf 6494019608349008805910) (lf 14295802005) (lf 14295802005)) (lf 3293463)) (node (node (lf 819742003734659206) (lf 100067101294636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104751532957909018) (lf 7305658325498614562824) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 936838893184253984) (lf 1843297) (lf 1843297)) (lf 3490121)) (node (node (lf 6375596059) (lf 8412553067204515938358) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 6051225687487578062860) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 7453250308979743342630) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 102263909990424) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884619280) (lf 981896874993221704) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377247941) (lf 1044931879968833548) (lf 125908377247941) (lf 125908377247941)) (node (lf 129207784521898) (lf 936857585284857894) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 221195) (lf 100064886849590) (lf 221195) (lf 221195)) (node (lf 58826892337187) (lf 1103472079396962336) (lf 58826892337187) (lf 58826892337187)) (node (lf 5302214727) (lf 114361558532116) (lf 5302214727) (lf 5302214727)) (node (lf 1949886) (lf 127557309022270) (lf 1949886) (lf 1949886))) (node (node (lf 11879587985) (lf 119857237147676) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 7010429355525432049672) (lf 1450033) (lf 1450033)) (node (lf 12765696389844703002698) (lf 7453376400973216923670) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227943)) (node (node (lf 102814874558611) (lf 125356540198966) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 1071957875511640072) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181459523) (lf 999900283084193824) (lf 7181459523) (lf 7181459523)) (lf 3277151))) (node (node (node (lf 872488965) (lf 1008892087766876188) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 1053967664244621384) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106405347334) (lf 6124994653782087483412) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 24696963120) (lf 936859784576581674) (lf 24696963120) (lf 24696963120))) (node (node (lf 112710479126669) (lf 123154631229512) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 101166479269930) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085556881) (lf 828747003898052630) (lf 123709085556881) (lf 123709085556881)) (lf 3514795)) (node (node (lf 12013723795) (lf 13690830888) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 936831194992132104) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 7453223280784909303834) (lf 14832853197) (lf 14832853197)) (lf 3244337)) (node (node (lf 1279038238836817932) (lf 15301640264) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325087) (lf 1071984263790706696) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425509) (lf 6494001601647080685604) (lf 128108474425509) (lf 128108474425509)) (lf 3408231))) (node (node (node (lf 13221601413) (lf 136348770959400) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565667) (lf 909801899774525448) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 6051252713483388846100) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 936857585955946544) (lf 2007251) (lf 2007251))) (node (node (lf 647199) (lf 1117015861950873696) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 909831586185822270) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 6125057705276382412822) (lf 1728707) (lf 1728707)) (lf 3244303)) (node (node (lf 954848892909928580) (lf 1053944574500093992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642742935) (lf 8191075019440519381000) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321435) (lf 7453340374375221149722) (lf 15101321435) (lf 15101321435)) (lf 3309887)) (node (node (lf 8117288054694580748428) (lf 123159932829786) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103366442483872) (lf 8781316788803793485836) (lf 103366442483872) (lf 103366442483872)) (node (lf 128108608643239) (lf 891813892295540772) (lf 128108608643239) (lf 128108608643239)) (lf 3359091))) (node (node (node (lf 40133852209157) (lf 13691347020) (lf 40133852209157) (lf 40133852209157)) (node (lf 88859811120685952419553286) (lf 1103490770289606676) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082885) (lf 8191093040436098662420) (lf 114912724082885) (lf 114912724082885)) (node (lf 206716307161204) (lf 127556637884486) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695919) (lf 13690830872) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 5534653800828964536328) (lf 3154468903) (lf 3154468903)) (node (lf 1728663) (lf 7231916392896497319958) (lf 1728663) (lf 1728663)) (lf 3195163)) (node (node (lf 18143619751945) (lf 116559775957036) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276715) (lf 6494019600652427411464) (lf 105015911276715) (lf 105015911276715)) (node (lf 23623114784) (lf 7305658338692754096160) (lf 23623114784) (lf 23623114784)) (lf 3260747)) (node (node (lf 10805829787) (lf 8634058111277509328950) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 7453178237092054122508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638249700) (lf 936845490656772134) (lf 15638249700) (lf 15638249700)) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 9059893259) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 1026922976333332538) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 7453223273088327909388) (lf 55530505150531) (lf 55530505150531)) (node (lf 61030076604459) (lf 891813892429758502) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 79791760533807327459983364) (lf 15033524320) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 1103489670912180246) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 936839991890591764) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905574121656) (lf 15570960568) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 3288473613) (lf 15435874328) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 6493884492663606050824) (lf 7449600047) (lf 7449600047)) (node (lf 14967005335) (lf 909828289865531414) (lf 14967005335) (lf 14967005335)) (lf 3440925)) (node (node (lf 50029725442067) (lf 8412535047308448284716) (lf 50029725442067) (lf 50029725442067)) (node (lf 855787295844221082) (lf 7305703361494888349704) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025113761) (lf 7453250305681208459296) (lf 123710025113761) (lf 123710025113761)) (lf 3375445))) (node (node (node (lf 1204359) (lf 123154362794008) (lf 1204359) (lf 1204359)) (node (lf 123705863938193) (lf 981901273039798344) (lf 123705863938193) (lf 123705863938193)) (node (lf 954875284410613892) (lf 7453340366678639755276) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449960495) (lf 127557308825638) (lf 7449960495) (lf 7449960495))) (node (node (lf 1400971) (lf 1026920779927552054) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 1103490771363348516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 7453376399873705295892) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 127557309071428) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 136349911810076) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 1044916486537379848) (lf 11879702701) (lf 11879702701)) (node (lf 121510733373595) (lf 1044946174291296278) (lf 121510733373595) (lf 121510733373595)) (lf 3457321)) (node (node (lf 8043492070650799079562) (lf 112162668904506) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325111) (lf 936856483759947784) (lf 12819325111) (lf 12819325111)) (node (lf 15772475619) (lf 7453367399271520305184) (lf 15772475619) (lf 15772475619)) (lf 3473761))) (node (node (node (lf 2483134469) (lf 1138728) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 8634058127770183745620) (lf 12013854883) (lf 12013854883)) (node (lf 180324806475844) (lf 7453160227091591118868) (lf 180324806475844) (lf 180324806475844)) (node (lf 1007735) (lf 882806693846089776) (lf 1007735) (lf 1007735))) (node (node (lf 112711552966797) (lf 128652189450312) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 1103492971191943216) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329751184) (lf 6051252714582900473878) (lf 123159329751184) (lf 123159329751184)) (lf 3260681)) (node (node (lf 1220629) (lf 15435874344) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 7305604282303086018568) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804045) (lf 7453232287984164061210) (lf 14832804045) (lf 14832804045)) (lf 3522871)) (node (node (lf 121506572230805) (lf 119860458373196) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819308721) (lf 6124985642184786214924) (lf 12819308721) (lf 12819308721)) (node (lf 1099004218327990436) (lf 936839992964333604) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3441003))) (node (node (node (lf 1105927) (lf 918828891312324652) (lf 1105927) (lf 1105927)) (node (lf 125355399856260) (lf 666609718919331852) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314768067) (lf 7231844334202947633172) (lf 129207314768067) (lf 129207314768067)) (node (lf 134155586912434) (lf 127557308907568) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1302673) (lf 85764591550488) (lf 1302673) (lf 1302673)) (node (lf 103915460010125) (lf 134704134651972) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531287650685304900) (lf 1044925283570057238) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3195157)) (node (node (lf 84022336846697872777953286) (lf 954875276826345512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855784546461073558) (lf 828752500516749320) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14967070927) (lf 936857584479551514) (lf 14967070927) (lf 14967070927)) (lf 3162439)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (node (lf 5570617411) (lf 6493929530858903093260) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526567) (lf 7453367401470543560740) (lf 131407143526567) (lf 131407143526567)) (lf 3375481)))) (node (node (node (node (lf 155659) (lf 94567060045848) (lf 155659) (lf 155659)) (node (lf 14966841503) (lf 9150503897146556252218) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 7305658327697637818380) (lf 55531042086981) (lf 55531042086981)) (node (lf 13355992207350703931434) (lf 127555698212902) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 79174032212100) (lf 15436177510) (lf 79174032212100) (lf 79174032212100)) (node (lf 26940786663461) (lf 765696606900404250) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 7453250299084138692628) (lf 121509793800333) (lf 121509793800333)) (node (lf 25502367860) (lf 936856487383826494) (lf 25502367860) (lf 25502367860))) (node (node (lf 9731940489) (lf 1035930175722176536) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 936825697433911304) (lf 16040468655) (lf 16040468655)) (node (lf 2040021) (lf 7453340372176197894166) (lf 2040021) (lf 2040021)) (lf 3244321)) (node (node (lf 50031738707987) (lf 9150503889449974857772) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548475) (lf 855785093397463048) (lf 1548475) (lf 1548475)) (node (lf 15101206689) (lf 7453277327278972731424) (lf 15101206689) (lf 15101206689)) (lf 3490133))) (node (node (node (lf 1335435) (lf 10469212171) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 1053958868151468104) (lf 1335331) (lf 1335331)) (node (lf 1026937276964839556) (lf 936857583540027404) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040943823) (lf 909828291207708714) (lf 16040943823) (lf 16040943823))) (node (node (lf 80999653353768227677749252) (lf 1026922978950807610) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 101166210834470) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 8191264177221939052564) (lf 16040730831) (lf 16040730831)) (node (lf 3252619) (lf 127557309120586) (lf 3252619) (lf 3252619))) (node (node (lf 5570224147) (lf 837764092583575592) (lf 5570224147) (lf 5570224147)) (node (lf 3959873587) (lf 6124994647185017716744) (lf 3959873587) (lf 3959873587)) (node (lf 999920078253867210) (lf 828750302701420570) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260715)) (node (node (lf 1286173) (lf 125356808634426) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 1044943974328483848) (lf 1564855) (lf 1564855)) (node (lf 15772442787) (lf 7453376406470775062560) (lf 15772442787) (lf 15772442787)) (lf 3375461))) (node (node (node (lf 4630814725) (lf 119856096297000) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 1103463281693196296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 5903651739295679725588) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007715) (lf 127555698294832) (lf 1007715) (lf 1007715))) (node (node (lf 7527046286980976582794) (lf 1008922874092453972) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351106279510458404) (lf 111063023394890) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5704933443) (lf 7010483406417541988374) (lf 5704933443) (lf 5704933443)) (lf 3195149)) (node (node (lf 10182981046450943836164) (lf 1026920777309929512) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957911) (lf 6051252706886319079432) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 828755800259641370) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 103914654638229) (lf 136353133035596) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685090977) (lf 7010429357724455305228) (lf 12685090977) (lf 12685090977)) (node (lf 65428391780423) (lf 1044928583044513828) (lf 65428391780423) (lf 65428391780423)) (lf 3285391))) (node (node (node (lf 581639) (lf 12214255627) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 1103492968776024076) (lf 30239321546787) (lf 30239321546787)) (node (lf 8634058123378647646346) (lf 8191075026037589147668) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2040053) (lf 891820490707484740) (lf 2040053) (lf 2040053))) (node (node (lf 1433739) (lf 102258474024984) (lf 1433739) (lf 1433739)) (node (lf 846771849111306380) (lf 134705745313866) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916693) (lf 7453232285785140805654) (lf 14295916693) (lf 14295916693)) (lf 3211543)) (node (node (lf 100615985488019) (lf 1117012562409111592) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576050203) (lf 1044925282630533128) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 6125057710773940551712) (lf 14967070879) (lf 14967070879)) (lf 3293511)) (node (node (lf 6375612447) (lf 136354877866086) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 936831195260567564) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166999206) (lf 127557308809252) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3473785)))) (node (node (node (node (lf 548883) (lf 1138712) (lf 548883) (lf 548883)) (node (lf 10625473221738958618640) (lf 9150566947541339553850) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 117111747289283) (lf 1044928581433901068) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857656139978) (lf 936856485773213734) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 9664798854) (lf 16644137080) (lf 9664798854) (lf 9664798854)) (node (lf 1333091880732508196) (lf 1103492969715548186) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 990904631520952460) (lf 1044931880505704468) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16376365244) (lf 936859785918758974) (lf 16376365244) (lf 16376365244))) (node (node (lf 10805715081) (lf 94568469331996) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 6124985639985762959368) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 936856484699471894) (lf 1794139) (lf 1794139)) (lf 3309861)) (node (node (lf 85232590957989897410068490) (lf 116560447045686) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548445) (lf 114361558433800) (lf 1548445) (lf 1548445)) (node (lf 7181475939) (lf 891813892027105312) (lf 7181475939) (lf 7181475939)) (lf 3473755))) (node (node (node (lf 1597603) (lf 954848892238331932) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 1053962166686400584) (lf 2886000675) (lf 2886000675)) (node (lf 56630151012419) (lf 5682272796012252938260) (lf 56630151012419) (lf 56630151012419)) (node (lf 1076488969238724782) (lf 7453367404769078444074) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81000834017453136196747268) (lf 112159514787912) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129205167055019) (lf 134705745018918) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 127557308678164) (lf 16040714439) (lf 16040714439)) (lf 3318163)) (node (node (lf 12013707411) (lf 12214255656) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 7231799291609604079624) (lf 12550824099) (lf 12550824099)) (node (lf 999919527894007962) (lf 6493992588950267789338) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522861)) (node (node (lf 18143888187405) (lf 14227767368) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309471) (lf 8781559980984648679432) (lf 105015911309471) (lf 105015911309471)) (node (lf 1603345245797105700) (lf 1044946174962384928) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3506533))) (node (node (node (lf 13221568645) (lf 126453166161960) (lf 13221568645) (lf 13221568645)) (node (lf 55528088969221) (lf 1103490769484300296) (lf 55528088969221) (lf 55528088969221)) (node (lf 113813212455107) (lf 7453178241490100633620) (lf 113813212455107) (lf 113813212455107)) (node (lf 811059) (lf 936856486444302384) (lf 811059) (lf 811059))) (node (node (lf 385041) (lf 1026940571136852058) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 13960151163) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 936836693489877014) (lf 14295916739) (lf 14295916739)) (lf 3326221)) (node (node (lf 954848892909928580) (lf 954865381221548072) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841255) (lf 7305631303900850290696) (lf 105015642841255) (lf 105015642841255)) (node (lf 1576312102422429726) (lf 909828290133966874) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3211583)) (node (node (lf 103914386137229) (lf 126458065109076) (lf 103914386137229) (lf 103914386137229)) (node (lf 104466222612640) (lf 936830095748923404) (lf 104466222612640) (lf 104466222612640)) (node (lf 13208400242012120989734) (lf 7453277329477995986980) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457393))) (node (node (node (lf 1630343) (lf 1105992) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 134705744805900) (lf 56628540137507) (lf 56628540137507)) (node (lf 182524098199620) (lf 6493992585651732906004) (lf 182524098199620) (lf 182524098199620)) (node (lf 8121147447) (lf 1071964475802632260) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 12214255640) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 134705745477726) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 7453250300183650320406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326231)) (node (node (lf 18143619768341) (lf 102266124582956) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104749883086422042) (lf 7453232278088559411208) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 23623114846) (lf 1044925284241145888) (lf 23623114846) (lf 23623114846)) (lf 3162443)) (node (node (lf 4228112407) (lf 8633913996089433210934) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 6272586616372495335436) (lf 15235342531) (lf 15235342531)) (node (lf 136904835916005) (lf 828759099599880230) (lf 136904835916005) (lf 136904835916005)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 112159246352408) (lf 1138821) (lf 1138821)) (node (lf 10805829789) (lf 1026932871938015304) (lf 10805829789) (lf 10805829789)) (node (lf 117111747289221) (lf 891813890684928012) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071985919098699946) (lf 936859784308146214) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 352267) (lf 918834388870463542) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 1103490771094913056) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 7305766418486741418004) (lf 6375989323) (lf 6375989323)) (node (lf 1818814) (lf 936857587298123844) (lf 1818814) (lf 1818814))) (node (node (lf 14027071633) (lf 123155772080156) (lf 14027071633) (lf 14027071633)) (node (lf 3288719401) (lf 7305577260705321746440) (lf 3288719401) (lf 3288719401)) (node (lf 12765696389844703002650) (lf 936857584211116054) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260711)) (node (node (lf 120407060603027) (lf 126456051843126) (lf 120407060603027) (lf 120407060603027)) (node (lf 1432179320012849198) (lf 7305766411889671651336) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15504023779) (lf 127555698163744) (lf 15504023779) (lf 15504023779)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 1116978478555529244) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 1117018059967332424) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 6493929535256949604372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 24696963120) (lf 8191264189316566958122) (lf 24696963120) (lf 24696963120))) (node (node (lf 112711552868493) (lf 125351037042695) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 909820591069544490) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123159329751244) (lf 7231817313704694988822) (lf 123159329751244) (lf 123159329751244)) (lf 3547567)) (node (node (lf 14161207443) (lf 14227767336) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680295) (lf 8191029983444245594120) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832853149) (lf 6494001596149522546714) (lf 14832853149) (lf 14832853149)) (lf 3309873)) (node (node (lf 88521223397525) (lf 15435874376) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292319) (lf 5534689831825006821388) (lf 12819292319) (lf 12819292319)) (node (lf 125909316706469) (lf 828753601907441700) (lf 125909316706469) (lf 125909316706469)) (lf 3424615))) (node (node (node (lf 11074183301) (lf 11543085067) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 134704134160392) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206375243971) (lf 6125039689778361270292) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007219) (lf 936859784979234864) (lf 2007219) (lf 2007219))) (node (node (lf 647215) (lf 1035953267949748324) (lf 647215) (lf 647215)) (node (lf 103915460059277) (lf 1103492972131467326) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728659) (lf 6272631657866327261206) (lf 1728659) (lf 1728659)) (lf 3260687)) (node (node (lf 116558702747780) (lf 112155286896680) (lf 116558702747780) (lf 116558702747780)) (node (lf 855785096552530086) (lf 1044923083607244808) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 123710025195679) (lf 7305793443383040573466) (lf 123710025195679) (lf 123710025195679)) (lf 3350935)) (node (node (lf 8117414157133615939732) (lf 125358956118106) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1597507) (lf 5903633720499123699724) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 909828290805055524) (lf 131407277777095) (lf 131407277777095)) (lf 3391859))) (node (node (node (lf 22541666230281) (lf 14227767307) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 114359142359060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301387) (lf 6494001592850987663380) (lf 121510062301387) (lf 121510062301387)) (node (lf 206716307161204) (lf 114362766786634) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7600842271574581133446) (lf 14227767320) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 5682227753418909384712) (lf 4228243499) (lf 4228243499)) (node (lf 1827015) (lf 7453277321781414592534) (lf 1827015) (lf 1827015)) (lf 3244315)) (node (node (lf 1261025489527668744) (lf 119858310889516) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015911276699) (lf 828755799051681800) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025212113) (lf 7453232291282698944544) (lf 123710025212113) (lf 123710025212113)) (lf 3342667)) (node (node (lf 10805829783) (lf 8486529194683838267446) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 6272613637970259607564) (lf 1613893) (lf 1613893)) (node (lf 136355080093924) (lf 1044931881713664038) (lf 136355080093924) (lf 136355080093924)) (lf 3473789))))) (node (node (node (node (node (lf 286725) (lf 112159246352395) (lf 286725) (lf 286725)) (node (lf 14966579355) (lf 1035930175722291258) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 936838891842076684) (lf 46734412161093) (lf 46734412161093)) (node (lf 13355992209000575549514) (lf 909828290939273254) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 79791760605864921497911300) (lf 15301640203) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035927981061849222) (lf 1103492969447112726) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301381) (lf 8191102047635353419796) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007723) (lf 130855843856494) (lf 1007723) (lf 1007723))) (node (node (lf 2214731785) (lf 15704342552) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 828739306377019400) (lf 11879702699) (lf 11879702699)) (node (lf 14966907031) (lf 114361558548502) (lf 14966907031) (lf 14966907031)) (lf 3522845)) (node (node (lf 50031738724379) (lf 9150404810258172526636) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844155546) (lf 7453277314084833198088) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305041) (lf 1044928582776078368) (lf 15101305041) (lf 15101305041)) (lf 3391829))) (node (node (node (lf 1335431) (lf 126452897726488) (lf 1335431) (lf 1335431)) (node (lf 15100813469) (lf 1008922871206674504) (lf 15100813469) (lf 15100813469)) (node (lf 1026932878448541828) (lf 7453367388276404027404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927759) (lf 7305703380186586021930) (lf 7449927759) (lf 7449927759))) (node (node (lf 1663115) (lf 1035927979182309430) (lf 1663115) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 134705745002532) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 936857584076898324) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 936859786455629894) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 954848888547246108) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 5682272789415183171592) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066955) (lf 8781559988681230073878) (lf 122610245066955) (lf 122610245066955)) (lf 3162411)) (node (node (lf 8043618172539944263818) (lf 116560715481146) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 1044942874816839688) (lf 12819325103) (lf 12819325103)) (node (lf 15504007363) (lf 936856485370560544) (lf 15504007363) (lf 15504007363)) (lf 3490145))) (node (node (node (lf 4630618117) (lf 100064618266664) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 8634103167064992415834) (lf 15235080355) (lf 15235080355)) (node (lf 180324806459400) (lf 936831195797438484) (lf 180324806459400) (lf 180324806459400)) (node (lf 974947) (lf 891813893100847152) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 1008918476045942860) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 134705745100848) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159329734800) (lf 6125039690877872898070) (lf 123159329734800) (lf 123159329734800)) (lf 3293449)) (node (node (lf 46731190542357) (lf 16643981352) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 7453178234893030866952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803997) (lf 936839992293244954) (lf 14832803997) (lf 14832803997)) (lf 3359035)) (node (node (lf 103914386186381) (lf 123158993305676) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819308705) (lf 6272559594774731063308) (lf 12819308705) (lf 12819308705)) (node (lf 1099005867796758692) (lf 1044926384021225508) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3457387))) (node (node (node (lf 73735) (lf 981879286095626284) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 1103472078054785036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 7305631310497920057364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 991349) (lf 909831590682116158) (lf 991349) (lf 991349))) (node (node (lf 1433745) (lf 10469212184) (lf 1433745) (lf 1433745)) (node (lf 846773498580123812) (lf 134705745264708) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1531287650685304852) (lf 828753600967917590) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3227925)) (node (node (lf 10256524826167014998022) (lf 1026932871938015272) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16711622839) (lf 7010501413119470108680) (lf 16711622839) (lf 16711622839)) (node (lf 1827035) (lf 936859783502839834) (lf 1827035) (lf 1827035)) (lf 3211591)) (node (node (lf 2214846491) (lf 128657893703776) (lf 2214846491) (lf 2214846491)) (node (lf 6644359235) (lf 828744804203675660) (lf 6644359235) (lf 6644359235)) (node (lf 127008828350631) (lf 7453376408669798318116) (lf 127008828350631) (lf 127008828350631)) (lf 3408249)))) (node (node (node (node (lf 286731) (lf 94567328481304) (lf 286731) (lf 286731)) (node (lf 8191210140627843104918) (lf 8043735281518988918842) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412128261) (lf 7453232280287582666764) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407411962059) (lf 1071957877524906022) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 79174032212100) (lf 15704612970) (lf 79174032212100) (lf 79174032212100)) (node (lf 22542605918217) (lf 101165405528090) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989769924) (lf 7305703368091958116372) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007261) (lf 8191237178713918963774) (lf 2007261) (lf 2007261))) (node (node (lf 10805715085) (lf 1053944574500093976) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 5534689829625983565832) (lf 11745452199) (lf 11745452199)) (node (lf 2040033) (lf 8191210135125922136086) (lf 2040033) (lf 2040033)) (lf 3277089)) (node (node (lf 85231410240267290920763402) (lf 102266795671606) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107373) (lf 882806691161735176) (lf 12685107373) (lf 12685107373)) (node (lf 1013431976714698912) (lf 936845490254118944) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359067))) (node (node (node (lf 1597579) (lf 10470121500) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 1117009263874179144) (lf 2617548835) (lf 2617548835)) (node (lf 43435608825923) (lf 8191264172823892541452) (lf 43435608825923) (lf 43435608825923)) (node (lf 16040943791) (lf 114361558712362) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000833945388945089052676) (lf 1035930178205564986) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 909818392046288934) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 1044946174157078548) (lf 13893198023) (lf 13893198023)) (node (lf 3260675) (lf 130857454665838) (lf 3260675) (lf 3260675))) (node (node (lf 5570256915) (lf 94562832187432) (lf 5570256915) (lf 5570256915)) (node (lf 12550856883) (lf 6272568599774962565128) (lf 12550856883) (lf 12550856883)) (node (lf 999920078253867162) (lf 7305631313796454940698) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309867)) (node (node (lf 18143888236565) (lf 128655343566906) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564847) (lf 936859782294880264) (lf 1564847) (lf 1564847)) (node (lf 8634112179769926238370) (lf 936857584882204704) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391845))) (node (node (node (lf 9463472261) (lf 123154362794024) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 1103464381204840456) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 6272586620770541846548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007699) (lf 7305766433879904206896) (lf 1007699) (lf 1007699))) (node (node (lf 7527046286980775231620) (lf 1053958868151468043) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351106279510458380) (lf 134703731900490) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107586627) (lf 7231844335302459260950) (lf 6107586627) (lf 6107586627)) (lf 3244301)) (node (node (lf 117108525670547) (lf 1035927976698888232) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 6125039683181291503624) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034767) (lf 7305676349792728727578) (lf 53332690034767) (lf 53332690034767)) (lf 3506491)) (node (node (lf 121506840682645) (lf 119860995244116) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685025441) (lf 7231790286609372577804) (lf 12685025441) (lf 12685025441)) (node (lf 61029808136231) (lf 828759099465662500) (lf 61029808136231) (lf 61029808136231)) (lf 3375473))) (node (node (node (lf 1122439) (lf 12214951990) (lf 1122439) (lf 1122439)) (node (lf 30239724216359) (lf 909804098797781004) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 1044923084412551188) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007269) (lf 909834889216999492) (lf 2007269) (lf 2007269))) (node (node (lf 1695883) (lf 4832165912) (lf 1695883) (lf 1695883)) (node (lf 846773498580074636) (lf 127556905820234) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832804037) (lf 936839992024809494) (lf 14832804037) (lf 14832804037)) (lf 3227927)) (node (node (lf 12282159251) (lf 1117015860944044072) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 6494001586253917896712) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 7305649331493499338784) (lf 1827023) (lf 1827023)) (lf 3342663)) (node (node (lf 2080595991) (lf 136355146301546) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 8191029985643268849676) (lf 15235326147) (lf 15235326147)) (node (lf 1044962122311188646) (lf 6494019617145101828134) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3506553)))) (node (node (node (node (lf 548899) (lf 100064618266648) (lf 548899) (lf 548899)) (node (lf 87046200935750735069642768) (lf 8634103149472806371386) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311491) (lf 7305703363693911605260) (lf 125907840311491) (lf 125907840311491)) (node (lf 130857656139946) (lf 8191237165519779430438) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1138699) (lf 837769595577647158) (lf 1138699) (lf 1138699)) (node (lf 1333091880732491784) (lf 909811795379175450) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 990906280989720716) (lf 891813891221798932) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16040845503) (lf 8191264200311683235902) (lf 16040845503) (lf 16040845503))) (node (node (lf 11879456905) (lf 100066027552796) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 6493920521460625080328) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 8191237156723686408214) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 102815008792731) (lf 119858981978166) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 999900281473581064) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 909828290536620064) (lf 7181492323) (lf 7181492323)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 981870490002604060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 1026943867054456904) (lf 3422871587) (lf 3422871587)) (node (lf 12027628456416746422278) (lf 5903633724897170210836) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 3014766) (lf 7453376411968333201450) (lf 3014766) (lf 3014766))) (node (node (lf 95117487743109) (lf 116553870278667) (lf 95117487743109) (lf 95117487743109)) (node (lf 129205167022243) (lf 127554489901094) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040845519) (lf 1044957169273520148) (lf 16040845519) (lf 16040845519)) (lf 3416479)) (node (node (lf 14161191059) (lf 12482723880) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 7305586267904576503816) (lf 12550824083) (lf 12550824083)) (node (lf 15101305051) (lf 828752501724708890) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 1279039888305635348) (lf 14630469704) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325111) (lf 127557308579848) (lf 12819325111) (lf 12819325111)) (node (lf 1603345245796859940) (lf 127557308776480) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3539301))) (node (node (node (lf 10000375941) (lf 128652189450280) (lf 10000375941) (lf 10000375941)) (node (lf 10773096719422698307588) (lf 909801899371872264) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410416455883) (lf 936833394820726804) (lf 120410416455883) (lf 120410416455883)) (node (lf 111830139851395718072385586) (lf 8191237171017337569328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 647185) (lf 1053962166686400523) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 16443572408) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 8191075027137100775446) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 116558702747794) (lf 981886979388424232) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015642841239) (lf 7453205256490795139080) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321435) (lf 114361558581274) (lf 15101321435) (lf 15101321435)) (lf 3244351)) (node (node (lf 121506572181645) (lf 128657088397396) (lf 121506572181645) (lf 121506572181645)) (node (lf 104466222547104) (lf 8191020978444014092300) (lf 104466222547104) (lf 104466222547104)) (node (lf 131407277777123) (lf 936845490522554404) (lf 131407277777123) (lf 131407277777123)) (lf 3482023))) (node (node (node (lf 1122313) (lf 589835) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 1103472078591655956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 182524098199564) (lf 7453223277486374420500) (lf 182524098199564) (lf 182524098199564)) (node (lf 7986798647) (lf 909835988728627270) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 12482723864) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 134706148212846) (lf 4228259887) (lf 4228259887)) (node (lf 1827027) (lf 1044928582104989718) (lf 1827027) (lf 1827027)) (lf 3522841)) (node (node (lf 13745439023113) (lf 11543314476) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559963) (lf 936839991085285384) (lf 105016045559963) (lf 105016045559963)) (node (lf 193520556818464) (lf 828753601639006240) (lf 193520556818464) (lf 193520556818464)) (lf 3195211)) (node (node (lf 6375596055) (lf 8633995060882726027318) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 828747003226963980) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093924) (lf 7305703377987562766374) (lf 136355080093924) (lf 136355080093924)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 116557292929048) (lf 1204357) (lf 1204357)) (node (lf 123705863954589) (lf 1035940071326974024) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311429) (lf 909828289194442764) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 8191264187117543702566) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 954863185889493046) (lf 614411) (lf 614411)) (node (lf 58827831894059) (lf 1103492970118201376) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 7453340371076686266388) (lf 7449731147) (lf 7449731147)) (node (lf 15973728446) (lf 1044943978355015748) (lf 15973728446) (lf 15973728446))) (node (node (lf 14027202705) (lf 125354795368476) (lf 14027202705) (lf 14027202705)) (node (lf 3288703017) (lf 7453151213295266594824) (lf 3288703017) (lf 3288703017)) (node (lf 12765696389844702937114) (lf 8191246163922941165590) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3309863)) (node (node (lf 120409073885339) (lf 128655075131446) (lf 120409073885339) (lf 120409073885339)) (node (lf 1432179320012783646) (lf 7453340364479616499720) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15772459235) (lf 7305766425083811184672) (lf 15772459235) (lf 15772459235)) (lf 3342687))) (node (node (node (lf 2483101701) (lf 94567328481320) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 1053968763756265544) (lf 12013838499) (lf 12013838499)) (node (lf 15503777987) (lf 828744804740546580) (lf 15503777987) (lf 15503777987)) (node (lf 3014704) (lf 1044946175633473578) (lf 3014704) (lf 3014704))) (node (node (lf 95118293049477) (lf 125351037042699) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 1103492970789290026) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1008921229322190992) (lf 7305604289999667413014) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178761)) (node (node (lf 12013756563) (lf 14630469672) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 1044917586049024008) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305045) (lf 828753601236353050) (lf 15101305045) (lf 15101305045)) (lf 3359031)) (node (node (lf 88521223397517) (lf 15704342600) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819341497) (lf 5682263784414951669772) (lf 12819341497) (lf 12819341497)) (node (lf 128108474179749) (lf 7010510435711887654948) (lf 128108474179749) (lf 128108474179749)) (lf 3457383))) (node (node (node (lf 13221666949) (lf 11543863340) (lf 13221666949) (lf 13221666949)) (node (lf 94569074278532) (lf 134705744773128) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314784459) (lf 6272613642368306118676) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859795) (lf 8191264192615101841456) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 1053968765970890854) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511141) (lf 909831586588475454) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569923) (lf 6493992586751244533782) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 1237015) (lf 116553870278696) (lf 1237015) (lf 1237015)) (node (lf 855785096552530070) (lf 6125057697579801018376) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1843423) (lf 7453367395972985421850) (lf 1843423) (lf 1843423)) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 128657491050586) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4765294659) (lf 6051207673089068548108) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 114361558663204) (lf 131407277777063) (lf 131407277777063)) (lf 3473779))) (node (node (node (lf 40134926016521) (lf 14228217940) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005338427555) (lf 114359142408212) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082829) (lf 828753600833699860) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161204) (lf 999910180299456586) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187857) (lf 14630469656) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 5903588682303826657288) (lf 7449468971) (lf 7449468971)) (node (lf 1826967) (lf 936845489583030294) (lf 1826967) (lf 1826967)) (lf 3277083)) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 7453250292487068925960) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212065) (lf 936839992695898144) (lf 123710025212065) (lf 123710025212065)) (lf 3391821)) (node (node (lf 12819112095) (lf 8634103147273783115830) (lf 12819112095) (lf 12819112095)) (node (lf 42336097181763) (lf 7305631306099873546252) (lf 42336097181763) (lf 42336097181763)) (node (lf 16644907238) (lf 8781442903887011250214) (lf 16644907238) (lf 16644907238)) (lf 3506557))))) (node (node (node (node (node (lf 548869) (lf 85770966892568) (lf 548869) (lf 548869)) (node (lf 12819095703) (lf 1053944574500208698) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 1044925282898968588) (lf 55530505183301) (lf 55530505183301)) (node (lf 13355992209000575549482) (lf 114361558679590) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 79791760605869319544422404) (lf 15301959780) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035927981531652230) (lf 134705744887830) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724033677) (lf 1044926382947483668) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007707) (lf 130857454469230) (lf 1007707) (lf 1007707))) (node (node (lf 3288473609) (lf 16643981336) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 7305541231908302716936) (lf 11879702695) (lf 11879702695)) (node (lf 122059885166742) (lf 999900282413105174) (lf 122059885166742) (lf 122059885166742)) (lf 3178785)) (node (node (lf 32437673615379) (lf 954857684640268332) (lf 32437673615379) (lf 32437673615379)) (node (lf 846779546229620890) (lf 936845488643506184) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101304993) (lf 7231916398394055458848) (lf 15101304993) (lf 15101304993)) (lf 3424597))) (node (node (node (lf 1597575) (lf 136348502523928) (lf 1597575) (lf 1597575)) (node (lf 15100813457) (lf 1026937269984591944) (lf 15100813457) (lf 15100813457)) (node (lf 1026937276495052932) (lf 936856484028383244) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076833839) (lf 7453277332776530870314) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155085) (lf 1053942377691824182) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 101166210785318) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 8191246162823429537812) (lf 14027448519) (lf 14027448519)) (node (lf 3219847) (lf 127557309087814) (lf 3219847) (lf 3219847))) (node (node (lf 1812127763) (lf 1026906483658915868) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 5903633718300100444168) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245066907) (lf 127557308694550) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 8043618171440365453450) (lf 119859250413626) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325087) (lf 7453376393276635529224) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 8191237162221244547104) (lf 15504007331) (lf 15504007331)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 100059182333963) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 9150639022727563657306) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 8191029990041315360788) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 909828291610361904) (lf 974931) (lf 974931))) (node (node (lf 7526974222789667537028) (lf 1053954470104891403) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 134703329247300) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 6493974572352735019030) (lf 1728595) (lf 1728595)) (lf 3326217)) (node (node (lf 10182728842672787832836) (lf 918834384642424872) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015777091763) (lf 936833394015420424) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832738461) (lf 1044926383350136858) (lf 14832738461) (lf 14832738461)) (lf 3391803)) (node (node (lf 121506572230797) (lf 126457528238156) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819243169) (lf 6493920523659648335884) (lf 12819243169) (lf 12819243169)) (node (lf 1892455) (lf 7010528450110397169700) (lf 1892455) (lf 1892455)) (lf 3506539))) (node (node (node (lf 188423) (lf 1008900883859898412) (lf 188423) (lf 188423)) (node (lf 125355869642884) (lf 1103490769752735756) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634004080183119200394) (lf 7453205263087864905748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 958565) (lf 114361961480254) (lf 958565) (lf 958565))) (node (node (lf 1695889) (lf 94560953106456) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 134705745281094) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531287650685190164) (lf 7231871356900223533078) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3293461)) (node (node (lf 10256632915856673923078) (lf 1117004865827602472) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16644513974) (lf 7453223270889304653832) (lf 16644513974) (lf 16644513974)) (node (lf 14967070879) (lf 8191264180520473935898) (lf 14967070879) (lf 14967070879)) (lf 3227975)) (node (node (lf 2214846487) (lf 136354475212896) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 7231799293808627335180) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 936857585150640164) (lf 131407143297191) (lf 131407143297191)) (lf 3424633)))) (node (node (node (node (lf 548875) (lf 196615) (lf 548875) (lf 548875)) (node (lf 1318945) (lf 8412697184591615311930) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 936839991353720844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407411962027) (lf 7453340380972290916390) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 79174032212100) (lf 16644104312) (lf 79174032212100) (lf 79174032212100)) (node (lf 26940786663433) (lf 1103490770692259866) (lf 26940786663433) (lf 26940786663433)) (node (lf 936861435992506508) (lf 7453277320681902964756) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007229) (lf 7453376422963449479230) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 1117019159478976536) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 5682263782215928414216) (lf 12819226795) (lf 12819226795)) (node (lf 16711950549) (lf 7305793441184017317910) (lf 16711950549) (lf 16711950549)) (lf 3195173)) (node (node (lf 85232590831888008332066826) (lf 12214403126) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107357) (lf 891813890416492552) (lf 12685107357) (lf 12685107357)) (node (lf 1859683) (lf 1044931881311010848) (lf 1859683) (lf 1859683)) (lf 3391835))) (node (node (node (lf 1335443) (lf 819740903416971292) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 1026940568519524424) (lf 2885984291) (lf 2885984291)) (node (lf 56629748359235) (lf 1044946173620207628) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911055) (lf 127555698245674) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017446539126980612) (lf 1053944576715079738) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 1103492970520854566) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 8781559987581718446100) (lf 14966972619) (lf 14966972619)) (lf 3285391)) (node (node (lf 10134659219) (lf 1008900880973791272) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 6493929528659879837704) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253801626) (lf 7453205266386399789082) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391789)) (node (node (lf 18143888236557) (lf 136351925076026) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564831) (lf 8191264170624869285896) (lf 1564831) (lf 1564831)) (node (lf 1876069) (lf 936859783905493024) (lf 1876069) (lf 1876069)) (lf 3424613))) (node (node (node (lf 10000343173) (lf 125351036780555) (lf 10000343173) (lf 10000343173)) (node (lf 55528088969251) (lf 1103469878763061256) (lf 55528088969251) (lf 55528088969251)) (node (lf 99740291233317385855918090) (lf 828747003763834900) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007667) (lf 7453340386469849055280) (lf 1007667) (lf 1007667))) (node (node (lf 139275) (lf 1053958870366240852) (lf 139275) (lf 139275)) (node (lf 1351104630041640972) (lf 111063023444042) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1745107) (lf 7305631311597431685142) (lf 1745107) (lf 1745107)) (lf 3260685)) (node (node (lf 117108525670533) (lf 102259413696552) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091735) (lf 6493974564656153624584) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913153249393756454942) (lf 7453250302382673575962) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522875)) (node (node (lf 103914654638221) (lf 123159530176596) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416589985) (lf 7305577262904345001996) (lf 12416589985) (lf 12416589985)) (node (lf 65427854647335) (lf 7010555471708161441828) (lf 65427854647335) (lf 65427854647335)) (lf 3408241))) (node (node (node (lf 1237127) (lf 12482723851) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 114358605488140) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 6125057704176870785044) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 114362364133444) (lf 2007253) (lf 2007253))) (node (node (lf 1302663) (lf 128649974317080) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 15570960501) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 1044926383081701398) (lf 14832803989) (lf 14832803989)) (lf 3277079)) (node (node (lf 12282224791) (lf 1117021358502264872) (lf 12282224791) (lf 12282224791)) (node (lf 11585104751532957909034) (lf 828753600028393480) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826975) (lf 7453223284083444187168) (lf 1826975) (lf 1826975)) (lf 3457353)) (node (node (lf 4228112411) (lf 837769591081353270) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 1044917586317459468) (lf 13624729795) (lf 13624729795)) (node (lf 1071984270166769830) (lf 828755801064947750) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064886702104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756950164884652048) (lf 9150639005135377612858) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182403) (lf 7453277316283856453644) (lf 125908377182403) (lf 125908377182403)) (node (lf 130857655943338) (lf 7453376409769309945894) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 106507) (lf 100064618414134) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 114359545012250) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 909828289731313684) (lf 1695823) (lf 1695823)) (node (lf 1949918) (lf 1044946176975650878) (lf 1949918) (lf 1949918))) (node (node (lf 14026940553) (lf 10469572636) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 828743704423596040) (lf 16040583343) (lf 16040583343)) (node (lf 50033349713947) (lf 1044942875756363798) (lf 50033349713947) (lf 50033349713947)) (lf 3211559)) (node (node (lf 120407194837147) (lf 123157516910646) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 127555697967112) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 114361558630432) (lf 6913024067) (lf 6913024067)) (lf 3539291))) (node (node (node (lf 1089541) (lf 1008892087498440732) (lf 1089541) (lf 1089541)) (node (lf 6644097059) (lf 1035953265466703944) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 6051207677487115059220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 24696963120) (lf 936857585553293354) (lf 24696963120) (lf 24696963120))) (node (node (lf 95118293082253) (lf 119856096297032) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1071947978631921702) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085573325) (lf 5903651740395191353366) (lf 123709085573325) (lf 123709085573325)) (lf 3482023)) (node (node (lf 10403111059) (lf 589864) (lf 10403111059) (lf 10403111059)) (node (lf 837769598262853778) (lf 7453160220494521352200) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832853205) (lf 7305649328194964455450) (lf 14832853205) (lf 14832853205)) (lf 3211569)) (node (node (lf 1279039888305635340) (lf 15033172040) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325103) (lf 1044957168468213768) (lf 12819325103) (lf 12819325103)) (node (lf 128108474425541) (lf 6272640672762163413028) (lf 128108474425541) (lf 128108474425541)) (lf 3359079))) (node (node (node (lf 11074117765) (lf 136348502523944) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 1103492968507588616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206509478091) (lf 8191048004439824875540) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007267) (lf 7453376415266868084784) (lf 2007267) (lf 2007267))) (node (node (lf 385055) (lf 1053962168901124186) (lf 385055) (lf 385055)) (node (lf 103915460059301) (lf 15570763899) (lf 103915460059301) (lf 103915460059301)) (node (lf 1794259) (lf 1044923084546768918) (lf 1794259) (lf 1794259)) (lf 3211535)) (node (node (lf 116558232961156) (lf 1026922976333217832) (lf 116558232961156) (lf 116558232961156)) (node (lf 100617327796375) (lf 936836692550352904) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025195727) (lf 127555698114586) (lf 123710025195727) (lf 123710025195727)) (lf 3277119)) (node (node (lf 6936696433977169445004) (lf 136353669906516) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 104465954111648) (lf 1044916486805815308) (lf 104465954111648) (lf 104465954111648)) (node (lf 128108608643271) (lf 1044931881579446308) (lf 128108608643271) (lf 128108608643271)) (lf 3506545))) (node (node (node (lf 13745036271621) (lf 13690830859) (lf 13745036271621) (lf 13745036271621)) (node (lf 88859811084653856798556166) (lf 1103489670777962516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 182524098150412) (lf 936838892378947604) (lf 182524098150412) (lf 182524098150412)) (node (lf 2039929) (lf 114362498351174) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 589848) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 5460866824533992112136) (lf 7449485359) (lf 7449485359)) (node (lf 1728711) (lf 828759098526138390) (lf 1728711) (lf 1728711)) (lf 3162395)) (node (node (lf 18143619768329) (lf 112161729380396) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916399583387) (lf 1044926382142177288) (lf 103916399583387) (lf 103916399583387)) (node (lf 193520556818464) (lf 7231871362397781671968) (lf 193520556818464) (lf 193520556818464)) (lf 3244363)) (node (node (lf 6375858207) (lf 8634031089679745056822) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 7305604284502109274124) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093924) (lf 7453277330577507614758) (lf 136355080093924) (lf 136355080093924)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 119855827861528) (lf 1335429) (lf 1335429)) (node (lf 15100813471) (lf 1053954470104891464) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182341) (lf 114361558466572) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960551) (lf 1044946175365038118) (lf 7449960551) (lf 7449960551))) (node (node (lf 1155211) (lf 981884783653765174) (lf 1155211) (lf 1155211)) (node (lf 58827831861283) (lf 134705744969760) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 936856484565254164) (lf 6375989319) (lf 6375989319)) (node (lf 15973728446) (lf 936859786321412164) (lf 15973728446) (lf 15973728446))) (node (node (lf 7674638256168252833928) (lf 126454307012636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288670225) (lf 936830095480487944) (lf 3288670225) (lf 3288670225)) (node (lf 12765696388194831515674) (lf 936859783234404374) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326247)) (node (node (lf 120409073868947) (lf 136351656640566) (lf 120409073868947) (lf 120409073868947)) (node (lf 1432179319744348190) (lf 1044939576281907208) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15369789635) (lf 7453340377673756033056) (lf 15369789635) (lf 15369789635)) (lf 3408225))) (node (node (node (lf 4630585349) (lf 1105960) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 1117021358502264904) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 7231799298206673846292) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 958563) (lf 127557308858410) (lf 958563) (lf 958563))) (node (node (lf 112710479093893) (lf 125353654517832) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913991695749628042) (lf 909820591472197674) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912791199888) (lf 7453178242589612261398) (lf 114912791199888) (lf 114912791199888)) (lf 3211529)) (node (node (lf 14161240211) (lf 15033172008) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 6125012661583527231496) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 7231871359099246788634) (lf 15101305037) (lf 15101305037)) (lf 3408183)) (node (node (lf 121506840682651) (lf 16643981384) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819341489) (lf 5903624713299868942348) (lf 12819341489) (lf 12819341489)) (node (lf 1099005867797004484) (lf 7305658340891777351716) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3359083))) (node (node (node (lf 13221798021) (lf 819749699509993516) (lf 13221798021) (lf 13221798021)) (node (lf 125355869642914) (lf 666609718516678668) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410416439491) (lf 6493974571253223391252) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859763) (lf 1044946176036126768) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 1117019160754192486) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 134705745215550) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 7453223278585886048278) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 30238247673875) (lf 125351037042728) (lf 30238247673875) (lf 30238247673875)) (node (lf 828762948696850582) (lf 6272631650169745866760) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101321423) (lf 936856484967907354) (lf 15101321423) (lf 15101321423)) (lf 3195205)) (node (node (lf 8117414155484147122316) (lf 136354072559706) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033730115) (lf 6124994649384040972300) (lf 5033730115) (lf 5033730115)) (node (lf 128108608413863) (lf 127555698196516) (lf 128108608413863) (lf 128108608413863)) (lf 3539315))) (node (node (node (lf 40134926082057) (lf 14630469643) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 134705744871444) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 7305658332095684329492) (lf 121509793849541) (lf 121509793849541)) (node (lf 25233924212) (lf 127556906319946) (lf 25233924212) (lf 25233924212))) (node (node (lf 1140957193) (lf 15033171992) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 6051162634893771505672) (lf 4228243495) (lf 4228243495)) (node (lf 1630359) (lf 882806692101259286) (lf 1630359) (lf 1630359)) (lf 3293467)) (node (node (lf 32437673631771) (lf 125355869110316) (lf 32437673631771) (lf 32437673631771)) (node (lf 102816351084699) (lf 1044928581165465608) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321425) (lf 1044926383752790048) (lf 15101321425) (lf 15101321425)) (lf 3457357)) (node (node (lf 14966595743) (lf 954865381221662778) (lf 14966595743) (lf 14966595743)) (node (lf 46734143692867) (lf 7453205258689818394636) (lf 46734143692867) (lf 46734143692867)) (node (lf 16644907236) (lf 855785095410728998) (lf 16644907236) (lf 16644907236)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p32805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4096073902381f20c9a810c33f1eb5407e0938f99867e3e023b3c2a70022063236cc0dd0db21f843b38f98a03b00e4057501b9f761ca280cc58b09851ac6032803d045e1ac415346df8dbe037280bc7290fc21bb40b2501585820c9a809c4f10a210596032817702c9404607180f5064d403e30184509fcb05dc7f2500d8daa03727a8cf5104ed1f6e3fb87db0ca91c7613a871d0f361bc40b4500b80ca0a3401e8080a0130dac1cc4f739ee61af2803c177020a0a3c1798f5aa00b078c1cf4f5b80ca3e543cd871d04ea00440028f5a9f2b019436286f11f293e167c282788eaf1f2c3ab5003824e07b404d836b067e06347f586fb9f121bea353c01701ba1a9c35250018f361cb27b6c0a31ed93fee0f780991ff53ffe11d82e89ffb04bc7e4476d8eb61db27fdc399031a1d643cd86fe8d671acc06e4ff980ae0b647fbc23b04b93fd636b80dc8d5f0dac06e86af03193fce0d582129fe33ef41094fef87860d8a7f6cfbb0d993fae093816285430dac1504f4580e23d127f4c09b05413f9e09881e08e8f1fdc3a34fe580ca04140f3821302c63e243854fe38f961caa7f0c2a31fbf02ac7eec72d0f361b427edc09f021e0b7c7d74fd9920a27540a289208d631cb400b879b0d613f5e16f83269fab0c1c140467b8cf61fd634587e50fee1fd2391c7d50e453f4e34083669fa3038c0778f8c8d731ae43c54f45860e3d127afcf5f0e511e3e3fb878e9f9f3e2439447e78fd21f9a36ec6dd01b91e163fb87849e071c9478183209f5708cc7d58f4e9f9b04347a44fcb895603ea351c10b0d453f260378207069e05c27e3c2a31f8b037435387269f871fbc392408b8216022a7e0c0511e1d3efe3f087189f7b1c2c7ddc7e10d813ece034828f1f653ee603381649f6f05dc1094f8180ce3e023a2c8010e893ed60278ee29f6700ec04046cb8fe21b2a761c6550d163b0c3ec4fb182223ebe02b80c49f5b026c03482331f363eae15187171f531fc43934f859f0a1c627d3c22507b13e960348f9a9f4707940d780dd015a1ace36a87ef0d911a8e04f804d0189001e38a871d0d461acc35e876b000d3e8636c80dc800f001c0424f9f8fc21d9a7cec71d0f361daa7cdc23304ed3e662e68f9787c210ea7cac0810006058a7c9c0511db53e4605583210d963e3e3f887369f1b013c0454f8b814a129407d4f879f0e03727c1cf8301b93e263f086ec9f0f1bb47c2c7e10db13e0e36d8ef902c53e0606e86d90d571aac37681688e771acc39d4007800e10da7bfc05704b93d2604f81c91e913df63f786e89ec7019c7b14f7b80ce00f408281771ef302047a5c0dd1e961af27bbc7cb0df93d5e7ab87149eeb07b40b14f738d461ba40b24f718fde1c527b7c7f10df13db611d82be8ec71fbc3b14f6b81ba1b64355876708691de606e86af8df21a9e3f886d68013063c37c86fd0d4e1abc36b877901ba00242254f698dfa1f2c3bc4f678e0e08527b2c109042603747a58706834b02840d24f63824e3d8606e86d91ebf1aac37681649ebb04bc0b846ef8dde1f2c38d4f5b82c602047acc6e91eaf1fbc35e46e38fe21b8a133c0a304cd3bb60528eec9eab1acc38e4f53809a022a3e0c7f70f813d4638e80dd0d661b72133c30f0575097e12f801f04cd06a605081a89e9f08cc13a41a9826e06a27a6c32101ba1cd47a5c7ef0da93d2602a80c49e8f01c41898f4584720a027a1c4f102ad1f4e31b86b78d6e1f4a7a0c0210066097279fc0531da11fce3f9868a9e7b04541934743814206a235dc6bb0e853cee12182450cc53c8e1c985471e451ae635c87ec9e7308442ba4f378172125235ac68b0fea1ad479ac79f0ae53cce3388678836b06140da4f299e521d12796c68b0aee3cb43fa4f319dde00d239ec8010e793cbe2b987851e5b1fdc3cf4f2b8d6a1fd434547038e061e1e3f487868e9b1e543d3874c8f071e0c3c6c8010f193ca640087e29e4f0e0c1c2833305713c96124831105713c8e11080b903b93b2e32b8eca9e430e4c3494f1f861e0ada78ec30d05713c6e2a1841909193c6629c845d09191e8633c8573098b1f9c3f487a0897712ec07384c49e2f007401884229e2b08f411d83869e270ea41c14f118a0a14040a04f0d8d2214f47864f0f80da0242786c22903fa0f42785c13302a13b661f78ed89e13029425683ef08d93c1e09781509e0b054401782629e071fbc39a4f01871a0e1a3a8c7ef0ea13bfe1c886929dfb039c07b8228811b044c0464efb8ed23be63e586ee9def10fc77ac5d70cc53bce07680f300693bc634587af0fd21fe2777c23d047e198a776c4af08d93bae34085109dd301b408d808c9dcf12d407d4ee58a7e1242771c1131db53b8629f84949dbf160c76ec4a90985023e0368115011d3b6e036808e9db3029425684648b131624349457b8af61a4a76bc1ff045215f43494ecf814a0fa47674ed5894e3b4e03983e7087d3b46036811701193b3e23c84a508c93b362a383950d253b2e1c98ec98a8e1a4a763c68708923b1628c868b0f1a3b0e40087f29d830c4415d4ebf84820ada75ec6870892182275dc6650cf616cc75cc7e50f5b1fdc3d647318d161cc43ea87fa9d6f196475ac53f0d253ace34384490a3d3ac609f81a28cff199433f467d8cca19cc33e44d589a6135401a4eaf84820c34144429384de0a4a33cc6650cf1) (ReplayFast.packedGroup 6 0x27c0628fd107220b9239bc10d013e0dac83381ab018e0314114853f07221a4c32b861913591bf604886ab16e6350c0fd806f02e2048400e836b03de2abc04d82f50e6e0a446e08fd10356063437e87cb0e560c741524737824200741b581ef020e0194557810d01360bd439b822f1b823f440d5818d0df21fc436b80dd092e406470d4fd1821a027c06380c504520b8c75a4737824200741b5809b05ea027c15390670e4e06ac3f880c50e6e40da048c6ab00de02446a88df71c4e02640f7836b05fe08cc153872d0f361bfc0458c171fbe40f46c581af20ce04947e88c8ea07b01bc0fd81709fbf0264090812f031a06c464740918d560bd481e80911a9e02647ef8d830212022c60881af03b3421478741d783b21a440eb5085806e01446e4828b05923e427e8cfd102e1024617a806f013608cc7ef808b20d22fe469782c505461c9c3f8873720de0a2c69c80510121420e08182c5035e41f2840c121025e419c83fd07f035e06b45e8507f97fe06c4633506985ea41a283ec09b06d60a9c396879b0da2419c00180aaa0df0bd40848320a0d70b141618c02a0cf026c0f7836b20d6063281ec2f51be2350c04d81ef06d63f7c6bd81090116303416281af054a1cb43cd86d10dfe419a3b3c09b0e1a1c243e587f10e561be43b3408b809a01bc0454f8f9f1e1c9a7efc06f03f640f27b9cfdf05491aae3558f731c1e393c6ac8e3105e60264119906f1b3e04243768c23058a06bc151872d0f361b440559075806e3c3a837d04b184641bc839d0471bc141be179809904660b14151872d0f361b440818043015606c4836cfb519390236026808c9ee73dcc6a88df71c4e33ec7f5c09903de0dac093806905fe08cc19f90729ee70bd43768f731fd6353c67981ef024e0cfc38e90179f82372238ec069045a0a2c38e4feb85ea026c1198feb197e2fa40f7836b02060b1415387270e5a1fc43cd87370da21bfc80b8cd1035e419e05580030319405e1628103208e337c14583209fd708cc04d82f503e60cfc7f58bf9058a0a8c83387269fd70cfc0f98233013601a417a836b20e93dce17a806d1be2350c6758c0d013607bc1b58127058a0a94396879b0dfe06340d781b11af632040898f8c9ebf07bc034833f1fd53d260338f5e8ddb01340858eda8d571aac3768e0f1c9e35647188b9d1a160bcc14780990466041c7b9817702ea367c64e810d1e913dce0f681070466026414782f300d241b47b98c9d00aa07b41198099051e0bcc03481ab0392367c374901720dd1ba609381ed0d7a1fbc3748164a0df041c83782a30e4e1fc436b870901ba085424b857109863a4a837c107010200fc744809f058203242438e929ee7049c0f6810700d23dcc7d9506da0da3eb415185c70e521c9c3f087f10d821b5c040808901ba00fc218906ea0db027c16082c31bc2015c062901782223a4a7d5c0330062099478d81589e933d241608f039e060a8a7bfc09920d91bb635586ed1bee37c45b98d4319d6026c1b581ef024e3dfc0c68fab1af606b4640901700aa026c17a82a7054a08ac11782c104ba37027d5c1ab05ea04347d58faf8136027c15382a5045e0b047d78dc09eff0dac04d82f50dfa1f2c39582a7054a08ac11782c11efe370283dc12703de01941b582f520f305a483bc6f120e31d641d046ed8d560bfc376833f197e33cc834c09903de0dac11982a70e4e1fc4832c7530739402602a81508ddb0bfc03486ed168a35446a78cbf020e0a3c04d823303e6401c7a78f5b1a5e1c640ba87e118a61ca47e682c105451bb617f809903de41a41b58233054e1c9c3f8875320111aae83886ab0dda37dc6f88d43181a0bd404d836b03de0b141528fab8e4e1fc43a982f507391bb619f9065197d1aae8388fab20e202640f786ed1bee37c45b98ceb181a0bd41b58065024e0b1435582a48ddb07bc04c806905fe1bb47138cfb06d608cc83ac12720e70a9c355c6ab0e511bb617f806903de0264834836b04660a9c39487e10dda1c647a7828f166e049c0b4506999e6049c17f806903de41a2838ce0f1c9e35647188b9d1a16308c03482f3013208cc147810703da049c01c82c505463eb439487270e5a171c3f087f10f361aa436086d70da2005c04280dd015e0ff4216906f9d123a3c76a8e929f57350c5a28d5117f2353c03482ff051e025c1628faaa0db064c835cfe3054d41a61cf86ab0ea9419e3f88753073d3f8e7f186fca0cb026417f833f19f62cdc6798be9051e041c1b58233058a3c0c1535063823612fa3acc79b0eb1417e17f806903de402482f8f4ea0c31a441e8505f8e321f843aa505d9c8e0a3c5c8505b9c0a416619f8d028ef71d6c3bd408f80a2023a82bc7ef0ded415604b81030592010c0555053824605cc0b1505181420814820504f83f603ea826c23904c51b6e06e86db0f961e642a74fc59f8a0a9a760c0a31d81145e28b8ec2a097013477150498db60372823c0511dc541160d5818ca00701a48015043823a129c07d5041823a40fe25480fa8d671acc057503d82e20074046503b81363e0281cc7630d7940de1608320a06b11bc25f503381ba1dd436b500f87c2403a7c2cf8501b940c617c8f4ea05f0474815502d8eca1dd63f88774a057028c18280fa88d302942345029823208a2236c0a508d9409e038830701f5407e0f78099203d)) (q (ReplayFast.packedGroup 6 0xa9e04d82a688a30274228436f8d120dba28fc6870a3d146e343851a86e71a241b943718d120dc2271c66909c50a9604d82a48b6b199c2da45b18cce16c22d9c6670b651eee0378f8c8f5f1fa43dd47418fd21d023d3c7e90f5d1df63fb877c8e5f1fdc39746a98fc21aa2388c7e10e211b963f086e48ee71fbc80646a18fde1a823aec7ef0ee51d3e3ae874e8e671d7439947058eba1c1237ac75d0de91e963d387a48f2b1e9c3ca478b8f4e1e2a3c0c7a70f011dc63d387708f7b1f543e247b78faa1ef23bfc7d50efd1dbe3ea876e8f631f543d846ad90021ab23cec8010f7d1e6e40087b68eb71d6c3ce47618eb61d82389c79b0e251e663e587988e1b1f2c38646a58fe21a923afc7f10ebd1c3e3f8870e8d171ffc34547f98ffa1a2a3efc7fb0d151f763fc868a8cab1f7c32a47d98fba1952356c7d90ca9005e35680168d531aa400b46a58d4a005a350c6a1002d38f608280651c793c761b581ef05f60e62785c06503ca041c0bc828f007606b471e4edf80d240c2761c12700ce3dd275fc05b02a13ac60388fd49d5f028c7924c2d81463c72396c0a31e3d1c9e02d8f0a8e2b046c76f4465814a1192066c09f0199032604f80c88b8319b42e0428180e20a02233c0a508cd11ae052846a851301c4144428580e20a12141c07105050a1e0388286857f028c15f42b781460ada15cc0a305710aee05182ba8daf028c75f42bd81460af221fc073087d05c60378170812701b404940c7813e031a062c09f0189032e04f80ca8b7f19b42df45c58cda17122e1c66d0b8513ce33784f28d0719ac34146ab81423ac20d1c0a10345068605081a0834f02840d34433822e3e4a06ec0711d5d024618b8fca81171aac0488e0f1c9e356471882f3013208cc2198d9f0212022c61182c5035e0a8c396879b0da202ac01b80391e1e2e72045ce4f0866367c6ac81e51c62026456e8ad901162e7410b8c9d025e042456d806f02e2082474a80dd05820b0c8488de081bb08cc179806905461c9c3f886d701ba1bde24f86fc842f0a3c08481e5046602641798069024a05e40d6803b1f661af43f786a10dee1c5400b82171f611bf627f8e8e886738c41198d590132393c1798f5d193a10cc6118103058a01040d88fe088673d7464e8d59011a2e747278e3108661b560f884fd1d2910ce01d828f020e0494119809905e601a427f84fd1d1e419474a4217831e3e6c7a78597099a0db433a8ec2811b01bc04640918d56024410b84331aa22e145618df71c4e305c04c81ef05fe0dac11980ff054e1cb43cd86ff1fbe40f46c581af1f6241f464782c1058e42446e9443385ea10cc36a8d43168a2fe46a78d2f051e025c162823305463e3c83746d585ea02640f786d5185a2df455e8c111b06041c1478039035e1bf47c88c8b05820b246e4909180b604bc037817101d213fc27c81571dde13c413280350b3e0fe271ecff1010130b603481ef01320bd4037836b0466420415381710e4e1cb407180f704121fc43cd86d70da23dcc08380dd212238f46165091820e026461682c5035e407423784bf1b5d30b6616849f09fe30a2841c069010200dc0a84f7385ea2d548418b089c7b0b1483e46d581320bd46f88b731af630341b58107035e00e41628f72886710cc6a78df116fa0a3c083806903de026455e8f5d191607ec17a806f02e200bc00e813b027242441168dc909fe13f471a86631c76127c71e80dd0b721b5413087ef0582425639a8320a1270b0412e5091851e041c03481ef013200ec09282f509fe13f471a8e3b20cb127c06e8f510daa1b5c3f787f10d7a1a94042842f002d10ce17a809b0866350c5a28bf90466041c1478719858a3c0a219cf5d03f60bd403781ef06d641940b882f501360dac11982a70e4e1fc436b87290fc21c64354806903de00c4090906720d2041c14780dd1f36125c2e39091036200ec00b8433087e30a2848c5c7092e2f4401c8017086610fc6515069963a06c458450658136303464082c5024a06c41528fe303193d760fd86f980de3d7210bc0910d56085c6a88b851bee389c04c81ef06d6019417f8233054e1c9c39687f10f361b5c37f86f91b16041406e8fb1191e04bc03781710412397424f84ff1cad3ec604c8125035a063237cc06f03f605c400e812102720e2439b421781221aac10b8d4f1be22df404c81ef00d20a3c37c8d830dfa3ec464550458b5200d27d8c12f00aa0bd4037817101c61b0401f8e339e8638ca392c487097d1bf60838179035a3fc47d946f99be207ec0378171025e322c01d801d021a0a3c03481ef01320bd4360c107013e13fc27e8e351c76127c06e8f4d0daa0b043f780c90d7a02142208e39090e38ca10bc0910d561bf403786f900d241a45a28d2f0d82314c09781710412359c07b80e3025e07a4083809b05ea40240d5872501ba1b543f78707042e15c42618d648e4b127c27f8d608d8307a4083823301360bd404f81791f661af436087ef0fc21c9438582a304260b0416181ab1a723ec46b246f981360bd40378b731a8635ec08381ef06d6423c640812f02e2038c83287f10df21c9c1538faf00224112847c179035a42263b382128dfb1aac84486fca11b041c7d95089846607ec17a806f02e20074090813907121cdc844508b83ee13f46b3508983f62a4c8429087839e07443495085821a) (ReplayFast.packedGroup 6 0x3ebe7c78d7b0dda30340d782f11af6042460682c51f473e5c7e08dc09f37238c473839505d13e5e021822f1f2b02ac7ee82a29e933d241514f9181360b0c1178f029f1f022c1e28e049f1b3e247dc4f73893e1dca7a8c11b04510fb61f683eb0cc53c2e0408f591d85393e2ae86968ea70204152c6bd02973df47dc408b81160ce4152814b0ea51bf67c682a68d83013c76d41d983623d4a0a5c6c1054a022c0a586fd03b12aee3d2857283b330446c18d4f035e2aec6e4833903b22df43ea8f0b19e6322c097805b02a2055c2a28abf872607720eccc111b06353c0d7810301320bcc0ec4abb85e60a2c38ec10300860b247a846fd82960a9417986c101160ce4119871d0e561d5c55d86fd1ab12aee152808b067208cc17986c10e3a1ca47df8275051e0a2c395875702962aec7b98b9c95773c747e08de08e3b0a8c72782c517f1052e1528f9102960a2c1478dc9208e2df20a5c08b054a3e446a786c118221c7471883391f1e052c5be4237823612f20a5c039020607bc04c8abb157e0bcc034814b0e2e3d5436586dd092e08dc6e48faf015a11bc8318e38846f00e40818f550d8a021438b870f0d9608b416482570f96101c11ac4730f021fe20a5c039020607bc04c82f300d20ce413a82790456004411b8235045a37247d7814b1916016c7ca8ff50d963e5c0554f9580723e8a0a5c0390206026455d8abf05e601a47ca8ff51f421b2c3718f6f1f7602b40c780850fba1e1c0a584c9080a138a7cac03902062aec55f8f9b0d7a1afc82b86e3031e1fcc0a584c90d5a173c7ca4f9b9f3602127d7c1ab03623afc6454f8f9f1e411c6e44f8f82060bcc11682c904ea3dc484a471d9c6207bc19c8cf3024e1c745be828f0672040c17981ef024e1c745be8f5b02ea322c7d7822d1b92016c115909302060ce41908f8f0e713ebe13a8fad8e363be40b4471d85e6411c38e8dc89f230a9417986c101160ce41198f9117f20b1415187291f7e09d4145828f1a72411c5a24f9184660bcc72787290e563efc3ab827505160a3c78e907317393afe0978ebe9d1f3efc76f4e4f854e0a8c1b582c518451b06152808b06721b043a9ce4f1aa2389c17d836b04661d4a36ac1771d851b0637682a501161b546a78e3116fa02640f786c11b063c2c64583390faa33cc02a8e31020e0a3c55e82f3013e01a471584fd1c763a3c13a822b045a37247c88e35093e3d347cbc2c10f7d3a3e38d8757073d1b06179828f020e3a3c0fd810d1c6207bc04c8abd00d20ce47c28c8b024a00ec7cb822d1b92015c3604fab8d0217f27d1c1071f360214362873b21260c827cdc4311f293e5e55e81fb1f0a322c01d8107051e0bcc03482750e2e3d5436286dd010a1a942168f9589fe38d27c2c05503924212747ce3103de0ce46798f5b02ea322c0e4900906620d8a36ac2a505e61bb4034808b0672026c11986d51f0a2e7456c8add1ab2367c14781070faa079410b8edf1a16327438b8f551f521b7415182c31bc2015456d809f09fa3a5424f8e8f1cca3e46097806f0696055c27586631dde0fcc01a4f8584660bcc19c8f85051e2d141b587539e3a0a9c7d487529f0b08cc17983391dbe1c5c38d8fa90eae0a9c1b586fd9a5e07a41cf46d58466026c179806906723e145ce8d59051e041c76f87171eaa3efc7d486c505460b047e68c9d024a00ec84686a5010a05d468586fd0daa3e8237ec42d0df93e1611982f306723e140fd8f9105160a3c5b3905d14ae2d1402b834b210a0e240e48737024a2c727c8cf850466026c17980691dbe1c5c7df8fa9054e0dac5a281071f22422c7d04f91821a125c80c8d649f0b08cc1798f85051e2d1459b836b03de049c15387291f1f3e240b44f8584660bcc76f87171eaa3ea415382a306d60b045a28cbf1f9a041c0f98f9502ea314a7a9c1251e090a9604583391a86383c6f88df706d60bec7a98c0d058a0a9439587571e393dd609381689ea7350c70781ef1be20bec1b58df701160ce404f86ed16e6041c83d8ceb00de3e146bd83991eea1d4c6408fa900aa04bc15382a50456004411782c1006a3fec6e081ab1f5e03340888f529f0b350c0f7836b1f1e3e140e48c809f0b350c1b581ef1f0a3e3e08682fb1f5e3e36395875707313e166a1812505f60dac0d58ffa9ef707dc83c4f7583ca423a004c09d00113c0e1788f029ea700847d54f51812e3e42359c0970d653d3e0348f509e4b01a47c24f1f82023e8a77bc0731ded1ac604d86b0800f01ac0034f0d83ce3dea782c2fb20cd0a8604d82a09003027480747ff8946154a3fec2ff203d1fee24d8f968fef151478647f180b63c123f7c1e720a51fa608a8f528fc301cc821416583ce05923eac1e7200d1f2e04b901c8f8b0be47d647bf80b60972042c065010902060328080810f0194043408380ca020a044c0650111182634286088c171a1430546078d0a181a302c6850c091476343851c8a331a1c28c418d8132063213ac06904e902be04b80ae8167025c05942a381360a8a0c7c099031d064e04c8192886f01ac21b40ab812e02aa226c09d089910d60358434887701ac21d443980d610e20c8c099032109ee034827a84ef01a413b427980d209e20b4c06702d1059e033816682c7019c0b1444b813a112a227c09d089d02b604b80ac8163025c05844e78cd2139a272c66909c9))) (q (q (ReplayFast.packedGroup 6 0x3f24017813b027213f427f8663175e2e9c2dc849f1f8e09820a3c2f1168a2c740d681250212026c82e8fb280971ce4088901f04660bc4376808b072e073c084804b15222a545a2814718a601547fe8cbf02ee1f540f3833d15da0b0406484871aba00fc04086bd1f864254153404b8e7204440e7901f0116012c57480551ffa1ba40bb8d230d0232bc16080c503a607545424cafa1321f12374cffd00aa07940888aed0582031406481ab03a6075424386e91a222b8601f8e3c8dd304243748ae10d252bb60848111046601a4178809b05461ca47d48fbb1f123fd40408497000600fc25f848702ca3442574c1e50212044411982f10136027c574817902ee310c037820709fa13fc6558ca3093e3d3c2e68091195d2ba6107811115da015c574909b05820314064848920a5426e3e286812133171c2fe5097865642561b890918e8a1fca374c03f0dd202027f0cfe10d79422e1f38422a06300cc2124739a03e1bb439c828f17591ce639c8d64828f08cc17881790076423483d86bd0d7e34e47b88fc30dc6015c13a8fa505460a9c33a82c1065603141b881ab0e92051c3a0812306891ce60e7901f0116012c39c801d00aa015c7e48aed02f205dc6214739a0623ff439c8de982ee347a39ccde911de419c08487389bd341ec6f45031a06205e4654503184660bc457688ef20620a8c833c2c1047d40c63948fbb211a32a27e3c2c11f8d2bb683d9031035a31d2574caed15d2085c65641cf8116073c832c3c51a5d407e5568d429fa71dcc7b346258afe130a025d01f01162ab47d18fd320ca295c02a810903ca08cc03482f10136012c36e900105460b0484880c480972eb47fe8b37024e295c0258b672116074c0ea8a570d25012e24b823300d20bc404d82c30f8a0a8c2e387290c4a2ecc34a8baf093e2e9c76a8ba1087e012c1ed86a8a0cb015476d46fb9f721bec0c7505d83ca1ca43958fa91f123ddc3868ff5031e08542a68baf0d2a2ecc2508fb9174e141459b4fd39fa6407e085811117593f4e107823305e23f4c80f82a305820b0c3768b6700ae0314064854720a70e4c0ed501f813e04240f2806905e2026c7d490011fea1bb458e8173166e01bc10384fd203e2ebc2518bb29fa708cc1788fd305460b0c16086ed16ce015c7eac23f11dd3f4e08481e50e561c343768b1d035a084a7d1caad0116073c145828f1f463f4c5aa8fc11add3f4e1198fd31f6a0f1482e4fd385e20f1460e8c97058a040c0d880411f293e8e1478fa3078a412c82e4fd1804a09727d9c31d05451c6616080c8839f2ab4119809b1f66041c0e7871920a62ffa6d9d0490f32154238ccaad04663ecc0458719039e419a38cc10705e2026c38c41cf9f66041c556823305e2026c04581cf1fa23f546338d951ffa33440f6812720ca3f4c6d94f739eaa3dca832c3391f5a3b7a7eac069024a00ec0ba8cd109fe13f46d58db103e241927e8c1cf1f66022c7e88fd51b29424e1ee8daa9fab3ff4668812703da41ec6b78057020e424c7ea80b9054a020401f8da31b6616f4278842a9fab041c7ea82c10e71424e54e908b2123074c847c1d50d253f8e0c68fe3054d422e02b8fd5018e056c17190858a861a4a7e8c1cf1f6641ec6b78057155a08cc1788c67024a423401d86bd0d7e3f0c37182a30582051c0d580c5022236ba0e7cfb301160f140838acd1f22376c0fe80571fa207440e78692a0fb12cc769507b820e0bc41618ab0a06340c41618c75024a423401d90798d7e1b8c0a35031820e08cc1788ab1054631d43948fbb21193ece55682330136022c8188fb317fe0b140818f029f673ecc0819067878a30727d9c23301363ecc5849053858a3c0a7d9c1131f2608cc7d95031a0623e8a747ce8f0e5140c604586ed078a2e4280fc31701f6125c25a86dd03e22eba807c2070df1401e0f681271f713ece04d8f911e060b146014fa38dda2d5211fc25d047e18620e7c057021a0b8c0e780c49f1f3be47dc4f73893e1b72542ca850d252ab60458f8f1af62ab47d18b731c0a3dcc0bc90069ee73e8c5b98e0502123dcc6068fb3058a06bc01c8ffd015633ac3668127201d3dce7d18b731c3e0a4408482f11ee540762de84269ee738146e0901d1ee632047fe8ceb024e1a041b383391fc93dce6e0901d00760494702806503ca026c8188ceb09fa1a0427f8e1d203e3dcc70b50438076079481ecff1010540c601d81251c0a07943408fe1203f1b843838149042a13842b88510a03b015c55781ab035a4034640500f9f120592806c7f10e4e05442dc8135826a198a7d1c2f102121bb460682c5035e3e8a7d9c109181a0b140d78c81024a010405586cd0dcb1b940a34faf8f1a153428c4aad9f1e35ec084808b1f5e2dcc7d98c0d058a06bc01c80ab0d9a38147dd8aad0102401e64081771ffa33aa7d9cfb31c091ce6178809b06423c0c39c80051f7602027fdc1e5035a00ec71e4fb3955a32047fe8fb319d53f867be81649f6705dc02a81091f660b043748081007e384470d8fdf8222121c0644fd580aa056c0a880c5019a00bc0888f1b04c93ece084817701363ecc04080051e053ece17881091f631b1439d8320956308bc01e82a320360202556c065021207945588aad05e2026c0d68179024a00ec04086bd0d7e1b0c82b87730dc61c340c78149042a1324762c54d1d89) (ReplayFast.packedGroup 6 0x1bc827481983060be4119809b00d2012c036904b18460dac0f782a70e523ea47c48ff51ebe125c5f481fb01f620641e6838495c307bc0f68d0a8d6306ac0c1804b0d622b8260bc1ef03ca367a570c2f904660c8c5368c2316122b3683f836b0f760a9c5f48729155f3e247af4a6d83561a8c0628b5500aa06b458e46b180960c8c1e78c1d0d462e420c1c04b0d62060a370c11d097d060e5668b730306303407f8df11a86383c17d836b155e1b845368d7a958703e425e46e1959a2dcc6f88e0f05f6060c60680ff155e238c6e080391a862b8435e80830d9202b405582c10dc2320470d846f03de019404c804b1586125c8248ba18eae2432561c119097d1b8657086e1024a07640a4822b080a097402f8e10955f350c0c18c0d009606bc5618d7a921b0f3c78e83391eba416a0c1c04b03061ac61e18e048307350c6f88b851af6383c17d8183159a2dcc082836b14d910b61e38e0e8307012c70283c30096043c0d58d43170a35ec0d68c8100aa031417082c1018e2b345b9810503ca3f6c6e08e1f007a37c4117809f00ca0264707838505f60dac15087291f523eec7fa8083092e2abc2168121024e060c675806f01f6054c48482090a8614ba216c4971be21ac41ed842d1c2e10fc2ed861712192abe24b8aaf061638842518e1b1c3a15ec2614b859586012a5b3c0651d8a1dca576cae10d7a020400180051e092b861b582fb20ae3f0c5678011054d2b3e1b581ef03192b366a1804b155a2b0c6bd8e05181a04040d78df1159a0f0c7074acd85f6238c0478dc095870f3c7024aad8116012a1d3c3a701f52a46184820b2081052e105814a950b168c30c4a6d83ca4222535c3dd0869022e03687e88097012c0458e468123081c037809094d3085405688e78d961c22045c04b011638aa39fc039035e38f210bc3550cc5052e18b8ee68163167430c408b8096354c0a5823305e6022c162804b1f4606bc5488739006e3c3c5c8408b8096354c0258c1d1f460794084809b02960bcc034804b01161bb45c8828f016205e40bb8c971a06081c097817109fa0ce427f8e7d1dbe3dcc73a40b183ca02c410b828f20f6376c02a8e7b039e1cfc06280c90356121c5708e6c8e7f2b340ea46e99f7a085210bc1111cf502c65658acf042e325a025c08b009602c46fb8d511c4e2b0c60b82f9078a362c0d7810111c6374c4738b850dd2323c7fe805b19f6049c39f8e5e8dd30be411981af00721ba408081e5013201a40928e5f0ea63df4350877302ca33ec24b83db0dd22b0c8218fc9085a04ec09c8ef71cad239e60b8df705f235446c581af0202238c7e08dd291c70b1c7cb47c584c216e43314739807203fc7ca40b18096022c0a582f30e7204240588d4f17f208cc16282a30e523eec3e28c531ffa32fc4718b45051e00e40bb808091c70bcc6a78bf904661f1454a8c528f8b04240d980410f8902c605888e31822239c0bc817719163ff467948e7807206bc14781e51c79238e179823311c600e454848e382120a3c5368a69042e2f447fe8be9024e238c01f8c2502ee41ec601805b14d630bc80685bd0356097c1608f9a91c705dc7f08080816302c45be88e311ce2bb467948e782e62a5464548e381622df4471828b202d238e0588c11035e2df41078c1111c6075c0278f9b11de0b04164823f1b9102c64738aad006e02c47878a8481632ab401b823302120bcc0b9907516122c7416281af008a0a8c5d0900109e21b440ab80b1006211bc2114aad84660bcc5488b09155a2fa4576cfc915d300747874aad85e608cc548817317a22a560278f0e91cf08cc17988e705162ba454a907515092a5603482f304660a2c574800303ca2a5455682c51e912ba65488b09155b3f046014a8596122cdc0208ffd1639239e4738a84952b049c04c810916120b140d7905d0545239e01b82330132042455682e720d6239a542c233013204241798a9116122a14119804f152a300c556c8ef20ce3c0a54ac24d05860b9c4734a91821206bc3e24a85841e41fc0eb88e28f8b0b147ca4739811641940458fa3078a360a0a5cd43155a37c2025c08b013e1bb40258df71aa2389c5c2806905f202641e28d8b03ca04143748e5b02221ce41468e5f029633ec03782071ffa323c0d687530ee6125c07d83171cc2128c2508e5d0a0a395a0a5c1e5024e1ba46e98057020a2b0c39f8c8f035a052c3a9c70704251cfe3408367201a0ce40d58fe48e730444374810503ca026417c823300d2027c1cb873901021af435f90571ee23f0c3b986e31dbe3e941538497065619d43a98cfb068a01bc1038ffd0e7e03ec647878f062e04940d681491cc21a840c784cb094614623a9c1270ea51ce608882f9046601a401b803f1ca2121c06482c105461f143948fa90b8e3eec7fa8ed5011210c472b46e982f205dc6478ffd19f50a967778262802f3ee477c8016828f1a042ff404b8dda022c0258df1157a353c5be8107028e322c02a8ffd19e607b409386e91b0638e408881cf054a37240ea833d01890a960bb82a520151ba60fe8f84828f353c092803b078a360c0d6817920f24232025c6ed0116407c03482330e72012c145828f16ce295c5a28bb100ae3e8c0a381cf201a0cf60e9869283ab0b8c34941cf8222075424480c6828f04245a281e516ce015c52b82f101362c740a38173166e)) (q (ReplayFast.packedGroup 6 0x1ce41468dc90b2e3044372805b0ece1b847af8cf3025e3afc0ab8545079e0f240ee46e180721bac77c86cb209202b424b846f0dc238e2372cd4f03de353c55e8dc90b2e304464581b1079e360c10981b1024a00e4372870a8b2f043c2cb47399a9e38c40f782ff204233cc39c8c110072020435e86bf1ee21b2c3b380ab05822ac4645873f06722b2c13a8dc904561efa39fcf5d0e7e360a3b3c1af079e360a39cce3105fe353c0f7902119e61ce43b34acb845a402c7ab827495630f3c7fd8d828ecf0f3c6c18e3d006e00f45588dc88e7306ac1e78d83035a322c02a8f0682bb012c0448b7d025b045404940898306012c09680891aa205740f284cd87860f1c6ca415d85f208cc0ae83c3183a133408e8e7a899b0c241e38d95035e405439c415d878e0574361870d099a0a341e18ddb1b2a3fcc7ed44cd85f2057435e82331f860a8c16082a70d121b0c38683c31b2a1d9c64b8acb09991d9e08780551fe603120aec10f0612402c1e18fd71bb50226025815d1ab22b8404440cb86161a62044c12d02ba012c0c180cb1ab20644044811d1ac902266978089051a34e45fc803905f2026c0348b670ece06ac576476780b60be41198ebf197e0cfc3b382a30582300e3df802f02a12d9e6978bf900720be404d806918a606cc576c2130e121c1c3658773015a125c23784bf1ac902265fc803905f208cc0449021054632fc1638d391aa60f3c6978e3d035606cc75f8c52819735640658ae183d22b760c88d2e8197043c54981911a5e032c1468d390b2e354a065cd5301963fc480580811a7200dc558c2df1fa9032e0878a9305f206ac7ed8d3915620b040658d650912132a56cc55d0d3505760c1804b02ba046408e84011d2529567f680ac8803305c2004655a0fe29545f481af19a10576025815d03de305c1e78e6482bb04b40c1815d051a0be404d80690096195456c8e65184600e41e78d9f035e084c38487070d961dcc056849708de12fc7494ad98802060a52ac1ab1d7e300c0d78d6e91df337c60e46bb9806076463a465588022b6c6f08e650b2f3f6c16f80570192151c265c3c90d25100617c836d84660d161b582a70e561d5c40c4187879e376a0aec12d03060be4119809b00d2012c570815d11de07bc60b8345184600e404086bd0d7e3dc47e186cb0dc63b7c15382a3067205fc0c382c71eba02b43508de1193a11bc1ed814909c21004744805f085216f474b434583de2b7456c8c1705f208cc04d80691ba63f3464e81250076020435e86bf1ee23f0c35086e31dbe3e9415385970cea0db40bf81490996195435d834481130be404d80690e523ea47dd8fbf1fea02040448fa5092e00fc01c84310b8e30947698c2891df012c0c1812d11de2b82266c2f90466026c0348125007606b404086bd0d86415c350870d031e08542668b6691df23bc52a8aed18461cfc6cf4aed85f208cc1b58aed21020a9c0d5907f0e523eec8414a5585f2378c6cf8ffb193a01546e980c5072629526f1c2f90466026c034836b15da0a9c0d587291f523f6c7dd8fbf1fea402c04080891f4a125c01f84310b8e378c7698de491df0f3c4778e650466417c19c8c1d1eba337e0ec8c9691df0f3c66f8fdb05be015c06488ef1d96186266fce6505f208cc1b582a71bb61ca47dd900a95c32b8417c82331c22342c1b58aed20be0a9c0d590590e520f3c7dd8cd120161cfc66f8fdb17d1384617c8f5b067e39941e783c91b3e3fec64e873f184629546e9c2c105be2ac46f04a5595b6015484780c4825b060c025812d14aa35426c5c62b0d2d357608a86c09aa30f0c6a94a5594aa29661e18b9094ab296452a4d239f9233ee00e8eda94b30f1c17c83c314b2238c0478dda995f3df47b34c2f8b3a16fa52cc1af1b29295604583c318391ac680a82a287430b04151412d809604b408a811d175904b60c182f9009604b46ac8b45032234bc0458bf9074232fc35881b30f76314a1d0c33f01162fe40c88d2f03d20e8417c8233058e0a8c3b3c7291f12059a358c8e30743023c69c4191879e354a096c18305f208cc04d806900961ac41d08c17175e30bc52a8a59173a2d541b58f050ece0a9c09682150e563ea47bb8ff50fe63ebc0c84c2f85f2238c617808f1bc130be17c88e3046607648018c2f0f76023c63a4c2f811e337a5d7c0a705f208cc0d7907f16aa367c1b582a70e523e247af87bb19a10e8617c823317422ebc5ce836b03de076480182a7163a2cdc3958f5d0eae0ce41d04baf85f2238c5d7907297670c2c1934baf846607640478fb518e92e8605382f9046606c44868b9d20d22ab61b582a717421caa486d06d05f208cc1b582a70e561d5c1e7890d192d1ac60c182f90466026c034804b0d6232bc60b8aad173a2c245aa836b2006027c3b382a7166e08543958fa900de3ddc7fa8191092e15345d782090a0a03ec5d3830b09422eca556c18304662ab46174caf8d62060c17c8233009632bc5ce836b1e0a0a9c092872b17422c72657c6b1030608cc8258c2f98463c14801812517d21eec5e84acd9cca08cc7828125192d1ac6025818303561ac45668a5716122d5453681ad05c22c7402a80c7175a12243494acd85f208cc3768acd184520661b5839c8d631ac40c182f90466026c0348819173a2c241b581ef013e0a9c3948fa91f123fd47af8497166e) (ReplayFast.packedGroup 6 0x4bc19e9008868b0d1417c823306d60cfc39c420d9a5e1a8c633820d068b0f0c6cf420d824a026c1b58f05054e06ac3948fdb0e221aa46b782550582031402c84ff2126368a0c8c3cf1aa60f3c1b683cd18390576045804b099a05745a28d2f00da04043f48bf882bb13340458089009605740c88b91011603f4360419181a20be41198d5d03222cdc7fe8345173906466ae8feb08590576119815d032203f476d804d0e7d064603687e920fe0f0c558408b81120be411980690136021c025808b03220834697817902ee354c6298cbf1ffa13f46ac8d6703d235941d080f509fe358424f88ee874313f46b382f9046601a404d84ff1ac2127c36e8f5520020e840978a9302e20ce427c8edf051a1bf469c420d8322022c04482f9046601a404d80870096238c35d811d041a0c242008a571ffa39f46ca84ff03d639d424f86b0880313f452b420d8096021c044808b03221aec47182f9046601a404d8c1714b21abc07a820d08023a5437b88ef8dba400415182c10da3047419346af982e0be4119806901361abc097817106721b4404686dd15b63d5480084f91dbe0a8c14682c11bc21bf677787be8da31bf437b8e948d5f305c08e82f9046601a4477836b011a0a9c24b90010da21abc0bb8d210946127c6928d1906161f8404f84bf17d211bc01c81af01591abe1b582f900d233443578db094b30644043808914b2022a557c5ab2089296627e8c1705f208cc1a288ee8d771aec4718a571ffa39ea52bca5702ee0f0c68146bb91c6305c52c86bb04122abc74946b18dba40043584aaf846601a404684ff1d52127c75246bb982e23bc6f486ba955b178433146bb84660be41b582a70e523e2435d8cd094b3305c52c812f02e20ce474986fd85f208cc1b586fc94b337a46d748ef9b3e05dc68548e385f208cc47783c311c523be64b81791b29238e60b8345193a05e46cf46a38d4633440bc8c428d4705d40bb8c668323012c0c8804b01120db417c8233078e1a8a39bc5ad0cc51aee093833f02d11a8e1e78aad1cc90f3608c81c900aa031c0ad85430cde2b821b6c3c7079e08cc73288ef079e399411982f906d60a9c395875703de0f341cc83850672416464b81fb02e2049400e87368117022402584cd01162d545c88b45085a0be40f2836c8cab1514349442d87862e72170c33f1e3905760ae8a590d45022e02580891aba0be4170808f1a5e314c69c808b17f206cc47142e1811e0be411982e10dda41fc32a42e1811e01b43f4907f05c20f0c21646af824e0cfc7bd44cd8096022417c8233099a3ed45a283c7155a2e7232acc1d11c6376a266c04b079e2e4402583cf1aa6012c04483cf0dda0f1c557442d9846238c6f042e19e0a1aec09288e317a10226043804b1a8602245b98065170a35ec082817902ee38146408ceb1ffa13f47078e1d05c2127c27f8e1687e30fcc1f8866285c335ec0f2808d002208bc0ec8dc103563f6c32a41d981360bec357408980963574044408d81360bec1b58fc48113012c043808f1b8208bc08a8d43190204940448d7b02e606b47028ceb1e0a348c70740898096023c6e08c811a8608bc8258c0d03b210b2043c04b0112021c0468b7d020a360c0c3c3cf1c5502361708088810f0224025808d020a021c56e41838b1612ea043c089011a03fc082804b010e2ffc1e78c1c810f022404681050306012c0438187099a2b320c3c28d16123f3416f8186959b021c044808d020a060c11980d300962b346cf836b054e1ca47c48f5f19a204bc80481d3070a23aa566c2331f9a0b0415187291f7e3b7c19c8f5d079e416c7324087811202340258acd010d2c2654e8d6f0b2e3652566c1050999295e1e18d94819f0fb421140878112023408281830466033c06880d300d2012c52b8d9f18ce36bc1b5812500760a9c7f1872903563eec7df86a91fb60f6c6b7828d010e3e9421785c714da36aa52bc08d030608cc04480d101a6012c52b828d079e399464b8ddb06d604947ed81ab1fc5295e044808d019e034c0c1804b14ae0f3c64b812500762b347324aed83a22b861e68692959b08cc034836b054e1ca47dd8fbf0d52021c7d283db085e171c73a8a6d894e10fa52bc3cf1cf50236044808d168a0b8607e8092811b022402582e1011924360ab87678a8a0772170c2e107860f1c39fcc1d02023652170ca5901fa013476d408d8112012c046876705c23574584810116a90b86170818301120354069804b01162e441198b9d06d60a9c39587570e523e7c78280130e7e243478e826f087613fc5d3490d91d60f241c24767811a012c1e78fb517210b8604681430306022407e804b0ece2ebc1708d5d16110b860258183011202340a1876701fa29b417080551aba295c5d681cf0d251d9e48683cf172102360c182330112034c025808d0d461d9c0458ab1956204947828c230202367a558cc6702022f423b3c18300960224069808d0ece2b32557ce65046623ba3b3c3cf00951a8e5ce8f5316390236046907f01160572046c1ab17420f3c3518c1d011a2e42351c2330d461cfe1198b9d166e0dac7af8fcf054d1ce674782a68d47307435182c105461ca47328aaf1a05057658e81ad16a90226025808902ba0f0c71546e589e2109a0aec08902ba38aa370cfbf04e905760448d4f1c6207bc0c182ff02ba026455e80690096)))) (q (q (q (ReplayFast.packedGroup 6 0x8a40a98211028a312a11fc84b17ea21744178185047e217a5fac0a5186508fe052809f0036028c0508d4b17ea0a6c16388a7047e34d27aec32b0d1232e4345874f06e20cfc1408d3c99e7029405180b1013e00b400d8cf29b9f1e2c2714dc7813e00a400d80a102ae077a6dec6891b6f1994695cf2b16cb1f9433f48678a6a2d92406c829101a03a406f80a110ce08a41088d2a99e7109c2494c5d8c3a1a62608c67317f71a2433d4bf3813e028c174485d8726027c050885c837306e4345484b90960d9a452c6730ce2229233dc6650cf52fc641a88d70536221a5b2c0a501421564297488781462fcc44381af03623172443cbf3013e028c5e281ad17f521762a0822503b9212e74b80eb01be029404f801b014600ac3358edb0502212c1c9890d079e0f14436887110862fc412e885d16ca094444380b1111a0a6c34985470a7621e4440844918220b247134b6581462d925f8c3cf0726028c6794b6597e236dc1b58dbd16ca0a3c6e74db79b8e336c19f8db69a671a243ee484b8a16212a698c0a5014214dc7ae484b90fa212a619c087113d21f64168813028a21f2425c82d109621c2587c4c909c9212e014801b02a2037c76d8e9701d2027c0508ee7102614341148c331096061458781771895212e42588d1116e084403f8b10986730cc5dd81af1869243604f80290036028448681d697e3027c05180a117e234c41628d329ebb13442984f5b803600ac12e4f57807202027a9c5d50cc53d263ef86b70c693c8e34480a301420dcc54590909e0f0e4404f801b014600ac77f8f05899a0baa3e9c7d30fbd34a627e869a989b1f7c3d885b097e7027c05180a117e634a40d98c4c9e07166c3314efb803600ac1314acd959a181a773c0a501423992770c6891e553b162c985b29cbf1a2472f4ebf813e02846958bf50366313a754c4c309213a9626b85309d2f00a407481709d2b03ac06f83269d271adc3ef4e8f89922e765ce87dc9d13310c2714e7d8d0e3caa73ac69107b139b633286790fca1eb4795864b0b65399626b85650a6539861868241050525a67ac816292c70c1c72d495d92d2258c203895c9cbf0a6c3f9874506dd397612382490cc5396e11c828298eb31d41ca80c69caf12641f0843b205a1142350c069045a1a82728c49d07c2173421d4e478b9a10e271dc46708da14e45aa4e39813a126c3b94e358206042457e4e33840638c61be81a09c4307f407d4e1f823238760ff80fa9c2f0c141934e11894e12fa707c23b056d37c6264851a9bd33ae433c4de58cca1fd433e4de38f86181a6f0c6371bb71adc3f54dd389661a5a6e4c11b021a2f4a6e0c4fb07e61a5c2f0843e9b6314542254d9f858a367a6d1c05b02ad367e0558fdd1fd136563d287f89b07028c18780fa9af70c4c1404d6f8aca1d0a6b3c123024e2ef26b2c6a50d7d35660338f609aa7406c7f44d51858a353e1198fe89a87017c2de82629a73017c01a4d258b4a198a691c325072202ec17442a385e208bc16182a29a43007c76d442b895a10aa68cc1e71f0e059a396c37d0e59342e28484229a07043c0644cf385ca33ae17481d103a9337e1d1832d070133462a380c303c132fe2c885b282b704c40d0415582b600740aa4c9d8cce1fe2382c111098110ae1f7843e83731c140dc4421884200842154c8b8fbe320635b863c98eb04440644c6787d2108a621c78b0ff130a63c287ad0b6219442714c2589a213ca611c41909e530763ef87bd0c150fae32e85c10b7e017c1f58422982f10642e14c0d85623c025ffc59d0c252ebe29c845d0a552e9e2d080349743026404e88e709921e445cec78709c92e162d0859f00692df63328f2a96e713442954b67833a2d5626b852c8c13187434b4223813a026c304421d8446087407d4b09862e18ca56ec7cf0c692b6e18b869a959b1ef43ef4abd85621852558c3a9153b159434d4a9385620e0252cc09d012e11d2477c09d013623ba52bc3a90d361a641c08311096a18ca3e1c7e70f8523be2c9860a91cf132428f476b80d21dac7cf8f551f42003413b48e3813a12743b947e9813e043407d47d9866e1d9e00e825c8e7f151c791839301f6027c0ee47398ba21edc3ec472980b2031a388c46908da0fa477046f780b6098a35dc6cb0ec91ac621b903901091abe0ff811b207d1a8e03387fb1df605a22cbc04100ce04042b187ef1efa1b222b1c1b301550e6617a8398899b19b4131442d8b46184a200c2f520e21b721d0c10308e20114359436d8a8207821a2c03f088210dc81c8082809b0134063433d861612ac319420d8142157c2ac80fb0046068a0e7c56309ae14aa0c8c201026e06820c3c5270d55057605588e70429022e08a80531db502260f9833f02c5021e26b85350aaa14aa03bc1a1034a04fc295404b8096021c03b8df1157a04b45be81871b0605e40bb8e2b191633cc0978089051a372402d8ebf0b2e055c1e48766811313f471d8ffd1c620bfc0828d4f03ca02640348089182200e40d78e39023a13fc71a849f1e3e1dcc23786c901560b0419380f9097d022609784fd1c763ff471882ff020a353c0f2809900d22af427f8e35093e1dcc35e8089010a00f42cb8dc8811301542208e3280ef021c0258089011603f40ae807b020a01dc07f81911b5e2ffc6ca8a9d1a5e0be41198069041a01540e7834519a2) (ReplayFast.packedGroup 6 0x3186630817519913c167d6827a9de72ce40b98b1e9dcf008c00c81569d7f05d46824d9f81de0384668c39304512e260ba817718d52d66037806d16762d640b98b2091830a2c5c44897872a3342422c17702f2311240ac83f108a1a041b280f301c22054261806d003200946cf82631cbe2ed4038807f112e23041378e22902b01c400c8025102a37b46cf82631cbe388c13788249d0f0ea4742c38b07a9399e29d86929b3f01c40368bb51c460a346f5484580e201bc6cf88449a6b01c40368b6f1be60a446dd48e1851e0a346e6484581e60384038806f00da130c7408d051c0e2e4c4708e67067e2054422807f112d23860368b9300e2381c0398e7700de341407780230d2a3a1418085cd094223846aa809903da3a1c1e38e49020e0a3c69a8ea99e9e3a5e00a843a9d0f01bc68281ed013201b45c98e871b2e04147b14e8f851e2022743c06f00da34145c981771b2d397e03980711c83166c2f64dd980e601b45c7828d1bb137f600c802504c537de4298f349bdb03cc07084c29b3f0eac1b04d6f8d1e3c121ccc1e90731352e7ac81669a6b0bcc3b54cf785e63d3a003c00704ed319e1c68382986714ec0f04bf1860209da029c0531e1d2ae6779843e956f12cc21f4a8d8b46186a542c5df1cb52a061f4846493a30bdc0818fa08a4f149c3a148e1875235ba46dcf3b05011b3e1b582c50d9e0634001801111b51b3e37f8f7720021b3c15080050155237e1c78ec891bb14540c948db85e2367a46bc1ed1ee9234e26c83f70cc523462948ed8919f0be413d48cb8382056a464c1f302d1073e29c8455039d1bee0f68127035a05cc37d48c5883e016c2e148c3844e12e42c648b9872a07741b688b782621d0a458c4b10c1a0fdc23348ad843a2192455c7df0f7a1812454c7bd0f25229e1c58cde914b240448e814513a122860388283005603ea44ac7e50f5a16c2445c38b0d25221e267866290db164c2d848658a821632431c3ab0d35218626b852b0856141a42cc4070b6121560fe8d8290a71024614485188ba124a41cc5c10b7e017c63344778fbe1dfc23b48358c3e16543024829872a030c174473980b203322dcc0a501462a12149c84310da222c438832b1096012c149866b01d600ac1408689072203b406f80a5013e00b401480a30cea09bc41480b10c660bac19b86830b7a3e4c2dc843f0cc6131c41a861f0b2a2adc39c4835918620be5b78e010882380a414c84b052620862fc8682852703ac0258391109603b4052809f014620842fb80b10c660ba41758319049a0a4a391cdef1c0a180c706429381d600ac140829311be22a442c88e104de187c7064293914a19e43f5872310da222c14988429043012c1c8884b014a027c0518829104220bc058861910a20ba417586170b1e0c64126861d0c6e20cc2d9482f90a603b407588550c66187c7434821914a012c1c8884b01da03ac05280a3104238bc73f86790fca1eb4417863311ba180c743482f814a027c05180b10c32236c175858f049a16ca410c0eb00560a040258391109603b4410882f106a18ca417c0eb00560a04410882f1d0d20d641780a5013e028c05888a305d20bac18c824d0c6e32fc419c7a70fa120be05280a30c3a187c30b88a6905303ac01582811096237c4548859104309bc705464f813e08fe05182ea8097012c11f88b1109622543398e9710420e5c33c86730cca028c05087e50fc61cf479586870c9e1a1455c8a81151a0d0c17c823303da049c7bf48218096212c44a88611d2e03ac06f802b10920c74140832719ee37cc19f8e40902f152c2bb423f80962254425882f0a1a1a0c11f88ad10c203b407580df014a028c4248327102e0c741378df7016237b445786330c0637f240bc8ab10c203ac06f801b005621241938261063a09441378db8847f218407680eb01be006c01585f310920c9c26188ab04c20c741288dd48097012c2868dbd1125012e6de8893109603b406f802d003608fc2858817097a108c02588cb11722284462404b9096012c11f881701da037c25e86890ae61e7c5688f2a901b09442da423f8a16012c344823f107220cc33486b4847f212c07680e901be00a400d8ee70452054c75f818511a223244108211028a130c634404b9dce08fc42580e901be029401680290036028c431880d0096234441a88d70a1602c4464822902a6208445b842711a608440a2840918c5012e41780a50142028c02580e901be00a400d85150a1608a40a98ebf1059203630088650a16221c41481851019221e195829b0a9603a406f8029003608a40a98887106619a434d83971cbd219607480df0052006c432850b0452054c5f84863909620bc11f8e9701da037c0518bf50a8a151c61984c1119e218c432829b1c59218e07680df0982029469a8863089239ea69ac32b014a028c14d8e2b0536145479148cf81d60294051802b0142233c46b804b0cd214547ae4c4b84de1ce2619ce97014a028c30c854b01da19746e0850697eb0e4c44cc66b0d25217e5f584711a25205e2a38816905f03ac0158280902f03b406f80a5013e3aa211fcdbd109622a411f88171dce227a40bc50b102e20bc44e839301da037c016801b1132217c2a3889b097a108c450c4051cdd217e3348689013e02840ef81431d1d205e45080e901be00a400d80a103560614285889d102e)) (q (ReplayFast.packedGroup 6 0x1e453d807300de343c2c58da102ee39ac74e84430d021dbc41387eb0cfd29ee53d844100f229f453d8811088201e4037858b163630fc0bb8c629637213453d4b1985e63c7a53dc811088201e40378a7b163205dc6f68d1296332c2c6f68da503963a843494b0d80e63e5a53ec84d193d29ee6f68c9e91b3152c3fdc07300de141c2758ee68d670e3c34942738a2213ac28341299a1612f203cc019004e01e421184e902be152c039806f0a0d01e601180191e8601e2093c06f00da07ac0fa8b2680f3057c093849f188e2eb40388063025214fc13981f500f23d746598c8708f2162c6568c6d013a05dc74684cb192501e60af8127188e04a42b8849f00da01e458f8b19090e162c57b8b110202236203ccc470d02057c093812904e607d429f849f175a01c426586b30ff6121c2408c8314fa29ec6488ca9013a0f8403c47fb80e2018c5e98bc3178e11e42c58bd1177e02740bb8e8c8d672eb424f846f0a7e09cc0fa868109961acc23c858b01fe00e404b81f5093e01c403185ff0bfa16f42e387fb161a01fc0bb8c5b194e3162586c07100c63a34637829110111fee038806318f6317c6478c7302ee1fec81c900a8d672c8464842738a7e11bc24f8bad00de3114243858b177630d434981eb04e60f2461d427380de01b458680ff007231240388c3900c60064012828f05e6329c3598b1d186d04a60af8127093e311c5d6807100de3eb458d86811bda31146418a7d14f607d46288bd30916120465483e10996324404e807985e60a3c08380631d1a3e8403c8f9f025210ec00882731f0131465d68ded08de2c8464884cb09da3baa590c0ff007201c464180630032009414782f3194e1acc63b8b1d858216f41304b1b81e603847cd4b19812e027457b8481163923660368b1900de2c340fa80631b65049e039812711b2329240dc22d04e9202e039806f0cba141a093c15f1bda23642c2807300da2eb4349858b01de0384037802300322c6c6208c6502ee049c63a8bcf1642206c1c98807034202a41c6880a989f03bc0118743071e068a093c06d00e62c6c0378c4102ee04140fa807118fe15c42a580ef00c611bc23c848719462f3c24d8039024e31441c58077035629a2093c177020a049a623cc471f8e3b9a623cfa5004e00647e3842308f2057c07980e1192e130c2c58c61010e311c40f8515189d3f1e7e38fa49f9b162c6f64fc781e6038428484c29f4b236464c45518eb615425c4c6610a0d1ae635c84e2824f049c5c44ea181de03840e682289d1b041c14782f30ee6356435e8003010139561198f4e9a5b0be47d24acb851a2b2a65ac319051e36fa0e5c0230032072c0a84cb18a7e108a5a1cb4319570e340d04ca785e608b416486b3015e10c43668fbf04ed32861458cf6990b18a434c4bad804e0064337866d084d2c2e01180190cde055a53bcbad08e22c2a0afca77109a057a62bcea10b16369a46cc4f11dcd21362848ee68f7f3a341e18e5482bf057c62b80f301c201b464287bf102a17f23dfc81514ee01cc0af8ca118ae236407980e100e201b42618b750cfe1fac35b85ff0b3621342f8861d0f7e0a2c31d4ca198ae03cc070806d190b130c5da4c7980e601b452dc0f301c2296a635c33f1d2129de6358a7700e601b458d815f18ad31ae53b80730aba329a62ac57f1bd92c860398c5118ca075c7e38bce94ef03cc0708a771966189465a4a779642057c53b8ded0882315464f4c57904601fc4264c5598aa3dec63b4c5580e2320c146884c94ef2c842208a76988f03cc07780e100461d0c0d1838f0e4a0db25c4c1af1a5929de53b807100de018c01380190a1231546588c85188e32842c58d0b1efe31ac5c4847918f204148058803010e32ac01e822d0d7e3d7c1f08c57024e1a9262ac50914ee01c40378027003215542bf8c451906327c7bf84230b0231dc7af8c6918aa041442281271fc2402a7e3c1af100d2c860368b210aba3eb60368fc6963301b40388b1305fe0bcc58c83c31629057e03685711f5a057c7e3cded163d3f163b48f9f1df23e840058fb882bf15c40af4a5b89862ea20afc15f1f5a1efe07980e100da008c01284c314b62da46d184ef0f7d3ebe7d786929f7b19fc413415f9f5a03cc07084c302bd3ece2cd85c0918323045bb45c98cfe11143b887ec82bf01b4126881520262ed4095c5ff0bfa166c2e1412985e6018c7fa86dd19ee1a947aa85cf0b9204a409582750d5a057c3f18679104d1c76179871c9f5f0e4c0a847bf9dfe1efa7d6c81100fe20fa7d1c5910b613e6e2618cb294ef009c00c866f0cda109c53b4f979bda3e1a7cace71088239e27c3ce771f0b11047374f7f804e006480e4d3591c234d27bdc5bd1bf934b604b8039015a1b343648fbb1f121dcc040826d02c52fde5fb8d2d03622ff25fbc1b3035a2fda7bac07300de333c0ba8c649847133c2a18c229ee711743094f67867e0bfc68c4f6387c2112a7b0c1ed1ec53d7e07780230346237c3a14f5d80da2c8a7acc015000a1ac279ac06f00da2cf2630c06f00da31820afc16102be1a9a6fcc6bd0ec610d235dc6bb015937d61b28682868b0f741a24dbf80e601c40368b711b7e0a446fa4dc380e201b45ba8dc3052237e255dc63515761f5a630cc3d18c22c5c037806d1e4705cc5984c6180de30f40368b50987b31840bb81791879) (ReplayFast.packedGroup 6 0xffc6aa4b0780f20b8c0378d05024601c470386bf0dc61af401d8063004e006473d809d07c21a845828ddd1c5a3dfc2de84e109da10940a481ab160e124258fc8051f9a294e529807900de1af47be8d971a0a2c4e0f38b0d82463ee2529cbad01e6038426186c30e1a01e403785710b0a15fc3498a531992341c0f58215036606b45f281c51971294e03c86bd1efa048c5298d99153707d47dc4a53962601e2402c6bd1efa0b8c220807900de39bc67f8123161a162c0b28d9087ff222c0d042e380e60ffc1718fcd1ced1ba607080270032031c21181ab163d0ffe03c86e905c601cc0378fcd07fe05d468d47f5859202aa1ffc6e905c601cc7e683cf00e238647478e5887fb1a243fa42dd85ba2c2a171c6e900f201cc1718d9307fe36241fe880501c200640638073153603cc2658541097a36b2402c0731536132c2448dac87fb01cc0378ccf024601c46bc81431eea00ec031802700322ff404b80ff100a294c36680ab015a0b042378b0b1ada402c11686bf0d4a1b8c1fe81491b4213842114a5380e601bc667812300e235e40a18f751f1202241e18d9c900b01cc0378ccf024601c46bc81431eea03bc01181ab17ee06841b483c31b3a07cc17f833f20ee02221ffc07900e601bc1718ccf024601c46bc81430dd23dd40778023211a0bcc35e8fc31efa02246ce83ff035620145fe8bf71c6606846c083691aa1201603c86e905c601cc1ff81ab02863dd40388d79211a1b1439d82f3051e041c0708019206e03121ffc07300de333c09181431eea01c46bc908d0d7a1afc37186cb020e00ec031814909c236b45298da1080a0ffc0568b0517fa36047fc8d6d0d420274402847d1b55294e03980270032108c2378487015a2ff2171c2e314a61ba403c817900e601c40378e191a363964588c12316212c7e270814894a7294c17186e900f201cc038806f1cee386468d8123078631ac7f24b1382463f82529c2e30dd201e40bc810501de0384039807100de008c00c81ab036606b470c8d1b1856358c0f380c503420b041b48a531fb60b546f38e37201608b417c8d5294a7008c07781a106d201bc0398d1b00e2386472c8a53211a0a3c81086bd1d223f0c7198d4f1c6d2c467f0908c94cf13b42114a5380e6008c17982ff05f239347198e24949742341798f4a838b03bc07080230032071465580c485c70b8c0f3806f00e607ac62a8d1c85c703cc07082e30985225e7c481230fde09ac35448079fda4232171c6e900f205e4082803b0286038400c8a530e163eec0408a4b05c6299c63a880701e203840398019004a225c193825d1621299e7dd817900e601c40378a6719d22a8e0918f8c94cf05e4082900b14ce2a3e2c2869294cf01cc00c8025099a2a8a525c6e900f205e40a18a6706da292c4034a678dd201e40bc810500761c2c7dd87090d9603cc0708a67151e40d40564b11996a36fc8058dd0961700647e84a8f8d221a3c03980711836302c84684cb1829299e0778073004606ac5fb838b0341294e2b886e900f205e40828218949703bc0d5802300e601e437482e317ee068c29a81b300e6299c34942e3835a06ac07780e100460064063853f090e11f41718a4b010e068a525c073151e1a4a171c0e10356006406281ad02f2041401d80ef00e601c4037806300460b6c171838d0342358469b8d4d1ab6350465e83df2016048c58286be8dd301cc036807914a62e3c3748b5318f22ea42c28a4b0212132c5c14a4b8b0a15c4036807300de2cd40b98a5314961a4a52dc1b314b52c1e070801905b20312582c09b04661a9252dc10101591ba6039806d14b60894039806d01de0384374822894f701040d8814894d3009c00c853d196129461e58692949701b4039806f166a079c091807116e2292c10a870b1f1202241de8b9a949701cc03681b3160e03bc070807300da008c00c81ab035a2d0c06248d9836629a2426c019004a075412e44438b7e057e32e84f280f303cc07080790986057a139c5110397150c26784f282bf110c0368b930886072c525807902be152c039806f0d0209ca3fdc06d16ad072e0368bb480f3110c0af807903951ba62c58ba8839701b40e5858b11b22c420e5ca7b109a01b452581cb16ad15462a8809705e6040c36f40798dd215c4221807902be01cc03681eb0ff6294458b8b8f171a127c5c9858515922c4c582869303a62c2a589c6d301e6038403680630046025c08080450dbe0bfc17c84bf17162dec23780ad035606bc7198b40959301b40398b8f093e15423fdc4430ff629ee01180190b0a14f42a08153149529e6037806d16711fee03c8443109a1fec3494a4b80da2c7a426c06d00460064337815714951fee3fd86910d1e00640128eff04b91fee3fd868102551fee036884d16451ba6221807100da2134589444382be152c039807114f6110c3fd8c7e8887110c01f8a7b02be152c0398b21186a15c42c2858b186e07ac53c8c9515921a4c3748b0b804600640a846e980de01cc6808105003200940d583950dd209746ec4a798b0a01cc0378b0b14f231043498a7909960ef46468b1d19352c2e011801916163eba61bc0730ff6319261acded164329ec0af854b00e61fec6524b1d867e1f520e5c1cb0d251ba60bb86e901012c6e16480ae888729ec03c80731d3603cc0708443098529f62cd85be8887))) (q (q (ReplayFast.packedGroup 6 0x1bc044806d04d204a417180d7175a29a42658b2f00e22cac145883e84d30b8c04480d714d201bc0948079028609a4669884501120b8c03780d7175a04a41388481899633f2138c08900de01c47478cec84d329a45d68a5081af01bc53c84411a25022617180d704d21104044827114ce36942c08c5703ea1202138c12905c609a422080d701123a8c340807902ea050c2888fbd099e1fb427987a504e220da044cfcd01e6038404484c287ff150c279408980f209a40ba880305c6110406b812900e215c42bf83ff03ce04142408e1516220222240c57100f209a40ba82e30882048c24f8a9b0a121bcc286881d0eb6209c389854e87ff01c40318da71aee36a40fa849f0df63a346c3426981ae01e409482e3028601b4408817304d20ffc2e7858b0afe1614527848110162d3c44b85510bfe21342e1455180da162c2a845cf80f204a406b881102e60ffc039806f0ff616043df80790252035c408817307fe1fec2c38a508b9306f406345518aa22bf21ffc14301e603bc07082690a22133c27985450a8608a425e87fa84d31a0444b40d7825201e41fd88150d02035c0b988270b9204a440a868100f2035c0b9807300de09a441185111f7a13a43f687a514f509a62b880d7020a01e40b981e7024609a47dc40d78252205434083fb05c601e40398071004e006406b83ff0dc2209c2e784271efe166c2f888090cfe18743f5876f0d6e111431d828f052235aa2e7c50900f20b8c094881507fe1b843408ac687ff04a440a868100f23f347bd85cf02ea2b241fd8809079e0ffc3738dc28b9f04a440a8f7b1f9a1a041fd807100da11145ba8b690ede1fac1e7867f170e0a2c42b40d781ae173c40f482589da1a4a2e7c3fb102a01e40ba84450ede1fac03881291f9a01b45ba868105c622242e78679111d207e0948bad01ae20543408827104a19c433c87ed0f4a20dc5348a5081af04a440a868107f60b8c03c802700321b8441388250ce219e43f287eb0fda1e143b787a5088a20dc53485091a16035c40e8479010e207c529c4c909c520de2bc88228dc31a040a180f301c201c4036806302ea2d345ab826b0df62bf45a780411c6a154428884bd08de106437088368aa301b40388b4d00c615c42bf8b5903ea127c2a8481580f2299c40a8175112f01b45da8fcd16b5205644b850b112e299c1fd807300de20742868823102a152c28384c709c61e143cf8578912f0fec0138019104e2b8c2138511103a294c44b4ae394ce2b262848ac790463ef43f687a50af129ee2b9854b0a0d299e03c817310211ba626486e894a719c472f8824912f19e43f2878500e601bc2ae8507098e138a41dc22d194120de6fe8b4a8dc308b4179828b1636329c36681610dc120c636483e10d4120166ca85788fdf14a40d147bf8cb2141a136c1e704d91c9604c8097013603c4077806d004600943928afb16020ddc15b839503411c9604c809d01c201b400c81c518ea11f45a246fb81e603c40708681098617fc19385850dc719b477f448181e603840368a4f09861614265408983ce048c04482699f121c2c10c4089953602243df40d788821b8c01d812300e236946be8db504d230047bd80d71ae109a61348f7b1ae109a60388d7d0076018c146822d04d212042658daf1b1a02741f08d652119035e116828d012e03fc80586bd1efa3dc43508fb9085e035c13b427180f2048c13884ed029205940138019084611bc082803b00e21bac77c86cb0d86296c0408c0f18620a347bf8c0484e30b8c220812900f203bc0118ea30d0209c42a385390a86068c6af86fb035a20ec41887138cfe132435c46e98f0a138a138c2e3088201c470981e7020a01e401d812301e6018c01386e90a76119474f809d09320f840b28d590dd61bcc352876d04e210ea374c12905c61104751868100e2384c0f3810500f203840318019018e309c04b81b3106e20ec33f87ed0f4a15cc24f8f671d1a3a2c1e18e528dcf0a346ea46e3975a2b8a1ffc31900e20a3c7118dc31efe384a136c1091ab104a603c814302523184036806f04da2cc47e68ebe84db01b4094807902ea050c6308fcd172504a60368129172601b40378129166209b43798fcd16a2079c6f685710afe2b245ca426d9f9a01b4094807900de2cc40918b5103ce3ee2135c0f301c21c92094c12900fa2022134c0e1004e006421280c90dd216bc16086e70e26095a0a4c0270032122c533412980e601c40a481291f0e381c741900b1ef63772094c07902920b8c22080f301e203840388129158e38048468e43064e130c2c28efe825301e401d8149010204a41348f7b1a6909a65d680f301e2038425f8327090a3bfa094c0f301c2009c00c82691cfe11e4094426985c6052403c80711c164234725806f1a12048c01d808100c6027424c83e104d21bac7e68d9b0fde079c44b826d1f4109a60378d0900e2382c03186a504d609a47c181e703e6366c1e38e6882930b8c03c803b01e603c4070807300e201bc03180250d7a1afc3ae86cb02923e547058d091d06294c2c58123097a11bc23c84871cfe308424c83e1089a02bc582860105820ae471741498d7e201458f8b0700f201bc6828123175a1b8c365803b01de009c01180191642108c37484e109da307c0a48a7b03560ffa590c0ef004611bc23f8481183e02b40d581b107ff) (ReplayFast.packedGroup 6 0x2dee1b383d296e3169c3314b698cbe0e025b3c10910752d6629b84d116a7017c02d84f2969b0cb41c44b4b9bd221b25a2c86d1b9e1eca5a1c5471e6d2cee778886c943f102c2048a1e9673017c2134b3789922c7a59ac40b18512cce01782b896630a5c4534b2d86ca0d6a595c3b90d352ca63cd87e2964f16443388eba964b19c44cd4b218b8a170420e8ba6963f19a47444b1b8d2e18743024b1980ae0332588c6590d252c2e1c5832d07460e0a398c731059d2c1e02b80c6960b12942334afd9886139a57dc3ef095a119a57cc6850b262b8e77885b291571a142c988aa959311b42528494958f0e4444c4a838cca199c4f4412b82561712439c0310042055a404c65d0bd1190625883111505147e404863f0c82182c454851e90131fcc439878d10112a0e15f803308d91a8633886a1106929f61008137034529ee08d84c2885f17cc2174a798b223132534c5f314f9299e3e08adc94b705c42834a51806a0cd4527c4db0cc5293626488e70f06138a525cc290fc927460b6814189b605024d6c02104c503c60fc83d4804b009407882be92b70c9417644c5898a19fa46ec41d11b3096c2e148cf8cca19a44eb48b983f203ea44bc0671a3121ce3428c1c8033006443948878cce221a447c241061a0afa444c0e501c60afc01781a0910f1a142c98c1c90cb1a2434289ac90af150445c46cf85ea1b3a0ecc1ef03b102360f7808c838b12c40e24851812e2742351c1f50d450836102820c909b010c58d483f83e2237241bc53910a120c63378886904f128472345638082158a150c2fb0541200624c88008fff07dc3ff46fb84861bea3f7c2050fdd01be087806e904b010452d48238a7e33ca40fc53b16cd1f2e07f87ca903b0e2c7894375840a0dd206bc5d901ad061e1028186902b183c75746d7861a1b5a408c46908ce13441f484f29017173400348098ca2147a403c4b5062203ea401c3a90d351fee11288648feb17cc27d85e88f8708e414047bf87521a62392c61d0e3b0eac34c4719860e0a1a389c02f003a098a37dc34905091b9e11c82848dc3119405846a18f8619e22e7c59d0b8116166ed867e8aa30b0c837454f89620c443088632800f3d6400345278466233a240c56516a9112e02d8158885f166c2f44377881610244ad4375827e149a026c10b00990b8e11d826085b7134429642d7840a056a138c66307da09ae2d3803484af176c55b41c58c2238ea0c6c241185905762de805f04c20b5c5478693090a12ea0a4c113012504a6488891304a22472093c2b105c9035e32b865d01133cec03cc307050501be16a80590189018e2e68bf0803301bc036808902520b8c093818d00c600645268b271f9a035c79a88251dd5006607980e1004e006422082db00f212f406b8825084501e6220825701de0384037854700f208a4669407980de3f342428ccc80c70634093806f011204a4171807900e2071401d844102f20b6c0ae846f0292018c6f68ced17d6132c52d880719f9018e23782db00de01c403185391ebe09ac242847b19ce345c5f38cbb1a221bec04b8499163233e2135c54308de01c403780d719da349c5f58cc108fe3dfc04b8a5b024a347c4188ce08293057413581490912035a135c44104af0b6c349415d88820b6c0bc8105007601bc07980e100e2009c00c84bd01ae33b46938423084a13b42d785bd0996338467e828d045a402c35f86cb0e1e057412b871917d509a62a381e0838b01b4044806f024e37b459c418d824e022417180f301c2063422084c314f1063609481271b3e01bc036808905c601e407980f101c201c40318025038a2cac593827116662ce425e826b08de11e457c8b37008206cc24c83e114b61b2482b875d089611342898601189e2c9409281e51e3e063417c8369057e2cb20e2cd9f0d221a3c037814300e200ec6f680d71a4e33b47bd8ce1051a334c422810520161af435f86cb09023dc4037807119da08b41798277085e05745f581c51982026409286a082bb06cc3fa4127811204a4171807904d2049c220815d151e0b6e0378bad15050576220857f0b1601bc0ae82db03d207ac1de8d0c85b701bc0778071004633346628cd719aa09ac37d8f7b03e207dc5ed8cc7198632dc665828f06ea06840d5871c82bb110401d857f0b1601bc038806302ba33346628cd719aa09ac37d849f17b6331c04b80ff051e0bcc7fa870f1ef6330c11682c904a90576220857f00e201bc031810502f2057416d83771a2a339c68b8be7093e1bec0e28cf919760bcc84680991e950dde037807100c609ac23c8bef17be2fb45f486fb093e02745258be285b703840378027003231d46858be682bb05e4082868f007616142b8806f00e206cc46c821502ba11bc38582c11f7602042658b0b05b60a3c1488cd885b7110403780270032342c67c412784d215fc2c5806f00da02241718079149a2c9c59d8127151e0ddc39282db15f10dde24f806f00da038400c826b18ea0714599846f08fa2c941ee8b37024a06b428a844b1ed2063a16dc06f00da022413482e30252162c2bf8b3b024e127c5938079008204040d98b3d00da01bc0388b2b00c61bec59782f31fea1b2c3fa80ab16520b04585427181e201bc03680250136025c04c8b2d15f22c9416d8377056d09a6044826900de01b479a82e301ae09c47bd8b2884e3)) (q (ReplayFast.packedGroup 6 0x3d3a726c4a30ae5391e29a85590a5938de18a8286890314dc24044e7828a139a2d2c5a5087a17b2571c6671cda19143218ae29c6b1a5c2b28e2d895e119263dc407106718d441985b08b67164c3d887bd18f616ca533ca670c09389602f8cb08e0b11f4382474d8aca32e228dc74d0a35387e0fc81a09c2b07040d14dfd9e760a1241ec0a3013e0b9c41e4ded8bbe3b4a6f4c1f51619379e08b806d041640fa6f1c49907c210d20c7c12503ca063a6ecc1370fdd37561e086929ba307d40b44c3b82f205dc61d4dcf8b3a185216dc53705b5370e1d583669b7f041c0424db38b462af26d7c4470c2536b630884669b573ca41b84da786560d0a6d2c105207936862208ea29b3f15147904d9d89ae15942834b5b82ea05cc5ad4c7b98f6093414b82e495270e345494d9b957a0ac45b44d998bce3352589c173162532ee0618cba993714ec64d46418c221902093c38d024d2136081884c8ac704042b1419b8a76066a6cac6870a2d364e18190049b23199c7964d8d80ce3e0a200c1e9080136260338fc484f317347288f9d04f1001638d86c30102001413b4d8781323d8257ec66915f93606192832301f5358629a8d609afb2b6c34b4d798c621a6219ec33d0d3935de02e84229ae3046c7e547038d320c445d68385027a068a272c2271ac906d6264814509ca1c0c0da4d6d87a235ae1858e1e9acb0ebc1d680fa9ac315642c64beb87162faa6afc2ed05d60c8c15f4d5b816e256a6a9c6150dae17c26a8c09f014a124a6a7c0a1014a14c26a6c16d06bd350624d85151ec534de6708a4e8d9f040c3674d358b8a17042cf8422965f05e40b98b2e9a3b0e4c112836c9a37168412c85c09a3307e43a14c3d83c207740988da285970a6c1654b51987a2d447918b169a2b105c26984f29a1b0284051838699630294686419b833632c2689c29b06dd2fde0718bf69a23017c2df4b8b8cbe08f45c54d0f840204dc0b84767805e1d9a686c3e90069342e18782be9a1333cc4c043f587ea1192683c313050534060cb852c99ff33843314cc18076020a470ccc116c623846dd4cfd86be33e609d866299e726bc14d89ec99db13d47774ce1865e3382674c0591fbd333627c86629973135c65c4cc1999a3302673c4ab09793386198803499b312a425e4cd5862a0a0a667c0691d193336148828b16dd332e5cb8e4b19930a3c7054cc589b60cc43314cc38cc20d6a660cdf311c22e0265ec33707d904d602e8156826704cc09a4cbb8a8e124a65cc53b0a550fe626c83f8996f1a04737408d8466023265ac21d01f602dc42b4cb189be14b2656c16f0a0d32ae2a086929947378433f40278cda329465382b10b3a186430a84b1193a0e540528465004e328a653c66d1d990e9e1d283a6994b14ec77f4ca38c5a0ea407d8195070932862a08efe993b0e5405b832505d11c4626e846688a73b9438884531dd9326e0ce8530992f164c3024c95876a2b6262dc61d1c9d313e1d48ad88773313c3f94383871e0ee40ca8382901b10244064be9880e203250cc40b081228625d6c3b717be0e0235cc4b9096e03ea359c6b90a8a19bc3594af98d0a323a40fc68517591e56331826b8b4a09aa3c1c41309e51ae63ca87830d72207c523ca451b6d1e5635c878318b627a235cc795103e199c35c4a438cbe17a23cacc5b1302290c1d48a470992316c40f8be9071e2f94401817d0a96146c3ca8c9c948f316c40f8a4717d21a6430e8af899231d743644c8d8ada1a5a57cc6671e561fcc57c87cf0f3a18dc1618c7a9487207c6468a43191f199c6954c83990619fa646cc5b13ad320e75c8ec498ff2e9c07d4c5b98fe316c3c189e098ff316c4f2838f103e316c5f2880302fa152c28589d90d0a199c3f9878d0a3613244e74c7b8b26181a59dc68516751ea612888e88deb1bd43d44a458d0e1a145224add82260782429c85315b931e620484c9168931de2ca86750c3e31d613785d098df1a6458fc4b50d3522a64548604943f132450f8b1e966f102c59b4c6b8cce2be2632c40b1689318e02a815698c30c5446d4b8b8b7e017c12e4783903e2e2c3c14bf781ee12f23c1cbf718b61e0c4e74c5b8752200c34c854b0c3a2aea3fac59b0fe9316630e854b0d2d315e257846898ab0c7431b4c5189b2198a627c78d0a35311e00f802f02ad31162028f2f14a5310e3d287d6988301640ef4b1b88923acc28e86510a962c6a61fc3fb14a530e61a683808f9b17443cd87cc97cb0ea45f24c3789ae198a5f7c7eb0f6e17423c1c9c5136e27644f2840509921124529878317de14620edc54b0ae503260ed81df021a032261ac4c91d6530b600f8033084530ae2818662984319b4781481f8aca207a35ccc011a55193635c864d1841309e6f18678984319a46954a438d0e1a1452146b98d7219fa60ec3330701306e33c8c810fd530562348c0f895e302e2588696980b165430f860698031a1c34289dc97fb0c7449f4bf78a8a0e3c5f8c66d0d252fbe2a5880297db0284051838486670ccc19a803497cb0e140518be497d70ea41e94be98d0e1a1452349f98d0e1a144fc4ac99592124a5f3c30505712f961d48f27070a2f7e188869897b70fe401a4815870220543314bad8fe61e347594ba987d2119a5d3c22107a92e6e2d0859b15712e2e33688de970f3bbc12e4b378d0e2cda5c1c0a908e9) (q (ReplayFast.packedGroup 6 0x2eea786c4a109463ade5e78d8989f62f5266ec4ff179d13a60bb8bbf01ee038c80c8bd288470ce47358bc505fa026c07a828104722f0400f828701c63b6c57b8f0d17ae12842ef8bce848b2f5c57b810501ee038c07a8a6119ba0ce43e18281050e2f245e0801f0066091412185c70bbe17741488663179e2f645e384a1068a2f345e984e90792108c75b84c299bb2f5c57b8105179603d4530909d17820a445e390a117b20c0c6c48bcf0bbe0a0c7308bc519ba026c5ea84a3112d428607185dd1766398484fc39105d536260f183030942362444b809b001e2f1421d85c71cc142765eb8af7020a03d411c8a851cb62f3c2e385dd17b212841a28d431799426e7478bc0a13339ac04d8bc4a12b0b4c193509386720a02848d083178d41368268bc4a11f0bd41818bc717b204742559026a11b0c5425986329f370dac0c94f0583e6019c19f8f051f423e047df801104f53c16005800d1e0933de04d8233107633dc5e0828f1f262bda46bc2ef060e0c245e18bcb04660cfc13d86ef11ad15565ec80e50942128c24e8bd3179e2f545e88f9b1e12155476e492d85ce0b0c148892ca1131dcc38386dd0eb20ce41a883991e3a2eec1b48bbd02ee36345f1812120d907a60f381e906b32eec1ac8bcaa10704745e9508182ee41fe0b88bbaa0f70bc41618f28a0f317745eb45e58bca198a83bc601057d41d60088276a0e7006c06f8eda80db01b408a80faa0e315fc5e9506f86d241b60d581a0a0d707a417a8772a0d3026c17d8fa0a05f0bcc17c8bc7205e2f12833c28d17920d445e14d3987da34e2832c07114c23a3c0408bc1006e08e401f803507da2f3282fcbc906a22eea82ec2c31789416e1e18bc89bcf127c6f38bd4a0b30f3c5e4505386a22f22827c7c317814136735904b869a2f2272ac09b1ca9411627e8bbaa0870a2c1478bc115ee40fe2198bd2975311e45d44de789322f445e980a51bcd40f623c8bcca07314a4784503783ee07bc5ea8529177940c65dd850517a940b680f8bc8a0430a445e0501f9a1e2ef40f281ef177e0f145e5501d8b9a0f74250843a9f6f0e5405b81e094231a145084fad899e3eb266ec5011e752f8e0828fb697bb2f7416382c317c52f765ee82c519b9406e4788913028a25e2680c53b1a0128463438689142132a6654847117a5405e336904ca02b017c214415980ba0562697ce6112c60baa649cddf1c160a345cb4c539716097a5fcce7f11812f966498b23051e321a457c13d0341223608b86c091030e2c5f248798d121a14457482d910220b443c888d0892029404f80a120fe314c69781b317f1314e052809f014241fc62950138a8610646a848a9889222a428c4c73858e0b146394d0d87163432780c3ab15b122ae33388aa951b02940518a8c96c30e441c5804a83033e7c6f1417f82fe06043534b03872a2432580c0a301420cb47804aff96022d8457f82c316052d8616282c716c140360758632a01306bc10a4b79814602845afc38b07092c065808b5f05922de22f4c5a30bd1401626b8532a00700cc63fc031066d057e2a1841902be305a012c2eb05da00948154557872a31fa22ac4550aae14aa7fdc3231b021ae422a8ee49ff3167401882b1066a2af40588f010962067c2324ff18146029405848d9883e23627f6c2b1071a049c7f5c2eb021e031a7f4c5a104b2305a7f1c5650d2d3f86205886c8f973fb43e54fdd9fba275a7efc4570c253f7620589ca9adf196c347802b0146006c04f8d0d1ade012a7edc93f13c209444be4fd78cda19ac2ff4fd58cda0144131823b04be1a3c376808f05d13f460ce8b0a98ff360463f4fcfa072378a7e6c47d0222129425f4fc78562229a7e2c22d1f870bcc13b4fbd802a09da394c4870e513ec60f98b0c9f5f00b4346866d0cde006c052849108513eb655b85069f4b0a6c1b94f9d8bfe17aa7cdc5a30c293e5e4318d6b0e393e562a1889898eb19d463a4c278b2a187c6134f9183fe200a6b6c3a918de1a6c34c838b1ad90dfe1bf8187102935b66b68bea9f1b168c31486148b670c642d94f878cde19561ca86549f0709447624f7f87520f4216bc2d70a553dd679d8f749ef718747a445e98c5217a2751c01f206132de65b8ea29eeb0c4c1a982809ed300cc1404f678c521c727afc6870fb93d7608982288feb1fd434b4d379a6e00d26b5c4b51ad53d6631486969e9715bc34d4f43896a12bc2164f378c5217aa79ac4d707e9369e1378da69bf719b484348c19bf623045b54dfb9bf60a3c1468dd69bf737141488dfa9e5f13e446d46f784721bda794ce8f05223ec2791c66f0a6e1a4a78fc69715221a62789c5350a82068a781c69105d13bc615883850702197c09e87ef0c313bae33488fa9dcf15644014ed38a8a13ca405c4a110152c7e58f86329d7f0c4415f4e4b9bbe392c1458e0a9d77359434d451f8d0a147a75cc6691e553ace12889e89d1f00f47474eaf851e0012750cf3b05053a7e01c80aa9d3b397415b4e9b84060df403b4da583ce05dc6d24e918cee17fa747c29101013a3601c80829d17038c07b84be975312945d44c3b86560dc2597d02b114e0d9a58acc3b165e2c52744cbc717823e445e24cbd806600c465e46d38ec21b4a73fc117012539b62cd85f30b8139ae120830d0501397e6fe8287027603d40b84e59809e055a729c00f002a) (ReplayFast.packedGroup 6 0x541f28137177a07bc1cb8f2f178604ec09c8121006200bc38d8aad011a2f444138c671dda2f142898f9a811b00c400a83e5026e2ef40f78f2f178604e409d871b0d5a1d5c7bb8397024200bc52f8a61011a319c5e2836b1e3a198c0c983410676163c6ca408d80d2298430086630c1e0232556c01507ca04dc5de8f2f178600c409c813b0e361ab47bb8397024200bc5308bd5155a2f4441f836b178a3c2c6334aad977a209c487c46d08ce14e4296482780d21804308808d811a2f1238dca610e362f5424d8bd10e5738f4331471b94c214145e7882709322f42356c031027204ec00a8137177a07bc04c816b1e5e2f0c03483e5209200a4011800f092e03ec3958bd50e360e5c0178a6117a6410408b8bc715ee0a3c3568bcf09322f4441385c71a5a2f143088c66904f18cc3ffc60d0cc51ab653086ac8e57298424f8bcf0d5b2ab455b43e5804600a400780fd01f609ee2558bd2802b04dc5de8f2f1786008c014800f17b2005407e80fb17a6129c25484a5179e2f545e8851504f50f8e3008c67178909ee7288fbd0ffd00565ec8137177a07bc7978bc300d202640b58a5f14c61cac78486dd1f423d547cf84ff179e173480e882708762f3400a83e507c63d3c13d83410676014c5e486ad15ee1f8c03f867917ae1a04487472b97b204dc5de81ef072e3cbc5e18069013204ec09c816b024200c40178a610cc6168c6338bc504660dac39582a70c062f4478490491eee064c2898eed0d3d3c2609c8137094612845ea8f11179d1cae04c816b02421cac7d48f771fea064c250849d0a262f3c7848bd098cf0afc63382b89e5f414c797502f88a20da483b500b94c2198c7e5c5d917ad3cbe017828082d73cbc177802f05023cbc7e58bd9060605aa7e5cf2f05de00bc83c45e38bc6198a7d5cc67031a0e227b0cf5317ad3cbe5e1802317a60c061808bd9001e12ac8174f0b8c1e198a761c3c3178d38f6258860d1c753746250849d17a62f3c5e880a50fc10d365df81e7067203f406f8bc7062a003c03a8177023e2f241a68bcb211e0e7c5eb87550bba3eec72d909a9acf05dc0f381210006359c8368e3c9b7f0f3c5df4d99851e36fa6c9d059177d34e61858fca88670a2c2198bc09257416c5e546d18d2a2f2a274cf550a4d003e0078bd285f313ec5e742d39f562f220b3c03f179903be24f84e9179d003e00780ef15ed003e0b38bcb03fa081c1018bbf1776359c007820b9df20592007cbd702ce2f2c1058bd51256080c0fe8bbf020a0b4c5e784e9177a02640078bc300d2078c361900b17820be482444e98946126c5ec8d3917a10be60078bc301ea0be417986d085a7059c5e58203177a02640fe8bbf020a082c5ea82071776359c495800f1786078c07a849f1536333c7b08ef9178e0be43618bc520160b4c5e0416797ae003c5e181e301ee038c17f81671776080410481fb177a2f545df8099020a13a46c987070431364e0078bc300d2078c71c877317a2128c24f8bd9179e34e61f78256843308642b884c289d3297c53184e91e91059e07b80e302ce05dc690d019177d059e0078bc3067e078c0b3800f17860cfc17f81e30de21d641cf46d1978a2f1c169c2d30da124ae0fe8207177e05dc5dd48eb9cba0afa2a8c5a30c2217aa211c479097d09160848107177e052457b4243820e3a3a007c00f01ea29847978bc8801f03bc007416ba0962f2a007c00f17b22eec57b84e902d60912007d0a701c6007c76d800f02d62eea007c23904822f14121800f177e07e40fe8bbd07122f2c5e4836b079e0d5e5e28bc1178e0b9c161892a848b2efc0fe8bcb03f22ef407a82450502429c19c8bd91d861bc43ac8d92848b2efc0fe8bcb03f22ef4007824304822f141c4836b11d505ae57b800f020a05dc0b58bd9214e08e41208bc1178a00f404086bd0d8a3df439d824517961544850424583c609120b5caf702ee3c340b5803d213a2f020b5c177001e108c08281e302d60204005896882d713a4032800f03c604142118f0b1ef22ef418182031795003e07180f506ae003c0b58d21050105ae0b5905e86af05ac5dd80e301ea0d5c57b8edb003e414c140435782d62eec07a84e917b22f2485283510f8505ae07a816b067203bc57b800f09d205dc03f8bd9177e42940fc81ff0472396c6b38bd51b32171c5e78dd1093e428a0b5c0e301ea0a0400f823902d63b6c57b84e9214a2f62122cfb90406359a0b5c0f50502007c0718edb001d03be071809280fb12845ec400f81ea2bdc0078e5b050e2f04833807d1775003e5eb8af700ca078c07180f50b8e17742ef8bd9179e12840078bbb040e08040fd8bcb177a2efc1818099020a0d147fa8bcd1f5203bc1408e6b04562f1415082c1063a0c9c5e340ef81de03a4530827f20ce0d5c0b58d391781003e5eb85dd17b2177c5e784a115ee003c07a828104722f0403ecaf717920a445e383cf078609145df400f979e2f642e381e30672059c379876d087210ec03e800f0026363418182fd209a2f2a853c0f520f341e414150a597820a44850cbd721422f1a851c6f30eda10e27dec7990ed113a67de84e9177d3ef607a8a6102ee2eec5e48fbd17863cbe1a88f2e9f7b3c340bb8bbb09fe2f3c08281e300ca081c5e5830304022ef404c8fa11f7e3e7c8518827087601fc7de50a38b9a3372274c1fb09d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f3c00a8bbb004600a4007807b1796023424b8de701f6372457b87d5177d02365e3824502cd01ee031824500d22f0c00a8bbb0ffa00545dd80230052003c24b80fb17a6045c6e48af7163a2efa031c24500f22f640348bc3002a2eec0f68005179e048401880f9062e0c445e58bc5067e0dac0318167032612642898bd10c5a11b203cc069178600545dd81ed013200145e7816b0b9a128403c808d178e091438d807b15ee0cfc2938bca811b01e40028bcf00d22f0c2e6801517760c1446b8bc480f300145e780691786173400a8bbb0282091403c808d178d05060028bcf094201a45e185cd002a2eec0f6809900ce05ac36e86df1eaa1db40a08bc7208611420a0c015177601a45e1807b011b2f2419f83c3179501ee00282e1179d01e60028bcf002a2eec09080230052003c07e80fb17a612a42528bd50d462f42034c02f00f601a41228079178d01a60be807b00d200bc046816680d300145e78015005e12845ec831500d20a2203dc02f00f60c4c825828080f700540178141048a2f4c5e38eb11cfe0cc41ae807b15ed05062e38bcb17ae17642ee8141000a2f3c5ec82e18942059e00a8bbb013207b4090816b1f0105060028bcf17b2128400a8bbb03da0264033816b024200c4017833902822f1c12282811cd63fd436f80f9178a3dbc3b6836b0326144c30a846d17a20f8421d4005802a2eec17080151776059c2188bc317920cfc5e58ec3002a2eec0b38bc9067e2f2c5748af70676171c0b58121048a0a3c1e28bbf02ee3e3c002452786120c3c5e38bc5048a0a3c72a4431867610462ef8bd687132f2c6c18bc486af00545dd80230052003c1ab433b80620cec21f4357952204745e59027067e2f0a0b3c1670677129c5e94167803a2f4c0b38ed115ed059e0b38bc717a600c426d843f002a2eec09084fb17aa07d40b48ef9067605dc5df8dc920310cee12285c7002a2eec0b58a611d5e2f0c2f285e7027a2f645de84a31b0d059e5e98031087e008c014800f02ce04743f08d3920561552170c1f51b11059e00a8bbb024200c40b3830706120c145e18bcb178a10fc2e388c90dde149a0b3c015177605ac0908031004600a40078a6101f601b407e811915ee2efc0bb81e71b1a02645de813d027e3bdc5eb4141860e00bc849413b82d604840178f81011b0ce4142406986620502031c6ff0eb20b8200ac16b024200c45308137027204ec5de8099002a02340318bd906160c5c1888315178e2f2c5e28bc3048a0dac0348167179e14145ea872b17a220fc24d877882cf00540318bd9062a2f0c1888bc504660074072830b178e0cec5eb8137177a0c5c5e5836b02720e24046813b024200bc530835702ce064c37f900105420b043e24167803a0054072806317b20c545e1830b178e0cec1888bc50d5a08cc0b582771db62bdc0348245011a04dc5de80990a26104435f8ff5093210c45e88bd31b323b3c0b344118a2600540318bd906160c5c09c813706220e245de8bcb178a0dac00e80e5178e0c545e1833b06ae08cc0b58bd71db62bdc07c8031005e3ea43af82a1054e0b04300826108da16bc2de8bd1179a0f842248441007e104219dc28f06751ab600a806317b20c545e18069026e2ef418b8bcb06222f141b5823306162f1c122808d01f202640b5812100621c5c7df8fa91ede3e841538193093218043ab4063811a005409b8bbd013204ec09c816b14c21ab45e383070f32018c0968af717922f5c4138ef5179d209e5e1806909423fd403dc1051b7d018e3cc8717002a1ab45e38307178601a409b8bbd06122f2c1828bc506d608cc09c8389011a02640b58f091fea209c5e785cd00c604b457b807b1215209e00a86ad178e04dc18481390c3a3c4434f4799826e2ef400a86ad178e0c245e58305178a0dac1838bc30466023407c816b024200c47d48f6f054e064c30086030eaf144c2368bd08d5b1ab45e18bc9027204ec017835120160a12356d043048a13f45ea84a30d591c6e12285cd107640fc5e046ad811a01a409b8bbd013205ac7d08f9f0dba3d5427f8bcf0b9a114674b8062811b04dc5de81f107c5005666e845117b200540148023001e023407d80fd1e5e2f0c09b8bbd013205ac2e684a11b922efc0f2876b1d51005600a8bcb1e5e0f945e14451806204dc09c813b011a00a4011800f01f629847978bc317ae3d4c38d80fd002a2f2c0348bbd013205ac331869517aa07c4824879908a22f44306890e88a307c428a8552811b00545e58f2f17860f945e98451011a2f1424b80e7002a2f2c7978bc3026e2ef40b58029094e02442548bcf17b22f542e681f11ca9114600a8bcb069e2bdc0838105178e0f1c5df434f9cfe2f4a046c015179602345e4834f203d023604684a517a50f96821905b178d0cee76d8af6811b04dc5de809902d6125c7978bc300d241247bb86df0ef60234090802f17a20cec15f8369107e0f8e27e8bd486772f4424b809902d601a436f877b0c022ffc19d851517aa0d062548bd28677125c018801d08a2113c1ef846f084a2f32046c497024200bc25984b509622f3c5ea8bd10a2a20fc1f0902e802b3cbc5e18069026e2ef404c813902d60484017839703de00541f286ad1eee023424b84b3096a12c436f8bcf17aa2f443bd8515107e0f841b583e308a1023600a813b027229847b086ad1eee) (ReplayFast.packedGroup 6 0x36c18c80370dce24b45e04037869e2bdc038830d178a0c4c5e580f9006e2efc5e486810b1609cc25e407980e20c545ec84a1061a2f1404d831317960bbc07c80db048a0d3c57b85c70bb209f409d8bd108462f3401f83dd088201e4358413b97b22f1404d8319069e2bdc223860307c2186c03c896108822f346a18bc105ce0b0c49840798b8e1284122834f15ee0194002800f14c20a445e08bc91a862f3422084371f3e05a47d081f3177501c6038800f17a63e2c5e8813b00f22f3a09dcbd300e2003c25380fb005a2f5c2ef8a6c80f32f4c03c8bd5095241c4261407997a6036c002800f027a2f6403c82f707c2126404e8245069e2bdc0328fa11f3e10ec17b8245013a0d3c57b80650dbe1dec47186bd000a003c2e38e5b17823a3c0798bbf033e4202079c58b0c3e12ec237844c80f301e40fa907e81b7036c5e940e1867e41fa06dcbc701e6129c06d80e081e72984079813b17a5064e19c902d177503ce5e780e103262f0c5e9834f15ee41645df8105092e03e407980ed00ca003c09e9041094a0c045ec8bd517a207ac04e86d88327408c348827b092e2f5c69785dd17a6064c17082dd1b250b867358f4505d50b761a78af7020a1a44002800f04fe067c1a28bcd090a12ec789853d161610842de8d5e81c3298407042d3958e17fa144d081177d09ee13d8bb3064e0c2434c427b84f62f0c1918bd30b8e003c09e8bd90b9a2f3c25387e1005a10fa13dc5c7060e258c730909f064d09de182909483d30a240d040ef8bba398203cc1f503ee0d6201bcbc9006e2f1c17d809b033e041419c835117762f4c44b811d060e003c24b8dd1204e01e45ec403785f60a5c04d819f03d2041419c807100ca0014007831904ee0a445e48bd717820d4484482391776125c13d8037010603bc5e6805f05a500de24b8071000a00dc01f8bcd05a732c46f68bd109322f3a13dc6bd04f61d44144c369073103be22080ef1d6d09ee002800f0d7a1b0c3a8870d1e3a2f8c8368bbc84ef067c0f48339178e0914002800f20962f2c13d827717920d441a48bbb20ca359c4b4427b97962f140508bbd169a0dac4244277833e0ce4122800506d20cb41cc87551f7641920cfc17720bd064e252842c82d716742e1416984f605c209ec169022e2bdc09e8bc717ae2f240b3816b17860a3c1798bbf048a00140078a610326171c2ed85d5179e1a042ff819f000e11045e685bd178208b413b8f710d7a3a3c0bb9081177609ee1a58ccc833f03bc5ea80232089064e1698bd682d703942ee828706a20d345dd416989562f5c007816b027a2f1c1798bd702d22f240b38bbf048a12ac34084c30bfa15fc2e385db17aa2f3c07781eb00d105a6255800f02d22f0c147843315ed05ae5e18169862a17744504167823612ac80c414187ce095a09ec4ab14c2047409dc0db01c3132c5e440db897e14fc26140d58e862ef2068c1eb1c71018e08e8d3880472efc57b817700c6008c5e3892b00e62f3c24c8bd101aa036c0388bc31792038424b8a61067e2b2c5e082dd099615ec23d84c080c701e400780630616410203cc0050056006c01680a517a22f5c24c8bcf0bb62ae2011c07100462f0a031cbbf15ee2f1c00a8497001e03ec0118bc3069a2bdc00a817701aa036c3e18bd71782177479480dd20b9008e58e86d0802b0c5418b8bc3163a2f2a002ca61006200145e78063177a04f409f8015092e128424f849917b22f545e885290ffe11b200ac063177a00545dd816b0242008c014800f02ce2f54068813b17b201e425a80fb17a637248288117177e2f1c57b817704d904ee068816717aa05a45e38015177604ec5e1819302d600145e785cd028105a60028bcf02762f0c2e6816717aa03440c98015177605ac0118029208601a40f38bbf0d5e2f4a068c13b178600145e78015177605ac0cf80d104f62f642e68f0517960c241878bc7178a410c6968bd30e3e1db4728901d17a23b3c5e640d181f204ec5e1816717aa00145e7801517760484068824517a62f1c1ab830b060a05a45ec8bc50de21734274427b82762f0c00a8bbb02d6048418b831117962f140f9833f2075067e09d8bc302ce2f540318bbd002a2eec0b581210a522f4404e819f04f62f6418b8bcb03e63e6213dc19f00c62ef40b38bd50a522f44289813b178600145e78015177605ac2e68f051cae2f2c301830f1789067e07c816717aa00545dd812101a209145e98bc706ae0c2c182816917b22f143758775033d04ee09d8063177a04fc09e900a833f018c5de8005179e144c294880117a104ee0cf8307178e091400a8bbb06262f2c0f9830d178a026c09d419f80c62ef409f8031003a008c014802f14c20a041418fcb19fd064e0118029001e03f41a080fa82cf0054002854b00c62ef409f850682833c14495407980c62ef4018802f013602745e2807917a102363088ebe80f71734821806880f312c430882bf033e11b2034c76b1ca610ea031c06300f22f640118029001e0c2c034908301f501a603c827b17b1018e03c8bd904f62f1c1228015177607b40b5809900ce01ec36f875b00d22f0c0318bc9067e2f2c03c8bd90d2a2f5400a8bbb03da00c453085530a2614545e88465077a1a4c23d8bd280f700545dd80691786018c19f8bcb00f22f640028bcf093e1a545ea4063978e018c0348bc3000a)) (q (ReplayFast.packedGroup 6 0xd8a0cfc40b0b61063620d83fe82d30a5c1b741639cd238bc1b58d5682c30b9c1768691071a1904248413d831a0d8a09dc5850c6903ce018802102a103860a2891a81b702942578e1c800f001c60c8c070586304a06bcd05193205d45c940d5840a1d0a03eccd50c2901ee3358df5165a0d741e880d7199901e62d48c5080e71644419407181521cc2034c61f0c6900de15886188047117430c401582220312007c3171c4100360988e1480170e4c1ea4007800e38a41638dd6800f0b241628dca800b01646584003821e0b5470b4001869e00dc000800700462f1c08f82f700f5000600380031b920002001c023178e0d3c57b828f000a2f0a000c001069e008c003811f00162f445df800d179e00545dd8af700d22f0c00186bd1efa3dc421585c720ea0592005c01517760d3c24e849b0015000e5df8069178600545dd834f15ee05dc0118007023e2f1c0078001001a2f3c07e808100e2000c5e68ed50b8e082c7574069801e001c072904f002a2eec1a78af702ee008c5e3800701fa01a483d8bc480d3003c000800d179e104406e400580462f1c000834f15ee00148104023a106001a007c0010672003c5e180151776001c1a78af717a6372408e8bbf0faa2f1a007c33901b200545dd800701fa0d3c57b800517822f4c6e4811d177e2f1c0bb8d4b1d1d003600a8bbb000e0d3c250849f17a63724005cbd900462f52002c239000e03941418bd7150a177403e8bce8003002c0008bc3000a412c003834f15ee3d1c5e0829121210016005801517760d3c57b800d002a2eec002803701e5001600580011786001400a8bbb000e03f41a78af700ca3de4001803d1b1a2f0419c80da800b001c002800f14c2026c04e8099178a2f445de824106fa38cc39687430a4637547db400180160d3c57b801517760004006cbc902ee0f145df4001801600545dd800701fa0d3c57b806514be298c00086bd0d86067c3868bbf03ce2f8c3b9809903710006006800701fa0d3c57b808100d200040394069800e00545dd81e700d101ce0398bc7002a2eec1a78ccf15ed01ce82d800a801b0f94005c0072122002c1a78af7001a0a441478079178208e45e1400d800e03f41a78af700ca00545dd8bcb03e600347d08fbf1f1201cc5e1833f01aa0044464407380160d3c57b8073007a2f0406dc239000e03941404073801600545dd8bcb03e60d3c57b8065000e03f40068005001e3de48408037177d01c61a78af7007e01ca006c00b179600545dd800701ca026c000800d178a01c45e0823b00f201cc35e8f7101aa1f0c5e140d5867e09d203cc00701ca0d3c57b828f05022f0a039c00701fa0d3c57b8005001e02046e4828880e3002c00a8bbb17960d3c57b829100e22f0c19f884680e34264005c00b179500de6e480068017001c848803701322ef40058339002a2eec0f98007069e2bdc002800f1b922efc0bb81631fca1bc40d5875903d100de19c8015177607cc00380fd069e2bdc03287731f421c1c7c48015177607cc00380fd069e2bdc0328005001e2f4c6e4811d177e2f1c36a8401177a41bc5f14015800e420c66e8bc7002a2f0c1f182f3069e2bdc1478007093e00dc0f580699b922efa01bc00701fa01a40b48bd2802b0014007905302e1001e5e9813d000e2f3c2538073069e2bdc06d803717860a3c122800f01c201e46c18bc501aa171c76a8bcd007e00543bb8fbb1f7e02040b08ede802b001c5e784a701aa171c21f83db00e22f445ec800f00e6038403c8d83178a180c00a9035089903ce0f38bbe81ab01c45e88bd9000e2f3c253800f00e6038403c8d83178a180c01b8bc30466005406d82f3069e2bdc14780051a5a1c5c7d48775054e0da425f846f089e144c0c480d481c301c45e8809d000e2f3c253801500e6036c01b8bc305e60d3c57b828f048a003c0798e5501c20e22079c0db006e2f0c179824500e22f4404e834f15ee019400a86df0ef62f640038bcf094e0a3c2e38ed5087e2f341ed803f09fe3de45dd817701e62efa070c01501b600dc5e182f3069e2bdc1478245000a003c792833901c101e65e581f303ee40c2038c007179e10ac2e38037000e2f3c06d8071179600545e182f3048a3c145dd85050d3d01c60038bcf094e005403980db006e2f0c122800f1b062f1421585c719ee13fc27d8bbb03ea2f5200ac0711776125c0038bcf00e6036c1a78af7001e3c345ec807917aa126c5e98bd11f1600546904079800e0be2038ccdd000f04ec002800f000e0ce483f8079000e01c45e581e7177e067e1e28bc882c30ce4002800f02c241fa003cbd3069e2bdc06d8245006e2f0c179828f02d204f45ec800708822f3413c8bd10327129421141698b9a01ea09dc499093e2f445ea8bd309520d3c57b813b088241c481e84bc82772f4c06d803717860bcc1a78af7051e0914405807b827a2f6203cc0db006e2f0c179824500f22f64250807a80f304f45e9407183e6064a01bcbd317ae298401b8bcf0bbe29b41f98c510df62f2201bc071061a2f1404d831317960c545ec82ef01b609141a78af700ca128401b807917a22ea41f484791d9e18046e78425206e017c36e8bc120020a8a03cc071061a2f1418a8bd90c0600dc06d8245063204ec03c8e8882770d3c57b8291178201e611c8d42806f0d3c57b8bcd088201e4038830d178a) (ReplayFast.packedGroup 6 0x17fc2f44a29929e28c44a78a29166e2f72516c94f169928a651686d9145128c65178a23146228645a64bdd947628dc3388bdb929e19ea5ecc42d17af26c44dc89b30816253c5a689ba96d30ac45b4803697ab107c46284f2819b033439c805702d5008e29c845d00463a6c2974bd38bfa20e2306c5350ab21974295860d17992f463318aaf80322aba5e7c6291b652f362ac8696979714e43494bc98abe362a1dbc3b70c5a1a6255ac55d1eb128161378ab4929f253c5024b55841e15d2502c6871369253e2b2894e93df14e4445494f9006253a430cb551a1e21824a7c94f13dd1de629b877893df1a243438a9d1401253e34486871402159434483ab13de1a14503864b0d2e3d6430e8a050c6a1f441a7894e978f310c31a4bc58aca3f8c405862910c12f0e34d8697072e18741b786530c0d2f0633c8ddb0c692efe2208e12977b0f742074bbb87263e9a262c4c50ae92ece01e8da4975f14dc6124ba98a2611925cec67117392e9e30f8522973b187c2bd4b9b89e204d25b9c59117dd217e31485f0870f198442f82b5070d2dc602e8c40969b199c53c438987160ea45f68388965735941824b1d976a3684753494d8ce219cc4a64a438cbe19842f68c6114852bf6309861906223a7257bc30f10012ba6195899695971a046e64abd8c521fd2221c4190a86110a55cc5a104721702556c547092922e605088b88b2f36d4618859719650b2e39982ca95233ecc2134a858cc6149629284af07e9223e309888e94c713542794a6198a234da447c88f05d1217e26f84dd00691ac642f8d1e88971ac431c4159889605642e14a5f8ce2309a525c03709622af24f6c05704c527962d582af0c2927762bf84ba93ab0e3415882e8939312c46d648078146201a1bdc20306f622ba4dec0e301ee130a0edc1db175d269e337908492d30ea44b2c38b0701258e0f581f519ad2586639800092bf1a646b5869a92bb25740eb4081807604140bc808092bb30cc0d4493182e207ec6cb492d81360bc47d0492b823a130a490c2b11b9d247e2fe85ce921f1a046a341b5842206d2485c6870d12269a482c6671dc104fe0d381a514fa04fc01880f7087e141a46bc6671675232610281a491870f9c3ff843e912f338401a85ab1061225661f816a90931a1c6db451b830a132428d8c3a908f03fc7ab483f83fa3d2a41dc907124605144eb44779d721e7c334840515fa15e40d98476906731b45ad8cd6904f0bfc17d8dee902f2184405c4fd03222d523bcc4d70aca3f8c24087790322141c430862915f5200632d866111d51ffe2b68dd28ffb197c3308e5d111e3afc2f5435386a61a62180c3010a611bfe5f68f26873f079437f41f783ee0e7a0dcc33103710a9e09782a68fc30e3477847d587262e9a367c3931ab507be0f786ce8f8b12647b14255823a09523e1c5e721191e0e2a1878288ab14d422a47998b463cda382c0ff1d1906b62528704831f06b40c7477b8a7e230a3bcc53716e509160e482448ed7027c7d741a9840206a2394c1110e51057611d815c8e070edc381475b866233f23abc3911abd1cc61d68bde8e57167c5cd471f8ad62caa38dc32f16e11c5e25390628b9304342e4470f80b63cc237fc10120111bee1628e9e873f0c0c1cf46ef877e1a4a373c313050d1b962628f388dbf292c33f46d98ce219ea36ac57919021e8a369cf2b0f3e3d24358cc590ae5148e29189ed0d5b19942ea8d2a8bbf08841ec45238bbe248429185b18a8e2fd2291c9c90d5a27b42ea85230d2e1ac430e89dd0c6a1f3c3c289bd0da6294c2d846d3880a16c2291c6ad13da152c2b2852313b91b4633a8da68a47148c4f289c9137a31142d846b193921ab44f685df124232e4223850b137a2754334840504691ab629189e50cfe1fac3f686b70f4a1a8e2b9854b0c371a5c30e86348bbf148c4f2861b0bbe27542ea8eb88bbf17542ef852313ca186e3cf8579042224122efcf2b0cca142c4f645d598022ac443245b18a162752217c42f1c823ecc18a87c28b0b19ec33c864b112909fe6da86811b2d092e13f824a877306141dc45238aba148a2bdcde10cf115562cd8c168aa7164463a45238a461a5c09dc61d0275003e56c800f1c9d149e2588e4e8a4714344f645058be637d212ac4ab0985010e145822d0592010c38b870f04a913a61ad81708923124407d856b1d7512462b48d8a88a3159c680442d8c5210b2227c6670cd2289a21bc66b1e6a198a219c139066d10c627882f88847017437242e185c22f745f0441187523212200c05d09e23c5c0ab43ff89fa218a1f2c35d06be0c4c75043e39aea33940bb8b6e873319a45ce4305860a1a6a1c4c3a9060a200a1bbc26f1be505a634c8615072e05a21bac38b1efd0dae30e88170d3d0d662b284d7175d0d5e3e8834f8f5e31d21a6c045081e1b4c0564345829e13c45ed434183ce085219dc5dd1c6d0c362af83098c5e1a5a182c3d307a235ac34c43018342069c102852a85af0b5c16e896485f30174439842685c3029c5ee8cdb059233c216ec95d05ae10144af42d786ee2572163c91f13a6051448142a79ffa3d2c0b842a3894a1192144c49b1b6109f602d805703bd09ee032828f05e63de213cc29b180909d616b8ea4848b0434120c055018d08ce1be837484170ac41c682ea83d30ea463741b99616229c1d181371cc2))) (q (q (ReplayFast.packedGroup 6 0x289a4b2c3a912c91ff632d87fc8df703fc37d46af8f061aba57bc38d16d11e0e2cf8b6486f30de457b44d389a61e0a275c1cd09de05521a2c4eb068905fe04c817e86ff0df41bf43b98d120ee2566c685159901ee1b2807a97c301947bc427b820e09ea381c0f50e0528ee2f9842e85bb11bc16e481f821241aa13acbed103d056e13a846701ee056c51d4bdf942236da5eec62f136915b634c856d0fd12f6e1d48a1e97b308942a08d1d02622afa4f9c6890d0a27ca16fc2df1a050cf619e83d4964b12a4584c4ab0d2d296e56c8b091c9d082610482070d3527ee339867113f5290e32d8a4292b31a24342895888a319cc592419b88a2135c0cd8a5a8ab7087c2ad4bd781ca08a2531ca6305c92e8e337853d1dfd2e2e08682e8946f0d9c1c44187840a061a2b3c4cf0a6e14ac2988a370ace22ba5c2c66d1d692d9e56c855d0ef61fa25b2c4150b7d2d366e780b1167718ac23242839cc20a0a0a9c13302a52cde3fc822707220f5259aceef0a060d8a597c4190b7d2cae2ab854896431504790458d896e1632183c5bb13110a0e141830705c90ef61de86928ab7156c2c64b1b8cda1674662407d9cc201f253bc16d06c5298e58382e894c31cfc4184a3f8cbe28fa528cfc100a6171251fcb8b0b8115361dd854c947b14d43494261806600841304a158d12285251dc2db095e09d2228c4d708a109d6268853704e928e665c8191200904f619683a30d662c2c4538a7d027928de33784d10cc5135633784d5117928d602a82ec87630ec41d980fa946734140bb8b9293db0b944f682e8834f04c40d34a3190c612d438e46318c6218bc07d4a158d0a2852517c38d1b35136626c8794945b0e54061854703b928ae112800a944f0cb410482051f560d8a512c6671899288e1d4838b10c61c741bf88a6944319bc6cf4a1f963e1a6250dc5431dfd05f60be850b0705205e2b28816943318a434f4a07832a1fe2501c56d01f5257e1e3895e940329dc5d149b9983e39ec2388e6e92cb0eac02587e8915b1584319869c8a9b158434d43098ada0c22225c00b1b860f621c3c743157d0db61d68710866b32f421242f988ba10b210ec8ad043a03ec088836c82fb26cc0be83a90d36152c19a82f91372253c4db891711ee08446c842f982fa0be44dc8335136e112c4d843838a9a26fa17cc3a90716237c32d89650706200c34c880704421f5408e80b916860be41344335989e05f20c3c18703460cd440a401980320e1a4ffc01914c5201e00c88069173006445c49b580322caa1c4c0190711262600c8a60912f006444b470f80321c3a4afc01912bd261e00c8d6c801f0064007449180321242182c01906090d1600c834481b7006406d48ad803222b2135c01904d51e5600c8794924f00647c5400580320012492c0191c49018e00c8062917f00647fd45578032155a45ec01919fd22ee00c8b84916b006452848ab80322cba443c0191f2d215e00c8eba90ab006478f481f803230723fcc0191b011fa600c8d6489cb006427247b5803235c23cec0191ad51e2600c8cb0874f00641d346b980321ae239fc01919c11c4600c8cb48667006419946af80322c82138c01904e11a9e00c88548d4300643f4421d80320872302c0190e7d177e00c86ae829700640a540fb803203ea01ac0190069135600c84d48b671f043dc452f828a23da227c5591c8e1c44297417d82fa15942274599872614ec44c444f889e1a5c30e894f1e9115de03b852e8a9b253c6db45198aca218a263c019061a3aea225c40b185210363cf87cf0d450fde2808e9c853f0afc75f830f0d3106d62d18d5282fb05f44d941698c5205a20bec9b502fa0a7c4d0850d0b6223dc48b81b5136d0fd62a38898853b0a74762429f853e26fa165c6b70b6618da14fc44f129e34aa14ec2cb0f69062e7b682e882fb05f44d8418980320c141d78b2b1b02177a0bec3f5089e062c0be8a2314320fda0bec18b07ea05f43508c15089e0a7427188b5089219ac4a787df0fe61fe445588870f7a1adc3c687a50c3a188430f829b16361a6434b871d130e06140c483ad0a96249428c8ca1098e12ec51288db18d6112c2bb8b671c350a760c583f5129e287c515418b87ea1a842278a27147228bc22484c9117a22ec4a787f30fbe1fe440f8ec70e8a1e743bf86b70f4a06140c4818b0a9620d44938697146e18745e188570c0a0a7c14e8a350b3208d42a684750896103408186a68d43281c50186a113fd05f60be8a211436253c647417d87ea05f45118a2b144e1124455861d144628ac22486971c9e315c25d85ff1d550fde59d8a3282fb113c1fa83f70f1205f44a787df0fba1ec43f3840b10da067c51f86450cf105f651c8a2f089213244a787f3103e1f7c3ee87f91d8e1d143ce817d030a1dfc3c387a50a96249c42b8a35161e15e423a8143041e029c0eb4857803222fc34b830d0d362f0c18b88ad0536087474584bf0222215c4c44789940e280c350ca0109c7132463243f787ee102c5168b3b14790fde5178a39147628dc22486a086e30e5c1b843f587ee0fd421689b113660fdc26389b90816138c3c487b11f4626ea514cb3516c928762f48ed908590fd61fa85251b150fde5ec8ed9143a303c23283f717ae19ac33186290be23dd434c4a1d97b23b645148a2117b619c45188a1c94532f6476c8a291463) (ReplayFast.packedGroup 6 0x82c367809f017a271c1d38a4b0cbe2abc0cc8c0c938f0ac457b8b5f145e12c450349a39dc2268a205c9c70816274a690c40702f9347e3738c929a2f0e4c1b383d09a072b5c6db4d01954a2acc1468a5c99ff0c5c1ea4cdba006234a66bc3931ccd22ce60088b298cb12c42f8464d880a1932619c16d07c930ae31a84730c3a36ba15fc055057d2dc67f8816b163611b2419c8330a0d2d9634a85250c251f4e34487d295a719745b28ed2915714643598bde88db107c20b846c832b28c4585819511560e22511cf010d650566099815890f303ec43c8db682b7056c5d749ff89fa0d82125c32f049510f626c80350cc210f42834019803204ee09d871c93f30e8c6854387844a15045ec838693e719dc288435d98560d724e0c3ab0e3a28c42a68b3712a520561d583048667288c5854019902a00647c389c11866205419985090033270440a8019072627fc4fc8db686671acc4f98db6803300642e786770676319200cc81515a614ec2ce816b1fe219b41c7819d09ba2dc4199801899870ea44fb4cb186560dca619c6770b9e0cec2fe885f0cee173c61985fc98cb217c2fe430986123192652c66d19492b4e2ce816b0cda335a31ec3950c792a163368b2093832a14339881502d60fec6588a2113822b4c33c4cb1902a1384336839302d60fec33986790fca1e147338cff15a71fac35b87e50efa330a40ac8150d592a1633989fd8baa19ea4d2cee11349205633b85cf0bfa2b4c54288150cda27f433685491dfd20565428ad30b9e19dc2fe8c330a922052542c6770b9e17f40b58ad31e2e30b43368cb119b60cdc5424cb195a632c267fc9c114a6270a08ac11505d933f63398c1a95a7142433b836709762b4c6db415b81e6056a67bc3a907aa3bf47c886a099e3199433d8f2b0ce610344cb4ce38aca30dc4018336902b19b44458814996305ac78b8c2d0b3a19b46278cb1102933866638bfe99bb158407d47cb8f96211a348c69105d9336e7f680590415335e6168f1719630cdc61b4c338aca3d6242fc59d1962217a58ac5cf0cee17f240ac16b0b3a30b478b88150c5a2c5415b8c32998711cc31a8c39888e30e2658c5db1db22ffa61cc61d17fd0afe408824101ca0afa540ce61187122865f383c3070120566e78bff056e03e4540450399be0ed465885031029001e07480a301be03ac07688a11db6001a41ec5a30c523e72003c09f000d140e661850306c5001e00388c110790eee07a83bb143d333e3148dce998f3fc44a94cb59a520d8a658c1d706fa1a62655c42b156e185a628c4ab09521a725cfcc51173d1cde7778736819309f406449538c5a18ac07d495192a6255c514895098e30cac7d2419b8e9a15940cd4c659406215a16fc05705bd317e72e829e98970eb46bc4be38656312a5b5c3c3143d02c61b988e7052e111c05849fd8c5210b462f8efe93ef317431a47d38cca1f4a4fac9fd13ee28a44fa45b3906a16cc63b40c597c6031255cc28506762ae2506d02500d928266b98ce302ee2daa0cfc6790cf61f94343864b0d12283c3d68a0d033e282262fc5210d2d2f1e1d781a0915b03d407b83af115915e65e385788e631cc47074a858b463d64542842c92131a1c344890898531ae47724b4f8892147a59dc6190c2618b470743e9969a0fa40584afb967618620cdcafb033521164228ef2942f1a243428a1687db3a8c1f685ac84cf3b041338698967b102c46b4b158042007c316862b056e119430c450389b6140c7e4869a95ff069410182050d352866099803494032c5462f8b4f02ea331a240c96118e10dee240856506f62862306c537102d008e2ac860d00461a6a00cc19d0032198a358cc65140205d43584833885641f430942e185c205d457f453190662cf459144dd833a14ec26e84630a6120467f582e488bf186461486128603134c29b8cab0602117c4084cab806214dc23183009953177430a4ca18c563232509c6870d12284a507c6870d12283a64fc45b0c3112be25786969167029404f89b911653206812892a98e71084613426b84d617c24b3c96712dd312628a8bb0906720cc0bc81771891296e72784ab14b5293e2d184d9949e136401a4c6b88562adc5ff4c659952327a630c5a310613166018842698af36a45d281771a2d2d6e25384c2967b2d6c59e433d8fd20cf2628cb3d067e2dda622c4bb1d050cee735833b1b9d310e600817c9883017c2124c3f8a86124a619c16b0f1202c2614c311056d309e58e817c984b3ac46bd83d4983b01740a94c1980ba109a2c4c5891ea130562108c00977f16f46004b819c8a390c2208b8096eb2efc5ba4c1381ca03d41144bbf977e3862603c03b00720002600ce771f0a2e4a4b5c4190975259e4b3844912d5113e29a844e965317cc3414ac9861618ca530c4411ac51bd677e8a7a82f7084403f81450af21bd40bd485390a631646fb435786ae18d24ffc53b17e111b645d8a6082bf2ca433c40c582be404c20c85431a2a2b2402b89ff1fd20314073811108da3c6a5fac031034118f63368caa8ae718d42bc85730c7a393417b81eb1ec92fbe3768b6e8f4f1e9c7f043799d7e0de434c4be388322eba5cbc59b10612b7604986ed152a2b725b4c6851bc92d960a7814d1175289e3428db6940715bc501491788822e5a297c52f122d1ffe3ff8dc08ab714d42ad43b38766)) (q (ReplayFast.packedGroup 6 0x2174205855f0ac2138c05c84b9168634745ec813489c725944a98698896f217411283930ff61dec26384b70679102e42e87fb0ef612dc42b430f844a151c0618abf040a217445f8529105228ac1878c2884970054510867f0fca1eb4012824d190616bc33b8523081632fc735883d0495102e29185b5197e3e34205448d806626b222fc7ed0f4a1fac35b87e50efa29642b941d583aa30f2201c25f00490e9e4a98fde802b2be400a42538cde286a0edc53f10463bfc32d8657074d005600a852303b608361d4820a83b7100c12983fb03b60e4429c845d179620dc7838657017618641558490802b100c00a85430cde148c445840306b2076e4858db6802b0834201852308be25e436f801507f6076c424897a88bf0834291801508062b8c1298db704a20fec343893d03b70e2c1d48bed0e3e200c78c883713de15a4088865b175a03ea00ac40304a6138c1fd86730cf219ec3f6868912161e944d4845d1e3220dc0ed80150cba007c22f420d8ad6100c291882300df0e2c29f86930cb60ea440e8969175a200c34c8205041a184435c82271852123403783d48ad7100c29180231216323a271cdbd13190e9e1588a931496348c1d344518062068a201c025049a2b8a1bcca0f1b6d0afe15f8d5e86e3168c45e4345851615ea18fc5131db1094e33285850c8a190c626424f8d120e2447a424b93a6102c36f423f848e0de20cac5a7049506262d48c9e82ff0e440c44127829a0d12077c0df166d02f65fa8b04804b009405e80ef024e05fc192871d061619dc0ca839310c618a4501802b013e357a0bfc71d0c52288c28c8bde824f009438e80bd061628c40778393024e05fc443821b0d4208fa0bfc3250e3a0c2c4318b031405049e01280bd0e3a19dc18583ab01de0e4c1938e952022043c182812702fe0e1c5108510811302241b1417f87560e4c1968a811969049e28c8024817b00941d580ef1462218c38e839300161f5410d880719be02f4625862910f102f600c80ef072600941d587d510c61c74005821b100e337c51886770bee001c4a980fb062a02f417386ed1182093a05ec3ab145622aa003c01b000d0096077817f017a094c0938325063e18a43178024863f006405e8371024f094c0bf80ef072619dc5f981270c5e0d9c0c44127803203bc1c9817f0cee2fcc05e825307520ebc2fb8e37024e1b3c4a98a11063e0dfe33b8366824f0eb4093863309621d32129c0ef02fe02f4129837f0d9e0ebc34b8403191a00961d483af07261fa404f8024880716e47a187f886ff006405e825306e30f0c33b85f71a050c7e725831e84a702f4077817f07262fcc3678c8d0fd1049e29d86cf1e0e124205ec17f003203bc33b8d1706320c9419180bd0d321874093869b1f0e15ec33989f51406227c44e88a309c6226a093c3930a762c7c34d862f0ad6049c2ab40bd82fe19dc0778d17064a02f434c862905263d2c4a9417f81de094c0bf837107522f7a1b8c3930cee345c74a836b86ce0c12129c0ef033605fe00c80ef04a6187433b86290c5a0dac1b8836702fd0dc64a68bc086d719dc31683931a2e0c9c1108b7a84a7094c727860684a73f8c00c86770d320eb434b836704a6006433b85f702fe2b5c18fc94d0cf5094e2d1842d1f3a3da4716417f8dce17dc0bf8f3d1c9505fe2fb8d1e824f34c46e3410b9462218c1c88fc71602229c1d982a90ff233dc17640ef827603bc093810b02fd093e6db86870d122554791895082ff0e4449f893312e619cc1d4836a8217164c1bf8665021621942918451131a264448a88691e92322c57188d70cf61a2c30e86230c420c7c129824f080619243a7817f06e21a62228c10b0b2621946f2410b8b2603bc1bf83910cee00643d3810b13ca35ec323883d08a11e9e3238c8508a1191e33286790fca191c4d28f23121619ea323c6650fca28a44d14593803203bc1c883a90416049c1bf85230b261e9c4cb899106d6191c55888030d3226542a5861d11510dae33c8c1b0fd61fb418c86b70f4a0f5431a820f06d51e9e3398b4b1a422714401854b0f41181e291868519e10ff650a8db686ff006433289990cfa1f943f58ee10d6e330c4d5419f87523172093c0ef0032049c1fe8c4f033e256428486651bca1f744ce89470f4e25220cfcc4f07222e8c0cf8ab51299067e33b819f06fe15647ac85f687fb252c627867317f6255a093c127189e0ff443285230a1219ec3398991167a264a1fec6771c9e313c077801902162b621bfc67b033e292451e41278032049a085c3af072218a431582930bee38dc3f487f91182042c176420b8fc21a6a093c665133219f43f28ee1189e26aa077c0ef024e1c7430e837f0cca082c4528934841719943e9820a86ff03bc09388630e3a0e2c4538b0b06fe19bc4bb8607127228a449d412781de049c571897304a20ff2093c67712e224cc3398c1b0632049a4b8c607075225c433e87eb0d6e27da4bbc977145225e24b9c935182224ca303c25115c50ff6332897112e60ff433e43758f82181a105c67b15c61a24128897281df0064332820b0e3a1874077837512ae22963448f488fa7190c7a44375803218744bf89ab063a1f4a077c8630e3a0eac1c588a7065a2c2c1bf866f02aa229453f84fd01de0d8a105c01912fe25044cc831d19f906666f289f0824f0d9c1ba40bd824e) (ReplayFast.packedGroup 6 0x2dbc03281111812025c08d8d7501fa1af4190877303ca34f2244c109056713ec704410984d604746f982f70c3a045c5b780650222302404b811b1aea03f425181eb10a21dcc7cf8fbb0e0e0acc4178489021231f41d0c1b30425042608d8d7503d604446048097022e2dbc25180fd023a37cc17b826b1c0201944288fbb0c3a3e7c159882f0912042406f8aa900b613fc67284f704da3bbc090803507de38141d082c11e81122608b811b09fe0f8a159cb6f0e0a0f8c27f82b31c050c8635f86cb0d7a09ac700811d1be60bdc08b8b6f00ca04446048039012e046c6ba80fd0642207c3b98dff03ce339409b848908e238142948dd9035206ac37d849d86fa37ba244c0af015a0b140d58e331bdd0c8607e811d022e0444604811b1aea0c8435f86cb01be2aa4250849d1c0638141f788d1207211bc412842b18fa14043cc85d7084704cc38743218d8a1cec6f982f711c20c846dd426180be00e466485bd0846098416080af0ac611bc63e84f10495042604b8b6f00ca1dcc39a8df311c204246dd426b823635d4135844383d6079c704842f89fa3392135c42f1c06128408e8df305ee187408b8b6f00ca04446048039012e046c6ba80fd01c621447fa8fbb0d9609ac5f0808107c60bac63e816d173509ae08b8b6f0222302408d8d75023a37cc06f8cc911c216f402f8423006209ac2fc4423884a108c237882518f910be08e8df305ee045c5b78111181200e404b811b1aea03f406f8aa907ce13ec27f84f71c1233941f184a303d62f8413688e102423bbc2fa42eb9aea2dbc1f181790df231f214eca7f0d25094618e825105390aa6616864882872e143368693194e050c221878310fa1abc154825b1a360bac2cd85bf091611fc24484d90a22331421744d9896622d426c87fd1e061fe4249c3af1e95122643e8cc50bd622d47a2888e85d7050c2218ca71fb219b434985030f06294468d82c70c3e0bac2df849309122c7455b8eac8a0714bc4d944938cbe295c24942eb994e050c221866d0d261e0c154825b1a3616ec24582eb09270b1c7ec829f1e060c641918a1f07861a0c5ce883a85d721f445a42a99a3619b42e78fb30b8a0e44349848b05d6357c1548bda89031cfc1ad44398a961ad21d1c4790976143c2104317820a3f4a125c5bd0841046601185590a7e1964347852d179a1a6c101831704961ae405d88891ac20464174439b8202084a1b8c3df08e20a2464880ac85ff19c45b98f3285c30b842498480856b03c435942b394d610e473985cd1c0106fe11080fa81e30e2c0df8bf107163d9c0df8fc700f617dc12f80f1154a1a4a078c1bf1f8e097c03d8f670bee222c1c588a7056a0cb47b386cf056634347e38b0b07460ce456f8ab301e20bfc1b887551f7e206c4348d01141a2b121b8c3a315be0da419c839a838f097c55281c3928a3acc4c041bf8d1a3f1c0df8fd1066506fe1b888a71f8e0ad47b38b0b03860e2c0df81c70d1a0cb4367850286e30e2c1d18b0b1f8e03c4346832d1a1a068c355801d00620dc40dc40f1a02203c24a3c02512cd24d61c9892d8cda3b22469c1e9100619ac45e88bf89f628ea45ec3a90716229434c880311522b24072831107aa0ba4455d0871dad22a64528a1e8c470d9431148a5804e082a1dcc3b9030a2a5a330c66118020d2c283489f84b6096401a489d980e020a044c65f011110ce11e8432913704345834315862a3a842f185dd0692290a43cc06b013a12647d0486985e60a2c40d410982120c861648320808708b4021828b1f8521960f081dd0262396242ac0931e1e038c00e81709093017c02c8d5e85771acc15d483d972a14545a0430f87520c3c1054837872224ac1764823820624b240ac1331b451fde23d86928fc3007462c47d38dda045404947cd81ca2b0a3d4c6e71c6e1a623d3cc6916ae05d4669475b80ca01ac5c7475784aa215238fc7f71ce90ab6701849f1c11065615681948dbf29845a346d79a0e335434c46cf9cc2341c1c0464787220f1c32346af9a3600d412d86ae883b007c12d841d018205ac3ab46518e7e30cc01a464b84b6107c09545978b2e349a324c5a104b2170a323cb8b14c5191629c8ac68c870cc44e843bb8776188e1c988148c0f13443034621883204aa303c66f16b22e1a2fac05f006916e67a486350c96190c3e645a78b3a3dca2c9ce9318a9161633489b2847308e403e45738cd600bc03e875a8ad7168c36b8ca8882b105420e873e89c717ec76d8c9283ab075417644b98ca2289208fc0bb023d12de1c88814892700044b082c9191111763d488f0842f13e410b43d7830a277a1ddc71d075628c41dd8a1f15922f5c1eb445b8662353203dc32d07460e2c03d445581e6134a229c8d308d508ee17482ed047627e2213ce5d1021104e501886287a717d458e43a7803600b42138d508313150c0c4841308b60b64249424b8a7e353c22a80fa83b7151c1c78b110495012e510804b043608841c98ecb074e26d2025cbeb00960e4c1e98ecb03b5102e2538a7a81b7036c60540c3802a2884061426986ce0f62061c0c313e5076e1d483af03b602e41d3896483b7151c1c981db04d10e1e246870e861f271c4ea424b88ba326a0edcabf026204d441b8742818700541258547044a12dc0618abf081615fc102830f08a6076c1c344b7802a12e42ae84b68973)))) (q (q (q (ReplayFast.packedGroup 6 0x3812093c125015e20bc5ad8e06824b049400687e1155204cc2db8e0a824b04d4006ce07001a12ea084c2c90f95003623784e1001222342788b6f1c0200fc006840b1c0620bc5de87610d8e03d638280831812041c1e68df2801b38044468b6f015e00346ba401387c212646fc8704801b00345ad882e801b041401f800901061af435f8f7d0ebe2ef42078e03002613fc0b28ce4801300346ba80af1c0e162c00489bd045100260068d751c0e162c0048c09010a2dbc01c80ff015e06ac26184bb01f2125c25384a5095611bc2a38e031c0a02b41f086c90eba113470586010e460aec65382d2817f3ed46ba40099c0e00346ba8109024e02fc0048ee916dd0026703812708fa3814237800d1aea04240de8d3d039231f409281d103562aa40ba8ce501ea13f46ea8ae11c1237fc6f9849b0a2a0bd40838008824f049c25d8e06824f00346ba811d8b16381a084ce07001a35d405781090b1608a2084c6ed16de019470387291c0200346ba81e303f207fc0fe81fb1a7a38246ff8ce5013205d463e83cd048a37cc237847d020e0bd470283df093640cc14440fd8a12055207ac1f109fa3822055cefb070d02360978b9a810b02bc049400d9c0e003473f8b6e80231bb4604400d841e01d41f184ff011a01d410783211c1205e463e83e3025e0414701800d1a7a0214008815509c213c416d8e01105e00fc1ee815101e6015460481af06e20d34702846f0546381a008c207035603d40748e0903d604bc0828b9b00ea20bc7008dff1a7a0ab4701812f00ca2aa427c80ab181201540088bd11cba319a042c00d00ea083c19082ad1c0602340bc8c7d07c604bc08280af155213e466680fd1812027c02a87951176318c5cd850b1c0220bc01f8a6b0eda1b1c042838709c503f669e82ad1c0638240f58105035e00e4097809900ca02bc5cd81171c0229ac1b88f9f01fa3812006c075041e0c84156808d1c1207ac0bc8c7d07c604bc0828065015e02841008d0f09d200346048097021206ac1088a7d1c66144c6f786db05fa38340488e06801b028446581c1001a0ec40e782408213380c0978039021238145cd81171c02378c23886ba8213025c100812f00ca02bc5cd81171c0229ac7cf80fd9f420bbc093408d80ea083c1908e0903d605e463e83e3025e041403280af011a302404b810906aa0cb45cd8e01022e13fc70182ad023a03f469e81a90322080465c8127924e381a07ece0903d604140d780fc823b0bbc7d08f9f14d5045e0978b9b00ea13fc4174109811a302403a820f064238240f5817918fa0f8c097810505d6403c68784ff01ea34f470182ad035e09ac07ec0fd015737fc01c809700ca02bc53587651f3e1b2c7d080ab05ea0b041938df2811b197c03a820f064238240f5817918fa0f8c097810500ca02bc5548055011a081c1008d3d09fe0424063872702a6305c278882f02f904261568e03013237fc07a8055013e06ac0088247006a0f6c08484351f3e3e8417a8df305aa200c15b41099c0e20bc2438e8a8023380c04c8def104e076483486dd002600447cf9001054210d41608e0719d220ba046c055013e197c19083e3025e0bac1aa832d065e120427f8dff119605440ab83db1c060ab469e84f1024e026441784351f3e41a47d08def0606023470640fd97363802068c1b3195e2c4a057ce0701fa2aa408e81110236045c6f98c091aea2dbc04b803900ca079405782430106211c6dd844319920344701882f04c216f40ae86cb0bfe37bc1d182f11c0a12647fa40d18212383408e8df3022e2dbc0888c0903ca02bc4238cc9023635d422182431b76039c0728aa909f605042ed82571c12380427f842b0c6617f41ed83f319ca3814300850b08e2126c40a844d18fa2a8c3bb40af83ca04247068117023635d40888c09023a37cc07e80e701ca037c55486bd0d7e3eec3ae86cb01a2110c1248c7d058a3824057824b1c02382c2ed8257085618cc1ed8e050c0211c424d844c849713c476a83e7028201742f08a9109ee108a057cb6f00ca00e404b882f055a13c402e881f1046382c6ff8def015e36ec426905508de06ac0d78f171c6634f2057c24b0b7a11bc17182c1015d0b165b780390afe13ec417805d1c1612ec237884d015e36ec16082c50b7a0b8c6f742178d2a37fa068c11b1aea110c10b831b1c0a0344159431b823a046c6ba8117021238340f28443042e0fbc12b8ccb11d9034608d8d75088603f408e8df30222302408b8b6f03ca092463e86c30e1a1af403280e301a20bd41788dff1bde084c0d581af1a7a04c471842498d861c341d042179c061b0c38686bd1efa07940848e0d022e2dbc032811b1aea0444604811d1be603f410b8499055a381427e8ce5200e3ee469e81211fe61fba10bc6bd0ec63eec4118def086a29ac6f183db1c02381423c89c883cb045c5b780650222302401c8097023635d408e8df301c6037c55483e302f20bac63e812f09fe13f427c8e03055a38240f5831b03ca1af47dd8763103e208c53584351bfe37bc70083db042e092402e80348637045c5b7811b1aea0f8c0bc8c7d09fe04bc135cb9b105d07960328117023a03f406f808511c21c3c1ed831b1ed5042608b8b6f0222302401c811b01fa09ac0848e09091220bc0f28083064313f41f141e58912380c25081091c1204746f982f7022e) (ReplayFast.packedGroup 6 0x2b427e81df1baa1b247048d0f1bfe1d4419c81f6808b000c6ba81831c0d004e2c58012808303fc6048013890e12ea004c00d18fa005c0228e051c06000c6ba80091552004c6f18c090eda1b1c660810715da37ca00bce07000635d42c580031aea00440fd80af0451004600b8011001a31f46728123008a381470183e1093201ac0018d75013a019c37587750d961f1422685130c02011c70485151a7a01d40d581bd18120104056810301661a946f982c104560a645f38dee80eb000c6ba81f90346007477140479c0601147028ce50022019c37587750f8a144c37887590d963dbc0018d75015e07fc02388071bde01d434a8dff010a34f40d188c9003a00c41c58274810b0bec0f6881880eb06ac04280751a7902160d580031aea003463e80a1037a1e746048df30082040c0564075800635d40ff80af100e37bc0068c7d02462b3c10b40479c06011470283e10932339400880750876019c3758775089a16543e286f10eb2005c0068c7d024601ac04e80af154e2aac70687230c4e172c7c98dbb008e1a9411880850a2e34f2042c06b008a381404e800d18fa048c1f080470d4a08ac0018d7509321dd422686010f8a144c05780831bfe07cc1ce836919f63462041c37d1a15019e0228e051c06339400883e10932005c0068c7d024601ac0018d75013a00240578aa9161a2a6c8038fb103c6382469e8dff1f2636ec0238067089a1ddc354822b045e37bc353837d0e5a0f1c1e08569034a421c1764067815e02840a58045155218040334075801a31f409180451c0a0f8424c8009015e2aa43b287690eea3be42268a9b200e3ec43008e091a7a37fc050814b00cf1c8c119837d18bd005e0068c7d16de00ec0088ce5024601147028e0307c2126403580031aea02740048e0702ce383405f8e0903ea2a6c00b86eb0de608ac3ba876d089a10ec30087230c4e356408380ff1be6302416a8be68073160c66c40119c0e11bc00181831ae9000e70380031c0203440228e05001a31f40088c0908e2209436686cb1f12020c01c8e028023000c0088e03010a1bb441740118022011470280d1093607ac04e84ff0072339477c806700ea4122042c01101a207ac0228e05010a060443c40838022011470280d1093607ac04e806b010a3fd203ac10517dd0046069800d18fa000c7008049008a3814004801119ca01d45b784ff1c0620bc09340758022339403a812d1be501d605782f505e20bdc6ff8def1c1a028c0484011801a31f4589807516de03f400840759df21b0c7c4870b01a6003463e80031c02012406881eb001202bc03a8083105e129c10c400381a207ac0068c7d001203640018ce516263e2438580f501a6084a07ac0d1000633940068c7d02460114702849b03d602740048d5904da04146f9808b16dd000e06c80451c0a034424d81eb013a00245548f3f16de019407a8d3d0402000c2898a7d0352040418b857111be12ea080c0a1015e0bbc07d84ab1c1a0c0c17e849d1bfd000e27f8e031e7e03d469e820f000601147028f3f16de041403280d901a2126c0f5809d00120c5c7fa85710eea1f1423784ba800704dc10080a1001a02bc17780fb0956383417b830305fa37cc6ff8def06fa38cc1c9800312b903d65b78105001a31f406c80451c0a03440f580090a2a063c82b875281b3003463e81ab03661ca460440d19c0e382405fc0af09521892042c101020a2fbc6044045810a01141594085823a30240428d75001a31f40d98e07022e38040248009017e11bc73f8b6f105e03d2022c0851aea07ac08e8c09001a31f470384a50202002405784ff0072339437580d10d9615c402284bc810b02bc0428c091c0e129423e858b0981021604280a7012e003463e8009015e2dbc07f8125036234f406c84ad07de13ec27f88b91c123394177812303ea35642518e0d04ae382a06ccb6f022e38040068c7d0012380c417889d0d7a1d8c7be8a6b01b20ab4586842e824b2dbc07f800d18fa045c7008049001202bc70384a50b16049441780f508de1302092ce07001a31f408b8e0100921c5c27d846f1c12049405641279f9e020a092c6cd1f1200e60068c7d001213fc01c411d9f9a381a08bc0af0326381a07ec1e7001a31f40d9800916263e24385839a817f129405784be808b003463e846f08fa209460440399bd23392006c00d01fa00e460481d3001a381c5548a8e8073011470080391a7a04c45cd4039817e35d454a8b6f007203fc0228e01001a06ac2b88009073e1c2436580ad08de100205fc11d0019011602280ff020202fc5b74045801a02bc08b8ce50d8201141fd81ab0ae200240578b6f1c0e162c6ba83410e161c247dd86cb0e0a02b4417846f1c21045e00681ab0ae2002405784fd1c121eec5b78e070b1635d40f582150e163eec08b870481eb1c1407f8a54807f12d407d400d9c0e049c0068d75024a380405786c116de00fc5ad8e0301ea1af43b18a6b0e2a0ab207ac00901e9049e05786c1024d0036097800d02a904be70380af111a2dbc08281331a7a04bc09a86bd0eba3b7425d84c3035a38242538e051c0611bc6a04135824a38044468b6f007e00240938082825f0494700888d16de00fc0d58009025d04ce0928e01111a2dbc01f81ab00120704097cc09025e02b43668fbb024e1c12097c0af08de11c45fb87cd124e)) (q (ReplayFast.packedGroup 6 0x3244be893f063a148c34286370f9e1eb475c8f83139e27844d385f309762bbc645406d802200544f3897d127e0c74291888313520a6c12889e1004617cc59487f504ce312c3178e2920220f3c1e1806d1b0a1a6c5bf84fd02ee33d2008c0c912fa24fc29189e3023226a413c87c10021046649f89e3002a279c064852312fa01ec4cb8c770f5e1f4462a40c9927e148c00a89e712fa187430f89e30fea1a644f08251075226a2042c07f14a22dda00ac97d024a278c06489e1002a148c52f8b9d05862c9a00ac0850192278408c801481931ab4042891b024a278c338866512fa19e43f287e70e5e03241ac89c5003202a41268bfd05a103267af89d8810b032404289e0819304bc2ce866d024a278c338867b0d0e1a244ec89a903b6032400c412f824a278c33889fc819304944f186710cf21f9c33288830cf63d7c34489d9135214ec26e819d071e032478a827d1431021609280850185049609789e1018619dc09789e112fa24fc09280af0a4609444d44125824a2782097c6ad015b18a43df80ac824f278c4d486890db102164f1871d0c3a1644338893f0af602141458b26824b279c08cc125022f26a43448f670db2278a06ecc7713c502fe2ce8021083e23645a6816b1c1e2cec07c8464817b19bc7d68079a00601e2057c3a90d32200c31485650279021e03f8b2280ef1a0464c407194ba005e573844115c9003e4338071002e089c0074017810e35840388ee70ab214d400b80e30ef602bc7ac8077089d02be04385351dce205a00bc071002e045a043c5590d36021c43383ad072601c42ac83af043a005c4b2877b10c628846b085590a6a21cc4308ab5160901c62ac807116123582038c0f70ab23b9c29a82250a4e15da00bc5591dce219c29a839117e202bc03880bd01ba14ac00b80f7094a118425881a11ac21a74017801d0b920f1c685871305cd005e29a85591dce02bc03880bd0a56219c06e8391017e1a6c00b8bcd0922139430883251ac2044417440718ab2219c3fd80af032e01c41d683911dce218c592821d0ff22eec465822506ce14d4335850f03a90376773853502323bfa05fc5350ab23b9c05780bd0a560e4423380310342387c071855b098e0cf205ec4df178e1a6a057c5351c8e196477f4071945631443fc406f93d627a42c88c7b02f9008e05e8901004600dc2858906806f00dc05e89010cda008c2a1888b1b7a23d2011c023015e008c77589070cfe1f9c037803705f217543ee4023806e19b477589030046241c79987e700e214e44458d3311e901c64818023120e3ccc3f38eeb00df3d7c47e402380460c644818037126a239433688fb1dd6204c03788e9063a23c477f8645072223f403888f515fe061405f84b7060a39d447987a9075e16241378d448047240c47d8eeb00de008c474803700e223d434480dd0b26191447840dd806e24d4472802300e223d447e818515fe1a24481866d102623a42c988f11dfe14fc05f84b711e61ea41378d491a7609546a240bf91d2240c1b288f30f5209bc4874071806e19b40f4888b117a14e447888fd11d21a1c2c9406f806e24d4472861d0c3e1a5c34c871d0a46152c1cb83a911e6169c47a851b11f9008e48189071e661fac3f386b7006e241c4818671126a2e74291859d004623fc3d0863b0a961874431861501ba02fa011c0371026008c03789090fb900de01b80bd120100de47c8037120e23dc09383ab00e2239428685990a1623fc47e88fb081a101437441278d32187434d854b15b22aec47f403791f200dc284812711f502fe47480bf11e5049e32688f6806f23e447f880f006e06ac22f867e817b049c05e8906824f049c0618f670e3a240c30e88e90ce22c9c1a282fe824f19dc09340bd91ee143447f88530179049e3568906824b03c406140bd8a1623ea038c12511d211bc47980711202199c20380bd12061ea42fc8a0514f102f646b852303562ad431484110d2e12ec7f188f50a96232447e890b09720ee2038c46f017a01c2092c8f3120e0d9c339824f0cf502f6650859d0cda23cc55e8903017a187434b86991b9e184c5b283a91cba38d463f8436817b09bc31a85b90fa218fc1a740718baa23dc286850b11fe11dc47d40378032204c0388db70d0e1a242ea88fd006e23d2038c8f911ca00641268665163223c405480bd1e9201c43ef861d052e1dfc6e78b830247180c29140bd897629c203bc0bd00ed04761b3834707a9045e4b28ad8820b016c60141039a221702080cf411fee1b8207fc45d120103f60e18dde81eb089c10f8c4b061a03ea06ccb2f0832404c56940d3828a264a068c6ed10c902c63c88749016102b63368629189602b47ac40cb9e96155a05fc367016500de2ce803704b2096c7fc8463006902ce1378002815f143447b8eeb11fe02bc48087f50c52175436940af90a623ea056cccf07ee06d2048c607182d004e8128012810b19c40af85d080eb028c052861880d70d9425b40679f821f4a023c0531f8205aa022ca691cda28ec02f908a808307f47ae403b8a7e009200bc55915b62f32009c3270fd2032a008c7cf18a900362b686968013388c75685cd1d4d000e00480031aea02bc70384a7203100267038e7f1c0e005c0d580031aea00440fd800d18fa02bc5548b6f00760024417858b02ce3344706804100263024022846f090a) (ReplayFast.packedGroup 6 0x3dea098c0f3065e0cc41c880750c9e00d426984cf175e3b4c431832d07222044198832f0c9e00d432f84fb07f2190438e407581e6197c03a80f30cbe0cbc198813102ca0cb401a8189010e057c28581690b7e17f4058862906a505a6197826282bf03cc197833102bd05961c884cf0a8a3b4c0ef878905b218620afc46d04c504c60798331065e0cb432f84cf0cde028401a8131040a05bc656843d07ce2ebc76980dc826303cc1978331014200d419681a10a8a345413140f38a1603cc41885a90b3a16ac6308391099e19bc0af8029003a05b438982830bf63c3c3288363078a04c20afc8310b3a059477d815f064a050a0afc59d0b560e440af41658a1603cc2848c6110620e44267866f0c9e2f440c6859d0b5617ec0ae815f93da183c38e415d825a12ec5da8cb31d060f3c01181791b6903ce418859d0b5631841c884cf0cde057407984ef09961bbc055828306b503ce1c884cf0cde2fcc5e8814f01e50576630866f099e20c4277816d0b3a16ac1c8815d06c61bdc141415d877a0f92079cbf301e61c3c51a815082af19b420a830682a7159451c8d9c82972004174410d9462218c33683910ff20ba41ea810d1155050e6508857001a18b450141418436002a094c1d11ce900fe0ff803e81ff3f6c07f8211025104fe14f82e8827b05546d18ecd0ecd04de2c1823681a723cc0698914826b14fc371413397da212a098c531004504be6778d7f02ee2dda093cd731afe0a2c6c741259306030c4c2411992760514488408789a2021a01cc11b0071045e1ca864e81df061c46440e18792228206ec8c9027d02c642f8798810f00c4180407d81c603ba013c12d0faa024a00ac71303450046008888300fa148c00a874b004e278c2d180e100d6104406e4027804e278404389e70162030a043c9b7004e171c0088087132e24fc2fc826f07221ea4011807f00ce2dda043c0270b8e02162fc8df4804f0044441802713ce01ac01389e700fa148c2e38ab9127e265c1378003004626dc3408084804f00543f58f32802b021c4f380b1132e19cc00a808713ce03844f180b1018627844cb86730f6e01f429180111242009c30e893f04de3ccc63a87e30ca61cf41a183970415038603e852313ce02c44cb80110cfa1f943a38bcf018627842ce80dd93522ba40b440b193ce01f429180111f8e045a043c07d0a4600441c880871f2a273c2d8891b0c8a276456387b7110601ac4cb80dd13c2167455e80c9083a24fc4f18ab913522bfc4db867504de06145748d4701621e1c44a85bd1a7e3514768847b167e184c220861d0ba50376008807d0a460e440438f95139e2b1c3d880dd081226da06ec0110722220c2da8fa3049a278c314842d001a120c4ad40c987522292043c9c5010e278425d89b700fa148c008859d0d6e1dfc1c88635185618741fd840512422ffc534816b139e26a42158f231f0e276448d818515fe3f0436f4087938a01f429189b70d6e1dfc3d88859080e163c615407d8022220c03e80c9010e278403e801107221c7430e867f05961faa043c07d010e141451389e6810f004403e8883010e032603589e6810f278c03e8a5f1662049a03ec07d13ce2da44cb407d80fa27842858087127e01144f180c900fa27842858011010e0aa44e289cf132e16cc137828508922764652802302aa038464340c980fa27842858011010e0aa44e289cf0cda265c2f989e3050a26dc25d893f0b6609bc20284491c26276478b85b719c5021e28589cf0cd201f44f089970d0a004432289d9127e132404385f30192278c3dc85950c3e19d45f187c10fb626a46028329052e25a2043c50b139e004432289d9099201f44f0893f0cd2265c342808714d216fc4f1858f01b9021e008807d13c2142c4e7864513b2132449f8669132e1a1430089b7010e278c2ca80dd8c3e19d45f188d31351021e653866d0722166c0ac802300a6050c04340c980fa27844cb85f301ba24fa03ec0c313ce16bc4db807d138a12ec203850b084232da03ec66b002219144ec8a1b136e31e44e7406d82ea349a00acbfb13510046064899700da278c008807d0b3a197400a89e70cd624fc6fe8fdb04be09bc2fc8dc4819301b4008807d0b56197c00a89e70dae0eac596407d927e26dc008801513ce04640648fdb0b9e1a04008811901923f6c2e7806d002a279c3358125067601f4197886307560d72092c003002204640648fdb00da05ac00a89e713c6220c137828d132e15cc5b8802300a62e6c4e78b170c46038208cc06d13c6004400a89e704be3d046358239023232040478125000609bc4cb8bbf1be9049608c808f190201b4008825f1e8231ac4f1801513ce0d944cb802304de02142de8b74823325f418e806d13c600544f3811906ca265c0118fc104de01fc5b6411980da004412f8f4118d625f418e89e3002a279c08c8377132d04666fa85bd1f822e02064c06d12fa0c74008801513ce04946eb81190bf2032419d4125824a32046ee412580da278c00a89e706ca265c38c8023025a09bc03f8b5c823325f418e806d13c600544f38db904de265c064c3651b9901b600a89e7019226dc0088abd127e25f418e825f1fb618a434c802300da0efc56540c980223d6427d85e880db24fc03f893f12fa27847ed82950e421eb45f4880d138a269c4e7401180da0e2c008801513ce))) (q (q (ReplayFast.packedGroup 6 0x3763f280dd0f82088c30e809b013a182c329885b0e8e1a641cb83a91a2621ba06ec52310b602fc06187e50e5e025c04d82cd059e0c74126884f012b02b458a40378fca00dc3e088ef012a2414437409581e2148a01bc7e5110a1cbc04b809b108200dc06e885a806f1f9406f8523017e1e3c04a8099013a218c4e0854b002200dc28e86e510fe329441540df8f821c9411140dd863a0b32060c6670d1502fe05f850d112102fe05f889110fe03045d08023028a20ac1c980dd07ea21da06ec09d0132293420288748183142c43d40bf802222443358cd71056026404b809b004608440db87010e8a2ac443783730656146443540bd874a304c74240b58a723bfa055c8450f4d013651080438cde001405580b500f2142c1c88ca1134e3c8c028814301c60c94232842d008602fc1b385fb07b2162474140438cde001405580b500f232841c88f23134e1194216843f00a2050c192850b0a12010c25d82e9169a01340be833507a5010e06080ab072219bc0288143134e3c8c0218ca1016a142c0028465006a10b421f80dd099e19bc34a8f0b027202f206ec42d064a2ffc0be833504c60bb408a811107a50306055839100a2142c002836a80a3006c02840b58156288410640ab8a16021e1c889a71442021c2b288030ef1021e5108391134e1424043801b0052037c0748151045220b2043c005099e0e444d38a210a1219bc1b38389060a317c32384bb07b20c940068bdd0bfa3a0a03ac3671d0501be0028a3680bb09d4228838480b30f5c4d740559ffe0bb2021c033008501460158ff1007d010e2d582af02c9001633784cf000a0154030804300a2123439b4051808601842858055000a0e44267805900ba142402f805b00a2015c0c684bb0bfe05f47418b1d09fe0d8c1e1823a80bb133c3378061054a010a02cc4cf00aa19bc692804300c201642a18c41099e0014030804300aa19bc41885d900b2150c29e80ab1f8201d202cc66f0086133c777806116a6098a021c50b00aa0014267866f010e142402e806f0086072c5d784530722019c02c84bb02ba3aac46089468087017402a84cf0cde010c02cc5e30e39010e02e806f0b8e01841c88055010e1424267866f0b4a010c2a1818d0c9e016422d827080b30e4432783bd14ee09c2021c42500b212ec0ae8e231bd6398c0218c3080bb018428585fb00ba021c0e584d30722133c2a1805500c2001433788310b5a397484f82e5090e132c741405d8a12018425d817d010e018402a80050722133c337883107da3b4c05a83f100b902d602a8831010e01840028391099e19bc7698b1d022a008402e40ab87e23cec2f285ac810f0e4433784ef0d2501d625d8c2680df018428585fe80c30e4403084ed17e10186030850b0255018602a88310b7601842cf84cf184200141c8807500de2ebc043889f01d62dac5f940878372037432140758b7619bc2a28ad309962fca037c4ef0dc5018602a88310b3e16842678c210a160e4433783e502da018429e854300de192c328406f8036037c07690730c9e1cac25e85bb116501863378055099e308441885a10b3e142c3258f070ca101762d68737003e109a02ac50b144201bc030865f11b2017402a8331065a00141c884cf02b60544279807506460c94416841280eb047473a406f8a1601bc02e8075099e018476983310cde02ac1c8854515ba06ac284805502be0d2c5c489dd0bfe2c746da8deb176a2ecc693406f89f6218a02ec06106620cbc196800500ba01ba03ac075065e098c02b87f10a12015419c82c102be0d2c2ff84bb0b2d01d619680050a120cbc1c882bf00ea17fc0ae4075865e0cb40028391047e27b202ec5431aa201740e5803502a20fbc65d406f80c20154198832f065a197c00284cf0a86354402e81cb006a05441fc8a2d08b2021a030c39109da19bc349405580aa142432f88d90036221c030405d8722133c060818d00b6357a02ac50900aa12dc285805d15060cbc1988055006a0e444d3820f065a00141a483cf1dc612340128a170bfe2304402896c80c30cbc19680050722133c3378f8713da304c475405d80aa0e444d38331065a197c0028f8708da170c44d805d079e304c0a5405d896e01561c880e90a123e1c8148bf2807f098c3274005807e03cc19880050cde19540a8403f800a017402d80550a1200fc2a18c3f092a115c41b403f8a1603cc196800500ba016c32f88c5029e00fc012804f004226fc0308ed902d10186309861d085a01bc4e5403f8a6e0dec40b400581e60cc4197832d0cbe133c03a8021031a3e1c01f80610ace2ebc5ac800509f6427c16d8e3313921a7a030c03f01e6197c2678075031a3b6430984b30042095c50e843e807f03cc03a865f11b2133c0c68509007e017c028817d097630040a38b1c807f03cc32f80750042133c0c6813102ca0aac2858f87003614241c8802500c202d40268059137e0b540b4861319ce30041a583470a0e00fc1ea41699c5a0a8c330416595f61852030c07507220bb40b284ed025a01820b2c4cf00ea0634079850b0cbe236428483910cde0bb4265815f897617fc741413181e60cb47c385371016367203acf8700e9021e198832d01aa32b43a1407581e60cbc198839100ea193c01a832d010e04c432f87890c26134c5b8850b02bd045637681151db5057e0128a131506) (ReplayFast.packedGroup 6 0x18b40308f4b1655018e012825313e5009606e8063004a2f7a054cb850a7e2d9c2ae8ad90782163204ac43319f1018e04a871d0c5a001c056867700c6247c72d886307563fc42ce866d0bfa16fc0818c53166a055a04ac007015a018c49a866d01ba19dc04a838b0752200c34c80ef103a17f451f4095800e0254054869b00c6001c2ce80ad167619dc2ce866d0bfa16fc23c847f077a3a0a054c007015219b467640a9800e167405480ad167619dc26d89250bfa16fa054c0070b3a19b43ec866280c70374012800700321cc47a08b4d17bd012e00380190cee368c04b820f031e0b7c0eb403f99b62d32012c007071219b408e837e800f124c06e8007004a030c523400b83ba22dc0f040078016009400383930cee00fc2a386931ade0d9c025403f8806002e01f80630016083c34d854b012f1314008400b80c6001c08b800b00fb31bc3fc406387520094057403f800e0e4c06e885d044a00fc03e80630ff6157c3fc8e8706da0f52031c007007e01f4112885d01ba15fc0318147164a215a03ec85d01ee0ebc0858140807f19dc00380250806013c01f8e4e809f0ebc8088140807f08941c9807d10ba1ae43fd869506d50096003839301ba28c41d588630e3a009442e8225145632542a6807d0ff2025c2014025800e0e4c054803f0152001c43180b904361c741108807009e28c433b879d0c6220a42fb8025098212347c99015017713ec61340b98152001c38e83ab14620e4c486807d019502a6027867f0fda1e94431854b000e1c741d58a310726037420182b50a8e00446e38b55001601f404bc54707264044009860501723f9c06a404f9442001a00ac3d11d2a0c12003c0dd002a001c1c8804f0752082c3818bda809f0374027871d012d013e00a8e91009e02a401280bb01c3411c2468ab71882309a05dc4ab20c502a6027800707223a4405483cf15aa3ad412a8e828153001c027839117e602a438a84ab0236215a054c007009e19dc05488630b02057a054ce910cee01d2027c0dd000e0e4403e8015009e18cc5188096809f124c003862b009e00940548efb0ff102a6003839101ba0f541d58096809f18ac0038493009e0e4403e80dd134e02a43fc80fb07aa047c69180bb075618440a2848f16723f5465e40a9872200fa027c0070722013c03ec30b19fd013e25580dd000e013c03e809781860de2027c007002a0e4406e892b17e60f540548397018627ec0ca400781ba005400380c313f6199433c87e71ebe276a003ce910cfe218c3f687a51e02001c02780971cfe097c2a5802309fa28247ed80ff0ae902a643183ab012e0f52027cf010cee100c02784550a21013e2018f010cee02a47878053009e09ca054ce911462005421f86771d06100c0038f010e3a218c1d58af1184e13d4288831508361cfc65a4089871203c419680e0800f3c0438e8863075628c400a8e910056028c00d809f014a099401284fd09ea001c12a848f0ed6022430c8ac8802b00547808197002a312c06e819d0c5204941c583a910061bfc2b080a8824b0374061819d0c5229140cb8015024a068c0d08198834737944ce41a18cca1f7c3de868b0e9e0a6c2ae8bc2824b19dc6f28124833b393c00a4197802a0c34625807d032e393a03ec3910756153403e80fb007f00ac00d803e83370c3462583a910062de403e8cdc832f030c06e8629148a065c6f288a2832f0e4400a830d0cee03d4134810b8ff20c940cb40af818603741bc401581ba005406180af07520de2057c0150186037434c8629148d005606e80151ece2f7a00acf6710c602bc1d980150215065e2b08856832b26644ed891d13560cac0c28dab0cf1063e1c9844a81bb15945588195031e218c0618f5913f603720cac863031e030c55883fc82a71d347328153115e1ffc61b41938cda336c2588467116227243148c37195610cc6ce41919e162ffa0c7c18f0cee003c288418f831e006449a89a70aaa0e2c306418f8a6e19b44458191175e28840c74191832213c46178193126a14640cd419396b214dc3718c0283232d6429b86e30b7a28846018bae831f10643bc418d8b8a346c1ca8ca71f0e212469a4189933e09bc4a240c794c63afc00f80c700a9023e0c4859b065a2c0433681831311022e047808b0b89062612c8194830f3f0402985c28307096c46e801883030e2c401888107522ac435987030ade02a60d18b3301510566336815882df3c5c6168336806f00dc13d416d806e1a920b4c0372091059601b8f4c82c329044c5829b1415057e002851082bb39c448b8e78822f3bec08b415b8c9205ac68541518716314c1c0414b8d0230020a3c0e501ce1c4200ac015161505160b0802482630c94501409b8752026c105411d992a0ad4199411599b61192079c6ed072204b47e082ec81d324dc53d8b1c81c72ddc5d585cd1771037e1df83af064a01443f48953095e185a06ec67b0d1226aa05fcbff0a421a4a05bc61f12dd018e1d4869d00c63a1a054c1a50346007402e409d82d60fec11a8c391e91026e1d48393061e0ac434d8a2f016e0e1410289528133272c49180a91301025e60985de806f02fc33f87e5017e00dc06180dd01be2214371809701921d1c04c809b10d632c443740978f1e1df404e809701d2235429c80e281d3026404e88e7009a2332071c475118d037e3428b7d017d)) (q (ReplayFast.packedGroup 6 0x640be8383002a14144dd401980760e0c0be8a6914761fd455e8b2900a61f0c00c403b802a26ea00cc38302fa142c49b866b008a29a445f859b126a307434d8503008500561c1850b070605f42e3803b072600641b283ab007e005200cc17d126a171c1c1817d0f52006449b8023131e09bc05980470d0229446bf817916ed011e2e387a904de02cc0238681152a0a9c097403b870605f449b85c7007600fc3d4898f04de000c340850302aa321a023c26f01661a04643404387861a045f2403f80d60eac0758ff1143d00ee2c28937129e25d42c987dd0c3a1d0434c871d072e0ea44c786d1134100e61c68bad115100d600d8e86804b26042918ba70b2a2b3414b896919e5006e6278009003601340c0401b8a22006600c88030b02002401c81490a160e24340880300f6060427d88d318e500660a48025003600e400c85810cd6002401a829309fa008c01d8a1f1baa13ac06b403b907e039407c8cd1136900d6518871d201a0eea012c0250036160400c8009041e0f141e783cb06ca1a0434c8a1f0f5213f430e8311182600d42008dfb007623040c6802305c215e4497403b8cd616ec28583eb05d2314c3314035803616040048019078a287c609869906220d9427e87a918de1a041e583cf007213ec3358b1d01d2008c4608a9d09ea0454675866b0dfa26c45c380570d61009600d84fb007205f40a4803b02962c7200dc0230d360f1400d83c7078219ac012871f0d25009634d83c5107e1a5c431814902ce00942008f1702e2035a012c6970032218c149869b078a052400d88570966303c41f8167078219ac60088990b0e009484389b91361006e34b8d7d003200240738632803320fc625801b0d2e1a6c31783c1078e0f1401f86831652044c08d80188037312c00d80350cd613d446d40359bea00ae2ee871c8037006c1b283ab13fd006e2c0883f006a1a646378237003618c40158681022613ec720803b184d00ae41f801b0c62044c3418b290033176c00c817c803719ac015801b0052142c42583370d062ca406785db0292310a01fc0fb17e6259201ac3c5165205f42c084bb029213ec00cc50b182900260048c4b0b463d647b38629003219ac01a84fb0be100d6216852511b5006600486290d320f141d48a8d1eb2312c2ef80f50a96083c0038011135e1a245688f2c8013002400c8035007e010c1d586e7000e27ac0c480028087011c00383d1008601444af4047800e0e44021c25f01f900fe00c80090bed00d600c80090bee0f1434c862b00320d9c43181370c5a18ac00c836710c607fc35083cb079e002401f825f1df61234389904700aa00d402f80ba807f18b4315801906ce218c0ff86a100120f2c1e7800705da070c6f54019801220fc00c807b07522de41db8803071207a43d4869912be254c3da85810d02026c08984fd04be230401184fb01d210c4016ccb300da2ed200cc009010a0064316883f0c5600241498e3712be254c3da8227022600b41e286810d36038446084fb01d200ee2858420805b0024410401980121a641e28820801319b4004871d17fe1a6434b8c0f07520f0405f811480133fc4004895f107e00642ce862b0c5a331c3508221005a00ec4c383a90d02173c0818ff702a100ee00c8009107e3fc44af862d0c561a846638221005a19b401d86931baa0f2c34d859d0cda2f1427a84fd1d423a7457e8361007d00ee2ce866d0a1615240128519186e064c0b785c2805b19b41c886e301920ba42a7850b004b054c2a44009803212ec2ce800713d617f42e785bf0472230c004862b004a00b410d8221198d00b60218510804b167408185cf0cda28fc61b810080333fc401640078cee001c01286e3003204d429e803b0afa087c1138047198e16747ac8bd317fd00ee00380250dc6006401d8259026a0e4406e805d02763094058804b00c501760258025000e1b8c00c853d026a037433b85fd00ba0eac0308a5b00e901861f5866d0b3a30bc41c83e902de064202ecad90031012e01280070dc6006401d825b0c7a0e4406e83a916f2026c0cd8e85115a0c9413b805c808f009400380190c7a04d41c88227189e393c56c83c7018d00b61138142803300640308007004a0e4433b86ed005a011c2fe8d1b011604fa023c02d000e009400c86ed00c20e44625859b03063b6c192818b05d900b6003804700330094030802d00320c94025827701be018e06e8bde809700b400c8025075e0e4432787f90632323430e8ca2803300b40308007004a1b8c1c8804b00320b94176848b02b5012e33b804b004a0e441348007004a09641c88bf3005a0ebc1d680610dc60f140318129044205fc78180db19c20a7a031c061005a0094003825907220ebc1d680631a160ba477e86a080c703740308aff005a083c012800707222fcc1d783ad00961b8c336859d1dfa162404b86a11e06152c02680791eb21a5c2a4889f038a123c26d8095106500b60258007004a1b8c33b802d06ce4182016c025064a0c8c34c869b18de001c030804b07223d2c5018807014200b404f80a510e2212c32781631256095c2de848f116501860258677146d012e0128391000e0eac025832d175a023c454404b800e0094031801904b202bc14f88630a960eac37180dd00c23d2c2a4810d014200a402540af80c61c741d58a31000e009437180dd1fe2) (q (ReplayFast.packedGroup 6 0x8400284cf008e02f42ce801916e230bc0328b530bfa026c2b58ba9063e3192023c509003e001402340bd807e107c05e805b025502f6002801f057a142401f841f0042008c2678c2309e612ec04d80c5017a166c5cb85c301762c644dc834b030e1ac205ec5fd0191022601d80d8808f229c0788089017a0ae201fc50b000a142401f80470a1202940118a8310c6152c02c8e7d0f3e3ce400840eb8d2e18bc42b4091812202ba074c5af000f02bc1b480bf000e03841868b66815302bc1b48007017e02a2064c523097638fc7558449019100fe2ff84bb007e097c6f540e7843606fa01cc0391cf5038604a8c5b0196031c01f8cbf01461eac3cd85531e0202d2060c4490a45025604a80091746233a035c50900d6143406040df976e31245a440dd983e39241648ddc81b734140b98d9680733a0428a8d54801300e405c868900121f7c35b80590c3502c60638c770145020e43180b51eb2031c01c80b90d360e5c06f400980de02ec01c80b9014a02fc0c280db009614f405880dd0a46270404180c7179202fc4e080b5007202e4004839102160f541cb8c3b0e921d0406fc6d10145020e186842d01062ea206ec391007202e405f8449186a1e4c3cb87bd0e9e20d4063830d01ea042c1ea8397075630ec05a40db80de013406d804a80df00e405c8689014a1fcc3c683910096269c01980b1030a37c42a588630d3602d41cb806e80ff021c02c8012802b01fc00a40db8a26152206ac51308d10316289846a8187144c3a140138a5a004a056c5330025028629d8012813714dc009408789ae004a027c095009d02065b0813280df1a2484b403980360204009806f0162132404d85d5007203041cc4039802e006e0cf80bb0136148c00d80cb0072325c3e3878108e6021c06140398176026c29184491562004a00dc039018e02fc00d8803189604c474340398146026c291861f0b2a00e41ab80b48073171c1da832d0071026e05f809a800f02e43448011000e233c3694007800e0b0405c80c5015a167405040c58d122a0c6458091863a028a003c2c101721a2429180c50c3a187c063871d0d3202d41cb832b1a261d143f98a83119e24d42cd8091000d031616080c50a4602e43448f490c6a18fc1ba87ce81a31f3c62a80a2819f026453740598aca004a003c00700b1032e00389e8804b001c01240c9800e058204cc007013102de00380b6818f001c4f540c5800e3422061c0071fb90306003883a817f001c44940bb800e272a05cc007135d02d6003899e8163001c4eb40af800e2602052c0071245028e0038944814317f459740478726151c023409f829e3b4a04bc4050029016649189af130233cc2ea85230026099c02c8c710a3e1d3c22480c10d16272c4f488cf1516069c06240958a82012a047c5d9008902367318deb059230c2045c11911d102160b68764801f003c009400b80162e1a041c00b19b5020600580b480fb002c09e407b80161fda03cc00b199901c60058a4e80db002c1de406b80162c82032c00b15f9018e00588de80c3002c7a9405f8016397a02ec00b0e35015e00584ca80ab002c44540518016236a025c00b1dfd011e0058692808b002c3314043802a16fc741815d0b3e166c536403d809a041201dc00b1eb609742fe823d0f2900ce29c8012802f002c7664013927a004c00a8017080a00ca00bc0170a162732019c023002a01fc01984450ede1dc43d187d70d4500ce01980108027270c00b85b1002500de60080148067143400b402b8812005200ccff116361674267854317aa225a009c013002f001c4ef40138a1a0044011850b002a24644e6817b127900060ac8000801700ac003801300161a34336868f0cd619bc7e086ed01a20bb441d8017003100ae0a48012802f19bc0aa40138cd619b400985ff15e1004e00a80430056002c346866d0d1e19ac337803b008a01942ff8ac5154a2a7c1488107007a004c00b8ae505ae0b7401983a7006e090c0408177053a2b547fe8a86806f171c253800b158a1af435f8f710d963f144268ab314e60c4c2f381111f9a2bd407d8aeb05ee078c4714033894e2a7c0058ac509f610fc21584ff15e600cc5758a8712c6341c24d8177006e2aca009c00b158a0a44336866f0842121c009846f021229ca022cfd714b9010e005868f07aa00ee335866f0b161442015c03b002a3f5c0388fd7001619b434784a714ba2b14032810704be1234160843f09f613fc5798a8703ea00ac2f38ab3051e010c24d8aeb1f9a0ba402a8551038a020c34d404385e60592015c1f500162b1408380650d1a195c3478af50bd60bdc251802b02d20a7477c8175161900ee02f800b0cda1a3c337825f091a1334214848700a900ae02d901680271a343478a5d153e05e40bb829d011a2a1a005c013001600ec32b8fd709fe17b2005c0130016196c7f7835e8027002c01d802b00162b541e78351153e2a1c011868d0d1e05dc0b98a5d1aba0a72005cd6f0076002c19183250611002e336866b04be001c0e18aa107860f3c336825f0cd6070c54c90111ade00ec346868f15b21a6454e80130c52043c0c08a6500162bfc49181af151100fe00381c2807719b433585f715aa0f0c7a58007007e2b541e1803b00f900fe336866b038d00ee32b80a3014a03ac076861915822bac319812315e900660e18a74802b) (ReplayFast.packedGroup 6 0x384fd10c60004001800709fe13e40058941000a250c2f98008800b00342918003000e343c002893b09fa13e430f859500d2299c3e784470f0a02b45878a530032022a006c0030016250400384f90b3a011409c820902e1002e0038005000624ec27e802b0016250c30480728017001c687800b0a4613f47ac400b800a000c49d802b000e13f427c8023168a21b426487b300261e2c05084e71221000e000800709fa13fc27c80230a1a001400a80031bea21546878bab176a2edc5a484bb137a127c23781710df200bc014801d006204e4591804500161f845d283dd001a171c038843b0eca1dd46a08bb1094a38ea006c001000e000c6fa850d0046005442a8bb5137a05c425d86f9164613e409c804500161c4c014805f0eae2fe2005c0011bea2154002859b00be3b2c5bb82c704de034a001c0010a1a008c003801509fe13e4002868100161d6c5c98b8f097626f400681710df204e458b804500062ca402f8ecb058e02cc069400380020484340800510421f843898061011e2e345b18b9900060f7480e8049045a0212006c3ff000d002e00286ed152a04b47e081491cfe03cc64c80dd001a406a004ca431841001e00080090046002c00a80110292005c6fa8683176a003c1e280f9094e12ac00385ef01c62e7c4cd40178002086c28686811726003c25384a9094a141c5c8808709b620f406180630975004600080090726008c286800d0022005c0008023001200340088393121a002c2868df50a62006c612801f0eae230200fc0010a1a001403e84ba80370014623400d87261bb454a8027025a2b740298e7f1e1e2ab40eb82030142007401a80c280170004004839300161bb40968fc102922b7473f83d90d221a04046892880170004004839300461434005800d0022006c00bc68107b2320400b84ba8037001443983930046006462b8c19125a35da00cc00512760e4c0158097128224b449c4011800209fc5198681176a05dc693400d8002002c4218009072614340088221037607240e6801900361a0400f807f001a1a544da84b10071007e0008681041e0f4418c86d48037000400481ab1bea1a0c6938c311ad224cc1e283cf1d32398c19f81ef1c4639ac71f40198442210c00c400b90860024011800b16a2035c110801982ce0032005c00100461a04298800b01f200b4007c0010a1a29ea005c00100461a0429883c50012210c63780e6801300042868023001e0d940048c13078a3bf40a48081003200041e58681002a2ed408d82370bbe002c45c807b01be00ca00cc0010046143400780090d0200140aa808b0dea32ca004c001004600240078681000a0554298800106ca1a04286801100461bb40968fc11cfe3c3c049801f01ca0a0400c8211011a244a00cc00502aa049c0458c68801f000400281550d06003c5a88e7f0002036c03b400f800200140aa850d02921bd406b4009800200140aa80230a1a0e4400780190dea035c0968008803303cc5a8400f8002143400781490dea0004340800502aa008c00c808b1965006600a8bb4801f0e4400281550046003c03380aa801f000434080231cfe14c2005c001000a01b402b8ac711320f2c007869b09fa002a007c00502aa003c01180151645003e000800511320f2c0aa808b1222008c008821118d9002e0aa808b20360c745008022801301041e84007850e20240284001800a0024000800b0152001a004c0010096233c2a3806e8003003c00288cf000200643448439000a233c00c86890fe61d143ee87410fbe1edc00480bf10c6020c34d80b50a460e5c19580b106de03ac14b8c9c801f001446780190d121f7c35b800f0d2e18740488638801f001400c86890002233c21c40018042000400880190a46003c057829b0176006c0528185169d006e29180190536003c1b48541044a013c051831d004a1f2439982cd014e006a012c00f0a4602ec224801905360da413c8ebd018e1874186869904ce035471583c31c4d00060008021812a0042000c01100022ad4070400180d62a1404c80050b3a033400040198032002e00580b880372afc5ec80c28033006c05c400b815e001446788030f7e016430e8e7d01a10016002804d0032142c00580cb01d202e2002c0050a1212ea00cc54300a90016002850b001617fa002c50b000a01d2005c50b000a0d9c00c800b0a12308c62240198a1600141b3800b0032008c26784f30b6e107c2848c23097600147878c9901ae2e4c03c8179027224c200cc50b0016142461184bb000a00642de8fc100460d9c06b84ff006d00662858021003204aa010c50b0016308c05d401980420fec285800b013615142848c230976013434380cf013a0062010c50b0256002c2a28c23009a1ce200cc0c10469002e28580050016106400c836700862234741401980320084393850b099e30842fe40218016142c00c805b099e01340a680888017142c28484bb099e00840a6804d0032016c005803b1d05008601e80198a161884284850b099e12ec0058ad109e205ac00c8c21018e0134012401989e2197c2e1400b8a160d9c002c50b007e133c0118019000a00840298509082e25ac005859b00ba02fc26a400b8a461a1406385fd176a2bbc00a80b71e91001601f8005099e002c5b84021800a133c00c800b025600fa00cc03f099e107c04f803f083e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32805 : (runProg 6 (evenMask 217) (s32805,get4 s32805 0) p32805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h46 h52 h54 h56 h64 h76 h84 h90 h96 h100 h107 h108 h118 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32805 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R Z5524 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1717,(R Z6941 u40 40),Z1717,Z1717⟩,⟨Z2719,(R Z7589 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z162,(R (R Z4284 u26 26) u90 90),Z162,Z162⟩,⟨(R Z964 u84 84),(R Z6195 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,Z7101,Z1957,Z1957⟩,⟨(R u108 Z3117 108),(R (R Z7760 u28 28) u40 40),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z6719,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2226 107),(R Z7250 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3451⟩,⟨⟨Z605,(R (R Z5206 u26 26) u90 90),Z605,Z605⟩,⟨(R Z1495 u125 125),(R Z6829 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2487 108),Z7427,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4020 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z798 96),(R Z5661 u100 100),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1759 u100 100),(R (R Z6999 u28 28) u52 52),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u56 Z2828 56),Z7622,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4344,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z6362 u28 28),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z7149,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,(R Z7809 u40 40),Z3317,Z3317⟩⟩,⟨⟨Z387,(R (R Z4948 u26 26) u90 90),Z387,Z387⟩,⟨(R Z1203 u32 32),Z6745,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2323,Z7280,Z2323,Z2323⟩,Z3509⟩,⟨⟨Z646,(R (R (R Z5328 u26 26) u90 90) u100 100),Z646,Z646⟩,⟨(R Z1579 u63 63),Z6857,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2542 121),Z7461,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),Z5748,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z7046,Z1822,Z1822⟩,⟨(R u57 Z2936 57),(R Z7688 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z292,(R Z4494 u100 100),Z292,Z292⟩,⟨Z1076,(R Z6486 u52 52),Z1076,Z1076⟩,⟨(R Z2080 u120 120),(R Z7183 u40 40),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3353⟩,⟨⟨Z436,(R (R (R Z5082 u26 26) u84 84) u90 90),Z436,Z436⟩,⟨Z1359,(R Z6769 u28 28),Z1359,Z1359⟩,⟨(R u126 Z2390 126),Z7325,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3575⟩,⟨⟨Z683,(R (R Z5363 u26 26) u90 90),Z683,Z683⟩,⟨(R u96 Z1635 96),Z6887,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2608 u118 118),Z7495,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3803⟩⟩,⟨⟨⟨Z87,Z4200,Z87,Z87⟩,⟨(R Z913 u84 84),Z6030,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1911,(R Z7072 u28 28),Z1911,Z1911⟩,⟨(R u121 Z2963 121),Z7722,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4716,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1116,Z6606,Z1116,Z1116⟩,⟨Z2136,(R Z7210 u40 40),Z2136,Z2136⟩,Z3412⟩,⟨⟨Z499,(R (R Z5134 u84 84) u100 100),Z499,Z499⟩,⟨(R Z1392 u123 123),Z6795,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u127 Z2437 127),Z7377,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3641⟩,⟨⟨Z704,(R (R Z5397 u26 26) u90 90),Z704,Z704⟩,⟨(R u1 Z1672 1),Z6905,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z7533,Z2651,Z2651⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3978 u76 76) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z749 71),Z5534,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R Z6961 u28 28),Z1726,Z1726⟩,⟨(R Z2743 u54 54),(R Z7594 u28 28),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z166,(R (R Z4294 u26 26) u90 90),Z166,Z166⟩,⟨Z969,Z6238,Z969,Z969⟩,⟨Z1965,Z7107,Z1965,Z1965⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7770,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4818 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),Z6725,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z7255 u28 28) u52 52),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3470⟩,⟨⟨Z615,(R Z5252 u100 100),Z615,Z615⟩,⟨(R Z1499 u125 125),(R Z6837 u52 52),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2495,Z7437,Z2495,Z2495⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4056,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z806 u76 76),(R Z5667 u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1763,Z7016,Z1763,Z1763⟩,⟨(R u127 Z2862 127),(R Z7641 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z267,Z4364,Z267,Z267⟩,⟨Z1051,(R Z6410 u28 28),Z1051,Z1051⟩,⟨(R u71 Z2012 71),(R Z7158 u40 40),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3321,(R Z7834 u40 40),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1235,Z6750,Z1235,Z1235⟩,⟨Z2336,Z7295,Z2336,Z2336⟩,Z3521⟩,⟨⟨Z651,(R (R Z5333 u26 26) u90 90),Z651,Z651⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z6864 u40 40),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R u121 Z2550 121),(R Z7466 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4136 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R Z5947 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z7051 u52 52),Z1879,Z1879⟩,⟨(R u57 Z2941 57),(R (R Z7692 u28 28) u40 40),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z296,Z4560,Z296,Z296⟩,⟨Z1088,(R Z6542 u28 28),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z7192 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372⟩,⟨⟨Z462,(R Z5092 u84 84),Z462,Z462⟩,⟨Z1369,(R Z6777 u52 52),Z1369,Z1369⟩,⟨Z2396,Z7331,Z2396,Z2396⟩,Z3593⟩,⟨⟨Z689,(R (R Z5369 u26 26) u90 90),Z689,Z689⟩,⟨(R u96 Z1643 96),(R Z6891 u28 28),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2629,Z7506,Z2629,Z2629⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4253 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z918,Z6077,Z918,Z918⟩,⟨Z1921,(R Z7077 u40 40),Z1921,Z1921⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7739 u28 28) u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u118 118),(R Z6665 u52 52),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z2164 108),Z7220,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3422⟩,⟨⟨(R Z519 u43 43),(R Z5151 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1447,(R Z6801 u40 40),Z1447,Z1447⟩,⟨(R u127 Z2441 127),(R (R Z7390 u40 40) u52 52),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3647⟩,⟨⟨(R u7 Z713 7),(R (R Z5406 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z6911,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u123 123),(R Z7552 u40 40),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z771,Z5562,Z771,Z771⟩,⟨Z1735,Z6976,Z1735,Z1735⟩,⟨Z2761,Z7606,Z2761,Z2761⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4307 u26 26) u90 90),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z982,Z6269,Z982,Z982⟩,⟨(R Z1974 u118 118),(R Z7123 u40 40),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3209 126),(R Z7777 u40 40),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),Z6733,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7266,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3491⟩,⟨⟨Z623,(R (R Z5316 u26 26) u90 90),Z623,Z623⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6842 u28 28),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u57 Z2509 57),(R Z7445 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z819 1),(R Z5682 u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1771,(R (R Z7029 u40 40) u52 52),Z1771,Z1771⟩,⟨(R u127 Z2869 127),Z7654,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z271,Z4416,Z271,Z271⟩,⟨Z1058,Z6427,Z1058,Z1058⟩,⟨(R u71 Z2019 71),(R Z7164 u40 40),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3325⟩,⟨⟨(R u65 Z418 65),(R Z5069 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z6754 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2346 u125 125),Z7308,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3531⟩,⟨⟨Z657,(R (R (R Z5352 u26 26) u90 90) u100 100),Z657,Z657⟩,⟨Z1590,(R Z6872 u52 52),Z1590,Z1590⟩,⟨(R (R Z2581 u52 52) u54 54),Z7476,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4168 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z877,(R Z5990 u28 28),Z877,Z877⟩,⟨Z1897,Z7061,Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z7706,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4624,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z6549 u28 28) u40 40),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),Z7196,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3378⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5104 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1375,(R Z6783 u28 28),Z1375,Z1375⟩,⟨(R (R Z2426 u43 43) u63 63),Z7347,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3606⟩,⟨⟨Z693,(R (R Z5376 u26 26) u90 90),Z693,Z693⟩,⟨(R (R u96 Z1654 96) u128 128),Z6895,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2635 u52 52),Z7515,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4260 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z930,(R Z6083 u40 40),Z930,Z930⟩,⟨Z1931,Z7083,Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R (R Z7746 u28 28) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R (R Z6682 u40 40) u52 52),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2177 108),Z7227,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3428⟩,⟨⟨(R Z540 u76 76),(R (R Z5193 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1470 u30 30),Z6811,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,(R Z7406 u40 40),Z2454,Z2454⟩,Z3658⟩,⟨⟨(R u7 Z720 7),Z5425,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z6918,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2665 u123 123),Z7572,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3996 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z783 u32 32),(R Z5655 u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1755,(R Z6990 u52 52),Z1755,Z1755⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7613 u40 40),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4324 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1030,Z6294,Z1030,Z1030⟩,⟨(R u7 Z1990 7),(R (R Z7132 u28 28) u40 40),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R Z7789 u40 40) u52 52),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4944 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z6739,Z1182,Z1182⟩,⟨(R Z2316 u46 46),Z7272,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3501⟩,⟨⟨Z631,(R (R Z5321 u26 26) u90 90),Z631,Z631⟩,⟨(R Z1574 u32 32),(R Z6847 u28 28),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2524 57),(R Z7450 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4096,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R Z5694 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u43 43),Z7040,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R Z7673 u40 40),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨Z288,(R Z4488 u100 100),Z288,Z288⟩,⟨Z1072,(R Z6455 u28 28),Z1072,Z1072⟩,⟨Z2071,(R Z7178 u28 28),Z2071,Z2071⟩,Z3337⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z6759 u40 40),Z1341,Z1341⟩,⟨(R u126 Z2382 126),Z7314,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3547⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5357 u26 26) u90 90) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1595 127),(R Z6883 u52 52),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2590,Z7490,Z2590,Z2590⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4184 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z897,Z6007,Z897,Z897⟩,⟨Z1902,Z7068,Z1902,Z1902⟩,⟨(R u121 Z2952 121),(R Z7713 u40 40),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4666,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,Z6577,Z1108,Z1108⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7202,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3385⟩,⟨⟨(R Z491 u90 90),(R Z5111 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1384,Z6790,Z1384,Z1384⟩,⟨(R u127 Z2430 127),Z7364,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3611⟩,⟨⟨Z700,(R (R Z5390 u26 26) u90 90),Z700,Z700⟩,⟨(R (R u96 Z1658 96) u128 128),Z6900,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2643,(R Z7524 u28 28),Z2643,Z2643⟩,Z3833⟩⟩,⟨⟨⟨Z156,(R (R Z4272 u26 26) u90 90),Z156,Z156⟩,⟨Z942,Z6142,Z942,Z942⟩,⟨Z1951,Z7092,Z1951,Z1951⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z7752 u28 28) u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z6714,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7240,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3443⟩,⟨⟨Z557,(R (R Z5198 u26 26) u90 90),Z557,Z557⟩,⟨Z1484,Z6818,Z1484,Z1484⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z7416,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,Z3666⟩,⟨⟨(R u71 Z733 71),Z5484,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,Z6926,Z1706,Z1706⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7583 u40 40),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3895 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R Z5526 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1718,Z6953,Z1718,Z1718⟩,⟨Z2735,(R Z7590 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z163,(R (R Z4288 u26 26) u90 90),Z163,Z163⟩,⟨(R Z966 u84 84),Z6202,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1959,(R Z7102 u40 40),Z1959,Z1959⟩,⟨(R (R Z3119 u123 123) u128 128),(R (R (R Z7761 u28 28) u40 40) u52 52),(R (R Z3119 u123 123) u128 128),(R (R Z3119 u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z6720,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2228 107),(R Z7251 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3454⟩,⟨⟨Z606,Z5216,Z606,Z606⟩,⟨(R Z1496 u125 125),Z6832,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2489,Z7428,Z2489,Z2489⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4022 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z799,(R Z5664 u100 100),Z799,Z799⟩,⟨(R Z1760 u100 100),Z7003,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u56 Z2829 56),(R (R Z7625 u40 40) u52 52),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4348,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z6374,Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z7152,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,(R (R Z7810 u40 40) u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4950 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1210 96),(R Z6746 u52 52),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2330,(R Z7281 u52 52),Z2330,Z2330⟩,Z3512⟩,⟨⟨Z647,(R (R Z5329 u26 26) u90 90),Z647,Z647⟩,⟨(R u96 Z1580 96),(R Z6858 u40 40),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2544 121),Z7462,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z5764,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z7047,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2938 57),(R Z7689 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z293,(R Z4500 u100 100),Z293,Z293⟩,⟨Z1077,Z6510,Z1077,Z1077⟩,⟨(R (R Z2081 u100 100) u120 120),Z7188,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3355⟩,⟨⟨Z440,(R (R (R Z5083 u26 26) u84 84) u90 90),Z440,Z440⟩,⟨(R Z1363 u28 28),Z6772,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2391 126),Z7326,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3579⟩,⟨⟨Z685,(R (R Z5365 u26 26) u90 90),Z685,Z685⟩,⟨(R u96 Z1637 96),Z6888,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2611 u118 118),(R Z7496 u40 40),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3805⟩⟩,⟨⟨⟨Z88,Z4212,Z88,Z88⟩,⟨(R (R Z914 u84 84) u90 90),Z6031,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1914,Z7074,Z1914,Z1914⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z7725 u40 40) u52 52),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4733 u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1119,(R Z6610 u40 40),Z1119,Z1119⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7213 u52 52),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3413⟩,⟨⟨Z514,(R Z5138 u84 84),Z514,Z514⟩,⟨(R Z1393 u123 123),(R Z6796 u28 28),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u107 Z2438 107),(R Z7378 u40 40),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3642⟩,⟨⟨Z705,(R (R Z5398 u26 26) u90 90),Z705,Z705⟩,⟨(R u1 Z1674 1),Z6906,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2652,Z7540,Z2652,Z2652⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3982 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z751 71),Z5540,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,Z6964,Z1729,Z1729⟩,⟨(R Z2744 u54 54),(R (R Z7595 u28 28) u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4296 u26 26) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z971,Z6245,Z971,Z971⟩,⟨Z1968,Z7112,Z1968,Z1968⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z7771 u40 40),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4821 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z6726 u40 40),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7259,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3471⟩,⟨⟨Z618,Z5266,Z618,Z618⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z6839 u28 28),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u108 Z2498 108),Z7438,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4059 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,(R Z5668 u100 100),Z811,Z811⟩,⟨(R Z1764 u100 100),(R Z7017 u40 40),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u127 Z2865 127),(R Z7646 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z268,Z4400,Z268,Z268⟩,⟨Z1053,(R Z6411 u28 28),Z1053,Z1053⟩,⟨(R u71 Z2013 71),Z7160,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3322,(R (R Z7835 u40 40) u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z402 1),(R Z5059 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),Z6751,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2342 u125 125),(R Z7297 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3522⟩,⟨⟨Z652,(R (R Z5334 u26 26) u90 90),Z652,Z652⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z6867 u52 52),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R u121 Z2551 121),Z7468,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4160 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,Z5958,Z859,Z859⟩,⟨Z1893,Z7053,Z1893,Z1893⟩,⟨(R u57 Z2942 57),(R (R Z7695 u28 28) u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z297,Z4564,Z297,Z297⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6545 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2091 57),Z7193,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3373⟩,⟨⟨(R Z465 u26 26),(R Z5096 u84 84),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1370,Z6779,Z1370,Z1370⟩,⟨Z2401,(R Z7333 u28 28),Z2401,Z2401⟩,Z3594⟩,⟨⟨Z690,(R (R Z5371 u26 26) u90 90),Z690,Z690⟩,⟨(R u96 Z1644 96),Z6892,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2630,(R Z7510 u52 52),Z2630,Z2630⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4255 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z6078,Z919,Z919⟩,⟨Z1922,Z7079,Z1922,Z1922⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7741 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4754 u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u118 118),(R Z6666 u52 52),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2166 108),Z7221,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3424⟩,⟨⟨Z531,(R Z5170 u84 84),Z531,Z531⟩,⟨Z1461,(R Z6804 u52 52),Z1461,Z1461⟩,⟨(R u127 Z2443 127),Z7398,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3649⟩,⟨⟨(R u7 Z714 7),(R (R Z5410 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z6912 u40 40),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u123 123),(R (R Z7559 u40 40) u52 52),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z779 u32 32),Z5564,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1743,(R Z6980 u52 52),Z1743,Z1743⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7607 u40 40),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4308 u26 26) u90 90),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R (R Z992 u28 28) u52 52),Z6270,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1975 u118 118),(R Z7126 u52 52),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7782 u40 40),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4921 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z6735,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,(R Z7267 u40 40),Z2295,Z2295⟩,Z3495⟩,⟨⟨Z625,(R (R Z5317 u26 26) u90 90),Z625,Z625⟩,⟨(R u126 (R u96 Z1542 96) 126),(R (R Z6843 u28 28) u40 40),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u57 Z2512 57),(R Z7446 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4084,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z5683 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1777,Z7037,Z1777,Z1777⟩,⟨(R Z2874 u120 120),Z7661,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z272,(R Z4472 u100 100),Z272,Z272⟩,⟨Z1064,(R Z6442 u52 52),Z1064,Z1064⟩,⟨(R u71 Z2022 71),(R (R Z7165 u40 40) u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3326⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z6756,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2347 u125 125),Z7309,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3534⟩,⟨⟨Z663,(R (R (R Z5353 u26 26) u90 90) u100 100),Z663,Z663⟩,⟨Z1591,Z6873,Z1591,Z1591⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7477 u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4172 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z880,Z6002,Z880,Z880⟩,⟨Z1898,Z7062,Z1898,Z1898⟩,⟨(R u57 Z2946 57),(R Z7707 u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4628,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R (R Z6551 u28 28) u40 40),Z1103,Z1103⟩,⟨(R u121 Z2117 121),(R Z7197 u40 40),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3380⟩,⟨⟨(R Z488 u76 76),(R Z5105 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1378,Z6786,Z1378,Z1378⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7356 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3608⟩,⟨⟨Z695,(R (R Z5377 u26 26) u90 90),Z695,Z695⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z6896 u40 40),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2638 u52 52),Z7516,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z932,(R Z6094 u52 52),Z932,Z932⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z7084,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R Z7747 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z6702 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,Z7232,Z2187,Z2187⟩,Z3430⟩,⟨⟨Z547,(R (R Z5194 u26 26) u90 90),Z547,Z547⟩,⟨(R Z1472 u30 30),Z6812,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z7409 u52 52),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,Z3661⟩,⟨⟨(R u7 Z722 7),Z5427,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),Z6920,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2694,(R Z7578 u28 28),Z2694,Z2694⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4006 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z787 96),(R Z5657 u100 100),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1756,(R Z6994 u28 28),Z1756,Z1756⟩,⟨(R Z2771 u125 125),(R Z7618 u40 40),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4328,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,Z6322,Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z7138,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z7798 u40 40),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4945 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1189 56),Z6741,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2318 u46 46),(R Z7273 u40 40),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3503⟩,⟨⟨Z632,(R (R Z5322 u26 26) u90 90),Z632,Z632⟩,⟨(R (R Z1575 u32 32) u63 63),Z6849,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨(R u121 Z2535 121),(R (R Z7451 u28 28) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4114,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R Z5696 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),Z7042,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),Z7675,(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨Z289,(R Z4489 u100 100),Z289,Z289⟩,⟨Z1073,Z6469,Z1073,Z1073⟩,⟨(R (R Z2077 u100 100) u120 120),Z7180,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3339⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1352,Z6761,Z1352,Z1352⟩,⟨(R u126 Z2384 126),Z7321,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3550⟩,⟨⟨Z679,(R (R (R Z5358 u26 26) u90 90) u100 100),Z679,Z679⟩,⟨(R u127 Z1598 127),Z6884,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2596,(R Z7491 u28 28),Z2596,Z2596⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4191 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,(R Z6010 u40 40),Z909,Z909⟩,⟨Z1903,Z7069,Z1903,Z1903⟩,⟨(R u121 Z2953 121),(R Z7718 u40 40),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4676,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1110,Z6578,Z1110,Z1110⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7203,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3386⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5127 u84 84) u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1389 u123 123),(R Z6791 u52 52),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2431,Z7370,Z2431,Z2431⟩,Z3613⟩,⟨⟨Z701,(R (R Z5391 u26 26) u90 90),Z701,Z701⟩,⟨Z1659,Z6902,Z1659,Z1659⟩,⟨Z2645,(R Z7525 u28 28),Z2645,Z2645⟩,Z3835⟩⟩,⟨⟨⟨Z158,(R (R Z4275 u26 26) u90 90),Z158,Z158⟩,⟨Z943,(R Z6149 u40 40),Z943,Z943⟩,⟨Z1952,Z7096,Z1952,Z1952⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7754 u28 28) u40 40),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),Z6715,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7242,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3445⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5200 u26 26) u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1485,(R Z6819 u28 28),Z1485,Z1485⟩,⟨Z2482,Z7417,Z2482,Z2482⟩,Z3670⟩,⟨⟨(R u71 Z736 71),Z5494,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z6934,Z1712,Z1712⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7586 u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3931,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R Z5527 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,(R Z6954 u40 40),Z1723,Z1723⟩,⟨(R Z2740 u54 54),(R Z7591 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z164,(R (R Z4291 u26 26) u90 90),Z164,Z164⟩,⟨(R Z967 u84 84),Z6210,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1961,Z7104,Z1961,Z1961⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7762 u28 28) u40 40),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z6721 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2233 107),(R (R Z7252 u28 28) u40 40),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3458⟩,⟨⟨Z609,Z5220,Z609,Z609⟩,⟨(R Z1497 u125 125),Z6833,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 Z2491 108),(R Z7432 u52 52),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4030 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z800 96),(R Z5665 u100 100),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z1761 u100 100),Z7010,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u56 Z2831 56),Z7636,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4352,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,(R Z6394 u52 52),Z1047,Z1047⟩,⟨(R u71 Z2007 71),(R Z7153 u40 40),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,(R Z7818 u40 40),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R Z4992 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1222 96),Z6748,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2332,Z7282,Z2332,Z2332⟩,Z3517⟩,⟨⟨Z649,(R (R Z5330 u26 26) u90 90),Z649,Z649⟩,⟨(R u96 Z1581 96),(R Z6861 u52 52),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2547 121),(R Z7463 u40 40),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4130 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),Z5824,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z7048 u40 40),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2939 57),(R Z7690 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,Z4528,Z294,Z294⟩,⟨Z1079,(R Z6526 u52 52),Z1079,Z1079⟩,⟨(R (R Z2082 u100 100) u120 120),Z7189,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3357⟩,⟨⟨Z453,(R (R (R Z5086 u26 26) u84 84) u90 90),Z453,Z453⟩,⟨(R Z1364 u28 28),Z6773,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2393 126),(R Z7327 u40 40),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3589⟩,⟨⟨Z686,(R (R Z5366 u26 26) u90 90),Z686,Z686⟩,⟨(R u96 Z1638 96),Z6889,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2612 u118 118),(R Z7499 u52 52),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4224,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u90 90),Z6046,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1919,Z7075,Z1919,Z1919⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7735 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u118 118),(R Z6622 u52 52),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7217 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3415⟩,⟨⟨(R Z515 u43 43),(R Z5142 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u96 Z1427 96),Z6797,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7383 u40 40),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3644⟩,⟨⟨(R u7 Z707 7),(R (R Z5399 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1675 1),(R Z6907 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2655,Z7546,Z2655,Z2655⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3984 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z754,Z5543,Z754,Z754⟩,⟨Z1730,Z6965,Z1730,Z1730⟩,⟨Z2757,(R Z7596 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4300 u26 26) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z973,(R Z6255 u28 28),Z973,Z973⟩,⟨(R Z1971 u118 118),Z7121,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3205 126),Z7773,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4822 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z6731,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7262,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3472⟩,⟨⟨Z620,(R (R Z5313 u26 26) u90 90),Z620,Z620⟩,⟨(R u126 Z1535 126),(R Z6840 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2504 u128 128),(R Z7439 u40 40),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4060 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z5670 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1766,Z7024,Z1766,Z1766⟩,⟨(R u127 Z2866 127),(R (R Z7647 u28 28) u40 40),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z269,Z4404,Z269,Z269⟩,⟨Z1054,Z6425,Z1054,Z1054⟩,⟨(R u71 Z2016 71),(R Z7161 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3323,(R (R Z7848 u40 40) u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5061 u84 84) u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1274 121),Z6752,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2344 u125 125),Z7300,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3524⟩,⟨⟨Z653,(R (R Z5336 u26 26) u90 90),Z653,Z653⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z6869 u40 40),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2556,(R Z7469 u40 40),Z2556,Z2556⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4162 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,Z5962,Z864,Z864⟩,⟨Z1894,Z7056,Z1894,Z1894⟩,⟨(R u57 Z2943 57),Z7698,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z298,Z4575,Z298,Z298⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6546 u28 28),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2100 57),Z7194,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3375⟩,⟨⟨Z473,(R Z5097 u84 84),Z473,Z473⟩,⟨Z1372,Z6780,Z1372,Z1372⟩,⟨Z2403,Z7336,Z2403,Z2403⟩,Z3595⟩,⟨⟨Z691,(R (R Z5374 u26 26) u90 90),Z691,Z691⟩,⟨(R u96 Z1646 96),Z6893,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2632,(R Z7512 u28 28),Z2632,Z2632⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4256 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z922,Z6079,Z922,Z922⟩,⟨Z1923,(R Z7080 u52 52),Z1923,Z1923⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7742 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u118 118),(R Z6667 u52 52),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2173 108),(R Z7222 u40 40),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3425⟩,⟨⟨(R u107 Z535 107),(R Z5176 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1464,Z6807,Z1464,Z1464⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7404,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3651⟩,⟨⟨(R u7 Z716 7),(R (R Z5413 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z6914,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u123 123),Z7567,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3990 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z780,Z5573,Z780,Z780⟩,⟨Z1744,Z6985,Z1744,Z1744⟩,⟨(R (R Z2767 u118 118) u125 125),Z7609,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z194,Z4316,Z194,Z194⟩,⟨(R (R Z996 u28 28) u52 52),Z6271,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1976 u118 118),(R Z7130 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u127 Z3257 127),Z7784,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4937 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z6737,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,Z7269,Z2310,Z2310⟩,Z3498⟩,⟨⟨Z628,(R (R Z5319 u26 26) u90 90),Z628,Z628⟩,⟨(R u126 Z1546 126),(R Z6845 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),(R Z7447 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4092,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),(R Z5687 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1787 u43 43),Z7038,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),Z7667,(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z285,(R Z4475 u100 100),Z285,Z285⟩,⟨Z1067,(R Z6443 u52 52),Z1067,Z1067⟩,⟨(R u71 Z2023 71),(R Z7170 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3331⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z6757,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2377 126),(R Z7310 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5355 u26 26) u90 90) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1592 127),(R (R Z6876 u40 40) u52 52),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z7481 u40 40) u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4176 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z885 u26 26),Z6005,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1899,(R Z7063 u40 40),Z1899,Z1899⟩,⟨(R u57 Z2948 57),Z7709,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4635,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R (R Z6562 u28 28) u52 52),Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z7199,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5107 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1379,Z6787,Z1379,Z1379⟩,⟨(R u107 Z2428 107),(R (R Z7357 u28 28) u40 40),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3609⟩,⟨⟨Z696,(R (R Z5378 u26 26) u90 90),Z696,Z696⟩,⟨(R (R u96 Z1656 96) u128 128),Z6898,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2640,(R Z7517 u40 40),Z2640,Z2640⟩,Z3830⟩⟩,⟨⟨⟨Z141,(R (R (R Z4267 u26 26) u90 90) u100 100),Z141,Z141⟩,⟨Z938,Z6114,Z938,Z938⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z7089,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3033 57),(R Z7748 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R Z6710 u52 52),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7236 u52 52),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3439⟩,⟨⟨Z548,(R (R (R Z5196 u26 26) u90 90) u100 100),Z548,Z548⟩,⟨Z1476,(R Z6813 u40 40),Z1476,Z1476⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7413 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3663⟩,⟨⟨(R u7 Z723 7),Z5460,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R Z6922 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7581,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4010 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z788,(R Z5658 u100 100),Z788,Z788⟩,⟨Z1757,(R Z6995 u28 28),Z1757,Z1757⟩,⟨Z2825,Z7620,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4332,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,Z6326,Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z7139,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7801 u52 52),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4946 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1195 56),Z6742,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2319 u46 46),Z7275,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3505⟩,⟨⟨Z635,(R (R Z5323 u26 26) u90 90),Z635,Z635⟩,⟨(R (R Z1577 u32 32) u63 63),Z6850,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u121 Z2538 121),Z7454,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4124 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z5698 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1805 107),(R Z7043 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R Z7676 u52 52),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z290,(R Z4491 u100 100),Z290,Z290⟩,⟨Z1074,Z6470,Z1074,Z1074⟩,⟨(R Z2078 u100 100),Z7181,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3351⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1355,(R Z6762 u52 52),Z1355,Z1355⟩,⟨(R u126 Z2386 126),(R Z7322 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3572⟩,⟨⟨Z680,(R (R (R Z5359 u26 26) u90 90) u100 100),Z680,Z680⟩,⟨(R u96 Z1633 96),Z6885,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2602,Z7492,Z2602,Z2602⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4192 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z6022 u52 52),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1905,Z7070,Z1905,Z1905⟩,⟨(R u121 Z2961 121),Z7720,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4696,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1113,Z6579,Z1113,Z1113⟩,⟨(R u121 Z2126 121),Z7204,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨Z493,(R (R Z5128 u84 84) u100 100),Z493,Z493⟩,⟨(R Z1390 u123 123),Z6793,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z7371,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3620⟩,⟨⟨Z702,(R (R Z5393 u26 26) u90 90),Z702,Z702⟩,⟨(R u1 Z1663 1),Z6903,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,(R (R Z7526 u28 28) u40 40),Z2646,Z2646⟩,Z3839⟩⟩,⟨⟨⟨Z160,(R (R Z4276 u26 26) u90 90),Z160,Z160⟩,⟨Z956,(R Z6151 u40 40),Z956,Z956⟩,⟨Z1954,(R Z7097 u28 28),Z1954,Z1954⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7756 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z334,(R (R (R Z4791 u26 26) u76 76) u90 90),Z334,Z334⟩,⟨(R u7 Z1145 7),Z6716,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7243 u40 40),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3446⟩,⟨⟨Z599,(R (R Z5201 u26 26) u90 90),Z599,Z599⟩,⟨Z1487,Z6823,Z1487,Z1487⟩,⟨Z2484,(R Z7418 u40 40),Z2484,Z2484⟩,Z3672⟩,⟨⟨(R u71 Z739 71),Z5495,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1713,Z6939,Z1713,Z1713⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7587,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3974 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R Z5528 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,(R Z6957 u52 52),Z1724,Z1724⟩,⟨(R Z2741 u54 54),(R (R Z7592 u28 28) u40 40),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z165,(R (R Z4292 u26 26) u90 90),Z165,Z165⟩,⟨(R Z968 u84 84),(R Z6226 u52 52),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1963,(R Z7105 u52 52),Z1963,Z1963⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7768 u28 28) u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z6724,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7254 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3469⟩,⟨⟨Z611,(R Z5248 u100 100),Z611,Z611⟩,⟨(R Z1498 u125 125),(R Z6834 u40 40),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 Z2493 108),Z7436,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4042 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z804 96),(R Z5666 u100 100),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1762 u100 100),(R Z7011 u40 40),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2838,Z7637,Z2838,Z2838⟩⟩,⟨⟨Z247,Z4356,Z247,Z247⟩,⟨Z1049,(R Z6409 u28 28),Z1049,Z1049⟩,⟨(R u71 Z2010 71),Z7155,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3320,(R (R Z7825 u40 40) u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z398 1),(R Z4996 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6749,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2334,(R (R Z7285 u40 40) u52 52),Z2334,Z2334⟩,Z3519⟩,⟨⟨Z650,(R (R Z5332 u26 26) u90 90),Z650,Z650⟩,⟨(R u96 Z1582 96),Z6863,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2548 121),Z7465,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4131 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z5833,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z7050,Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z7691 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z295,Z4539,Z295,Z295⟩,⟨Z1082,(R Z6538 u28 28),Z1082,Z1082⟩,⟨Z2083,Z7191,Z2083,Z2083⟩,Z3359⟩,⟨⟨(R Z461 u26 26),(R Z5091 u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1368,(R Z6774 u40 40),Z1368,Z1368⟩,⟨(R u126 Z2394 126),(R Z7330 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3591⟩,⟨⟨Z687,(R (R Z5368 u26 26) u90 90),Z687,Z687⟩,⟨(R u96 Z1640 96),Z6890,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2613,Z7503,Z2613,Z2613⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4228,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),Z6074,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1920,Z7076,Z1920,Z1920⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7736 u28 28) u40 40),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4751 u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1125 u118 118),(R Z6646 u52 52),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2162 u44 44) u46 46),Z7219,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3418⟩,⟨⟨(R Z518 u43 43),(R Z5146 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6800,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2440 107),Z7385,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3645⟩,⟨⟨(R u7 Z710 7),(R (R Z5401 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z6909,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z7547 u40 40),Z2658,Z2658⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z3985 u26 26) u76 76) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z758,Z5560,Z758,Z758⟩,⟨Z1734,(R Z6966 u40 40),Z1734,Z1734⟩,⟨Z2758,Z7599,Z2758,Z2758⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4306 u26 26) u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z976,Z6266,Z976,Z976⟩,⟨(R Z1973 u118 118),Z7122,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3206 126),Z7776,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4896 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z6732,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2280 108),Z7265,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3489⟩,⟨⟨Z621,(R (R (R Z5315 u26 26) u90 90) u100 100),Z621,Z621⟩,⟨(R u126 Z1536 126),(R Z6841 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2507,(R Z7442 u52 52),Z2507,Z2507⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z5681 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1768,(R Z7025 u52 52),Z1768,Z1768⟩,⟨(R u127 Z2868 127),(R (R Z7650 u28 28) u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z270,Z4408,Z270,Z270⟩,⟨Z1056,Z6426,Z1056,Z1056⟩,⟨(R u71 Z2018 71),Z7162,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3324⟩,⟨⟨(R u65 Z415 65),(R Z5066 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z6753,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2345 u125 125),Z7301,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3528⟩,⟨⟨Z654,(R (R Z5338 u26 26) u90 90),Z654,Z654⟩,⟨(R u127 (R u96 Z1589 96) 127),Z6871,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2560,(R Z7474 u40 40),Z2560,Z2560⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4167 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z868,Z5970,Z868,Z868⟩,⟨Z1895,(R Z7058 u28 28),Z1895,Z1895⟩,⟨(R u57 Z2944 57),Z7699,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4576,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6547 u28 28),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7195,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3376⟩,⟨⟨Z484,(R (R Z5103 u84 84) u100 100),Z484,Z484⟩,⟨Z1373,Z6782,Z1373,Z1373⟩,⟨(R Z2423 u43 43),Z7337,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3596⟩,⟨⟨Z692,(R (R Z5375 u26 26) u90 90),Z692,Z692⟩,⟨(R u96 Z1649 96),Z6894,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2633,Z7513,Z2633,Z2633⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4259 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,(R Z6081 u40 40),Z926,Z926⟩,⟨Z1924,Z7082,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7743 u28 28) u40 40),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4764 u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,(R (R Z6681 u40 40) u52 52),Z1129,Z1129⟩,⟨(R u108 Z2175 108),(R Z7225 u52 52),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3427⟩,⟨⟨(R u107 Z538 107),(R Z5188 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1469 u30 30),(R Z6808 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7405,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3656⟩,⟨⟨(R u7 Z719 7),(R Z5419 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z6915 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2664 u123 123),(R Z7568 u28 28),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3992 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z782 u32 32),Z5582,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1746,Z6986,Z1746,Z1746⟩,⟨(R (R Z2769 u118 118) u125 125),Z7612,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z6273 u40 40),Z1023,Z1023⟩,⟨Z1977,(R Z7131 u28 28),Z1977,Z1977⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7785 u52 52),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R Z6738 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2313,(R Z7270 u52 52),Z2313,Z2313⟩,Z3500⟩,⟨⟨Z629,(R (R Z5320 u26 26) u90 90),Z629,Z629⟩,⟨Z1553,(R (R Z6846 u28 28) u52 52),Z1553,Z1553⟩,⟨(R u57 Z2521 57),(R (R Z7448 u28 28) u40 40),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3741⟩⟩,⟨⟨⟨Z35,Z4094,Z35,Z35⟩,⟨(R u1 Z827 1),(R Z5693 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,Z7039,Z1788,Z1788⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7668 u40 40),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z287,(R Z4484 u100 100),Z287,Z287⟩,⟨Z1070,Z6445,Z1070,Z1070⟩,⟨Z2058,Z7173,Z2058,Z2058⟩,Z3335⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u90 90),Z6758,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 Z2380 126),Z7313,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3546⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5356 u26 26) u90 90) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1594 127),(R Z6881 u52 52),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2589,Z7489,Z2589,Z2589⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4182 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z887,Z6006,Z887,Z887⟩,⟨Z1900,Z7065,Z1900,Z1900⟩,⟨(R u121 Z2951 121),Z7712,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4636,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1107,(R (R Z6563 u28 28) u52 52),Z1107,Z1107⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7200 u52 52),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3384⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5109 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1381,(R Z6788 u40 40),Z1381,Z1381⟩,⟨Z2429,(R (R Z7360 u28 28) u52 52),Z2429,Z2429⟩,Z3610⟩,⟨⟨Z699,(R (R Z5380 u26 26) u90 90),Z699,Z699⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z6899 u52 52),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2642,(R Z7520 u52 52),Z2642,Z2642⟩,Z3831⟩⟩,⟨⟨⟨Z152,(R (R Z4271 u26 26) u90 90),Z152,Z152⟩,⟨Z940,Z6138,Z940,Z940⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z7090 u40 40),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z3071,(R (R Z7749 u28 28) u40 40),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z6713,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7238 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3441⟩,⟨⟨Z551,(R (R Z5197 u26 26) u90 90),Z551,Z551⟩,⟨Z1481,(R Z6816 u52 52),Z1481,Z1481⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7415,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3665⟩,⟨⟨(R u7 Z725 7),Z5469,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z6925,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7582,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4018 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z794 96),(R Z5659 u100 100),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1758,(R (R Z6996 u28 28) u40 40),Z1758,Z1758⟩,⟨(R u56 Z2826 56),(R Z7621 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4340,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1041,(R Z6342 u52 52),Z1041,Z1041⟩,⟨(R u7 Z1995 7),(R Z7147 u40 40),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7803 u40 40),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z386,(R (R Z4947 u26 26) u90 90),Z386,Z386⟩,⟨(R u56 Z1201 56),(R Z6743 u40 40),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2320 u46 46),(R Z7278 u40 40),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3506⟩,⟨⟨Z644,(R (R Z5325 u26 26) u90 90),Z644,Z644⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z6854 u52 52),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u121 Z2541 121),Z7455,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z5703 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1814 u100 100),Z7045,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2935 57),(R (R Z7680 u40 40) u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z291,(R Z4492 u100 100),Z291,Z291⟩,⟨Z1075,Z6471,Z1075,Z1075⟩,⟨(R (R Z2079 u100 100) u120 120),Z7182,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3352⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z6766,Z1358,Z1358⟩,⟨(R u126 Z2388 126),Z7324,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3574⟩,⟨⟨Z682,(R (R (R Z5361 u26 26) u90 90) u100 100),Z682,Z682⟩,⟨(R u96 Z1634 96),Z6886,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2607 u118 118),Z7494,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4196,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z6029,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1908,Z7071,Z1908,Z1908⟩,⟨(R u121 Z2962 121),(R Z7721 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4704,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,(R Z6594 u52 52),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z7209,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨Z496,(R (R Z5132 u84 84) u100 100),Z496,Z496⟩,⟨(R Z1391 u123 123),Z6794,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u127 Z2435 127),(R Z7372 u40 40),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3633⟩,⟨⟨Z703,(R (R Z5395 u26 26) u90 90),Z703,Z703⟩,⟨(R u1 Z1666 1),Z6904,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2649,(R (R Z7529 u28 28) u52 52),Z2649,Z2649⟩,Z3841⟩⟩,⟨⟨⟨Z161,(R (R Z4283 u26 26) u90 90),Z161,Z161⟩,⟨Z958,(R Z6162 u52 52),Z958,Z958⟩,⟨Z1955,Z7100,Z1955,Z1955⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z7757 u28 28) u52 52),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z6717,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7249 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3447⟩,⟨⟨Z602,(R (R Z5202 u26 26) u90 90),Z602,Z602⟩,⟨Z1490,(R Z6827 u52 52),Z1490,Z1490⟩,⟨(R u108 Z2485 108),(R Z7421 u52 52),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3675⟩,⟨⟨(R u71 Z740 71),(R Z5522 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1714,Z6940,Z1714,Z1714⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7588 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32805 ok32805)
