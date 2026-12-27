import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31091 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105560230330379) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 9150539922645040398388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101532530700077006856) (lf 1130500272620437512) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7986798679) (lf 936849887495585812) (lf 7986798679) (lf 7986798679))) (node (node (lf 1663115) (lf 136348770959466) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 9371972910223507357750) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430150867) (lf 138001058578458) (lf 14430150867) (lf 14430150867)) (node (lf 3227913) (lf 107763280150566) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 8412634117704157593628) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 117660629778496) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832738461) (lf 16443228222) (lf 14832738461) (lf 14832738461)) (lf 3375445)) (node (node (lf 990895282651824268) (lf 11543314476) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 69823350956087) (lf 119860995244116) (lf 69823350956087) (lf 69823350956087)) (node (lf 7449960523) (lf 8560145008904202862600) (lf 7449960523) (lf 7449960523)) (lf 981870490002604060))) (node (node (node (lf 1597575) (lf 13691347020) (lf 1597575) (lf 1597575)) (node (lf 15637733541) (lf 1026919678201331764) (lf 15637733541) (lf 15637733541)) (node (lf 981897982089117834) (lf 1130488178260787212) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 25233924214) (lf 7010456384819777716246) (lf 25233924214) (lf 25233924214))) (node (node (lf 6346382602072256233604) (lf 8486276978811053899804) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 105560230330426) (lf 7449468971) (lf 7449468971)) (node (lf 186922681532436) (lf 1130507971080994852) (lf 186922681532436) (lf 186922681532436)) (node (lf 3522845) (lf 107763951239216) (lf 3522845) (lf 3522845))) (node (node (lf 117110136348821) (lf 8265123215508996046876) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091763) (lf 1035933474525855808) (lf 105015777091763) (lf 105015777091763)) (node (lf 7181492323) (lf 16846225512) (lf 7181492323) (lf 7181492323)) (lf 3211615)) (node (node (lf 253981) (lf 8412724198492798189612) (lf 253981) (lf 253981)) (node (lf 9371810785588483047582) (lf 125358687682646) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61030076833871) (lf 6051207673089068548108) (lf 61030076833871) (lf 61030076833871)) (lf 1116987273641295883))) (node (node (node (lf 4630814725) (lf 1008923970718318603) (lf 4630814725) (lf 4630814725)) (node (lf 15637880969) (lf 100062672142390) (lf 15637880969) (lf 15637880969)) (node (lf 990906280989769924) (lf 1103472078591655956) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007229) (lf 1071957876451164182) (lf 2007229) (lf 2007229))) (node (node (lf 1433735) (lf 819740897981153308) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 1144031961552699450) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101255893) (lf 1130534359494672422) (lf 15101255893) (lf 15101255893)) (node (lf 3375413) (lf 1044949475108126800) (lf 3375413) (lf 3375413))) (node (node (lf 188437) (lf 1116978477548781596) (lf 188437) (lf 188437)) (node (lf 9076626847213796245654) (lf 14362001480) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 125909316706469) (lf 828743704423596040) (lf 125909316706469) (lf 125909316706469)) (lf 3424627)) (node (node (lf 11208532131) (lf 7822239241346715402292) (lf 11208532131) (lf 11208532131)) (node (lf 5570601027) (lf 136354072559706) (lf 5570601027) (lf 5570601027)) (node (lf 811091) (lf 8560054939110678544396) (lf 811091) (lf 811091)) (lf 1144013269854748683))) (node (node (node (lf 1122439) (lf 15033171979) (lf 1122439) (lf 1122439)) (node (lf 95669055742090) (lf 918834386655871030) (lf 95669055742090) (lf 95669055742090)) (node (lf 53331750395977) (lf 1130496975025029142) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018049) (lf 8560054952304818077732) (lf 17249018049) (lf 17249018049))) (node (node (lf 5436219409) (lf 1116978477548388380) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 17046683706) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 1130514568956166192) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522875) (lf 936856480941473860) (lf 3522875) (lf 3522875))) (node (node (lf 981870491076804746) (lf 8412535047308448284716) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 32439015923739) (lf 8412670172889455689804) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108016365787996386) (lf 91268592222216) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3408255)) (node (node (lf 10773348927598900822020) (lf 8412580087702768582708) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 9372063008604333998182) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859795) (lf 7010438369321756573716) (lf 1859795) (lf 1859795)) (lf 117653516009483)))) (node (node (node (node (lf 286739) (lf 1116998268757737479) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 8412679166894570913844) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979607107) (lf 1130507969201946632) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130791) (lf 104463537258516) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000833945388945089052676) (lf 16644137080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846773498580123812) (lf 12214681654) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698602707) (lf 1130514567479771162) (lf 14698602707) (lf 14698602707)) (node (lf 3293453) (lf 130853024677926) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 8043735265026314502172) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 981890278997311552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364451415) (lf 138001460740158) (lf 69825364451415) (lf 69825364451415)) (lf 3490133)) (node (node (lf 516127) (lf 918828889097732140) (lf 516127) (lf 516127)) (node (lf 96114251527134608856825886) (lf 1026937270387376212) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181262891) (lf 114358336749576) (lf 7181262891) (lf 7181262891)) (lf 10470121500))) (node (node (node (lf 1335443) (lf 981901273039798283) (lf 1335443) (lf 1335443)) (node (lf 12416508041) (lf 12080463924) (lf 12416508041) (lf 12416508041)) (node (lf 5167996997) (lf 1130496974353940492) (lf 5167996997) (lf 5167996997)) (node (lf 17249018041) (lf 91269531746326) (lf 17249018041) (lf 17249018041))) (node (node (lf 139271) (lf 6715425576528734748700) (lf 139271) (lf 139271)) (node (lf 11879702699) (lf 589882) (lf 11879702699) (lf 11879702699)) (node (lf 14832804037) (lf 137999715909668) (lf 14832804037) (lf 14832804037)) (node (lf 3195173) (lf 12752191550) (lf 3195173) (lf 3195173))) (node (node (lf 954862087519248530) (lf 9371927859933582409756) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802505339063) (lf 1116998268758081600) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369789603) (lf 138002266046538) (lf 15369789603) (lf 15369789603)) (lf 3440993)) (node (node (lf 532509) (lf 1026915280154820652) (lf 532509) (lf 532509)) (node (lf 175926223028272) (lf 14362165334) (lf 175926223028272) (lf 175926223028272)) (node (lf 69826438291503) (lf 82472767504396) (lf 69826438291503) (lf 69826438291503)) (lf 98960878764043))) (node (node (node (lf 13221568645) (lf 1144031961552699403) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279761125512) (lf 7822284278442500816950) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 990906280989720716) (lf 1103478675661520916) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826438225983) (lf 107762206408726) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695919) (lf 8264961085922410414108) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 14630469690) (lf 11879702701) (lf 11879702701)) (node (lf 136354475983060) (lf 1130507971483648042) (lf 136354475983060) (lf 136354475983060)) (node (lf 3506485) (lf 107764890763326) (lf 3506485) (lf 3506485))) (node (node (lf 1269787) (lf 9372062967922403770396) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 1144034160575987784) (lf 12416639157) (lf 12416639157)) (node (lf 9003056068993060733092) (lf 6493929528659879837704) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375481)) (node (node (lf 11476983971) (lf 819754095341912116) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 126458870415456) (lf 14161633475) (lf 14161633475)) (node (lf 2023669) (lf 882806691430170636) (lf 2023669) (lf 2023669)) (lf 954863182198259723))) (node (node (node (lf 4899086345) (lf 15301640203) (lf 4899086345) (lf 4899086345)) (node (lf 26941055131685) (lf 8486466144289054965814) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556881) (lf 1130507970141470742) (lf 123709085556881) (lf 123709085556881)) (node (lf 3187075) (lf 882806693040783396) (lf 3187075) (lf 3187075))) (node (node (lf 11879456905) (lf 7896071240443822080028) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 12885491776) (lf 12148170899) (lf 12148170899)) (node (lf 1126020867820175514) (lf 1130534360165761072) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3440961) (lf 127557308317776) (lf 3440961) (lf 3440961))) (node (node (lf 1946378253) (lf 864785690750566444) (lf 1946378253) (lf 1946378253)) (node (lf 1414162721943142426) (lf 8412724216084984234060) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108016365787996326) (lf 855785093397463048) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 105562176487435)) (node (node (lf 125905692565667) (lf 9150449850652492824628) (lf 125905692565667) (lf 125905692565667)) (node (lf 954875284410613892) (lf 1103458883646619656) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2040053) (lf 828747003763834900) (lf 2040053) (lf 2040053)) (lf 123154631229498)))) (node (node (node (node (lf 1106053) (lf 1144019867797536832) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 8265123228703135580212) (lf 15503515811) (lf 15503515811)) (node (lf 113813212455107) (lf 1130514566271811592) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114783959) (lf 7674728321559367811092) (lf 17114783959) (lf 17114783959))) (node (node (lf 95117487743109) (lf 1144050653854679160) (lf 95117487743109) (lf 95117487743109)) (node (lf 846773498580074636) (lf 139650191573046) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 1130534358689366042) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 12349423658) (lf 3260687) (lf 3260687))) (node (node (lf 5704491029) (lf 116558702215196) (lf 5704491029) (lf 5704491029)) (node (lf 1499191) (lf 8412724209487914467392) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 16845930564) (lf 1843297) (lf 1843297)) (lf 3490135)) (node (node (lf 6375596059) (lf 8412670155297269645356) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117039) (lf 14227947604) (lf 140200686117039) (lf 140200686117039)) (node (lf 876645) (lf 8560199052099731406856) (lf 876645) (lf 876645)) (lf 810742494416699403))) (node (node (node (lf 1089541) (lf 14227767303) (lf 1089541) (lf 1089541)) (node (lf 11879620745) (lf 9372062981116543303732) (lf 11879620745) (lf 11879620745)) (node (lf 12248998395249496195084) (lf 138001058463756) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056411) (lf 7453250300183650320406) (lf 2056411) (lf 2056411))) (node (node (lf 1187975) (lf 8043591149838238384156) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 13690830906) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 1130500274633703462) (lf 1761367) (lf 1761367)) (node (lf 3227943) (lf 936856486981271620) (lf 3227943) (lf 3227943))) (node (node (lf 5838921751) (lf 123155772080156) (lf 5838921751) (lf 5838921751)) (node (lf 105015642841255) (lf 9372062987713613070400) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876069) (lf 138004279394398) (lf 1876069) (lf 1876069)) (lf 3408231)) (node (node (lf 794641) (lf 126455380754476) (lf 794641) (lf 794641)) (node (lf 141300197695665) (lf 123159932829786) (lf 141300197695665) (lf 141300197695665)) (node (lf 139654017630382) (lf 7453178237092054122508) (lf 139654017630382) (lf 139654017630382)) (lf 963869282075574283))) (node (node (node (lf 11074183301) (lf 119853881704459) (lf 11074183301) (lf 11074183301)) (node (lf 32438747504683) (lf 8412580088802280210486) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449747535) (lf 1130507970007253012) (lf 7449747535) (lf 7449747535)) (node (lf 1153061709118619886) (lf 127553416003606) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 139277) (lf 9371765730346996776988) (lf 139277) (lf 139277)) (node (lf 11879686289) (lf 1144037459110920250) (lf 11879686289) (lf 11879686289)) (node (lf 16644833492) (lf 138000118562858) (lf 16644833492) (lf 16644833492)) (node (lf 3424567) (lf 12751454270) (lf 3424567) (lf 3424567))) (node (node (lf 85232590831888008332066826) (lf 8043591158634331406380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 1035953265466703944) (lf 16711622839) (lf 16711622839)) (node (lf 61029942616103) (lf 675614717204676616) (lf 61029942616103) (lf 61029942616103)) (lf 3473785)) (node (node (lf 15235113123) (lf 954862082686664756) (lf 15235113123) (lf 15235113123)) (node (lf 42336097181763) (lf 126459138850916) (lf 42336097181763) (lf 42336097181763)) (node (lf 2007219) (lf 1044936278015803404) (lf 2007219) (lf 2007219)) (lf 1035927978913873974))) (node (node (node (lf 1138699) (lf 126452897759334) (lf 1138699) (lf 1138699)) (node (lf 3020251173) (lf 8412697182392592056374) (lf 3020251173) (lf 3020251173)) (node (lf 123159329751184) (lf 137998776385558) (lf 123159329751184) (lf 123159329751184)) (node (lf 3252619) (lf 107763145932836) (lf 3252619) (lf 3252619))) (node (node (lf 5570207763) (lf 864776897476165660) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 8265096213702441074752) (lf 1482805) (lf 1482805)) (node (lf 14832853205) (lf 2007224) (lf 14832853205) (lf 14832853205)) (lf 3457353)) (node (node (lf 103914386186389) (lf 11543199788) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559197) (lf 125358016593996) (lf 12953559197) (lf 12953559197)) (node (lf 57731273498697) (lf 936849886690279432) (lf 57731273498697) (lf 57731273498697)) (lf 85765799510027)) (node (node (lf 15369347237) (lf 7822338320538517733428) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276964839556) (lf 1130485978969063432) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2023543) (lf 8559982885914686996500) (lf 2023543) (lf 2023543)) (lf 475147)))) (node (node (node (node (lf 1597573) (lf 963882476215304203) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 9371927873127721943092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 1103509461182251016) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577650871) (lf 7674755343157132083220) (lf 16577650871) (lf 16577650871))) (node (node (lf 95118293049477) (lf 7822194192156302082076) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 981890277923356730) (lf 4228259887) (lf 4228259887)) (node (lf 186922681647172) (lf 1103478676735262756) (lf 186922681647172) (lf 186922681647172)) (node (lf 3195163) (lf 12349472816) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670547) (lf 8486466129995403804700) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 9371954901322555981888) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17248821457) (lf 16846028880) (lf 17248821457) (lf 17248821457)) (lf 3473755)) (node (node (lf 10671579287) (lf 117659287601196) (lf 10671579287) (lf 10671579287)) (node (lf 864796144030826654) (lf 119861129461846) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 827437) (lf 7231790286609372577804) (lf 827437) (lf 827437)) (lf 1035922481355735084))) (node (node (node (lf 4630585349) (lf 1117009263874179083) (lf 4630585349) (lf 4630585349)) (node (lf 15637717129) (lf 981884780365168694) (lf 15637717129) (lf 15637717129)) (node (lf 112713566560397) (lf 1130514566540247052) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105589) (lf 12349259798) (lf 2105589) (lf 2105589))) (node (node (lf 1302667) (lf 810733701947621404) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 1144030862041055290) (lf 16040452263) (lf 16040452263)) (node (lf 1540295950055694358) (lf 16845684774) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 3178801) (lf 1507422) (lf 3178801) (lf 3178801))) (node (node (lf 819742003734659206) (lf 9371972895929856196636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968320663) (lf 1144030862041055304) (lf 135801968320663) (lf 135801968320663)) (node (lf 6778560549) (lf 6493884492663606050824) (lf 6778560549) (lf 6778560549)) (lf 3285391)) (node (node (lf 1335331) (lf 136350985551916) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151792) (lf 125358956118106) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1144045712428351662) (lf 8560027917512914272268) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1026919677798285323))) (node (node (node (lf 1105927) (lf 14630871130) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 9150449851752004452406) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 1130531059751780372) (lf 14027448523) (lf 14027448523)) (node (lf 17249067257) (lf 855768597904474138) (lf 17249067257) (lf 17249067257))) (node (node (lf 3288473609) (lf 981870486714007580) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 15435874362) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 138001058758704) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391803) (lf 114362363281476) (lf 3391803) (lf 3391803))) (node (node (lf 120407060603027) (lf 9150395803058917769260) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 868424) (lf 16711688377) (lf 16711688377)) (node (lf 131407277777123) (lf 8559982879317617229832) (lf 131407277777123) (lf 131407277777123)) (lf 3219847)) (node (node (lf 29140078338053) (lf 1144013269854797876) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747289283) (lf 139653278580836) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023603) (lf 5682272796012252938260) (lf 2023603) (lf 2023603)) (lf 1116992772475125814))) (node (node (node (lf 614411) (lf 868359) (lf 614411) (lf 614411)) (node (lf 103915728511147) (lf 123157516910646) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107603027) (lf 1130493676758532122) (lf 6107603027) (lf 6107603027)) (node (lf 3449251) (lf 936849888703545382) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 1008892084880998428) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 9371900858127027437632) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305037) (lf 16845832286) (lf 15101305037) (lf 15101305037)) (lf 3293515)) (node (node (lf 990878240020267148) (lf 864785693569187884) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864795044384964764) (lf 136353133035596) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15638257893) (lf 7231979435594699227144) (lf 15638257893) (lf 15638257893)) (lf 954848888546885639)) (node (node (lf 99517413499013) (lf 8043735278220454035508) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 1103473177297993736) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147447) (lf 828755799856988180) (lf 8121147447) (lf 8121147447)) (lf 139647305891898))))) (node (node (node (node (node (lf 548869) (lf 12886007872) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 9371900851529957670964) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 134702523547656) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 101165002637332) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155085) (lf 139647305891946) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1035927976967716918) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 1130507970409906202) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 114360350015526) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 918820093004709916) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447573) (lf 9371909865326282195008) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332690034775) (lf 16845881406) (lf 53332690034775) (lf 53332690034775)) (lf 3391829)) (node (node (lf 1302559) (lf 7822338316140471222316) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 8412724220483030745172) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449960491) (lf 107761266884616) (lf 7449960491) (lf 7449960491)) (lf 1008892084880637963))) (node (node (node (lf 1204363) (lf 1117004865827602443) (lf 1204363) (lf 1204363)) (node (lf 12416589991) (lf 125356405981236) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 1103472078054785036) (lf 1679437) (lf 1679437)) (node (lf 25233924200) (lf 6272631657866327261206) (lf 25233924200) (lf 25233924200))) (node (node (lf 7526974222789667537028) (lf 774704904928591900) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 12885426234) (lf 4228243495) (lf 4228243495)) (node (lf 14295916741) (lf 16443015204) (lf 14295916741) (lf 14295916741)) (node (lf 3178785) (lf 114361021104176) (lf 3178785) (lf 3178785))) (node (node (lf 117110136283269) (lf 8412697168098940895260) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 126456722931776) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181459523) (lf 16443621486) (lf 7181459523) (lf 7181459523)) (lf 3277151)) (node (node (lf 6509813789) (lf 1008900881645305900) (lf 6509813789) (lf 6509813789)) (node (lf 1144019320927797406) (lf 9371972927815693402198) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69826438324303) (lf 6272568601973985820684) (lf 69826438324303) (lf 69826438324303)) (lf 1116987274916986924))) (node (node (node (lf 9463472261) (lf 14362402902) (lf 9463472261) (lf 9463472261)) (node (lf 828759099600830600) (lf 12214288438) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 936861435992506508) (lf 1130493676355878932) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1810621) (lf 104463671476246) (lf 1810621) (lf 1810621))) (node (node (lf 1695879) (lf 7084369465202851627036) (lf 1695879) (lf 1695879)) (node (lf 1369129474381430828) (lf 1008926169741606970) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711868629) (lf 1103478677137915946) (lf 16711868629) (lf 16711868629)) (node (lf 3391797) (lf 127555697705054) (lf 3391797) (lf 3391797))) (node (node (lf 1543675913) (lf 1144000075715657756) (lf 1543675913) (lf 1543675913)) (node (lf 9076653869361651826838) (lf 1144031961552699464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108474179749) (lf 81372987424776) (lf 128108474179749) (lf 128108474179749)) (lf 3473779)) (node (node (lf 11476967587) (lf 7896026217641687826484) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 139652607492186) (lf 13624713411) (lf 13624713411)) (node (lf 811059) (lf 828759097855049740) (lf 811059) (lf 811059)) (lf 1144013270727770164))) (node (node (node (lf 1237127) (lf 15033524320) (lf 1237127) (lf 1237127)) (node (lf 94569476931722) (lf 112162400469046) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388905489) (lf 1130500273559961622) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248821441) (lf 828759099465662500) (lf 17248821441) (lf 17248821441))) (node (node (lf 9731940489) (lf 1144000075715264540) (lf 9731940489) (lf 9731940489)) (node (lf 3959840803) (lf 1144050653250650170) (lf 3959840803) (lf 3959840803)) (node (lf 120410684874907) (lf 1103496269726875696) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277119) (lf 114362765934666) (lf 3277119) (lf 3277119))) (node (node (lf 981871590588432522) (lf 819749697295401004) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414164371814629418) (lf 116561923440716) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076870068535266394278) (lf 6494019600652427411464) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441023)) (node (node (lf 11611185315) (lf 8486367063997741006900) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311429) (lf 16643981418) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859763) (lf 82473304375316) (lf 1859763) (lf 1859763)) (lf 117657073008698)))) (node (node (node (node (lf 548883) (lf 1116998270033264704) (lf 548883) (lf 548883)) (node (lf 10847144912193109417990) (lf 117659824472116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 16442785800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130775) (lf 8560145015501272629268) (lf 16712130775) (lf 16712130775))) (node (node (lf 81000834017446539126980612) (lf 17046757502) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 1116992771199942710) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 1130517866014703642) (lf 14430134467) (lf 14430134467)) (node (lf 3162383) (lf 828759099868315690) (lf 3162383) (lf 3162383))) (node (node (lf 3556941843) (lf 8265096193911231774748) (lf 3556941843) (lf 3556941843)) (node (lf 9002839869819446395028) (lf 119859653066816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364451407) (lf 1130531062570352702) (lf 69825364451407) (lf 69825364451407)) (lf 3539285)) (node (node (lf 778271) (lf 112161729380396) (lf 778271) (lf 778271)) (node (lf 106115691372719) (lf 125358553464916) (lf 106115691372719) (lf 106115691372719)) (node (lf 61030076801067) (lf 9127575560) (lf 61030076801067) (lf 61030076801067)) (lf 1116978477548142603))) (node (node (node (lf 1597587) (lf 1026937269984591883) (lf 1597587) (lf 1597587)) (node (lf 15637880999) (lf 1144013269855191092) (lf 15637880999) (lf 15637880999)) (node (lf 42336231399437) (lf 1103478675124649996) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016057) (lf 6494019608349008805910) (lf 16712016057) (lf 16712016057))) (node (node (lf 647215) (lf 810733698726395932) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 981896874993221690) (lf 11879702695) (lf 11879702695)) (node (lf 14832803989) (lf 1130531060825522212) (lf 14832803989) (lf 14832803989)) (node (lf 3227941) (lf 1071961177267748926) (lf 3227941) (lf 3227941))) (node (node (lf 954862087049461892) (lf 8412724189696705167388) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 1144019866924957760) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007363) (lf 1130534361910591562) (lf 15504007363) (lf 15504007363)) (lf 3490145)) (node (node (lf 794653) (lf 125355869110316) (lf 794653) (lf 794653)) (node (lf 106115691421873) (lf 136353804124246) (lf 106115691421873) (lf 106115691421873)) (node (lf 140203773452495) (lf 6272586616372495335436) (lf 140203773452495) (lf 140203773452495)) (lf 918833285130780683))) (node (node (node (lf 10000375941) (lf 1144031962425442390) (lf 10000375941) (lf 10000375941)) (node (lf 1044936280432230536) (lf 7896071254737473241142) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1695823) (lf 1130500273425743892) (lf 1695823) (lf 1695823)) (node (lf 1720444884563640414) (lf 111060741341206) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7600842271574581133446) (lf 8412535038512355262492) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 1144034160575987770) (lf 106114751783085) (lf 106114751783085)) (node (lf 15034138836) (lf 16845717546) (lf 15034138836) (lf 15034138836)) (node (lf 3522869) (lf 7674728344649111994430) (lf 3522869) (lf 3522869))) (node (node (lf 50031738724379) (lf 7084360466799689891884) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614297269) (lf 15033172040) (lf 136901614297269) (lf 136901614297269)) (node (lf 1099004218327990436) (lf 828744803935240200) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408249)) (node (node (lf 12013854883) (lf 100067638165556) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 15033253984) (lf 15235375299) (lf 15235375299)) (node (lf 2056437) (lf 12349177868) (lf 2056437) (lf 2056437)) (lf 963870385144250422))) (node (node (node (lf 9740205138888510980100) (lf 15301959780) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 117659958689846) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159329751244) (lf 16442900502) (lf 123159329751244) (lf 123159329751244)) (node (lf 3195139) (lf 12349374500) (lf 3195139) (lf 3195139))) (node (node (lf 14026940553) (lf 8043645193033766928412) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 8265060184905422045248) (lf 12282388643) (lf 12282388643)) (node (lf 9224362949183415074970) (lf 134702926594110) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522881) (lf 15570108510) (lf 3522881) (lf 3522881))) (node (node (lf 1946329101) (lf 981879282807029804) (lf 1946329101) (lf 1946329101)) (node (lf 11584834533905444192282) (lf 1008918473831350348) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1108016365720846502) (lf 882806691161735176) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 774704900767711243)) (node (node (lf 125906229436579) (lf 9371810779537410097204) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 1130480481410842632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007269) (lf 84672327663636) (lf 2007269) (lf 2007269)) (lf 126452897726522)))) (node (node (node (node (lf 1138821) (lf 119852807815179) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 8412697181293080428596) (lf 12282355879) (lf 12282355879)) (node (lf 120410416455883) (lf 1130517864806744072) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114783927) (lf 114359142055956) (lf 17114783927) (lf 17114783927))) (node (node (lf 95118293082253) (lf 6641602571436743295004) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 9372062982216054931510) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 1130494776941264932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293455) (lf 936849888971980842) (lf 3293455) (lf 3293455))) (node (node (lf 5704687637) (lf 9150539909450900865052) (lf 5704687637) (lf 5704687637)) (node (lf 34638307581975) (lf 1008911876761583680) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338129) (lf 16443326538) (lf 6510338129) (lf 6510338129)) (lf 3359067)) (node (node (lf 4228112407) (lf 954857686116761644) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117023) (lf 1144030862041235540) (lf 140200686117023) (lf 140200686117023)) (node (lf 876621) (lf 936823495592640520) (lf 876621) (lf 876621)) (lf 918828891312324652))) (node (node (node (lf 872488965) (lf 14228185172) (lf 872488965) (lf 872488965)) (node (lf 15637815461) (lf 864791188308705334) (lf 15637815461) (lf 15637815461)) (node (lf 114912724082885) (lf 1130507969470382092) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105595) (lf 96767089967126) (lf 2105595) (lf 2105595))) (node (node (lf 1302673) (lf 8264952078723155656732) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 981901273039798330) (lf 12819226795) (lf 12819226795)) (node (lf 1540295950055694418) (lf 138001058676774) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3309863) (lf 1044942878038360132) (lf 3309863) (lf 3309863))) (node (node (lf 100615985488019) (lf 9371954881531346681884) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841239) (lf 13690830920) (lf 105015642841239) (lf 105015642841239)) (node (lf 6778806309) (lf 138004682096734) (lf 6778806309) (lf 6778806309)) (lf 3457383)) (node (node (lf 794689) (lf 11543593004) (lf 794689) (lf 794689)) (node (lf 869299194305118384) (lf 9371954915616207143002) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407076245678) (lf 7674539165976971395084) (lf 131407076245678) (lf 131407076245678)) (lf 963869285632622644))) (node (node (node (lf 13221666949) (lf 119856096428122) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 8486367065097252634678) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1103489670777962516) (lf 6375989323) (lf 6375989323)) (node (lf 9445881521099734106302) (lf 130851950936086) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3288473613) (lf 864776894657544220) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 125351439925306) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 1130531061228175402) (lf 1794139) (lf 1794139)) (node (lf 3473719) (lf 127556100358206) (lf 3473719) (lf 3473719))) (node (node (lf 85232590957989897410068490) (lf 8412526040109193527340) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 15301640264) (lf 12953526453) (lf 12953526453)) (node (lf 61029808365607) (lf 8559964864919107715080) (lf 61029808365607) (lf 61029808365607)) (lf 3506553)) (node (node (lf 8338730055520019054755) (lf 981883680853540916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 15301689444) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056439) (lf 8560145011103226118156) (lf 2056439) (lf 2056439)) (lf 12214919222))) (node (node (node (lf 106507) (lf 15435874311) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 8486484158687564480566) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159329734800) (lf 1103509462121775126) (lf 123159329734800) (lf 123159329734800)) (node (lf 3285391) (lf 114360215797796) (lf 3285391) (lf 3285391))) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 8412670166292385923136) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832853197) (lf 2056376) (lf 14832853197) (lf 14832853197)) (lf 3490121)) (node (node (lf 103914386137229) (lf 1144008871808286764) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 126457528238156) (lf 12685058221) (lf 12685058221)) (node (lf 66527500755017) (lf 101164197330952) (lf 66527500755017) (lf 66527500755017)) (lf 85771235573788)) (node (node (lf 12148056197) (lf 8412634130898297126964) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874309) (lf 1130488177992351752) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523817079) (lf 6272631656766815633428) (lf 8523817079) (lf 8523817079)) (lf 1138746)))) (node (node (node (node (lf 1138823) (lf 981896874993221643) (lf 1138823) (lf 1138823)) (node (lf 11879637157) (lf 8412724202890844700724) (lf 11879637157) (lf 11879637157)) (node (lf 927853687049044106) (lf 1130531058946473992) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2039929) (lf 8560199058696801173524) (lf 2039929) (lf 2039929))) (node (node (lf 112710479093893) (lf 7895981168451274506268) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449485359) (lf 1008911876090232890) (lf 7449485359) (lf 7449485359)) (node (lf 186922681647124) (lf 1130500274499485732) (lf 186922681647124) (lf 186922681647124)) (node (lf 3277083) (lf 936849889374634032) (lf 3277083) (lf 3277083))) (node (node (lf 117110136283283) (lf 963856089278496796) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578646) (lf 1026926275271098432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140752589652176) (lf 2007134) (lf 140752589652176) (lf 140752589652176)) (lf 3490139)) (node (node (lf 12819095707) (lf 981879283881033772) (lf 12819095707) (lf 12819095707)) (node (lf 1144019871287656622) (lf 123159664394326) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 630829) (lf 81373255860236) (lf 630829) (lf 630829)) (lf 94567328989228))) (node (node (node (lf 2483134469) (lf 1144030862645379156) (lf 2483134469) (lf 2483134469)) (node (lf 12416589961) (lf 1008906378532044854) (lf 12416589961) (lf 12416589961)) (node (lf 121510062301381) (lf 1130517865075179532) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105565) (lf 936849887629803542) (lf 2105565) (lf 2105565))) (node (node (lf 1433739) (lf 98966515908636) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 981902372551442490) (lf 16040583343) (lf 16040583343)) (node (lf 14430134423) (lf 1130514568285077542) (lf 14430134423) (lf 14430134423)) (node (lf 3211569) (lf 15570763880) (lf 3211569) (lf 3211569))) (node (node (lf 963857191810515078) (lf 1035913683316555804) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7010591510958326464662) (lf 981902372551442504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13134550210374361710628) (lf 76974940848136) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3482023)) (node (node (lf 2617548835) (lf 139649520484396) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620231119024) (lf 9371972930014716657754) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 974947) (lf 828755799320117260) (lf 974947) (lf 974947)) (lf 98965375500340))) (node (node (node (lf 73735) (lf 1117012563684425818) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 12214403126) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 1130488178931875862) (lf 16040730831) (lf 16040730831)) (node (lf 17249067233) (lf 127553684439066) (lf 17249067233) (lf 17249067233))) (node (node (lf 5435957257) (lf 1008892084880883740) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 1144040757645852730) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275530) (lf 1130507971886301232) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440955) (lf 13154107460) (lf 3440955) (lf 3440955))) (node (node (lf 120407194820755) (lf 819749694074175532) (lf 120407194820755) (lf 120407194820755)) (node (lf 1116998273120780468) (lf 136347495776328) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 128108608643239) (lf 6272631650169745866760) (lf 128108608643239) (lf 128108608643239)) (lf 3416479)) (node (node (lf 55528894341157) (lf 7822284277342989189172) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 15435907174) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056419) (lf 6272568606372032331796) (lf 2056419) (lf 2056419)) (lf 1144014370239397942))) (node (node (node (lf 1155211) (lf 1106026) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 9371954895824997842998) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1130494776270176282) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 1044936279760633894) (lf 3514795) (lf 3514795))) (node (node (lf 14161191059) (lf 85769021095964) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 8412679173491640680512) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101304989) (lf 134705745166440) (lf 15101304989) (lf 15101304989)) (lf 3457357)) (node (node (lf 990895282651873428) (lf 105564659515436) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 139651667968076) (lf 1564735) (lf 1564735)) (node (lf 16712016103) (lf 104462731952136) (lf 16712016103) (lf 16712016103)) (lf 954848888546885643)) (node (node (lf 125906229502117) (lf 8412670159695316156468) (lf 125906229502117) (lf 125906229502117)) (node (lf 1477237857751474244) (lf 1130494775062216712) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 8523800679) (lf 855785094202769428) (lf 8523800679) (lf 8523800679)) (lf 954868679756480523))))) (node (node (node (node (node (lf 286727) (lf 12885426187) (lf 286727) (lf 286727)) (node (lf 56628540137507) (lf 8043744285419708792884) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979623499) (lf 138001058430984) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986667575) (lf 1044936278552674324) (lf 7986667575) (lf 7986667575))) (node (node (lf 42334217805837) (lf 16644104312) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 126456051843126) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 1130511268944838682) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 11140841510) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 112160655638556) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 8265123235300205346880) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701915) (lf 1130514569895690302) (lf 69825498701915) (lf 69825498701915)) (lf 3424597)) (node (node (lf 253979) (lf 8265060173910305767468) (lf 253979) (lf 253979)) (node (lf 69823216705583) (lf 123159530176596) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181459531) (lf 882780300064096264) (lf 7181459531) (lf 7181459531)) (lf 10470088732))) (node (node (node (lf 1335435) (lf 1117004867103031372) (lf 1335435) (lf 1335435)) (node (lf 11879637129) (lf 9371972909123995729972) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 1130493675819008012) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130793) (lf 6493992586751244533782) (lf 16712130793) (lf 16712130793))) (node (node (lf 7527046280383705464964) (lf 94568469331996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 1116998268757737530) (lf 7449468967) (lf 7449468967)) (node (lf 14295916693) (lf 16845668388) (lf 14295916693) (lf 14295916693)) (node (lf 3293473) (lf 127555160834096) (lf 3293473) (lf 3293473))) (node (node (lf 810733704834072708) (lf 119857237147676) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091751) (lf 9371981922920320254016) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504023779) (lf 16846274670) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 532511) (lf 123156845821996) (lf 532511) (lf 532511)) (node (lf 1581121) (lf 126458199326806) (lf 1581121) (lf 1581121)) (node (lf 69826438324271) (lf 6493929530858903093260) (lf 69826438324271) (lf 69826438324271)) (lf 864790093830291508))) (node (node (node (lf 10000343173) (lf 14362001419) (lf 10000343173) (lf 10000343173)) (node (lf 1044936280432230564) (lf 1116992771199549494) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 990906280989769868) (lf 1103473178103300116) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1153058959936684220) (lf 855766398881218582) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1433759) (lf 7822239228152575868956) (lf 1433759) (lf 1433759)) (node (lf 1369121227842879504) (lf 1026940568519524410) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711950551) (lf 1130500274902138922) (lf 16711950551) (lf 16711950551)) (node (lf 3424565) (lf 130854232637534) (lf 3424565) (lf 3424565))) (node (node (lf 188425) (lf 136349911810076) (lf 188425) (lf 188425)) (node (lf 9076653868811560468630) (lf 1008926169741606984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1099005867797004484) (lf 7674512142180183867400) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3506547)) (node (node (lf 12013838499) (lf 8043600170231632674868) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1026943867457142880) (lf 14161584323) (lf 14161584323)) (node (lf 679987) (lf 96766418878476) (lf 679987) (lf 679987)) (lf 100064886734902))) (node (node (node (lf 1368199) (lf 1117015860944044043) (lf 1368199) (lf 1368199)) (node (lf 95668988559498) (lf 116560447045686) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396644407632502292496) (lf 134702523662358) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1157564758855778496) (lf 96768029491236) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 11879456909) (lf 864776895194464284) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 981890277923422272) (lf 12282405043) (lf 12282405043)) (node (lf 1126020867820241098) (lf 1130517867491098672) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3375425) (lf 127556905664586) (lf 3375425) (lf 3375425))) (node (node (lf 1286173) (lf 100067101294636) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 117661435084876) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1071984270166999206) (lf 93467615510536) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3506559)) (node (node (lf 12148056227) (lf 864790091615698996) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182341) (lf 17046683754) (lf 125908377182341) (lf 125908377182341)) (node (lf 1728691) (lf 7674521155976508391444) (lf 1728691) (lf 1728691)) (lf 119852807700491)))) (node (node (node (node (lf 548899) (lf 1144019866924613639) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 9150548929844295155764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 16845438984) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130743) (lf 107762072190996) (lf 16712130743) (lf 16712130743))) (node (node (lf 81000834017453136398098442) (lf 17046683659) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 846773498580123788) (lf 1144014369366818870) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430134419) (lf 137999044821018) (lf 14430134419) (lf 14430134419)) (node (lf 3211535) (lf 96768432144426) (lf 3211535) (lf 3211535))) (node (node (lf 29139004465171) (lf 8412670146501176623132) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 9150566950839874437184) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105784551419033653416149022) (lf 1130534361105285182) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359063)) (node (node (lf 2080595991) (lf 9150503889449974857772) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372703) (lf 9371972926716181774420) (lf 106115691372703) (lf 106115691372703)) (node (lf 61030076604459) (lf 127552476479496) (lf 61030076604459) (lf 61030076604459)) (lf 1116978478823964700))) (node (node (node (lf 1597603) (lf 116557293109332) (lf 1597603) (lf 1597603)) (node (lf 15637733513) (lf 136351522422836) (lf 15637733513) (lf 15637733513)) (node (lf 5167996941) (lf 1130500272888872972) (lf 5167996941) (lf 5167996941)) (node (lf 9445854497302812360888) (lf 828755799991205910) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 81605370723245044590002182) (lf 7084360458003596869660) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 1008918473160097850) (lf 12819243183) (lf 12819243183)) (node (lf 14295802005) (lf 1130534359360454692) (lf 14295802005) (lf 14295802005)) (node (lf 3162407) (lf 13154844740) (lf 3162407) (lf 3162407))) (node (node (lf 954862087519248516) (lf 8486511165991677591580) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802102669479) (lf 136352327729216) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504007331) (lf 138002668699728) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 6510092317) (lf 9150611975841031946284) (lf 6510092317) (lf 6510092317)) (node (lf 106115691389105) (lf 139652339056726) (lf 106115691389105) (lf 106115691389105)) (node (lf 140203773452463) (lf 828747003226963980) (lf 140203773452463) (lf 140203773452463)) (lf 918833289358835764))) (node (node (node (lf 11074117765) (lf 1008926169741606923) (lf 11074117765) (lf 11074117765)) (node (lf 1044936280432214152) (lf 8043645207327418089526) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5436465227) (lf 134702523645972) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563640382) (lf 114359276273686) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187857) (lf 100066027552796) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 123152416636986) (lf 12953460911) (lf 12953460911)) (node (lf 16644751572) (lf 1130514568553513002) (lf 16644751572) (lf 16644751572)) (node (lf 3359031) (lf 8560172060188781084734) (lf 3359031) (lf 3359031))) (node (node (lf 50031738740763) (lf 7527082324569524437036) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526455) (lf 1117015860944044104) (lf 12953526455) (lf 12953526455)) (node (lf 1099005867796758692) (lf 82472499068936) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3424633)) (node (node (lf 15235080355) (lf 9371765743541136310324) (lf 15235080355) (lf 15235080355)) (node (lf 1017928978064244931) (lf 136354475212896) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 2007267) (lf 909828289194442764) (lf 2007267) (lf 2007267)) (lf 981884783653765174))) (node (node (node (lf 9731907717) (lf 1117018059967332363) (lf 9731907717) (lf 9731907717)) (node (lf 3288703019) (lf 9371909859828724056118) (lf 3288703019) (lf 3288703019)) (node (lf 1008921229322190992) (lf 16845553686) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3219847) (lf 936849888569327652) (lf 3219847) (lf 3219847))) (node (node (lf 14027202705) (lf 8265006121918684200988) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 112163071557696) (lf 12282388627) (lf 12282388627)) (node (lf 1126020317460381850) (lf 138001461477438) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3547567) (lf 15972810846) (lf 3547567) (lf 3547567))) (node (node (lf 1279038238836817932) (lf 1026915279751823404) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559221) (lf 123158993305676) (lf 12953559221) (lf 12953559221)) (node (lf 1908841) (lf 12349145096) (lf 1908841) (lf 1908841)) (lf 810733698323546123)) (node (node (lf 12148121765) (lf 12080185396) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276495052932) (lf 1103463281693196296) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007253) (lf 7453178241490100633620) (lf 2007253) (lf 2007253)) (lf 9329000506)))) (node (node (node (node (lf 1204357) (lf 1105992) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 981883681927544884) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 134699301978120) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577781975) (lf 127553281785876) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479126669) (lf 6715389547731715719196) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 954868679756480570) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1103475378200330276) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 127554758180906) (lf 3326223) (lf 3326223))) (node (node (lf 46732801187861) (lf 9371900838335818137628) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170161687) (lf 123158187999296) (lf 65425170161687) (lf 65425170161687)) (node (lf 193520556818512) (lf 16845979722) (lf 193520556818512) (lf 193520556818512)) (lf 3391835)) (node (node (lf 6375596055) (lf 116559775957036) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833775) (lf 139652204838996) (lf 140200551833775) (lf 140200551833775)) (node (lf 876589) (lf 1044909887320735752) (lf 876589) (lf 876589)) (lf 954857684640038923))) (node (node (node (lf 1409359877) (lf 14227767307) (lf 1409359877) (lf 1409359877)) (node (lf 12416491657) (lf 954863182198292534) (lf 12416491657) (lf 12416491657)) (node (lf 121510062301387) (lf 16442818572) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056413) (lf 855785094336987158) (lf 2056413) (lf 2056413))) (node (node (lf 1433745) (lf 8412526031313100505116) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 116555346772026) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672278) (lf 1130507971215212582) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162411) (lf 13557497930) (lf 3162411) (lf 3162411))) (node (node (lf 118209782145171) (lf 1026906484061798428) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 1117004865827602504) (lf 105015642742935) (lf 105015642742935)) (node (lf 7047258149) (lf 6051162634893771505672) (lf 7047258149) (lf 7047258149)) (lf 3506535)) (node (node (lf 6510092305) (lf 1116987273641803820) (lf 6510092305) (lf 6510092305)) (node (lf 9445602264933595545776) (lf 8486529214475047567450) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139654017433774) (lf 828752500785184780) (lf 139654017433774) (lf 139654017433774)) (lf 981883680853491723))) (node (node (node (lf 13221798021) (lf 14630469639) (lf 13221798021) (lf 13221798021)) (node (lf 58827831894059) (lf 864791191127326774) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 16442884116) (lf 7449731147) (lf 7449731147)) (node (lf 1153061709118619838) (lf 12349292570) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 5435957261) (lf 918820090991296540) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 15301640250) (lf 12953460881) (lf 12953460881)) (node (lf 52232909905947) (lf 1130534359763107882) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522871) (lf 130854635290686) (lf 3522871) (lf 3522871))) (node (node (lf 87421711769747) (lf 810742498040643628) (lf 87421711769747) (lf 87421711769747)) (node (lf 136902151184565) (lf 1117018059967332424) (lf 136902151184565) (lf 136902151184565)) (node (lf 13208400242012188368994) (lf 828747002958528520) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3539321)) (node (node (lf 1351717) (lf 1008905279020417076) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 1144039658134257764) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023651) (lf 114358605185036) (lf 2023651) (lf 2023651)) (lf 12214255627))) (node (node (node (lf 221195) (lf 15435874315) (lf 221195) (lf 221195)) (node (lf 3288703013) (lf 119858981978166) (lf 3288703013) (lf 3288703013)) (node (lf 1728595) (lf 1130531059885998102) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 130852890460196) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 9150449837458353291292) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856932) (lf 116561118134336) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832853149) (lf 138002266783818) (lf 14832853149) (lf 14832853149)) (lf 3195211)) (node (node (lf 121506572181645) (lf 7896071249239915102252) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058205) (lf 13691076684) (lf 12685058205) (lf 12685058205)) (node (lf 66527500738633) (lf 1044936277747367944) (lf 66527500738633) (lf 66527500738633)) (lf 864776899690758172)) (node (node (lf 15369412773) (lf 918833287144243252) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 1103472077786349576) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147495) (lf 6493992585651732906004) (lf 8121147495) (lf 8121147495)) (lf 136347495383051)))) (node (node (node (node (lf 1204359) (lf 112159515033676) (lf 1204359) (lf 1204359)) (node (lf 12416508069) (lf 123157382692916) (lf 12416508069) (lf 12416508069)) (node (lf 981897982156300426) (lf 1130534357481406472) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 206716307161192) (lf 1044916484390502420) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 112711552835717) (lf 8264916049926136627228) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 1026926274868150330) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 134702523777060) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3440925) (lf 1044936280431722544) (lf 3440925) (lf 3440925))) (node (node (lf 99516339626117) (lf 117658213859356) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512780695877238806) (lf 125357211287616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1859683) (lf 2056286) (lf 1859683) (lf 1859683)) (lf 3539291)) (node (node (lf 12819095703) (lf 119858310889516) (lf 12819095703) (lf 12819095703)) (node (lf 1144019871287656606) (lf 8486529212276024311894) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1957999) (lf 7453151215494289850380) (lf 1957999) (lf 1957999)) (lf 11543830572))) (node (node (node (lf 4630618117) (lf 1144030862041055243) (lf 4630618117) (lf 4630618117)) (node (lf 15637881009) (lf 1026920777309962294) (lf 15637881009) (lf 15637881009)) (node (lf 114912724033677) (lf 137998105296908) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105533) (lf 101165136855062) (lf 2105533) (lf 2105533))) (node (node (lf 1695883) (lf 9150395794262824747036) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 1026938369496236090) (lf 1450033) (lf 1450033)) (node (lf 16577650839) (lf 1130517866820010022) (lf 16577650839) (lf 16577650839)) (node (lf 3244337) (lf 15973417070) (lf 3244337) (lf 3244337))) (node (node (lf 963870385950048390) (lf 126454307012636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 1008923970718318664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 128108474425541) (lf 5682263782215928414216) (lf 128108474425541) (lf 128108474425541)) (lf 3359091)) (node (node (lf 2885984291) (lf 819754092120686644) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620096901296) (lf 126458467762266) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 974931) (lf 93467883945996) (lf 974931) (lf 974931)) (lf 12080021515))) (node (node (node (lf 188423) (lf 1144034161448697946) (lf 188423) (lf 188423)) (node (lf 96218878664867) (lf 1144014369366540342) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 1130493676490096662) (lf 16040714443) (lf 16040714443)) (node (lf 17249067201) (lf 828755800930730020) (lf 17249067201) (lf 17249067201))) (node (node (lf 401425) (lf 1026906483658801180) (lf 401425) (lf 401425)) (node (lf 3959857203) (lf 868410) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275482) (lf 16443113520) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473723) (lf 127556503011396) (lf 3473723) (lf 3473723))) (node (node (lf 711654513434574986) (lf 7084369473998944649260) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34638576115755) (lf 16643981384) (lf 34638576115755) (lf 34638576115755)) (node (lf 135805726957799) (lf 6493992579054663139336) (lf 135805726957799) (lf 135805726957799)) (lf 3359103)) (node (node (lf 55528894275589) (lf 8043645206227906461748) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377182403) (lf 136354877866086) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056403) (lf 6493929535256949604372) (lf 2056403) (lf 2056403)) (lf 105562444922938))) (node (node (node (lf 1269899) (lf 1138794) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 1026920777712959542) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839151171) (lf 1130496975293464602) (lf 5839151171) (lf 5839151171)) (node (lf 3547567) (lf 104464745218086) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 10469572636) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 8486466149786613104704) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832804045) (lf 138004280049768) (lf 14832804045) (lf 14832804045)) (lf 3178833)) (node (node (lf 990895282651873420) (lf 9371810775139363586092) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738356244535) (lf 117661971955796) (lf 35738356244535) (lf 35738356244535)) (node (lf 16712016101) (lf 7674701293364533772296) (lf 16712016101) (lf 16712016101)) (lf 963856087935844363)) (node (node (lf 125905692565637) (lf 954862084163272756) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477237857281671176) (lf 1130496974085505032) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 8523800663) (lf 882806691967041556) (lf 8523800663) (lf 8523800663)) (lf 963875882702389312))))) (node (node (node (node (node (lf 548871) (lf 12886040640) (lf 548871) (lf 548871)) (node (lf 10846928735012479320070) (lf 8265105214304626065460) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979639883) (lf 1103486371437723656) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114800375) (lf 1071957876316946452) (lf 17114800375) (lf 17114800375))) (node (node (lf 80999653353768227677749252) (lf 16643981323) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 9371981917422762115126) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 16845586458) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 127554489745446) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 9150503880653881835548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 8412697187890150195264) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701911) (lf 1130517868430622782) (lf 69825498701911) (lf 69825498701911)) (lf 3473749)) (node (node (lf 253975) (lf 8412634126500250615852) (lf 253975) (lf 253975)) (node (lf 69823216705567) (lf 8486529211176512684116) (lf 69823216705567) (lf 69823216705567)) (node (lf 7181459499) (lf 111059801817096) (lf 7181459499) (lf 7181459499)) (lf 10469212171))) (node (node (node (lf 1597579) (lf 963886874261880843) (lf 1597579) (lf 1597579)) (node (lf 15637815463) (lf 126455917625396) (lf 15637815463) (lf 15637815463)) (node (lf 44535388921869) (lf 1103475376589717516) (lf 44535388921869) (lf 44535388921869)) (node (lf 17249018089) (lf 828752501456273430) (lf 17249018089) (lf 17249018089))) (node (node (lf 7527046286980775231620) (lf 9150359765465805717532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 1144019866924613690) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 1130514568150859812) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178789) (lf 130853695766576) (lf 3178789) (lf 3178789))) (node (node (lf 954848892909928580) (lf 9150566931048665137180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 12885770304) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789635) (lf 1130517869235929162) (lf 15369789635) (lf 15369789635)) (lf 3375457)) (node (node (lf 237585) (lf 8486529189186280128556) (lf 237585) (lf 237585)) (node (lf 4362592305) (lf 9371981935014948159574) (lf 4362592305) (lf 4362592305)) (node (lf 69826438291535) (lf 828744804203675660) (lf 69826438291535) (lf 69826438291535)) (lf 98965106786356))) (node (node (node (lf 11074084997) (lf 14362435670) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881714614408) (lf 1144014369366425654) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 990904631520952460) (lf 1130496974890811412) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2089087) (lf 8560145016600784257046) (lf 2089087) (lf 2089087))) (node (node (lf 1695903) (lf 8043600157037493141532) (lf 1695903) (lf 1695903)) (node (lf 1369129474381430800) (lf 119853881704506) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16711950549) (lf 138001058709546) (lf 16711950549) (lf 16711950549)) (node (lf 3473717) (lf 1071984267011932264) (lf 3473717) (lf 3473717))) (node (node (lf 172041) (lf 139648446742556) (lf 172041) (lf 172041)) (node (lf 106115288719541) (lf 14630469704) (lf 106115288719541) (lf 106115288719541)) (node (lf 1099005867797004452) (lf 8559955857719852957704) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3252619)) (node (node (lf 15235063971) (lf 8264961099116549947444) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 125359358771296) (lf 15235326147) (lf 15235326147)) (node (lf 1666396739890462770) (lf 8560081960708442816524) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 864791193341919286))) (node (node (node (lf 1122313) (lf 15301640199) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 9371900852629469298742) (lf 1417261) (lf 1417261)) (node (lf 123709085573325) (lf 138001058545686) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162371) (lf 8560081973902582349860) (lf 3162371) (lf 3162371))) (node (node (lf 14026940557) (lf 7822284264148849655836) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 1008911876090298432) (lf 12148170915) (lf 12148170915)) (node (lf 1126020867820241050) (lf 138000521216048) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3408193) (lf 13959413840) (lf 3408193) (lf 3408193))) (node (node (lf 1946378261) (lf 9371765739143089799212) (lf 1946378261) (lf 1946378261)) (node (lf 1414164371814563866) (lf 119860458373196) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1108013067185963174) (lf 96766150443016) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3539327)) (node (node (lf 15369281699) (lf 105565196386356) (lf 15369281699) (lf 15369281699)) (node (lf 1026937276964839618) (lf 139654620758136) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9224480056518695862450) (lf 8559964871516177481748) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 119856096297018)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144019866924613643) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282290339) (lf 9371909858729212428340) (lf 12282290339) (lf 12282290339)) (node (lf 99740291233317385855918090) (lf 1103492968507588616) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17114783975) (lf 7453367392674450538516) (lf 17114783975) (lf 17114783975))) (node (node (lf 81000834017453136196747268) (lf 17046790270) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 846771849111306380) (lf 136351656640566) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 1130531060154433562) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 8560081977201117233194) (lf 3244303) (lf 3244303))) (node (node (lf 3557007381) (lf 954848890023739420) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424645268) (lf 9371927879724791709760) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 105785658228184424664121374) (lf 16443277380) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424599)) (node (node (lf 4228112411) (lf 7896161321232462676012) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117047) (lf 126458065109076) (lf 140200686117047) (lf 140200686117047)) (node (lf 13355938164155175485482) (lf 130851011411976) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1144000076588236828))) (node (node (node (lf 7158066364012550996100) (lf 116555346771979) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589989) (lf 139650057355316) (lf 12416589989) (lf 12416589989)) (node (lf 44535388872717) (lf 134702523580428) (lf 44535388872717) (lf 44535388872717)) (node (lf 2089211) (lf 93468555034646) (lf 2089211) (lf 2089211))) (node (node (lf 1187979) (lf 7822230220953321111580) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 112157300195386) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 1130496976098770982) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211559) (lf 909834889216999492) (lf 3211559) (lf 3211559))) (node (node (lf 1237015) (lf 1008892085552283676) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 139650862661696) (lf 135802102669463) (lf 135802102669463)) (node (lf 1035953273856082082) (lf 1130534362313244752) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391845)) (node (node (lf 532497) (lf 1035922479409578028) (lf 532497) (lf 532497)) (node (lf 141300197744817) (lf 8412724223781565628506) (lf 141300197744817) (lf 141300197744817)) (node (lf 139654017630414) (lf 84671790792716) (lf 139654017630414) (lf 139654017630414)) (lf 954862082686615563))) (node (node (node (lf 13221601413) (lf 1026940568519524363) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8265006136212335362102) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 138001058529300) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563509310) (lf 10067099670) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1140957193) (lf 9150404801462079504412) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 15033172026) (lf 12953460909) (lf 12953460909)) (node (lf 16644833494) (lf 1130517867088445482) (lf 16644833494) (lf 16644833494)) (node (lf 3408183) (lf 114361960628286) (lf 3408183) (lf 3408183))) (node (node (lf 85231410240267290920763402) (lf 7822230229749414133804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 1144037459110920264) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 7674521149379438624776) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 12013887651) (lf 864790088797077556) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 139653010145376) (lf 1613893) (lf 1613893)) (node (lf 2007251) (lf 936849886958714892) (lf 2007251) (lf 2007251)) (lf 1008906378532012043))) (node (node (node (lf 79174032212100) (lf 1117018061242564708) (lf 79174032212100) (lf 79174032212100)) (node (lf 24741897609229) (lf 8265123229802647207990) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912791199888) (lf 1130514567211335702) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227907) (lf 8560145024297365651492) (lf 3227907) (lf 3227907))) (node (node (lf 1204243) (lf 8412580074508629049372) (lf 1204243) (lf 1204243)) (node (lf 819754100241744018) (lf 8043735284817523802176) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101305051) (lf 138001864130628) (lf 15101305051) (lf 15101305051)) (node (lf 3424585) (lf 130857453863016) (lf 3424585) (lf 3424585))) (node (node (lf 86322065875085) (lf 94565114003500) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559213) (lf 1026932872340865100) (lf 12953559213) (lf 12953559213)) (node (lf 66527500755045) (lf 909828288926007304) (lf 66527500755045) (lf 66527500755045)) (lf 810733704162213916)) (node (node (lf 11611185285) (lf 1144013269854912564) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 1130484879457419272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007221) (lf 7674539170375017906196) (lf 2007221) (lf 2007221)) (lf 1105978)))) (node (node (node (node (lf 1335429) (lf 1138760) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 119858847760436) (lf 15503646887) (lf 15503646887)) (node (lf 120410416439491) (lf 137997836861448) (lf 120410416439491) (lf 120410416439491)) (node (lf 16577781943) (lf 130851816718356) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552868493) (lf 7527046286976412385308) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 963875879145439290) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 1130496975964553252) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162395) (lf 882806693846089776) (lf 3162395) (lf 3162395))) (node (node (lf 99516339626131) (lf 8265105201110486532124) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437260579116744491030) (lf 9150593972437638709312) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101305041) (lf 16443375696) (lf 15101305041) (lf 15101305041)) (lf 3440987)) (node (node (lf 6375858207) (lf 8412679162496524402732) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833759) (lf 8412697199984778100822) (lf 140200551833759) (lf 140200551833759)) (node (lf 827469) (lf 828743704692031500) (lf 827469) (lf 827469)) (lf 963864884028997643))) (node (node (node (lf 2483101701) (lf 14228217940) (lf 2483101701) (lf 2483101701)) (node (lf 15637880997) (lf 963870381587251254) (lf 15637880997) (lf 15637880997)) (node (lf 114912724082829) (lf 16845471756) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056381) (lf 882806692101259286) (lf 2056381) (lf 2056381))) (node (node (lf 1695889) (lf 8486313007608072929308) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 14227767354) (lf 12819226791) (lf 12819226791)) (node (lf 1540295949585891350) (lf 16443031590) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3195179) (lf 13960151120) (lf 3195179) (lf 3195179))) (node (node (lf 118209782210711) (lf 125354795368476) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322647) (lf 14227767368) (lf 135802505322647) (lf 135802505322647)) (node (lf 57731139018789) (lf 6272523563778688778248) (lf 57731139018789) (lf 57731139018789)) (lf 3457387)) (node (node (lf 10625756967207314882576) (lf 1144008871808679980) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1153027620231151800) (lf 1026940568922259546) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1144045712428351662) (lf 90169349013516) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 981883684142137396))) (node (node (node (lf 7231862348606289805445) (lf 14630838362) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 105565330604086) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 1103509461987557396) (lf 7449862223) (lf 7449862223)) (node (lf 1153061709118554302) (lf 936849887898239002) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 139273) (lf 954848888547131420) (lf 139273) (lf 139273)) (node (lf 864788446912544912) (lf 1144039658134208570) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 134702523875376) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359035) (lf 8560226103384309628990) (lf 3359035) (lf 3359035))) (node (node (lf 120407194837147) (lf 98967589650476) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 15435874376) (lf 16711622837) (lf 16711622837)) (node (lf 13208400238713586335782) (lf 84671522357256) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3187075)) (node (node (lf 55528894275619) (lf 12080070708) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 136354743648356) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023635) (lf 127552744914956) (lf 2023635) (lf 2023635)) (lf 12214951990))) (node (node (node (lf 352267) (lf 15436177510) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 9371927874227233570870) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 1130534358420930582) (lf 5839167571) (lf 5839167571)) (node (lf 3350935) (lf 12349390886) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 9371810766343270563868) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856916) (lf 9150539929242110165056) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101305045) (lf 134704134553680) (lf 15101305045) (lf 15101305045)) (lf 3260747)) (node (node (lf 846763051944411276) (lf 8412580083304722071596) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 1117004865827848268) (lf 12684992669) (lf 12684992669)) (node (lf 136904835916005) (lf 1071957875511640072) (lf 136904835916005) (lf 136904835916005)) (lf 918820090991050763)) (node (node (lf 15369281669) (lf 112162266251316) (lf 15369281669) (lf 15369281669)) (node (lf 57729259970569) (lf 1130493675550572552) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147479) (lf 6494019607249497178132) (lf 8121147479) (lf 8121147479)) (lf 136348770959418)))) (node (node (node (node (lf 1335431) (lf 13691314252) (lf 1335431) (lf 1335431)) (node (lf 11208532105) (lf 9371954894725486215220) (lf 11208532105) (lf 11208532105)) (node (lf 981896882577490058) (lf 1130485979237498892) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 206716307161192) (lf 8781695095570539806740) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 112711552966797) (lf 8412490002516081475612) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 1035933474257109050) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 138001058660388) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3490077) (lf 8560145030894435418160) (lf 3490077) (lf 3490077))) (node (node (lf 117108525670533) (lf 9150548916650155622428) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503480342) (lf 9371972915721065496640) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6913040483) (lf 16443572328) (lf 6913040483) (lf 6913040483)) (lf 3162463)) (node (node (lf 104464276209814) (lf 9371927868729675431980) (lf 104464276209814) (lf 104464276209814)) (node (lf 1144019871287591070) (lf 1026938369899003990) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69826438324327) (lf 7674512144379207122956) (lf 69826438324327) (lf 69826438324327)) (lf 11543863340))) (node (node (node (lf 2483200005) (lf 981902372551442443) (lf 2483200005) (lf 2483200005)) (node (lf 15637815433) (lf 1035927976698921014) (lf 15637815433) (lf 15637815433)) (node (lf 121509793800333) (lf 1130534357749841932) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007261) (lf 1044936278686892054) (lf 2007261) (lf 2007261))) (node (node (lf 1302663) (lf 9371756723147742019612) (lf 1302663) (lf 1302663)) (node (lf 35737416605713) (lf 14362001466) (lf 35737416605713) (lf 35737416605713)) (node (lf 135254360342678) (lf 137999850127398) (lf 135254360342678) (lf 135254360342678)) (node (lf 3309873) (lf 936859785516154954) (lf 3309873) (lf 3309873))) (node (node (lf 963870386419851398) (lf 10469851164) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925142) (lf 117654858416200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 128108474425509) (lf 6493920521460625080328) (lf 128108474425509) (lf 128108474425509)) (lf 3391859)) (node (node (lf 2886000675) (lf 7084369478396991160372) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 14630600794) (lf 5033730115) (lf 5033730115)) (node (lf 974899) (lf 7453250294686092181516) (lf 974899) (lf 974899)) (lf 1116991671687872523))) (node (node (node (lf 319495) (lf 15033491552) (lf 319495) (lf 319495)) (node (lf 783720904639398026) (lf 8412634131997808754742) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 1130494776001740822) (lf 1712209) (lf 1712209)) (node (lf 17249018081) (lf 93469494558756) (lf 17249018081) (lf 17249018081))) (node (node (lf 663569) (lf 10469457948) (lf 663569) (lf 663569)) (node (lf 3557187603) (lf 139646433312826) (lf 3557187603) (lf 3557187603)) (node (lf 1558297154224209946) (lf 16845766704) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506491) (lf 130855037943876) (lf 3506491) (lf 3506491))) (node (node (lf 981871590655615114) (lf 7527091331768779194412) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 34638576050203) (lf 17046683720) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407277777063) (lf 90169080578056) (lf 131407277777063) (lf 131407277777063)) (lf 3383707)) (node (node (lf 10773348923200854310916) (lf 8265006135112823734324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 139653412798566) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056371) (lf 828744804740546580) (lf 2056371) (lf 2056371)) (lf 116553870163979))) (node (node (node (lf 1400971) (lf 136347495776267) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 125356540198966) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 1130500273828397082) (lf 5839151123) (lf 5839151123)) (node (lf 3383707) (lf 8560145025396877279270) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 1116978477548503068) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995733) (lf 963875880487796800) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832803997) (lf 138004682702958) (lf 14832803997) (lf 14832803997)) (lf 3342673)) (node (node (lf 8117414155484147122316) (lf 963864884029227052) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823350956091) (lf 8265123246295321624660) (lf 69823350956091) (lf 69823350956091)) (node (lf 136355080093924) (lf 855758702299824136) (lf 136355080093924) (lf 136355080093924)) (lf 981870486713761803)) (node (node (lf 125906229436549) (lf 116560312827956) (lf 125906229436549) (lf 125906229436549)) (node (lf 1477237857751474184) (lf 1103478674856214536) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 8523800631) (lf 12349243412) (lf 8523800631) (lf 8523800631)) (lf 1035933476472012864))))))
set_option maxRecDepth 524288 in
private def p31091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x168c7e8841d01923faa34ac0770c62349c34a8cbb01c206fc7e28bbd029a2b62804d001200a001c7f685d30bb615ac0ce8c311a4a337c14d80e71f62402c7fd8ff92011402e2c68bdaa01332ec6088fe501b23cca803c0070ba6176c2b58c1f1a49401680080070ba6176c2b58d2519be3efc61b826b183d400600390011fe6332a801c68b0eae1a0a7f9c07f056609847f98fbea003018c665807f056609841328fbf002e01be071806e9fff034c13982c49ffb01ec02180a09ff718c45de8ad9029624f27fcc06300de3fde31b8635008601140bf4fb188b23ec234ac4551a2919de05686770d293fd634780ac9fe701ec0ce862f056609841d1827f064e090a7f8c2b3198d3fae0ce8c310c5e0e7c1d183a506220b1c35c86690d161ab4056820b1fd53fbe5ed8ad904a60b127f6c05f19713fae0a68c7a9fd308247f3c1b904c93f960df82089f6301ec3188fb09fc7094c56c4fb58c6e18cc31785df0ba60d047d2c3bd07353e760688c2c986301f47d240078c5e0adc00381831f6a0e7a60fc62f136230c44d940079a4a3e740038c1e9863167c4dd4c1f8c6e18cc3178c1f077a0e6c19a8cd9054201dc618826b01a633e4633845700ba3f5e056868b0cd21ae41624c1f856e18bc192822907360e8c1d2819d1fc63f947eb8c1f028a2faa7f2cc01028a318a7ebc07704d6034c7eb4fe388ae34727cec0071f7e3eac15b8d250c5e331c1928f9d07453f862c68cf49fbf021c1608fdd8d0a1aee3ac86ba9f2f020422c80ca8d7f290c4b282531511001e003821d000e1afc0ce821f1f2e319a7edc7470d1d3e5e0a28c048d7f0adc31b86330c5e3e5a33ac6750d7d3f667ec8c8d032a316a7ecc18d032231c27ebc29b1f4601746364fd380ea01dc63e4fd181c203646094007856e18dc319862f000e0e7c1d183250779001e0ce800718ba051464f822917ed001e0ce800718c60514600822919b1001e69282b700f63f3c0038f9d033a060c03285db0ba609a47e88325043208ac2b04fd181ba0a8403b8fd10d7219a43458c6719f2017422b80ac9fa30a841624f9d833606740c18cc518fa3184668829b00ea017422b80dd015a1a2c33486b9198e0a6c317832513370e6c1d282c6800f00a47dc802d002e18dc15b807b1f9e0a2469286330c6218bc107839b1f3a0e8c1d280a50142031c0c1819d0846059421083bd0452001c7e88c6318ba316c6378c7104d2163426b899a9fa301747e8858d136616343188fd304d231e46548fd589ae2efa7e9c1451801001e0038c609fa30a8403b8ce1194e34a413480dd08ae3e8a003ccc518fa334466680dd053601d4079845709ae001a7e7c1c904c93f3631783ad1f970c941cd4f319e620b027e4c2ad0c5e0b3c1cf4fc781ba3f1614b805f0c5e02b47d1868f074a19c41cd86b10622081a7e1cfa7074a0c441cd4fc18eb21a627dfc637051a0a4403f82b30d351bde148869b83860992339c7590d19001e0a886990d3619b4339868d0dee02b4003840a9f7b18c40afc07d02bd3eee1d182ad07793ee60cd8f909f6f03d409c4fb58c6e18cc1d1834d07793eae03f8faa9f67010c0374fb1886e10727d7c6750d653eb635980ad0cea1a4a7d2c6311f493eae15982609f5301f47d24fa7837e081a7d2c0fd02c53e8e16080ad0d721d5c3454fa184660ef27cfc04b01413e763178f9b81663e6605a83a29f2f0ef41cf4f959e0218727c9c1f51e6d3e463188f0580fa058a1cec5f31e090e6e1ce80c507353e3e31782bb0b721b56063839e8cfb19f436a4f6585ee07367b286d68397072c0e685e69f1b126c33dc7090c4219ec3a94f8b8cfe3da27c4c5f31f0619fe33f875c9f0f02542244f858e120b7433d86c905ed3e0e2f9864e9eb33d6436b4f818e963dfe3ad86c29efb1d2c3104f778bde3dda33cc74d0cf21ba41d4467f8cfe1d243104f7b88ee126a7bcc60109653dde17283089eeb042417b4f738b8a0bda7b8c5f30c413dbe0e3802e9edb19fc3724f6b8e0a126a7b4c5ff0c9d1b363af86cc9ecf1d747b2c75f0d813d8e16d82f69ec304c418d47418e82171a7afc69d0e0b1d3c3824f5d8c5e181c3294f5b8e021c4e3af87129eb31d7c3a44f578cf21b4418d4f5589f605f27a9c4b30e021c363af870c9ea33d342f34f4f8d3a1b163a786c49e9b00a4015852e9e97074415a825e9e93181409884b49e8f0dc43224f458562097a394c4fd07be1102239c5150e9a1d3c394446b88d602dc23945458bd615127a1c6590c593d062ff838106313cfe23b84989e7b005401583e89e770acc12f4f39860203e40924f378bde0d4c1b683069e6b03d40924f33858a3cc635687570d713cbe317865d1e5b0dbc3224f2b817a030c01741c7838a071c2f34f2981f6124a793c4f908893c96030806e8e3f1d5c38f4f2381ea049a790c4f908913c7e3178ade9e3b181c307857e9e37304426b8c169e3317bc0fa854c9e2b02041e18f149e2f0184075806e9e2b10cc22c84189e2707fc0f5802e9e2317742e78f0f8a020ddc3224f0d8a021912785c2b504c11cbe3ad872e9e1317742e78f0789f21912782c61f1e071934780c7491dff1d7c3ae4efd8bee188277dc5f90c413be62428487005d3bde77b859503ea28a277bc1f103ea255a77ac2e106fa0d8a779c1c90562086226dc50308f6136a778c46107f5) (ReplayFast.packedGroup 6 0xd6454582f50be6407235fcc3104ce177c2e986bea03730c413385df0ba6406c35fc33f0d7d406e2ef901b06923cdc52a501b9862406431b85cb0bb618cc80d89c914aa0d6454585f3203e076c53e8547047a0ee280fc2f5203b1b2c37687550c41406e2e585df0bb6174c1a2834d0456151c2cc8b1aa033172c2ef85db0ba618bc546833f068a087411585470b322f5280ac36506ce0b8416e900fa01e40547ea8bf31902405e11d823518fe09a463c5015990630246188c69202a30cc808814118a14056137826b194208c466d500fa01e320c809cc31028a31a2618c1991861404603e863101ee05bc0b0500f8c5e40347ea900f073e06740a28c5aa01f3204804c34d06a627227ead00d0c5e066c7ea9009073d403615d900b855a0632804cfc50c6e172c2ef8cdf075a0c245144fd5833630c42ef85d30c5e0af40c682bb184a0e8c7ea83409fe30b841c183649fb70aec7d2c45b0b691d763af875d1f053e3e63e858d19113c6e78d8bf2992f325c15e86370c5e18cc7d28fab192e3e3c15e818d0576177c2e9862f06220d040ce839f074a3fc47ed80e11ffa401e22d8d189ffb18bc2da4ff388b6032a7f8c295052e32ba7edcc3105821af43a386b11fda3f4c3178fdb04163f8e2a785b09fb73fb43178c7b0b6a112c7d18191197d3e3e15e818d0c6e18cc1de8f8e9fab085c2d84f8f8c5e0e6c10b8f8e9fa318bc0ce832707453f1e0718ffc9f8b03dc7dc4f9f816602e47cf4c439886050462e4c97992e3f0e15d862f184a3ed606385b4984b18bc6124c7580c6067463a4c97857a063263ac32702711a5616e8fc28ce7096405686730d6d19a633486951851307e03f82b304c2099413381b91f89267e318841d0cda108c01980888d6b02b4340cfdb1f4d19c63a386b08cd309cc1358c9684db1d1c340418d800e32e413680071f6a19a40c6826d1a4a337c00385db0ba61ad411b82350ac6267c11a823703aa017c14d86310c5e0dec3388d2118ea307c0f68bdf10ea2ef456c8a270b463f5c16e814d1f870bd47d9c1cd06c932ae3af86d698eb348463a8caa9a4315446904cab9fc62ff4652c14518c11ad60c68cdf000e349431b85db0ba61ad42b18ca5194e32ac63a85510512325c7f18c1e994b18dc68a8c750512307c1348cca98eb0204318862f056609940168421018e30961cf834d0745267e4cf8c6e8d6b090435a499f828a304235ac26d18da0514606467181b2034c7e88fb117d519a60038cb9000e174c2ed8d25031a18bc35a839b0bbe09b41a0899f0ad619a4338499f9a2a31d431880810c5e267c1cf46b58d6a06341368007184a3452649c0c7074530962ef85d319260d047f88c2499270d346128c758566332a612c631010218bc1d1899f818e266e210802d04ca332a35ac00704da3ed40038d250bb6174c3348563197219c66498d208cdb18c4040841d186e10dc68c466984da001c334899f18bd19a666f80dd046e01dc692829b0cd209a4652418d99be03746928c2518ea063422a807919be061c3384669837e017c31782590d6a1adc334866d0d721abc7e182c08ce3017c14d862f015a1a2c34786690ce21ae4358899b1f4d334e7c0861e984b31d4612818d00be349422a807919be0a6c7e38fab1f66061c056868f0ce21ac40a28bfd048208d46698c970aa206ec1044fb39f56033406c80d317fa30a40308fb29f8f31d4612818d00be349422a807919be0a6c31b82671f8e0a2411a8bfd01b2061c7eb4fc79f7e01ec1338c75031a349422a807919be0acc13281b9030e3f1a63acc25031a349422a807904da337c0038c7518c201fc159826104ca099c01481b91f72037462d81851f8931d603c829b0b1a06fc63a8241046e2fc462e80d904d2096435dc6b70d760b1263ac5db0ba6158c63a8c938aa22f6a612c00704da3ed234ac269184906360038cb31a4a001c66f826d031a32bc62f805d08aa01e414d80dd030e3f5c1348c93046a1a524cfc2410d2b05145fd418d98be017422a8079053601fc159826104ca099c0148fb918f60634342c0dd1fad09b60038ff3000e09b465c42c38eb21a12136c19d18621a541368c8719963f4c69281bf00be337c14d862f1a2a3f541618d2519be18c431785a10b3e40247d88fbf186e267c4b980d3200d402666f86310c5e34645e18ae101c2401e0a68fc49fab34942a88d2119be0a6c317826904d6329461b82391f6234647e884511faa167c1298ae09fab06fc02f86310c5e2efc56e9009029a19a405686b90d1e0b1c33883a50d620e6c1888fa684db06746188c871a4a332c2c6800704da32fc3188fd484db3494665819d18623f4c66f826d200d402634586b5015a053412d5007837e017c2c6829b0c5e0b0e12c86b50d6e19a433686b90d5e3e9c188839b074a0b0a4cdc3111335401602680a09ff33fe47fe4ff380fe0acc1308ff31f7e018c800c04300dd3fee03b805f037e3f947f7c2590d5e1d6435b4fdb9fb61ac27f5c05f1fc91a5666f900104da1a527f1cfe317b51a56802900100ee001c7f685d30bb615ac0ce8c311a4a337c14d869518f606fc7f286ad0d5e19a433686b90d6e09642c68c891f62322c0708fee8d2b4004803900500ee001c7f685d30bb615ac6928cdf2012402c34a807b033a30c414d86310c5e3fec5ed8bbd15b22f7c0498ff9013e)) (q (ReplayFast.packedGroup 6 0x166c2075027818a16d2812c58d1991408e152805b01b202b4812868a8e7f031c0628ffc8d671d6c39f85c68d13021c34486b2a04306fc1af826704ad404e318862f20260df41c08aca949b18c43178a4d161e0e0c54c4801818a02e40dc81bf1001407e0198169010d32b666a82771959406e26b8cbea03301dc6655017853e0a5466d501588ae3492809c6310c5e29dc1bf8a38a01f05146188c6ca013114c05650058c5e0ab437c5003833a0cf27f7cc9b198a1a6e03f869a9fcf0c9c4db4fcf9f9e324213bc1c304ed3f5606484709f9f0d7c66a4fcb83860a3213dc07b04f609827e1c2af0b693e3680180ac9edb18bc7e54f1f80fe0ac213bc07f04ee098a685c5db0ba6159a650c47b0a061372642c62f0336316e156839e93fb066c1a2490f9f2203dc0c0472586fe0ea236cc75b0db11a2639286888dff01ec0728283200919de33b86fe8563072415882649173243c4fe81111171243e0878113121d314600a804303020582550c7390d212a3623c8f8c936f18bc1d6839a8ecb17cc30f47158eb61c523a6c74f0e991a4e34980ac8e071c4439687648dcb1d6c38145cb82820bda1aec2dd05ed0946128835d18b61b942e58d029003099466445cb986218dc31985cb1002321431b85df0ba60d1419f82131f9e08741a6828912dd172e64286370bbe174c1d2896f151a0d1419f82131f9e172a372cc5b19061b944db8a8d874a2a346288f1e936f18cc31b835d18b6320c372880187722a82372c80106ba31fc62d8c83053209442ef85d30c5e0c441098c7b067a0d3465082b519220e9c3728b2a92df18bc4b789b706fe25e2650c05f18fa3f4c0df8fef1f4d200662d835d04a218dc3198ca107722002650cc83190a18dc31786331f9e3284685896f136e0dfc4bc834d0769342e31b8d0a9943320c31b8ca11a170a2410e8c8095432a345504ca18c5e32844b74c858c6e01fc03d828d0f3531a602f8fa7040e3f9c63e480198b631ec02f835d18fe320c14c82510c5e06241d380dd1542200459582c11f460e0c35e844b0e8e1ac41058ffd0b4e324262dc35d0c5e40340c68c5b1f6a0e7a62dc35d031a18dc3198fc30779172e10e828886bb094431785cb201a0d740cd8c85073d0d7612885cb0c5e0d741cd83ad19010d761288c8504a2172c80685df0ba618bc1cf819d18b631a41a0823b06b931a6806862f073e067462d822506b9172e56e862f0b96320c7ea837f17c9172e56e85df0ba618bc6188c6904460d142e58a8d059e32864db838312c52a363178a8d06fa0e0c5954a8d8c5e2a341bf8a548b97176c2e58c69045e08f42a38c310bbe174c11183451942342c7ea8f6d0a6a29f27b6cadd057a0b847b683649fab32145934f6d87521b5e7b686d6990b0b3c4d94c6998622b742ef85d30c5e0cfc63482cf136e32144b14c698bbe174c19f8add0c5e31a452a8b2b190b0e0c6764c698bbe174c19f8add0c5e33b41bf837d151931461c08a409653086c19e425184a22b72545cf8105e91b963248c8c881b153c2d743bf833a0d02128c5df0ba618bc20686d70ebe1b04128900d077e1b9461888830682085c54585b103192a2e2e585db0436089c2a38fd51392076c5e946e5877e320235fc5fd0a0e193a1dfc251201a099c7d58c251fa2066c62d83bf18f9094635f8251081a1b5c3af86e51516336c594822f19420ea48104b2984a233b2545c6bf04a2320c13382e31992103436b875f0d8209a480789c985ba0bd235fc25113921afa515cced043a088c650826919b52726188888304ce0b8c6648ced139209a466d823b202630224f2c66d1a090b8e03e82e2939333b403e8267194208d41178c0919b62724619826b1992070c13149c9986231a4808814318a1220e317900d0df3066c1d146bf86220944133862f19063eac80683a318fa067462d8c81077f405c1aec14517e5094680d825085c7098c1308029018a3e42128c25106f6103436b875f0e921b0413386370bbe174c31982e30df20dfc1df835d00fa30c419f8a55076a0b341308cc686bb099c63e835d00fe1afa37cc25106f6099c3178883203230c463e835d0d7f06e413143bf8b96176c31783bf069a0d441a48b2b165227942f9861f05ea15b40ea8547203d0efe2e585db0c5e2a3452a900906b20bd454581d503b617cc30f8a7d0ada151a171c25106f6177c2e982e3077d10362ef85d3202a0dec128836905c60b841dfc2dd06ba30c480c837f077e103410e9009068a2952206cc310c6e177c2e98633067e0edc52a43bf8bbe174c1df90091e6e0cfc4e443bf8c6e172c2ef89e514aa0d24183435d84ce18c43178c7d00fe098c1308017005a070c0e480b501920a4c15482b5084231e463d8c7f19223224139805f040e01e422a8c210d66029439284230d261be420683bf190a10f464580e1015a0e1c5f2425184a20d7451586bf06fe408c6409017043a08bc5f98c7b18fe016c06c8fa70d5a40963ab86b9058d408e63c826918fe3204810c5cb0bb608f42a3901f14aa29f40ed9008a03f0d341a489e503b62c6a515c35d06f618dc317863307060df45958a2b19022f5611783b89457172c2ef85db0c5e31e479b8269145631fc0ed8bd50a8e08f4640435d86ba406e1c186bf8c5e2f921aecc3106ba0dec2ef85d320320dfc80d81d50d7e08741a28a552012) (ReplayFast.packedGroup 6 0x2f403a845d1a2a32e415180ad0d161a343ab87590d061a6435b86f51002102c001800b1996095c1308c3704ce022a400c2a3016e02f403a8423084a109c6888c3704ae013c66590210149102622f86330c6a146c04686311a6630ec289880081df030c09d818f019202f403a802901de03d4132815302a20d7c2044fd18c5e40aa7e7c33507453f0e318842181021082659c0650556032a658c62f1f85267e317899e995b0aac7fe4ca58b5e016c7f74c3b8d1e1d1c3588cd500fe0ac4660837b0b06003402d8cad055206ec1328207003e00a41888313027231da4cfc2b90b691cfe68a8ccb089a3f3c68c46fd85320a8c658427b80b632e4665807f056a3fa2046c08d1a39095e154827a811b095c046873f0dfa402c681473f84ae1cfc4cf818d1a05267e39f800d0c5e340c407c39f075a33ca206c0810c62103239fc257011a1bf6317835f1a4a1924570440d88b203b4152d03108410236006862f011a0a9478f8cc9056e0e8c19a8ca4854b023466582a50566340a152cccb04ae349480f800d0c5e1cfc206858305360a941cf8cb1075a32ca206c63101020994016841f0846108422c826104ce40540c8807500b602b434587570d061bf42068c370872203c28284651a31023680f80810c6202340648421005a0a4c66582a904c6267c06c80db206a3ec4672499f84ae18c480f808108420f0c20e9015032218bc6928649101e117c570807500b602b434587570d0602040a5899e901f18d43178449013e203c3178946811b407c39f838901191cfe040800d019a036406780db0e7e099400f80cb08b2339413d8c3a811b095c1bd85830c62407c0409015032201d43178d250c92332c1308265005a107c046880f82962b82206c03301150236211826700b602b434587570d0618bc0468c37013e251a12bcd1d081a408c15a82b9055e0a4c06484d70322095c03a8fd11f62332c81a805b101e32e281ac0d9019e30b27e8c2b505720abc14980c900b633346708cbb01b2203e0df862f0b5e153c814850b15c1103681182b9052603243178fd1081a34640c8807500b6036c227880f197140b661c828d133709ac4cd5023a05a407e26b8d149fa3135c80f42579fa2408c12b50318042032a811d02320620aec6815031a05a40c2819c269192d40c67e881450dc53f467e88d1c8d6b34b403a844d2062334414e86b4a06334b4226807500fe098460f82cf19cd3f468118d0305763f42817c45d0b693f4626b8fd1205b11747fe4fd19a0a0aec7e8502b857616d27e8cfd119e9408e26b835f203f332c68a901780fe0ad4132802d0c6211742104fef8a9e40a27e7c45b1f1f18bc633c2b50b691cfe6688c29199e135c7d88ccc801b035c807800d190d1b8e63884d718dd103e1c4829f1a050e2678f8cca84af0514638400d98da103c7c78f1f1996403c7e9818300b60674681835f053e02b4633868d0eb21a6435b873f029e002412b82671a3a403c2078f1f1fa6060c02d80ad0d221ce4371800d01660314692864907120e9416b4f8f818e0314686cffd18ff405468e4c67881e3c7c665819d1a060a7c8078fd30306016c05686910e721b8c39f8d1d1a060a7c1af8d250c9206a41c44a2b828a319a4f2c6490a26143a494c4ad09a110260b38c4684b709447c78c90801b24a466f400b853e0d7c005800d02a6102412d49298c6618dc20780c70c5e03142da800707723c7c49489e5165e2a8c593825319aa33243248cd093cb3c7c1d38a2b199124a62078f1f018e18bc06285b5000e24a431986370772403c0c1805b0c6a31fc1d389e51906020c0b4817d051a229263fcfd30c5e3e8c5978aa3164e168c7e78d0c93cb031c1d38d0d18fe114422a89e498ff403c2078f1f1fa6060c02d8fd698671a2c056499b874e0d7c4b44929a02e0a64664440f818e031431785b5081d203e0df902890030d7c561440f98da067420785838b060a941538cb48b0733041518d0c881f349468e80d718da067431b86310c5e18cc49483b9081e203c2c18801196a32ec6588649186520064cd86330c6e06741dc80c5017218c431781b9037620041328fef0c923334619c3a709ae2c3a4cdc4570306016c03a80ad0d1e1d1c358868b0eae1ae43198637033a0ee410383111336031405c8cc919b6098413382c49337192461983a71336404a619c07508ae18c43178b0f2046266e26b8ce0901f18cc31b8c6d033a0ee422b900f030618bc63d8c8318fe19241d3880f2045103e636819d1252115c807818300ee103c63d8c8318fe0e9c8114929a01e321c22b80d70306016c03a80ad081e160c34887390e461a2c3ab868318da067406280b91336192449484d7199a098413d8267203e30e24cdc075018a02e4664826104f6099c80f8c329253060c06380b30a1e1444289892908e2333a494d00f018a18dc31a86310c5e09ec0be81ab1251160e06380c5017218c44cd440f88ae035c0c1805b00ea02b434687590dea1adc34587570d0631b40ce80c70172103c2c1845f1f6230dc0b4899e8b0731b431986350a3602e4063819d08ae060c02d8075015a1a343ac86b70dea1a4439c86e3081e1a2c3ab86830c5e340c324835f07122b440d68513133d103e03a84570b0632d44008d0509ae163420745838c5e19241af858315bd40a67d6820898db0514636440f84b2))) (q (q (ReplayFast.packedGroup 6 0x1a6413d84d7133630f213dc63104f51a663188c2d19ce05a426b88d88d2318c46628c2919a205a41d384d711d503be001863117fa300478d835f04f5002e0058061200203ba346c68d19ca34b406e90088d1b113406f80ac8d17038c7fc41b1874e135c2898b0481df18cc31b8009077218d4222817d0c6a18c4319851b01de0d7c0d884d711b22b0c0d68a9881df18cc31a851b198a30a46688ccf084e0e9c2898aea8017000c5fe835f01dd002600480b9018a02cc06381830016320c6448c7b00f2017c151868b04b6324413b825704c2115463c8c2104ce00ec34680d100191a36211842708de322a345c0c7196106c661e8d2d02d2109c46a40ef8c6618d428d80030c623c6c60b8c130a262b0a005c00b00060a7a005cd150ba618dc2ef86330cda08ec19e83b702a61a02004c0090006214a004cd031a2a002403f82a904c2002c33685d3047e06c42ef834501de1a3434540ef8ba6176c2b58cb90c6203bc5398d211a4903be26b8d331a4203ba0d8c00900fe0aa413281b10cdb000c606400b990e340c03a800b011a002403f82a904c2099c132825704ee093c7f6873f0cda06c468a85d30bbe0d1403f82a904c2347426b868b859e1a02336c0030cda30420d8c029003e177c2e981b08cdb000c5fd8c1317ee2fac151803b084e0354006cf8d01150026004800b8d6e002c641400980060024006825b19960a7c2ef85d3068a18bc1af866d197631bc69583130dea291a336c35f0bbe174c1a286310d161a44563866d0b1a0c4c66046918d161a3626b86e3062632fa345c35f0c6228e452084d7081f1634699429f853e30220a7c8c10702234a077c58115050036006868b191100360048ccb0bbe174c1a280ef1fa600340a7829f847633b20a7ccb1011a0d7c2ee85d3097e3fb431a86330a360a7c0a78d14853f18c451c8abb197e0c4c638414f8896135c3718cbf081e03cc18980df147602b434687590d3206ac0a7400d8bbe174c1a280030c622fec5f88c091e360032004c29f0012096c6818d1506be18bc692858d15be192468e41b1827208ec19e4009811a03bc0d88c8b01be002465841b19962023414f80ef00121a4440781b101be103a407c0df1a4d06c61af86330c6a146c31884d703622b0a348c0df1a0d103600180df18250a7e0018bfd0476331a077c0ef053e0a7465a40ef881a3322004cfed089602347e98003015a03bc40780090d22214e5f9823b19011a46681831100061a0478d823b19ea054e26b8cf88013112c7f680ad0d1e1d1c35880bd055e00246348c7a8013112c7f680ad0d1e1d1c35885df0ba6002419e8fa7196a32ec65f84d70d0100262258fed015a1a3c3a386b10d1a1d6434c80030d220d7c004823b040e2fea004c009037e054c80d8cba901f18cc31b83b7055e18bc11e87399a1616c2348c00304763022077c6910e721c8c34687590d32112c6648ccd18fa333c66884d70a26143425880ee8007403c0014801990a40141d683408cdb19b463b468b98fa162412840038006321a336c58d18c110361518cae858f03940c0408d88b632c2005c193032e31c46188c8c8007035c001808d031a0234005844b1fa109ee1d38a98811b340c68e808d000609ec005844b058e1034345835f1002093c31b86310cda3ec4135828d12d5200600584531a291a2e13d8d188d03404c52642c780160b1c63f4583874e2932205c44b1f1d0b1e13d90071f1e332a13dc801001500361af83131471002e001800d031a09ec35b8d03001a160c03a805b015a1a2c3ab86b900160234318862f17862b241bf82c684f7340c78f800d1875002e001800d011a18c43178cdb19d2002c673400d801a18bc13d82bb0746102c1928cf28817000c66f800d0c5e0aec1d1831100ea016c65c8d1d052e064460f80ad0d02332a13dc08d0c6209ec78f880f133d09ee35b840d10a601d4317827b196a3e3c14b840b199109ee2068299011a18c4684862f10a616bc2a7807500b602b434787470d6209ea429c07500b618bc06486b71972340c15180ad0d1e1d1c3588fe31972016c7f2827a881b000c66f440b837e3292204c6310c5e2f0c5df859f1779000e00182ab0812112c686440980060aac006862f08120e8c19a8c6c8813102400182ab1e3e0194046800d13ca3ff42058d1d10a62172205cd071a4a03b4206840b0195214e318835f14561f9c429485d8c6218bc66a8cc9199e1924076885d0195279666589e51a063474515c6310c5e0d7c3248aca93cb401c6924853819603b4697440f88b634b2204c1850812000c006862f055628aa204c4091a39102e2058d04881301d402d8003081e02b44298d030d221ce4391808d13ca1022429c853195a000a429c00305560034317885314570e8c7e6833514552aee318862f15962b0c2838aba90a7340c0018f1f10a630ee04686311a4a30ec6688d0986be2b2261dcf1f0c6218bc3248acb06be332a429c0031e3e0234318880f88ba340c6658c3b1a291ade0c781911a11000e00182ad001a18bc407440b8c6201fc81288528007340c20580030d6d30ee1af8589158d000e0019006986f18bc7f1441d81021072001c0031a0520062278d1c8007000c205c08d1962102a001cd03011a016c00186b68deb192469446b7811a102e318862f1a3a3494005c6491785000e0c7844b0192) (ReplayFast.packedGroup 6 0x19bc00746678cd6003a32bc667001d19568068c248ca701fc7a5465180fe3d12316c07f1e75172e2f48f428b07014479c441981021062053c07b014d029603d80a48a8f17ac2a3430b8bde0c2a186c5ef0619106e040841a883f020420f421980ca0862132c07f04c9097e03f825e84c701fc131454d8c5e195a2a5c62f0ca51526317865089db18bc32a44e78c62139a274c63109d113ae31884ea89cb18c4272413980c604e209fc063027d028e03d80a2814301ec050413d80c604f209dc063027512be2f5854c881f17ac2a4440d8bd6152a205c5ed095d0c262f78308861f17bc18743078bde0c1a204c5e90c59057603e815c82c301f40b044078c6213b2005c40300150eee0328ef28767000c60843ad800630021c4c00317f90d860018bfa8563000c5fb427780062faa12dc00317e5095e0018c08841b000c60d41b985763fca0d8c0631f6d05e6332864482ef05e43218176830b0dcc144415382d2059c6ce40ad877618f41d9400b8012177c2e9800b18622002005c009001626dc6408009001626dc156862f07460a7c06385db0ba602b411f85b5036102b600489b702a5002e00482ad0bbe174c317800b068206741cf80ad059e3eaa056c0ad0012002c0dc818504a20ab42ed85d3046208fc10685631a4a095c26b840884af32fc6688c3d195234c414e826f0aa23fea0dcc5d30bbe0d043458009033a3f220c2c63500120ab431785d30bbe002c1a0819d073e18cc0c28c8d18fa096c610808d088a322c28d8513084e2ab412982cf1309061600480ad055a174c2ef800b0682067418885db030a08fc10681b18ac610246924185855a0614317839f09ae32fc2078c3d00be023406886b4815b0a7c005c00900f23f9c7ec80ad036208ec188800b04a202b400483ad057a0dec00186311e362ff45848ac706c20ea4373875b0d860d242e58a14801702b40048fe71fb201e400581b184ee095c7d582670476000c5f98f1b17ee2fac079803b02d2034404381510d06058e3ab869680170024156862f075a0e7c05c8fe71fb208ec0018bfb17fa0a742c6800b183902b60048fe7000608ec5f8406f852e034c7d3826b0d11002600480ad053e01bc059840d001101be1c4806100fa18dc31a86311f7a058c07b806f0301064e03980d304e600ec04340ad801202b40c98003182208a465d8235194e06ec68286fd186231bc02e8313040e1ab43ab86b90bbe174c1a28ce10292094431b8633077203741d38a330582094c13382e31999064e1588229046a340c3198637077230c40dc85df0ba60d1403c814904a21bf43408407080a160c34780c503261bf461881b90362404434641b1881606c434883a70cd23e8a348cc2d19363314137803b00191a3e61881b90dfa160c318807d02c603dc0c986fd186206e4346c68d01ba0e9c7d1826705c605046218269188d1a360a08c4a8b0730c46318c5d031203741d38fa304ce09a41718c60856301e40a48251186201f400186370bbe174c3198c0918022fc414c805d03260ee406e868d074e0b8c1588267068a3e8c20385828d1b30c40018bf10d1a05045f7468d80062ff4600863720222fac146826b0b1225ba056c003015a088c1128c04881f103c668429f80063012056c003053e002461885df0ba60d1405644559fc233fa056c0ad01d210367928389808a01f431b86350c623142106c62f0e7106e602e805f18bd02b60a48251186201f400186310c5e2fec6088bf100be0a8c03c81890626002c60e84550b1a2ff4171827704ae099c5fb8beb01a200ec006840514ee192460b400b80f2017c00182af011a304c206844d015a1a3c3a386b1001608340dc81bf04ca2ff2005c2af186d0026001800900162fcc1148c8080170024001868d00123c7c31b86910712002c114821f051233d41af863119b233e426b896b04d2327a005c38906be1a440048f1f00061a64005821d1809002e0018c010c6e18c45fb828900151a660018f1a87130e24004469180120894001822318091a36604822919d9102e06e8f9c84f701fc7854009990e0024681418f80923c5a005c26912d50026319863700120ee4005818f19c20e9c69480031822018469586370c6a18c43178649161e2a9c0a588f71fee01bc0be418f8012337c319863700120ee4005818f04c2000c318862f183a3c6c60b83a70c922c3a0c7c6330c6e0ee431a862f02fa0e9c0c7827b00be20343248cbe831f0e9c13d8455031e30f40b4858111e109ee3188d33187e135c0b488ea84c3010c0718f248413017c10441b180fe18dc37b8260831f1bf40c780750c6218bc26b8649161e06cc0d7850f015a2a84391400b80160ad403f826104ce002437e818f00ea06c465d8ce100be0e9c06e840b1f4506c6004800b056a18bc7da863700fe0ad4130826503860a440dc801f04ce102c319863707721bf40c780750c6a18c413d869101c6032c22d851b1fda1a3465e81b1197d1a3603a818f0dfa1a3434787470d6218bc7f182088d23000c5fd80dd00be0e9c7d1427b800618d4318862f0c66300467380e309ae032c22d851b19ca144c5828ac306fe2eca077c0c7204d002e004800b0006304431b8633077203bc071804300063c9460840ef999a338431b902c8017002c319863700120ee4077827b00863c5a13dc6370c6a0a340be869106be)) (q (ReplayFast.packedGroup 6 0x307c0cd865b0be20e946308f1b8a36210c2f88cdb0912307c40784c1097e210c378845d0e7e0aec31785f101fa25ac199874108d2039c42385e70bde19044cf812b0032106a423c45d0796106a421c65b0bea17dc2fc85f114d6210c4238ba51e362e642768549072a0e5c2d580cb175213bc2fb861b0b2a26642c8859317422d94234809708920f7c2664f1b8bea17dc5d285f914d63cb41ca8397108e210c32d85f10a9216ac78d4f2d8be21cf278dc0cb1752164c5b284691752134c2ca8999012e26dc7934f178e7e0dec78b8f1b1b6629d452184ef183e05241b24f1b8e7e0dec58584ef183e05241b28aa29e2f1cfc37882bb06f63c6c4018b23100e295c2d5839701962c9c551836306ca094c0a4814b12f63c5c4794f1b8e7e1bc415d837b1b660e4c54287d70fa6290c2d5836306ca032c54482530292052c4b288cd1e2f0ddc0498f549e173c2c087811312193c2e45a811113f53bce30785489ca7120430c85e69bd3198c7964ccd8b7a16fc6664dbb89f6146a6d9c613071e32fa6ccc489097d365e1ac8d289a6705f40bd804b014934c628c8f209a5f0ba408d830c9a5b0ddc04f828c814f013c0534d2b8c1234a633084089a43348465c4d27880a3aba692c07b00fe07ec1474d2180f601fc1678d1d83da0a2a68cc1ed061d34560888f7a9a230db41834d0d84e636ea221c443017a02bc2384ca9817a02bc040807b1951171e2e386970931342e2808444903b166c40e4d0982960d92683cde902d2365a682c4ef19b51e6e3a58f7f06b91e4e3cd87929a07044c67ad01d05ed1e6e2c9879a99d307c41454ce785b6043c17b4ce586e201ec03e8f5499c30e0c1ce4cdf8e963dfc4e44cdb810201f42744cd98ada151a40ec5951039335623c849a998b020403e84f1198933463028f60999f11e40898ccd8936332e17b8cc98d621c2a3a3c07b0046004c03e874702ed331624184ea998301ec03f828e997f19742764cbd8ab2179a658c373196132ee65d87db06fe1f1a65dc37d0706204265cc87d0b2a1e7a65ac2cf051921ae435859110f932c60f6828e995b17e46564caf9eae1d8a656c31b0c4219f43aa4bfd8bde2ff2654c4710889329e040807d091213aa652c5f905c20bdc64fc6ed0635326e01180b9027132460b581671b651b863708762991b0dbc6194c8b8c860ef2644c5050fcd12ce02780a483a316ec2e084b2839f073c0e885e68caf017c0dd8656832f0a8c0cb8ff4990b066c0ae4c838bf6193263fc0471e4931f62ba8b5698f726ec2cc8bd898f315cc2b78b528ebb1d743a44c7780aa1cca638c427084a366218fce511ca615447144317862e16fc18f4c6f80a204aa636c65f0c8931a60818f0498c701540174c6187320e6c15d8c5f8cb6152262ec52b0c2e179a628c2d306de025c1464c4b85ca0dd41844c4783360acc1cc4c4381ca029261fc3831f1530f62808c3b813e060261bc2ad074530ce16783bc986307b41834c2d8cc21912612c4f70c8930862f98a8c983f1224273412d81ee0572094c12d002a04a21f8c09f05210f9e1f3801907e13076027843907860fa260dc5d50a8d305e2f1840c9827120c2054c1183f60c32606c3df0815302630c84be980b0db40fa830e98030b6c1c0831a97fb0db43224bfb85ca0c2a5fbc36d06112fce1ef840c97e31b6c362835c97df1c1436d4beb8a5200ba26fc50509bd2ece03a8079145611e47b58716961f0acc1cf4b09823e102a56fc5290a4e00ba565c48309c92aee2eb84e4955b17ac3224aa182420c32541c2bb0b6529de3478a73822a05b2526c2dd06d1291e3a68620947311742d94a2b88f2138237cc2b30df1285632184408cd71a2c33549e5809e028a4dbc41d08420f0c790406b807203641fb806a933f13ec0c0499b8086028a4c2c2af12df116c2d9496b833203f40ae48d5816e02d42da48c18206057242ec1990271214e2a183ea901f122427784e4820b05740af810509c9203629785e6900313fc322475f818a16ca3adc2ad05ad1d6630985488eaf0dd4183474f8de60fa23a3c12b09fe05f23a2c5d508111d0e17283068e83018c0ce80ca8e7f184439ec65b09d91cee15782d688db0324236473989fa191239bc127025a03e418341b9833a018c0dc47338de60fb219bc3370666179a396c2dd06c51cae14386448e4700b41f5471b857616da388c02904011c3e08b81e5005d1aee35d83988e13071c10046fd8bde17a41ad46fb87360e6430886bb8576152214ac19d0361096614a86bb04b11bde34f85c68deb039c21e80a48de70f1c1e285e68de3196c377c6110a911bb636686c08dd7034c01d82730dd50d0e09d861906790cee19d85d906851bae0398fde80df01cc037400d80e60032371c05f205101ae02d806a840f017c103408b80e6022a047c073011d096603b825882a301d40a8408780e6021a105c05f0415022603980888dc31d3c3a046d18e9e1c3a365c74f0ddd1b0e3a786d0801f1d1c00746ab8e8e1aaa35cc7571865195e3ab86568d6f1bb437546b58dda1b82358c6ed0d951a8637686a08d5b1cb439546a98e5a1c6a34fc72d0e211a5e39687088d231cb4379468f8e5a1a7a346c73b0e6d1a2e39d87328d131cec37d46818e761bc2334c75f0cd1199e3ac86668cdf1d6435445c78e8a171a335c7430b8d19a639e85c6801f) (q (ReplayFast.packedGroup 6 0x77a3f5c4fd08151da62e785c9097d19fe23c84988cf319fc325444f8cf2188a061c23d01850f462f58de8860715f426440d181a20fd41fb8ee881a33b641fc8edc818708bc2a3406387ee343a008c011028e018a060c5171059018e030801100c602c60a08d4c80cb151400fc5e10815004606180b1002211c400f405989a2133c010c4fd0902102a00fc7eb00223bb40308d890a26217a008c7eb00c235b403287eb00423bb4060806100b2007c3ff80111b06350c0688d8d0c560f4469d803d089e0c0c7f58871047a05947d18d6704be0c440378d64889f01841e8866d105a018469d8d831b1210bc224881e87a301840318d4d0cda030405f83d1105a146c6c486630cb6113c06f8237047a357c6b381bb0ed23fa2416c5190c890346030866d07e6362428c80d11a7619141e8cfeb1f99034603083f31b1214640318d4d0cda030402c801f00e6034401e864506063d547f58871098e05940b88fa304be355c1888d6501e60a740df82070d5e0b0c33383d10111004600e80110a2e13dc27d812700c23e3c6a247ff80c2007400885ef0bda04ac5f640658fd601940308d608fd7019403187eb028a38a23f5c7eb00720fdc03187ff105a20cc42b4871803a00440924857828a38e2419c0631f3a146428b80631bc618ac00180c1003a004400f8fef0c8a0c0c7f581251f9a08f40b28fa304be0c44717482d90fa1ffe3f583f500c63f42045c27301151fae01080631f791f4629285448cef05146f344658cee1192010c02120111e660dd8206804301843368f17079e018c010801d002212b41f483ed1fa604ac7aa90070c7618a4331865b060a133480785470ada08f4419880f183e138c21c84bf052217c430a861911161e6431188848f331d2c3a886d90dca1a2c3cc87d10b82148424e882c8fa315542cf887a8f331e643ff87eb10e21f4441dc2531de920ce42b8f17003a12b4008812b060a00841f683e900c219b47e98629099a403c2a3856d200e196c1e7883310763f8c448500f80c6402e2f085d5097d20ce78b80610cda008400884ad07d23f4c3148885095a17cc5468832a01301840318d431bc705146f15007925218a47e950058bca176425f50019a2e0fd46874feb803a00441b9837702491b8e0df86e29f5b0a747f54769852e061c02c8313074e081c3b48fac8ebb1d743b24fcd816200447e64ffd807600327fdc5f91ff3334c7b14fd3895a3f4a7fbd03307113fbe00e80110bde17b40954fed80160eca7f4c39f1af53f9e80e835c9c9f05147274fe39fc6188a7f2c74b1efe3d8a7f1c74b1fc31b942504fdf8c3a19a43a44fd98a4a151a7e9c01d002204ac0938f2d8bde3cb2348c6910ea538be0318059028a36a4719806f1c5d3f460a28e4c8ad33dfc17d45658ad217542b24fcf828a38da7e6c17301413f26748826b1d3136be0b581671b5d3ef60a28e489f6f1204606c4fd18193ed62f9864a9f4f027c2244837837620da7c1c37f1f053e8e181837106b5352e7bf82f48f371e6c3114d419a9605046a04f8d9f1a35b27cec1451ca1172e30385ca9f1f3e3c1fa8e0c9f1f01846a14f8d87ea3ab2694c60d069e34a27c5c3f91b153dae08984a09eaf0dec1a24f55803a0044093837502553d2e0a281471bbd353e6a781411a893bb60308d8b028a018c7274e859d0a3bac2a88eec9e8b0e047b48f4387523cee35b8766987b0ddc61e4f399efe0bda393c7271e9137960a281471bc93cb61ba8f0c9e3713d43224f1780c6018471c81451ad93c460fd8d09982e0c1a5f7c5250acd1c9e386872690fb030c05884709087044c7bd4837852e1b8a410c5e10bca074a3f7c10301f205ea3ebc2b71f9d1f4e309854a8d2701740ca86928f3f122c3a0c3cb0bcd1aa60b7812c885317d42fc865b10861cfc37882bb08521aa456c87f30fde290c2d5839701962b742c98c6115611aa627c85ba8b7f164c53145bb9562164c56e44298bea1d045ed88430e7e17e4378874115120e5c2dd837b0b7e16f42d58bbf0f3e24fc0a583650db61b7c38286a909c21f4c27b84f9172210a45ba47d38e7e1bc415d887b10fa032c32d85bd09822e442148c6116e910a621484988f3f1cfc37882bb0b5621ec43e80cb0cb613ec28d84691e221e765ba859b13651d06421873f0de20aec32d85f50bf216543a08a850fae1f4c4b285ab0b26298c27c879d0726066c52b81a9119a027c1bb817c8f3b13e478d47418e8213dc27c84fb0f3a2d8a3c4c59316e51d0642186f10cb61d0422d851a8e83210c260873f072e16fc1bd85950b761bc415d865b0c5e16f479687410026009c03d879f10b220dc2c98821088e0f3c1f685eb0c8a12641bb87010f1232ac68447418cb6210c39f86f1057616ec1cb838f0b2a1d045f7851b10861cfc37882bb1e2e13045b18f110f393c5e2c9881e9e23032c073880297df164c4c54b638b262d8a401c37702fa267c07b8f048f3b210c2fa85f90b7e16f43c281110352126c5f78f168f0b164c48247418be2146c23480cb0e82200c3ce84bf1e2206a43c24f2d8102108420e80211e37032c630c4690a3516ee421873f0de20aec2ce837b0cb617e42df85bb09de329c60f880f0292066c201845d06ca1b743468c610b2a163c2c9824f1e360e643e9896514c631440654c618bf231845938db315113186421873f09de) (ReplayFast.packedGroup 6 0x11741e48420892700b424950c982121282650c47b0a0643246504ccb8226332a888c17b02fa443e025812aa21b044c84a4f039e061882885c59d1351442615a865d0a99441e080813c8e4f1c9c28a50c5a18a136a882c48b0bcd440e08e81ff06194406204860b099543fe027817e9e9311ec2818f48a1fb15f46cb50838226420a87dc11319a943e6108856694c3149420749899312166c2c98962931329842ca895e92ab26244aa50f7802e00b41f450f5972216544ca50f38a02006404d83e320d143c62108444a1df17cc2fc85f5150d43b609d833aa1d714a40f3840ca1d3107450cc45d1351283e2b38561042a16d2502ca051432140c5074a058a0e14145024bd597aa0eda873c48120e5439603e807b02fd074e29481d2a0b3107482c84bea0d341a422350e387be43861e1841aa1bf17cc67a50dd843a10223cec79d0b2616544c550db977e16544ce49f597c616544dc498d931a27d286cc59512c9435e30b82170a4a15e42b14f7588ea17147ba50d5a1a22f2a869c5091f693d0e82583811e853dd67ba840aa1a316544d250cf8af61022695c57b1a5543363078870a19715f42e550c98e2e1b447a450c78786107a862c6d10e2d26a632c89a8a1872f4c2ba8b58a1832f4c2cc89b29f033e0417d50bf8ada151285dc139097d42263a58f7f211242ec2cc90bd99ce258a85dcce714f925e62cc8978a173185c29685e6a16f012c07280a0a16713f485950b59e4a0932859c09b07c21122858c2db19e92fb616d810f17da05b2857c05307d542b629481e70a8d409e31081d5204d42ae30a85e6a153084429681d2a14f04c471c483781ba20da52fc59314bd4296278848321470154850c0510815263e23d898e88e711cc3b24f878a023e1a84fc113093542762ca89508c97167c2fd864aa1370b6c3598f7ca133044c5b550978b9217342b0509599961282849c5070c9542462b986210ea21a2c2aa460385b6180c334508f8a42167c2aa4beb895e151c1f18bea9713264484785991711423e2ca8991932216444c9508d8e8209d41d4508b8c2e0d02843c591210d42264518599126941d683a8efaa10f166445150858b22165444f50839996210a840c59513412dbe1a884089353181c2a4474185b60bd21e4c3c90e8126362c98595131926262ca85931299261e4c389a90b32165c4c449a99352166c5b74b778bae139a4fac9b50b362dda4c3c5930b2216544c3495592aa166c4fa507f822a2daa83ec04d01452d862c9859116c140fe15e828896d7333481f4b6996d22f142cb8b6a96d3164c2c88b68a0f70f2c297507988b2106a7b9c61309d928867b9849e93e727cc510859713e927ce2c9859113e5320e2cf8c82a0ef07c4144507585b62a2a839c62f0c22179a838c45908e141be1ae82f705b628f2836cf25048d40561b790149483188c3a58f7f06ba0bdc16d8a40a0d70464017439da0520e727c0cf810c4541a621084590891419e0d588ee961313f41f08b08a0cb1b6c523c5f3148d418e1b78c2ca0c303dc092505f96b216445a95011a0222f8a82ec6591f79416e5af8bdf0ae22f6282cc0c70271415e014802b04ca03242105041818a031c820505583360e7a829c14914994146015801902552ed62cf8bb4a09f16445ec4a8d8be62a32636c5e918d94136245802e951b044c546504b8bfe0e04326504987961082779c65b1de5411e32e85489fbf14842fa8fdea08b0dfc3b28f590e59410e1ae8f810ec94106132802d084140fe310903d8e963dfc3728f10a077171424d503983aa2a2c3115037891a40d607a84be9fd715f47f547d18aee1f427f1c2cf1fc540ce304856096af167c5ab50318b3e2f22816c59f171d40a62cf8a26a04f15a43a54f5b891a179a24cc47914563d6c24c5025891a04d46044af38b222bca588c5911621408e0888a8ca0431724322467b8cf61282616c5e91859073652681cd1391407e290859f0b1d40761bf8abea0370f5c79f5015859e0a42809c5790a8d40462c88bd6a01f01542244fe59fca3bea804c1fd0819401e6fd8e070c92380a7f7c1f108191e9e00887a69fd707c42574fe983e2151a7f1c1f105213f4e7ce8b269fa316445d04fcd816a02cc132802902b93ef630384ec9f4f06b45964fa39f1e24fa7cec59116393e5616882909f1f164449b4f5d8b222f1a7aac59112553d3e2c88b8a9e2f289c2cf8a2e9e233dcc24d4eed8e9a1a72729ca230b2228a2401c4fb100530fe2ff8c3e90a70154429470f83e61c3a037c05f00dd065e02f81969c5f117c068408b8076022a63ec5ed1ca515be2b78c7c9c5314047d347d7833a1f5a6f3c3811ed1217607e885c980b0d4c6024c8780ea321a6f1c63102c200ac0af80c70842066c0044d6580c219b23e9c65d0fa534961b98d249a8b19647ae4d0f883a106c24183c3081531e603a807714992fb67a782f697c315f41ac85ca8fa70e3c3e94b558bc6159a5a8c5e50681266e4488bd30b2e2dd2448c5930b222dc2445c6010bee17f45f0488596aa31e45a8487d81c6266a43dc0451e45035624184e6801b0354228800c90e3179c379885f8a5a00ba419c5f31f2a192a328c1c90ca11d661cf8759073119be1b98f108b6306741d045af83820862103c5af019216c20f0c1bb040e078433786ae905b0124792481f8a0206023ffc6870d56))))) (q (q (q (ReplayFast.packedGroup 6 0x4382938c45908dd37860a28de084b7378c12d526f8b222d62936c0b3018e11ba870c45921c149ae0ae8ddd802a49aa6ecc2e106c935264ab835d12e134fe6ee8d491a7d34f66ec81451a7949ae01583eaa4d300b401582ef0de5499e219846e862739dc1898ea8a36b14942bb854681fb03f48da5265808a3cd2931c0450255498609f813d0166005479248e98a0e06cc0d588e8a4bf497c58c81ab11ed497e0d981a91265145622b84510a29404e2929012a4bb017402f831ca4b70984121525989de139a92bc0f5027949560ce813e9e73044c79c525389e2307a813d027095d494602a82008e8b0d5c0fa9251060e18f43a28546a4a3178c2a3524f822212827e0c52b0acd35060908c4a8dc31b8432747218bde3502286c50d02a23f04390511d85ca44726ebced31d4a375c316826b1d2919ae3358554a49b0e34056524786da491a925c36d03ea491a924c3471eed491e1a38742a48b01548d751998bfe4662921c5511d7532be2ff8caf1ed137760a381451bb9035627880d4a483197491fc3710bda200291ec5fd195e1afa91dc149245d48e61be922ea46f186c26752358db248ba919c1151ec548c616d91fca45f0b741b2522d82923fc2915c4f5185948a608a84a0a44f178c2ea8340a44b0b74334522385c20df418c5221803e103290fc1cf04c93f8e1b78fe2a2cb027c8b2510386ea440a069c6631b75022e069808a9f7b19647de521d89de307a0acc4f502b10b2e16982cb0195486e27b851aa433196c90bc4ef0a35332e42182dd199548560298f3d024d3ef6303854905763ef2909c37722d548460f88fd8a41f0114792520d83da0a42618c3731861482e30785ad0a9548264c2854ca40f04541ae520586e61912901c05307d13df62fb8f7ca403196c3178644a3ff0b748fec10f19e947ee20984e4a3f3196c3178c24a3ef0e4c1c880caa3eb2f8c2c98b78a3e70a4414782cb04c947c62828f68a3df013c0298176a3db01f48f5c07b02f947a603d8081088d479e03e808109d5479609a8340a3c70cfc10e8344a327461c8c951e18652179a8efc07d00f605da8eec3df0a89476e30b82170acd476607180a4a3af149c1ee8544a3ab46bc27551d3895e151c29383e89a93051c0a08d48a3a3178c2ea833ea39f0dc44cf51cd8c2e159a8e5c0eb049546161f29184a393120c2438f04a38f14a40f48546a38b06040be80f718dd470e029812aa3830bb4782519fa33e2cc2882c48b079900f603e8f05017e00ba006c03d00192e9e30c91049117222c5d34b5b83fe2d6a745c375030205f408b8e8a9a830b9462e4c979e96350213bc3ad192e09da8dfc3df089146f622f83faa37709a41d451b987ba12142054f5b8c2a3d6a745c07d005d397631e81809a1b3a2c6868e5ca35f02048d7495b87020dfc4ad4ff7875a00247fb82b0a36f0df44e651598bae159a0acc15922b1243e322890f02f946d60cc813aa36701542a24c979f56325c1358388a363066c7824d659aca05f40c0807d1f7203dc7e28053001246be1e1802ea35b107c29383c3081946ae15982649fef3eac7fb4fb9805a00a43188f051f72031c8d4cfc30011469e20584c10bae17942438ef9038246961a0833d2347067409d44d58db21acc26a836496b70dd45ad415582aa05ea8d0c5ff1801467e571837d15250d0e1a1833aa33b124427a916309ce106c0ac8f2aa3331d043768c009e27055c2734b5b9e2646348cc4b3596b6164c59a51818c2e461c2f35171a2e246028cdc2ab0ac5466608b830882030d0408085e6a32f02d4059839ea32b0fe46b651938c323d6a8c8c5470bc6149c294830d231f045c017518d85ce0ba4017518586ea0f748c2518785d6461a37ac04f0de912f625e84bb0bcd462e05a80b70b7146262449162a30f0bb40174f038be63c0a33cc5f30cf14616090917ea30735cc0a28e3ca3032a941c18a58a2ff34bc18682e7005d45f6090830ea2f7186424682ed0bcd45e623d85091ef145de04f8d0a946f0dfc1c08a36a2eb0bbc2f35173952a0e0c524517187020dfc5224c09826e30228b7cb5f08c22dea8b6c6c30ec5459e3069166a2d713ec636516981f203ec2f3516785da0cf28b2c501088d458e27a84e4a2c30b7416d8a3aa2bf337c3b2515d81ee05f28adc09302f9200e06580931005456624884e6974f17d45d35157937e0e0c4e7515593ee11844f6515386ee027c8a8c1f1051d453e247841aa26f008c89b514d8c2a158a8a5ca5502622bfa8a4c5f30bee2eb28a3c5f30bf22a428a2c0b501660e828a1c45d054945061258c7f048944fe2b88bdc896b17f425a513da1de18725fec66317f944ee8958306a2730e041d45137802604ac872513584420d02899c355076d263e23c898ea26311a423380caa1f318542f3885f8a56217a7abc52d21f112d63868eff08f6142425a864f025e3d5a897c3d9081544b62fe81311bce1c0e38184b4948f1afc5238762a25707940f9802ea253122c29590aaa24f122c62e51258b2a2c6a4d9c5990b2226ca4dac5911369426e2fc909aa247332424f5081a1022f1288ec34b2239448604d881e854b02041525031a0622f3a88fc2db02260bda695c3591a5544760908308a18343042ca85911355446e2828507173144666f38f670e81270e2fe85ff1385445e1eb867ea22b005c014812aa227) (ReplayFast.packedGroup 6 0x45c6084d3d8bde4812691c62f201a0e7a550c3751541341e16d8f391ef907e60fc8123061933a60178ef907b24a1265ec0e7014105d62f185d5067903e63218d11061e03e40258175014613f40934cb183e2404a64fc439218d31c61b883b898c7318c747826f1ccd318e139826b1cc1300631d8e5c963f066c0bb488586da49222b7c8850ade2d72581c04f235d12ce21c84b295b711649334ac1958237a42384ac188de13e42384a5181da294254ec399208e0e8a543c4d3084129b6210841b09e6139a529c6130a9218ec31e818102b9114622882a71fe929461578ff2947f13dc205497d8de6318a371c0770dc525ce1bb862c8abb157465e409386ee024c0c047ff8ffe341a4b4ca5315b60df4543496795022c7c1be8ad692bb25745288383153925761c0837f1479256e529838106fe28fa12cc25912ba25a41c1897c84b3256c4b3837d12e5038607082588b5f16bc1264a67a2e2467a51dca4f07062a6a4a7c94f04de09a46d2494f9b4209ac712489995ee23d408a89e8911f223c44c81131125223e0878111129d222627a8f1290ef3f3c6b5484b98e23842408c8111c3210ac6cf4811885e10946ce43ef809e17ac2f683c307dd202e0cd8106900f32dc2a88d228ffb4a942f347f38226044445f47ed86fe0e0451d47e381d6483a3eeca6715720df457c47db958229b41be8b028f9b005c01683ec8f97120485547bb82421eea1afc86b06be32e23e3c21704950d7e40b835f0ada15cc90888768f770dd427f90e48f6f07d4809449b88f2044424d47ad9df63d6477a408584a602123b7c07b00fe32c2042c08100f601fc03e80851b7e36ac202814b0fd9054e3db876f0f5a1eec202808100f601f40a987c702d636c23e3c08100f601f40a98dec8f8b13f41ef91e88f87075480947b389f6480200dccc5003601ec013802300260094093812b09ea3a2a222c08100f611123d2c63b0c7a47b23c7c07b00fe18f414745b984de09ac6fa435f86be01ec03f8cb119710d7e2dc835f11111dd60a28e348ddb050c6fd435f8dda02e401187c302720d7c65a80bb002601f41cc8775024a1e9482e878f0f8a050c710478f83521e3a3d2c07d1bd51dd605d8cb501721f0c1cc86ed004604e41af807b002601f40bb81090256331482e84c30f661fe43ed884b06fa04c471046ed8172008c3e1813906be32d4033807b002601f43ba817702121bb409547758f4a008c009807d024a1dd40878d3c8f8b0dfc1c087c48f870d7c2b68cb5010201f45b78351101618ec32f865909d2201c03e88590fe6223c431850506fe39621afc56d196a02ec05c807b0046004c03e835f0e8e05dc31e810902562dbc1cc8cc520ba130c37687b30fb61f0c42587f905c20df41ae86050262327a3d9c7b30172008c09c87c50fc61f9c1c092b08f6702e4011813906fe1ecc3e687cb0a12051472247b386fe1f1c3db92b10f651f1e2ff835d0d8205143668c008ddb02ec05c839920ba1e943e387dd10220b741ae86ed0bfe0e0c18d84c302621ff2068c56d01a11dce05d80b907310d7e0a380130046049403d807d1a6e004c01181250ada33a41af877299d302e40118d2906b204e47a5435f817602e4011835f02720e64674435f80fe0d444058df906be37ea674cce906be3782674c07f028a376a405c0bb0172172c1cf45b999d216e42b6880b1a522222405c86b0b7215b444480bb015e01ec03f8b6f0c7a454416b45b990d615b42dc85251fd232e23ecc0bb015e0b5a2dcc0af017616e46748cb505ad16e64358ce90fb202f405d80b900f601fc2b68fe31fd207c42ea828f0b6618f41cc854b0b7221da3ecc07b00fe15b465c8fe31fd207c411d85d5051e18f420480bb01720e643ec880b0fee0df47544d399f92372a69bcdaf1b5933a64358ce9197134d669b8d5d1a6a09a469c4d5d84d609bc6ae45b9817602f42dc802504324a9a958c1310a123912674c07b00fe33a2957c5d916a94ab625683eca557185c9554cb580f601fc65c836f19694aae10b92a98ace178c19e4d63995648ba6adc28b218134de69b8d5b04e6358a437c8810b2221ba953cd8f0aa23582952c02d00560bba00fc4fd07be007c5f952a3891e1392804c3e520114a86147929f81ca028a16fc52903d22fca086c2df021a0bda6a5c5eb0bd2085c2bf4ce38ad615fa2e1c5e90bda133206dc72f1a96170c29d40d981b60364671529d9966158a669c5f919a61d02938c43701ce49c294dc1bb25330a5c10443ef88720fba94bc43d13c94a5610c8242a527244c08988bca523185c1a2503f86fa3bd41d4824f207d20062f6837710014a3e19885e6a51b0e5c09d528ba2d200ba8ecc1090f351c8e00b8722a327464c0174b6f8c1a2dba7fbc61109d91bae31b82891fed0a661d382990dd53ed62828fb48e0717f4381864e9ea7190c14640438086476279fcf3f08ee3d4a944c38305c20d8a943c0f701f6139a942c4ff08154a0e1a487428fff05ac3ff52818bde0c2431b85e6953f18547ab8fc1005d294e5928a9f0706294a93fc4ed040d0ad615a8264a4fb0d3410b8244a4f719748fb84eca4f30c6c2e284b6a03b2c0480e8bac9b5b366c0b48dea8fff059c6d6403b807609cc3ff808a860b0db418283bca4ef00a409240878066021a93ad169024905460798150a4e70dc40be50e18866)) (q (ReplayFast.packedGroup 6 0x36741e783d71fd6257245fc36f06e60ddc6cf839b0c86259c45f84c506b604a497f48bf86de0ddc92f88bd11320dbc1b983771b3e0c5432181b305ba22fc60f814924721b6c36289cd8d860bdc464c141234122fe0d488c8917b22641b7837306ee367c18a839b117a2734454837f117e06b44e348bf915227042628129146522f644c836f06e60ddc6cf8315117a29640d488be917b22641b7837306ee367c18a837d073604a458884c5117a28cc5004b1186e60ddc44c8b11035222ca588c1b311330dbc1b98377113222b458889e9098a06ac4ef4b1186e60dbc44c89bf13d60ddc6cf831514b317fc32186210e96307c36c922c94670d6c0888dfa91330dbc1b983771b3e0c54244864314660dbc44c8a590c164bea44cc36f06e60ddc6cf831516221314598917111312c463218c1f02920dcc1bb8d9f06de0c5492f837706de3fc436d86c51f9e0d72553c57d1fd129265888b1291330dbc6cf837706e6226452c82dd0c86307c0a48f651bb128ce51988c320fe2922519c5f90c423f9c3a592110db24ba47f843158c86259c18a8aa7146617fc4e788d305b647f455284c503562a6a18ac31515c527560d689d495c706cc522c1a911b50c561cd84c506b60c544de8a35148a22ae7d48b6a862b0c540d488aa862b04a416d8fa91bbe37ec18a838125be2b8a827d04f17c9494e53f85911511367e26183770c864bb41b9836f06b60dbc31e8d9f24a64be630884ed2013066c35d4d9f86de0ddc321896720120dcc1cd92f91b3e4bfe6fd81411c694be61b792ff06ee190c4b3900925460dcc6d192f907361dd46cfc95d0b222f8c5f285f31b3d4c0e1138f1f05154c06321837725db186497652ff93364026321837712ce122425f864315960dbc1bb9009095a259c1f28373098618641ad90e3016e4bf67928c96a01312241bb83730c86102c97d85d520114bee321837725d94be632192f78fc6098422452c9a5922c4c0d4892e9f4f2f347d38944a01340249438124908f211c27252f5879e3672979c37f1f114bc60cd88c0a5df1844976c9671b314bae49b8a23171641fc5eb496792d6307a4aec95d12cd4ba60a484e6a5cf1224929861112d612fa972c37f245d4b8e2ec85d10bbe179490f52e18bc617642ef85e5039e3c7c15a8562a5bf33d44ec52dd9e9613aa96dc10302c14b661c18f68a5af0f944cd50938bfa424a3e5c5ed0f954a8e20a92a2a33b00a48ce52d58f761d1a8acc5e122b14b4e076928c9b8f18546e341f986e607e2897c0ed0e753efe27e912e84ef3efc13b52d189de47ea7e0c6151f81319e22e8c669117186c4454b4989f22d227acc65b1eb12b2e2788aca8e8b15f43a252cf8c5e174c2ed8567040d4a5e0739296a34f13dc8d350cd8c5e43328c8c375232104061768100a3e70dbc8f952cd8bee42428cec0152339359631b8d64a2130e44884488b8be6222a85cc2eb21712d263318c6096772cec5a48507168916be2d7824a9edf01447b7408784d6021a21cc04f078610e41f543af87560ebc3224b518bae2d427c6cf8d1d6d4b2e08f811910bd4b260d581b311e14aee1be92baa0d70f7c8eb85450bc214a49428b0920d54b1e3618318a58b08d425752c3943216ca960c3711fe54afe09892bc8387070c15a52bd87060b8491e52bb85c2334279dc5fd06fe1c9479d864ea573084c10b85b2a56f13e490052b58a4a2fca864c3cf219146d60848c3ca1bb18242928577236a43742b352b38bd63c1a958c4f90a352ede0f38bb6a0ef0dbc1679076a3ab1794175815d23a94ab65ee859f17c51dd63ba8d689aef39040a28d76a54f13cc20a83db088d4a3622d8470a4cf19c435e8ffea493067419a81b092f316444bc521195f2045447b52058c260cf49468340a39314b41324e23895a38aa339c0770ce5368e02992ac929f388c4a78da2a15714948554f1b8c623c6a8cfc203057a09128a8c053095a3cf409542f985ba0be289fc57d1a5144ce1218743856e08621a5c34b0e8544761ba911ca1cb0b843594cdf99be3dc2826c1750ac53fd68e481769fe70b541de4fcf821e044c4734fc993920bec7d4c10f0226235a7becdb90a5e3d3400b81249ecf19841b691329eb3183c2d5c5ab0a913d2e27281609e730dd48b54e2b80a641441f64e238106253c71182731c553c4e041826b1a193a3e00b8029024d399e014802d21ee2fac1f6473380a61cca730c57b16dd397630784ec8d771aec2764e5982fa012c0bd4e2581f64132710cadf03f6103270cc37303f645fa051c04b014538462c98b7a977717bc8c691a90bcd292e51b8a4a952745c4549456f8ade2eec2ba857317a12eee89f8bd6976f2b7c2074bb597762ed45db4df98e823d9c8254df586e646341864ded87c21faa6f5c63b089137861b6924700a249226edc37702f5371e29585609b7f36fc2f98bc29b83491c8cb4c1186e63042594c37303da4a0a1a3c36d05ca491c1a38b29076936fe2148bb09b7300ac00c81249b6336c40888113117536c6488810f13fd27e64588909021e27e2458c111022622c2631cc631b8e36e41348dc09b5f25140878a2c9ae338ec70081431ae136b62818bac9b572ec488d8bc29b4b190c1db4da184a63a426cfcadd127e28a48ff8be28dc7198c1b883b6833306647d4429d853a1b8a6cec1151f0a12826aec37305d2) (ReplayFast.packedGroup 6 0x49ea656c1d52029312e13282b50566152a619c62f1e5930861a9836d1865307e04f828e892700a42494c139666165c5a94bb78c2a133a5d7c01122752e9e2668611183e21746cc4b7f80222eda5b1c011023a463a5a2c0ed1965205607a813a8023004440a4b4389f62ff2598c1fb05212c5e27c8bfc9627198c1b883bc9623044c7f34af195e20c32586c121154217949424b0782424a12582c4f118252be62d985488833134c20c4af78f661342578c5e508152bbe0f68aa095d70b6c8414ae786fa46ec77a43f186ee0fc2572c12106ea4a14571c5e506112b0e02990fe83a31b440e84aa395463ba2552c22119c52a8e7178d8c95372aa42308ab09533495482e406587be13f4032401d80560074339870f25052a562808448952705a40b38d9a9267248448b85091265284678f8288940b430c5f14913940a244c5084a8d8c7219041de4a5984d236d2522c14d0521287e6ea8ee308563b6250dc0b9073d281e77c840a94072e9c8c949e98c6227a24fcc65b241527a62f389df8922277a4f2c4fb1bb5277e247802e93bb192492f47858f0a24fa4edc57d16dd275621f89e4939f06a459649c7816602d43ac854c865b0cb42f341bf95aa2c747c18bd881c306fc07049bfa402133a376c6ed1ad126d61b98d18935b40c45e546518ca23eac19e48e388ba106a0d0c0b3018e11c20a7c14f0342238a489ca1f0a12281a485c5050a062d0a39cc5ed0e7123e677d8f01209501860308045251523d619a874291db3b1c9218e7a91d726d44d645b98b72366a472d18723c123060ce8138817f230496d80bf09e64a8c8c648b581da11c2389d2ad17cd19ce1a48c4a8ac71794242848722562a8224fc5d90bc6158a216c1d513910d96309873c862b0e54905414d829a0ddc0a989450352127a0a6c49f03660c540a683770986127c216836512422dfc5618b4513c222d45d74365898629140d48364893f10b40a9814d062a0ddc1b786430ce62a6c58288ed162e052c2618af1240e045423c86c10d921c4c3478697145629cc24f840301060f3c2238a1a8ce70c541b78377085a054c3398b0d11d62a642618aef11ca2c1c4f08ae491cb19cc18a836f06ee054c58684c315de2a64475842d116b4bd47f5467382a60dbc596836f0ce6130c57a467386de0ddc45a842c837b06f433948b5a1f61c2c358811306ba06ac46945bd999233521b2c90b0226069a0a9c5bd06ca10b445a81530f3615cc2ba88e506de2c8a472c36f19622c722dec31502a610b445a88e5035a0d743608cab0e2605347f385bd1b7e052c52684e10b122f2a472c42d02a622d41ae86b10eaa0d940a683770366244c311436586ca06cc1b7837706ca06ac4724365829a0dbc573842d116a0b740a9831506ca23e40a588f491f305341bb88f891eb36fc67a4365885a054c45a835d0d8232ac16e836506f64b940a6863d1fee2d3a46dc08b1fba3ffa45ac36f15460ddc0a68ae28f4f073c145442d885a05341b9836f0f4e06a44ef47a7835610b20a9c37306ee054c6d8442d86ee0dcc45d41538c6e190c1b7837306ee0c540a6810911b623d40a98a290b2222d20a9c7a70902102c8dc8fb707ca26fc0a9842c937f271c45481ad137d10b6240918718fa2b7c2168c0902bd23d61b7837711ea0dcc46b492d96c62e4248ac5250819244e2ba8573125632c449648f583660ddc0a6810f1261239e28e840c91b70dbc1b9837711ce23d40a689130366236a489c36f06e60ddc47388f5029a043c4ea48f591a6043c4e748e786de0dcc1bb88d111af23cc08789e691a30df41708141195922c603d828a915721f4145480986de316c52c47f38b2627da3bcc7f3122a043c501458780460492285c1a9122113762c98ab0893707547ec442d8bc6178409a810686c707c44cd414f8342053a17cc1e303de00ba0d0c8d111ee0e0c461414d862a0ddc1b98267098a13040d082f9085a22ec0a689271402244c0d388e0829b17cc310874b1efe3f240a688ab11ad05362f986210eaa1adc3a586d91efe0b741bf835d117a4bcc39283631e06044c4fc814d035e142c14d81bd0ef213542c38672885b06a40d042f9834206a41bb837311760dcc262837709820c5417c891511ae244c6d884291fcd0be628882f9124e23646df88b11fcd0be617c88ab11c10be60d390991401069e7c28cd483431304262831506ee0dcc1b781a1034e239c47a90991159069e260863d05f2069c83f8aef15f22a540878611070b13b416e814b06ba0dec7d942f9898227744f589db139e11e430884ed0296126c1bd87010e2632ac27083670b1228a20d3c4c1098a18f45868af714022cc45528cd50c2213b40a5870106f6358a0d0c36f06e60ddc5468267034227744ed89e9022230820d0ca8d15262c3457b8a01154a20240a5847909361c0438581a1034e1c4c65586a10d62138426e922f14e60be42298385085a3ff2549ca8d0be6043c7f38b6b15292a3647588e711ea2a344564a01a52604440878a00937b0e041bf89bc93b346dc4ec4a59961e0a2a519c37d1bb123461bf837d11a1286e57583d315cd27861eb8d9c917f186c26848bda0ca4b9245aca1b116a06b44f04315a6020c5244cc59115b90c561b786430c7a0c5497c8c1e862b367c1bb837306de0c5444c88bd117e0df41bf88d10fba04545b58a9314ba))) (q (q (ReplayFast.packedGroup 6 0x40b45be923b170a3c0c1bd900715ea0dfc55b5007869a1b8c0948db1200d4ca600e93278ada4c9630b821717dd3d1e27d8f46a647164c5994f478cc63d1a98ec9df09c94a0e0fa9282a1af007499190d7264a15cc5ac89ed16524c72992ca2716524c42991c01d2646007486b856d095e0f3c99285730bea18843a586e51ed62cda992d099171d4c8e0f89321a13243d298fc9f71452101450b531d8b2a260286bc5eb0ada149410b90d71f824b3c8bd9318a63707dc0f3802ea6330d7c2b69013215a07dc017531788ce146a98ac56d095d4c4e293852911794c465ed859513614c3e7088be499b3149466c530d8a4a0f94892530b91aa4a32984c01507ca4c1e9798efd8ada475c2f5835f0a8a17842ed85d51df94c1608c9284a6032b7c2a252fb8946179a97cc0f5024a014497952f5a0fa0a32979c35f0ada12bc2a392ed87ca2b7a45cc88f0b2a22e2974c3db0a892fae25783db17d54b7e7a69168a5b7184c1cb84ec9043208400852d188ee48924d3c595134d4b2e7a6917a935f16642c889aea587073c14452ad89de1912052c01501494a4e24084bea4eb3df493a4e599cb20294939526b960a49ac06a5235890613c496e80f709d541368268340a45b17b431884830bcd468e022840aa24b17b46fd8ffe9267043c49950df829a0a3a826c2e5064e04ec07a8308917b048c45e4f838bc212fa7b7c11b10bd3bf67b7840a967315d45af49ef93de15d45124979967215d45c646bd92f24492162c6bd0589337e2c88b90962314247c1442d8852452200ec01d037f15d482f412f8b222ea200ec61b0ade04bc216801d0c3613047b892ea803b04bc216801d0982288c5c58113037e2f642f9872196222b520dfc4291fce2b52097ccdf1dfa04bc6d98bd8825f3bf45d086170bee06fc49b835f0ada085c1a68ad523fe288c172922d025e1c845dc4efd837e24dc0d48b1c917b046c01747218c624564390470f944a47fc56b412f8a1211ec19e834106f604bc38141bf8c3615bc0df8ba10bee15b410b801d14461c3c5dc847b1dfa2b543a582dd0d6614748e6470f885a185c2b6873d22b20dec56a8efd24b21d2c339c149246906fe5ec8ba10bee10b41af856d042e007451181bf06e20d3433183b7077a2b541bd838b071a0b5416e80cb0ce62ee423d85090dc214748ed41bf803a288c10b8ba1085a13ec2b68efd0e9206fc5dc91590e1d06fe77f8bd90a1206fa387cb1d17b22b5497488bc8ce713ec8ac841789ca4b44069841720f110b65e38f710859007630b837505ca0d7c2b68673003a0d2494182170e1e0cf41a08fc1234510b62168cdf8c3615ba216c217144610b42b69293069a36cc5ec8ad50be60b7458890df209a337c5c5810917420754240914f25094a4e0d98b1ca09b185c28386791f1216741bd904ca5170464017527d8232004293dc37f1e0544968928976885b10b47c78934885b186c2b7842d178e06b458e4f7196524302216c56d15aa36cc5ec8f7121821d2c59482cf1efe288c216927ca45b0b94442922d248b03d41a05241859e430291ec101234948ee2838678a45b39ec9234cc989164192652c2e10262334465286cf0212332259ecb3b0a0a142459e45638f76158a915c3771bb3027c280817c99570e0c6558dd8a41704c491e4dd9a4163762908c1310a1232ba905c14901a9481e167925b202947de3318c70987f0d4c4da429d87060b842f988f91df61d2c3a48755187e062c36c86cd0d6e115c94483190e4a037414e4ef589f234f259fcddd002125fe95d8ef512fe094c59f51e18cba30828ead27f0a9546ee24090649d6337b40174eaf85920b440654e2da4da146a713c0b5057241b26e6d26d0d752eee2f285e31f7e37b45dd4dc989fa17b42f3911309461102215c3310485109e6d38e2704de38b2212c42b1b9a109c2128dc89b9b3abc2178dcc8857373c75f842b1d6146de3179240a35f32e47ee51a78b6615328c9d1b10e7916ae30885aaa3233c1493947fd8ffa106a8c7c411116946368da8f62a30f26a47de92c31595461693483ea93f30e544fc51819dc60d0260fc377183d45fe60086bb163e13b28b8c19d097d0916124913b0489453e1248245009244ee0748f24a26303f40bd512b90ba05ea87fc5e123b543ee6dd80cb01ce267a87cc19b02f5433606385b2940f3a3c18640118022281a4f4c01113d1277e00889de940700445014f6f80223dba2b1c0110ac50be600882f891cb004447250c380224b2a841c01123a941ae008906a9c33004470c4df5802237d2710c0111c41399e0088e669c4b0044712485f8022217a832c01121f12eee0088bba9f2f00447cb4b0380222c0a4bec01112f940c6008924494a300445284ce9802233a27ffc01123012b7e0088ade9ffb004493d4a9f80222a7a165c01105953f7600891f69f9300448c84fb3802246ba7d4c011234d3a2e0088e8a96b700445ad4f85802246327b2c01123093c0600891309df300448bf4ee38022461a401c011100539ee008912a9c5f00448664beb80222faa438c01110e11c3e008870e81970044065402f802200ba6fdc0111df1375604e828e9b7f49648a784e895772aec62f4d9f89121cfc44486fa9b3b26042ca8b58986719646194d6986e218bc9154d63820a13a268cd26d1b75332636c923b02f532ce008860f1eb2) (ReplayFast.packedGroup 6 0x19e4511420981de42ea085c10b0d9a04c4668831d03760a8c10486af0cce148c23e8668a0fb43044cd85f9236a42c280bc2cf0f392c3631e828883ff164c57641b582422c3494281ff03693f865e98bd117b23f262cf88f89f13196c6dd4f179e2e28a2621c28318853d3e32e873913353bee7e981a91f4537067a78b9098432d9c2c98bbe96c732c43ce4a83a4120ee2508c45b1539281e39f8a830de125e65b28593175125a616d8a4292c732c44cd4961833a13b24adca11048d21a64ad89688c4317d4310467b8bc24c1456f4575823a07cc0f28574823b0dd43ab830f023a3e122bac37516c63e1418445738ae625842c889628ae716542cc8a7c83d70b9c50341078c360d7c2b681070aea15bc2b981eb0bf225e48e38fe91e32178c29383cf1822042445e867b166d15ce083861b0ade15d400e835f0ada15cc5428869238e3fa478c85e30a4e0f3c6088efb021222f43a58fe1171d29a67e485470bc6440a310c5f70bf229a22bac1070ada18842ba905f184207c485f84ae984336742bac1070ae615d45e886210ada21a40f884af07be1e22310c10712f218849978b37020e417c0f8856d095e0f3c61088fd03d63f940848c3d1b8130860f582db1841211e2778846994b4bd4144462192f2041c2b685750ae62f4451381f1095e0f3c3104c21822a4252310c01d150a17e45c786210e961b947b549799b3a21a62b981072621211e2ea884683d7007452d41079f1232c4083905e836b07ac6fd41079f1232c47c48107036a15d400e8a7f18422c742608ba11df61d2436692bb15a9219e53f8efb0e961b647bf886710d2099c4bc8bd90c5e196c69e8a2315aa41bc0b392389843007453f8fad09ee0dbc33182cf1842288c918893723ee0dec2608ba1194a2b52803cbd314fe26ac56a872116393eb621491469f131e742b6810721823cce29291dc836b06d4658856d036a041c655c52523ba1e723d6c3dd05ce22f20dac5750a9e00745e98a7f178e43041338cab163a06d456a4255987a266a0dacefb0eaa1adc3a486cd0bf20df43d69223075209547d681b51e6532ae2ba801d14fe17e40838cab17b24784511865d0c5e48c44008936995715d400e8a7f1df61d2456a8eff070647c46558bb89def405c0044d9f8bda46ea068c0d11b060fcc6c44d07a32a3ada681c0e720f927be2fc9230820f041c65889ee99eb17ac95b4cd9a326055c35d4bdf97962c5453c89a50e422b3a59cc1291b35297639f8b491fb927be4f781d5020e007477b8a05a0ea436454449ef99b2041a448c67f142d054e27792dc820f007430d905f0aea28145c58a7f020e2c7477d874b0eaa1b6435b90c10cf2288c1b981ed1121041e083905f0aea007453f8b8b02a62e8486091e113dd25e61c088f912f23e224f7cd0714451c8612987ac82a7041c82f8575003a43040a98b8b14fe1c840f691e11df61d2c3aa86d90d6e2c7453f8891a07e2b52390ca7f0bf21c84511467985b617e483f8cf5126e042461e8890837f196c6cf41078cf206fc08390c1003a29fc0f68efb0e921b344f749798b4a25e24f7c01d14fe17cc2a7856d15aa0b841c18f0306321674101849f1e6e0a7458e49799df61d5435b88f908ae44e40c58684820f041c4bc89ef14ba00740328a8094bb00742ba8a5d00cb17e403241078be600740df81068cf32ce45ec4107944629fc5c5806585b6340a00ed27b0cf2184c317801d0ada2f7c65881f11fd212bc97985e10bc60f7c03284f70cb64b6c91d88471002057c80384ad020d2f7e33c917b00ca475c1c78bdea3af19e4032865b2652409a5efc01d24f62f7c33c84f703ce0d7c0fb8dfb0c2618bc2f5856d23ae480498d8ee306f2046497d840aa2f7007493d8cd917be19e42b6806524760e3c1bd917b09ee4cbc2f5835f215a151c25792f324024c246fd85e3200e0de408c8107029218843a586d9245e2b642b98aa880cb019491b52fb8bd6150497d48478bc2211c62f52f986ee2ab293dc0652497186c266523b8cb6409a8bdc4290cf1435e8b481269fcf0134028818080cb007433c862f21ae3f9c0328bdf265d3f9e24085eb06be14947f351498fe628a260dc24d064a091a032c01d1836435c03290bf87be37066e087898f122f6a813c61323a9019600e90d70cf20bc4309902703e21e74010806525f24a4a813d3150039401e1938335229d3f9e85c90bf07ba4c3260dc01d0bd619e4317852522f615b410b8fc1263119e633c8c1b003a15b45ef9325265d3bf64eb8a2f24f6279a5efc34903ea2fec25681f5262919e660d801d0cf20f7c5ef8dc18ae6409a5efc67918364ca45ed8dc1003919e65ef8c1b003a3bf42b98b5916822d7c2cf923b0cf22d2c28484f7168e2c1494393069dfb2f7c8a49329183600742b68bdb200e24f43c4806589fe15b403284af02323bf25efcc1b003a2f7c2b985f516b23f9c1ef9322a04f4c8c5ac4fe79836120400e856d200e23f494281091fce2aa25efd329183600745ed8dc126522f7c2f98c1b090200742b69007127a4a140848fe715b1401e08790269b830f7c3c44c1b803a15b4803834905ca492c0fa8b2917f61d5c2a38c1b1e32014c09380f523a20d046e0821305ae42d2803c01d200e4c9c997ca270ae627b2996c59512ad4cae576859b12f5401e84c9329040e0bc486b8b951722)) (q (ReplayFast.packedGroup 6 0x18742b9810b114622dc4f3874910ea23c68358afc916f07b40da8f9c91471884083861d0e921c34366861b22962bfc5908679096e12e41bd85c1212216743248b2b11f61532085c10b0c36041c24d86210c3a1d24366870d0ae6228c45b835b0a4213fc31081070c3a1d44345861b11e2240c9668557248615fc0f882df0619240e2908a0b0b2224641ef8ba091e3041c30e87490d9a25e495d84dc821723c424d8875020e188430e87490d9a1c342b988a3116e042c51348fb8cb6133a085c74b1efe1d243a0810b1ec523c624d8ba4916f07b40da859117422b541be867887770a2414883bb24b5228e2b9837709361884083861d0e963dfc30d88a306b628a47b18109175204c40aac4ff1c7204f40aa813e91471eec0908aef03da26d40da88679bea266a2b9c49b0c42041c30e88671276228c466874b116e3dfc3a489cb150a14842b9898909fa0f7c7ba9225148522de0d48a549147219c49d849b0c42041c30e874b1efe22dc45188f113de16544a548f1835222da451ca2911463bec83a8fe503aa042400f859b120522de30d84cf09ee23ec24d8621020e18743a4893b11e222dc290894307be22ec48cc74b1efe1d247ba8602916f21d445b891920d741d40858fe49287219c3ce48fb89361884083861d0e9223c4433908491e3186c47d88f1099d246e5f987c5123524ee433906b03ea32e43ce8bf312374c4c00f48f18e1a1b34478893b123604c425b86790b820dec1c092cd1286167432d854ca0d7219c8604fbf91e606cc498486790ce126c3108fbf20cf295c0d488cc9f7f041c30e87490d9a1d2c7bf8f6f19ce247447992bb11bd3dbe4f38d2f835222ea578ca8913de24fa481c9ef1205219e433861b15e2133a0fcc3731a5e290420685e303f12bc60f884f715e238661ee83e5095a3862578c3731a5e29040918af090cf186c26784f710ce16445938b1b835224fa433cb1b10ce2c7258dc93503522c6a717c5e51edd033e1b7915a810f033c0434e21804a38821e5c5e1079506d671787bb03693e56015919c9acb18d46b24f8f8cb64b6a7b2c52725d13cce2428fbe9baf099c6eb4f13852e499a286c2ed210506460c8850c9c33349470c4e67857a3c4a710c0171ccd0f2e1e58a6c99570fe468f4b5b8f8a41aa520cd251c4104765ad811c8937126c9298579196232aa24dc0bf1e66290424d907c9e67394c51487f3149315e4799449b8af2126c83a410b807e1b3416d925d02152906520924a92574b242c888ef91de06a48338a4891df23bc0d9892a916706cc4594efb820e42243114a41948243042bc8caa914742f44514a41820e32c4311874b1efe3bec520859120de043c7c74a41817e29040878fa29df702fc6588e529483041c5208a289def014c39b4bf7a4ae04f41748bf69c5f1eec7b24c3f812e3e520f5c019030b02740299068817f475c0f681eb017e0d4c61f82cf030a258e02580452606090a152c2cf187e0d4c0918184817f07ac8eb8cb112c602fc1524d1d8c2a178c2b542a5854a129e0f68373136a30c4173830d0e6e027417ec29105fa0a3a186cc1f07e20bf61648264854b07b415240bfa3ae258c3b78cb103d6186c82f81ed06e634bc05f8481061a18bc26084a70042048c42f8d9f05fa3dbc1e68411030a08fc45a8f8c830b07b40c28f1f1a390c36594837307360c3461885df0e721304332430d890218541b981ed1a5e1dbc2f7923b047a37d40c281f910be0c3205fc96323ae186c1b985ef017e4adc26740bfa3ae0dcc0f68d2f165204f44b18cb103d6186c05f82a5847a0fc477d40bf96520e6c27e876f03da0dcc2f789b5186245f409185e50bbe3dbc05f873907b24a8c3328d31012e0304220819f08220a9410a82c91a39219e43389369beb179417e90be9a3b30c40f6824304c23c9468e80b525c5375691a841b018e04b406a430d8bce3bdc2b542b5856a15920f5cdf523ae07b41b985ef12c61dbc0f589b518624b846ea8c1f00321cda0f5c3730bde186c0f592b709a107ae658924b0c36417c083837303da48ec6588fc11c5e1dbc6ea830d241207ac2689231051e02748f8523184ca02d4164920f12b548260f683f122ca0b248178564a3e30dcc2f792389bab0dcc2f792e11baa3e12717c3730bde0fb404e8053051e4b841864df5a3ae0dcc0f68cb10c36417c2f7810712c61dbc6fa89b51862048c2ef92e11f0a09140c283d9044a48c42678dc725a62a8a6fac76f09fa0dcc0f68d2f247647c430784a715e2048c42f8566894f0dcc69785ef07b20f847c28e2f094e37d28f8d23b0ede13f41b981ed1962186c82f8d2f0bde041c9048af102460bf442f926b090247c4832526b899e48e691c8564a47707b478f8223030948e646a8f25041a48c60608aa2a4131dbc0f683d907c212b46fa51f1a59e45328f0c26105214776063926a92c7258c8ebc7b7218146ee2f28487090a39ec1855195965e2eb495d8ae0a2fb0dd48be4a1b8176286a653c631194e1224832512785ca185c1a48217068217bc09a91271cf545ee0f98053061d440e2f290bf9f7e3dba85dc65b09064964804873ca16322f473d830e9edf0b9c45e8ded1f0919e609892788ccf104450745238c1e18bc29183530bde3cdc5fb85e703e63dba291c35306da17942438485175d0c7627d91cf01ee49ca151cbd31716) (q (ReplayFast.packedGroup 6 0x6d603280f30c361bec92940f380ca03cc4e5909914c903ce07984c1021503ce03280f3032306cc53c40f394ae0196079837500ca2c6a079c37500ca041c2fc861d0e961cbc08581b503f202fc14e81ff0b422e442888165020e17e430e87490d9a3bfc3a586e50db212c45ed8add17ca0b841be8a331bce23e418d88d10b4e03cc66a819083ff06cc5e541f9836a0dd403281070bf218743aa86b70e961b647bf810b14521d040fc81ff15ce426455a41b5836a07b4085814d06ea019408385f90c3a1d5435b874b0db240fc56e41b5836a042c0a6837500ca041c2fc861d0eaa1adc3a58f7f0c360d6c514874103aa09542f58cb107760af489c84d10f66447c5c94255820e17e4032861d0e963dfc12a8a28836b0dd403281070bf218743a586d909fe118c0f681b502421eec577917d1bea158c51981491bb5118e27f810b0902053403281070bf218743a58f7f0c360d6c514918d0e823d8c0ea810922564a144cd8cb107ca0eec16892fc86eb019459342a39e9a41ca14ec107090206d4260829d03662f1214ec463079e1eec09081b506ea261c58483d91df2075429d851f135d07fe88f899283f313040fc8ae703662b320fcc1b31345055696f812680cb01940aa81f90b2a06a445241f9892a055608385f90c3a1d5435b82a302aa07d4085814d03fe1d2c03281f904ce1d2477f86e5017e164c26e8521117e0a74337840d047a178c5988c110096042452080f7243a15cc66a8bc319ea2d9a2b9c83b19ea24b214ec10b02aa02fc08385f90c3a1d2c37281f900ca07fc45f83cf0b420a74927883a8a433fa478c85e3079e304408484a10a150a7605f85a10d7907fe0fc810b0546041c2fc815503ea019445f861d0e961b944798af52046044458584a1243a0f3c42e840d0baa36620fcc2a302aa1dbc085814d03ea07e41f283dd095a3be20aac1ff020e17e430e874b1efe01940aa8db11ec634ba0aac107054601940ff810b098217e430e874b1efe164c0aa8f6302123edc087890483ff041c2fc861d0e963dfc03289e711ae3d8a032c2a3020e01940ff80bf0a4215cc2d18fc9053a2b622d1cae10e4226ea2b9c10702160a8c03281ff017e14842d081b317bd14860fa83750bf218743aa86b70e923bfc3a586d90c3640fc2b9826715c213766f388f91f9244e42d185a5031621d4439868483ff019408581ff020e17e430e874b1efe1374290483b972a3f245c745218b2a43d488f895689bb13040d990d083ff186c1ad8065020e17e430e87550d6e1d2477f874b1efe0a8c08581f1196205341dd82bd03fe13748c691391c21137678b904b145d07fe30d814d03e217e430e87550d6e1d2c36c903f0bd61ecc26881ff09b9019608382a30216019424a81b503ea0dd42fc861d0e961b9430d85210df62bd441d823d1a124324187483b9aba06d41ba8b31013229041e78c1d0cfe203c58546fb836a13422b9c1b506ea17ac57b406580ca12562ca897a83ff12042f587c51f6e2c241ef811921d62b7c177907280cb07fc57a806513cd07fe083861b06b6042c0a682a303e232c41dd849510021e3c18983df03fd125667e823f053d0a8e8608f9d0b220a8c05f8fe1054602fc2b984950216186c26885a18e7e196c50380c70df50a8e2c88573092a0a8a2b9c5a1171216842b9883b0b2206a4486483b8b422bca2b9c57306e6168405f85ef15e616445c381b317061ecc7e48b8c8b4315cc860810b0b2216840f6917d0f76219c55046bd928e3f2449e4679831a00222b9c573171215cc08586bd0b22130433c859512d919e63908603836626822b9c1070bf218743a58f7f0ae616444fd8f6302123c2c61e8b608ae7042c2b985910b4313044774573820e17e430e874b1efe16444cd918d1445158e5698597155d14866928a688217042c925449b8556086223fcb5b12a9118e2b18b0684ab3d8c084825482ab06a4459410b8216296c085846308fe186c2b9815506b6494c86c852109fe186c1bb8a6b259a167c6798a9111f62ab223fc10b1511118e085849b15090c4e0f881d989fe103491090eb0a4e047c94541558ae606d4929410b82aa2ba424d810b02aa1884083861d15521d24366874b0db225fa0aac10b0ae613fc24d8621020e18743a4815511460c4c45b883b11e2148430e87510d16155c102805f212216843a4870d0d9a1a044f3880512f6180c098867920ea076448c847f08fa12e400783cf07be065c1fd846315d923c67ce88a2907716544ba4313836a3e720aac9430c3624ec1ad88f112061484085857309fe126c31081070c3a1d2436687510d161a043a58f7f10764b342ab859d0b3e080c99687411ec624640ea8109079e0f7c1fe84cf00ce05548ca82430626196c4e3875a90771884083861d0e961b644cc883b157d250e08590c0927723c40858573036a1644803490391e2042c2b9849b0c42240c43a81070c3a1d245d2906b144d240e0da8591134d23c608585730c3623c41ad8a2920ea3f944d981d502122f4c00f8ba9099e04c40aace3902aa04fc31e8d1891e343040dac1f50369042e0858ae9021615cc24d8621020e18741bb87550d6e1d2c36c905f03e240fc55448b790ea23c44f1410b8c36041c24d85730216228c45b835b13ce0b6c4818fdf08ea2c0423d8b0b026222240ac813b1c71240e24d8621020e) (ReplayFast.packedGroup 6 0x18402290d707ba103208ed0c100160db40f682cf23c1002e1b685ef06a6002c08e92471bc209dc67284fb0cc62c4c371838d0716243c6218f0101a509de08e800b06a6350492384d1156a34a208ec00b06a60a941b6811d162609dc2ef83070436034c57e8fec84ef002c5a1811d9a420474005835306da15d40f682cf005a45f413b411da1821d1400583532182047426842cd8bde15fc664857484ef0ed426840f98dda38d202cc3d507ae260a005c36d06a603e42ef830703ea0db41a980590cc603e42ef83070dfe25e400580f906da0d4c2ef8307054a016426285db0ba618bc1668233205e08342b0856e81f30d4c02c827701f201643318353054a0db42f78c250c320b94923836d116e086c1a040f980b2198c1a9836d01f20ef2378d2b107cd03e602c82a506a603e4459836d0466250c0fa8b1720be219c936846f08b61bc461b48b386da01641a98663076d03e602c835304ee0b3c07c427786da198c1de40f986a6016407c836d061e34442f185d90bde271c20690c081f31304152405986a60a7c02c400b80120ecc13b821b0015016602c874506a6016445990c106da418c0f69015187e03e202cc05916522302221c07b0102110a460c05906da4a0c860405989a222cc1a982a506da34841ba80590236230448c81f503ca39ec2bf89a3059a0b544fd81a102723e5c94985d5220924661b683531a420dd415284811a22246c2f182e71c5e417c2bf83cd1346463c06848c191660d4c690836d06ea016408d8123054a12042f787b720ca2c8449d905f079a10444608919116a089c06849198c2a02b4924929291831854690848111822bfc65f820891670d4c152836d1166491c17286191232130c69488b722692466459836d25062bcc2bf88b3110a0db4941846b1232417a579c36d2506491c1529127017e21ba55ac23306a922ce1a988b3054a130c2358745160d29a60d884be916722cc268491995e60342459c35312320b3455a88b3165607d42358a689657344412482e7043122ce69088b30afd2c8649d87cb05d20b9c8584ab588d62ad459087b707ce27ea590c46b06a615e4583c3e715412ad6690891906a60a941b6893b0f960ba417390b100322ad410d8233153d2ad61b6835308d60c3c2568915154124662688353054a24641b68309015a230617488c1156924661a98b0705ce0c041218919160e0d4c180824d08d615e458dd05f095a3e32583c11b024634841a982a506da0c1c7c98d9f03ca15fc4d14aff8c2a217c2b54afd8c6a174c2ee8fb1097e21740be4af7a0b200ac20f4af3895a4852577c4d71b2119de0a3867695c73b246bd83f51d9d281e378845b140d2b4e7ad8cc9005d212e1fa8ea0902320444258e0e959b00ac1f64ab58bb24a4a557c8f91aed2a8e0d0846b005610549388f0502f92a0e27f850107cd0a961a982a4929705046a947bb9fba2a0a152c7bb06da0a944a582d512860d5426749a3849624663a180ac8a47157c12142a58f760a9427b8523123234424bfce4912fe3532291c7bb0a460a9427b836d095a0c2448cc5df17f9148e15287bb09ee131c55181f5156a0db43dd81e5054a13dc52f81231a42246455184a50602148c557824b059a268a557c66306da2aba55ac56f041a2ff2557c21b07792a8e152836d0cc63e8237fc6ff07792a867c6905e914707d486042a5899e186c3dd83a5054a228a534c86720bd23e647c8b5892333e1448c4a5f95c6102a52ac4fd088d290627b8de8946739dc2a88ebc944f3b04759842f1ba10ed63308d2b076927ee068905e86ab0db41aa89e38cc20ef24e3c05321ad1eee3dd84cc93771d1486049a19342358239bc737061d26be25090f4934f23440d08f9908e1268e2958565205e0f32485cb3d1676242c5a749a19d060fd47404993806a00cc6cd40d181a22a8a4bfc3f51c990ed689983b492f309dc1da4975843a159a2c6ceef1dca163474a494b98fe3c94091830e9287198c7f94375895a0f641ba48b386da30140fa88b31a1124361ef846a91e306ec789929891af235c47842a58e8a3f441528f66868f12ac61642a5854a0d541a38fab17ee243249dc5e30a5614b448cc8bd061124368538a431b422592481d2550e7923ee2778dbe91f32d5c5af48f388c22de2478cb9b179e14246d548d7a23636b46d548d18192324a45bc3070612014479148b38a861eb468848a3964e1eec5f1487380a6368c0158126868f34a430682e5248e19841aa836d068e0e34110904c90cf341c75d466f9c3219ba0fdc66f03f620ee77b830e8f771d141aa866106da49041de47b38c120d5c867472f8c6213d4556472195be3b8c63e467b8f8a0f7c33d42df803e1f141ef84fd237241a4026801105be028405b80e708421ca235ecf8f0c2613bc62f8d6308ba106c6df8685805605722d2c61318bd168e62e885f1ffd1686972816706b915ce15b85638572152a29dc01f07be0b7c0fe80108a43335450b44dd8cb6336224bc51d092e426a231c3df16090fee3a8868107f50dd671783088637164452f429d83d2103212ac1a91f7d047657287bb07ba04720ffc13d192d07e600f8bf3036b047c08c8ade81e738a47d9917680cb01940798a88821732c40f883ba81e703cc032906681e7042c07981b5017e019408385a1227a1d2477f8a5714862a14548837f1905)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47543b788f50c363e0c26640a1a0d2012c65e80a1088202dc824481da1820df430d879d03ea0d245fd805305ca184c48d92830c6e1d5c2f789c7024e20740fa891b099920762f0861320691fe630884cc8fdb16e46f947e98b3624123eed19706791f6e1e983d712011ede17287570682400c3db47d7a0aa139a3dbc2e5067a002c5fd8c5b0edd1e4e309839504260cf23b7c34110f6090a37dd28108161bb61e3852e8d6f0f641e48a55197a285233bc5f70bea2e722bac3651f1e169427783951472358a295cad50b3225c21bec00b00c90dd61be87ed1475006e295837503ea006c1ab800b00ca2cb45f38a8f07021c4c82587670d6e27d48fa83a9057a06a41f889448a571edc1bac00b00ca006c1ab9010856b3c7c15a4355847622aa187c88901950c3604e8056861312b443942e98c2a13320cfc19f1e010b9e33b894b1a8d0b366c081471c15095e85680e08413483c070411ba10216644d240239f663c9a00dc01b0e8a046a00dc00b00360dcc01141ed8c86112422381a101d63e5a08dc01b06e6430208bd071088d03e685b82d701da112205dd0c723ba343a01ec9df09cd006e01e8745003630c4860401b8176006c01e85df22d500f601e8207001601941cd8374807b03e400d803d017607b408b830881f30824187811b017607b401e92af043e03e2104c03d017607b408b801a83db197c3d9411b807a15ec08d830f047203e6005806514ce0ba409e839b01f1046e00d857b007a045e09084cc807b02ec00d84fb0bde046c3ab830903ca07cc08b8ca703da08242ba803d23d50826013835483db006c08d8309022e1d5c0f981e50f6e02ec26284fb001608e40f6802700f63a2a0f6c39b059a019453382568237006c30a811b0c2a17940f682e9041107b600580bb098a15e400d81ed0aea019443741ed83da002c05d84c50af2006c26082e70bc6179430a8885154a0c3c295830d004514ae82f83e71f1a49b453441ed8bca185425f82e901de04e208dc5e50aea326c25f40bb8036046c2ba91ed0a0202ea08dc02d00361bb40f6811b1eca430208dc01b0dda00b40f6811b13761bea264cb95205a2e420f6c1ed0619046e08d84c91b8e133c29585d88993002c00d811b0dda01942bd8a670f6e417c332839b09920f0c0048f2c899315ec2958ae50ede4414264476f8af6140400c802b004e2a8c2648ae3045a2bfa39bc5511cf91bee37d857e8ddb1bb4005866780ca47d22ecc57b206502ee3b780ba8237006c39b82070f66199c00d85d902361cdc103857b0c121e4c8bd8f570e8a00ac98580f321811e4e103850123d211042ba845b0a56283a39bc00b0736046c004801b0bb21994796411b8bb2006c00580810aea019422e85b5040e0ae439b857b0c12046a39bc00b0736299c3328f2d0bbe4b3c12b82390ead17662ec86ed8e8a266a1becad116320df453d46678f4a15d22ecc01b0bb207b48be84d08bb3081c3db89868a47087c433449b89361f6a253c5ff0c9a4b1c3b1449b94960e0c51b8a96860f3e2c77343018a46093213bd2a1051107ee3ee917306fe0e0451a411b8a56199a070c24d0936092205dc81d0f2501b606280b30dd9008e03289f48037008c070806d00361cdc0f6802301c201b400d88a30e6d006e01180e104c203a4906802301c2006c075826102360c1c18481f50175046e01180e1016e002c8a285d9015e01b47c2801b09ee046c5dd91b9130d046e01180e101d6002c8a282610036131c25683010176245403288d506e902ee256898709ee34c428d402382361dbc005811b015e09dc0098023024e12b405d802503f607d448a86ec83f7046c05e8013004602bc13b8127095a020403d905f1f1a2954237411b8236129c4da81ed107630c42ef81fb00160e6c00d905f0fd23bd43eb87f90a2e2b8a3fcc7d707361dd471681b08fd3146455047d792ba165c3d6ca6316f60e0c55844a79376129a337c6312559129e08d800b073643040fa883b122a081c032837594ce1c4c755411b8236006c00584c7136a130492b839b00ca299c3ba411b803613dc08d830f14be07d41ba899a823712b4091811b218207d456f840c82f303047c6401b801605e40578a1b01c209dc00d8c9b0eea460c65d87e919121fe213bcc9b192d05e63d68179094e07ec4cd41798f5a26d461882e7117a07b43eb84ad095605e44da866f163505e661881ed0bca1f5c2f1827702f20eea3d6c7ad13761342459c609176d1eb6451830f060e43042f187ad0819221668e822d1b8d05e612683070bbe002c2f7857b02f109de235827711691f5e07082610f3f03a414846ff818a02cc16b46ed85ae4a522c6c46b1f19104608e83b5914a06ac4d2438d8fae12fa1b6c23301590a5614a84be86ab389430a82098412371a1a9cb790b2e2f5a182c449130d0a966ba81451c7d09de20883cc823b166449b806183562f1a005c00b00c1038663f8f25008a0c3a005c5df0c66002c1b683531e6e0c24118830480c30d4c00582a506da17bc0309247110a378417286190462087c1de80ad06aa0d0432e837b04c23c9411c87e3026a4a0c59481e5015e02dc5d7862d224e1c6c3cf856f1dd2163474a8e871d4a375c070406180c234842ba801900160db479280b501660b541de80ad0cba0e8a030c11d001617bc6908f9303ea30142ec85e305ce) (ReplayFast.packedGroup 6 0x5341bc40a381460bf2439c11505f614e451045358d9e3dfc29a874090df03e44cd4821927e202e6738a888f1303ac2374025802e00923a2c5ed21cd1cb63319216879711741e540079a46031c317839b042e1c6c00382251eda0a7a384d22d1b911a1602889628cf30abc71345f580361c22012c02516fd16fe2058057104116ee3429078892f1844823439f830203dc8d8434396ee411a187cce509f6105c18740bb89ee120c33c80bb0b7d097695283c883b30dc478d40f996c60262061c631198a120c7ff40998c3602642dd80c30f3a09741bb92d50c5e07641f283dd1dc6184c08385eb095a128c2f385290a7a2b7c17e80f904c204d417340c3818616ec24b861b0cca09743ce837719820d0c25681d8868713fc1bb88010e5e46b4004900d21f20e7a12ec61b09a2030e06185bb09f618bc32d92f90f39074e32d854912de36ea061c745092e041c260888b0c3e1d443a4868b1dfe1c34061888b0f12202c396859317522efc5888b268187125c08380990e8a16ec3ce837709f633040ec84c107ca0f74771801b1f2a120c44484e702762b7c0178547041e074c127825d161e0d0c0618241052205bc445861f0ea21a2c3c4886f15c217d4597486f8b2628a456e9045164d1d1600d87448f132dec5ba908f16e51cb655f8ad922f22b222fac61f0e961b645178d3f074e1cb22ddc7890bea006c8a4878523fe16ea051c04b0145216e51791ff15c1212e23d9224901b176c20647d3925a45243ee87848dab032436a41b58bc206d49424745925a42648a443439e3e4b8c132802906850c761f283dd0e410296052831c8cff13ec1b88e58892f405c24b45bf8cf22c1224bc099092e0dc43ce828905220d3413085219e3e090a24bc0990f3a0dbc14482911e3e21f41a68242871f0e3c93f87d2863b13ec18e9190813302642df8a888133148408385eb0f3a019404c84ff1e5e41dc12785f90c3e1d2c36c85bb25124c3a04cc0990bf2006c083861f0e961b948a48ff900364524496867f079e125c20640998f3a019404c80d50292041c2fc861f0e961b6400d9077049e1d142dd40998f3a14847ca806506ee1cbc3c7880d081a13d487b91f31606026498e483b859e0632412c01b12a920762d58ffc8cff24b433f8c20901b14a456f809923e5202e2c98be48fef22444ff47dd822a333481e861c8f6f045489192328f67265491988a48def0f3c8de46799b723752290c61b0cf2134433c80650f3a0dbc00d81070bd61bbc6d88fad0c3a1d2c7bf86e50a423d8c17b903b14c9148629089fe8cf301943ce801b020e19e43d186230dee451c57885bf0b260b6c8fe89048def41dc884865d0ea21a043a586d9049e0b3c1b7826521d60f3c37b83b906f61cb23d1c8bb0f2706ac50e4679859e32c41b785eb14821bbc8fc91ad040e19e20ddc643052100ee0dd803a8e8b29341b482e113951bde5588acf1de22aa2051c277014602d413246f392d627f409646ef8cc619ba1b9c37312e11ade37983ba8c0b124c0e5448d8c260e5c8ea44639e020e5439e441188b615321ddc1c710190bfe30282fe86e7166c55843578c5e073c625434b82120b7a17fc6f71e910b7e23182de83e713dc8dc41e599aa43d205fc39302b901b632e80c5018e0e4c8d3401b80da079405f83570f6618cc31e86590986006c172821721160d2c45b87a5224d079603680bf06ae1ecc304863d0cb2006c172821721163ddc0aac0f52349048e02782fc80db02fc3a28f71017e01b40f2848c80db02fc3a2806d00362ca40aa812280db02fc091806d16521d140aac4c5082101b605f812309860bfc3a2862f0c1617bc03681f302a901b605f812306ae0bfc32c87450612131482f85cb0c5e01b41b98d3d07761bbc11f92d31f1901b605f812306ae130c17f8e8f0cb218bc3058745001617bc036815485ff02fc1ab89b51375048e05f87451ee2123409180bf03cb30cc00d4123817e048c59489ba8247048c265801b017e1d14317848d0cb23bd48604123803602fc303800b0f26079405f84a50e8a0c24091848d0cb218bc27e8d3d0c0e17bc39c82ff0bce1adc8c380a08f27181c32c80b90d75079624684fd017e0d5c3a29103237607923b7cea31096359a37dcf011e4d0c2e7af8d1483eb277c20a9162817f07d400d8b29017d04ce099880b23c5079618581e50df507d605f85ef06e6123495b800b03e902fe05f89f48ddf18ec37741f5817e07d23adc21f0fba3c923abc2bb0fad054e7de85b2815f02bc79240bb817637740a9406d808a184403686ba810b22043c687f70f462094042885a891b266c05f874523e90a8e24682a28e4737946a7456384321d0c2b1454b8e461bcc297437d84f63eac2a54349873247520facb2d03662f320afc9cf1289049e63a84ec81f7057c0cd84ec817f002c05f8b2900c903e625489be817f02fc86081f500160df41a4928305ca2fec3ab86430f3a246c07c80fb081a17842ea852701421edc10987d7067e25ac27340fba18207d41be834917f61e7448d805305ca1d5c09380f501f2002c07d853d23a2465c3ad90b481f743040fa837d06922fec3ce891b00a60b943ab812701f60f3c08492830c6e00742f785e70be218743a586e5135d03e686081f50f3a246c1be92830c8618f417283490eae2fec00586130f26207420690eb01f2)) (q (ReplayFast.packedGroup 6 0xe7627f860d12ae283c2f49285073a0ddc898833b244e0d0487c810102f6316c8e08acb2062090a1cec4ff14d216da112c09901e6133c507860d09960e741128e231b721dd440482f90b064912404c4cb0956133c12482430c4e20242358f8d12163ae2404c739050a41a23bac60d12ae25e42dbc2430dfe316c510439d8c1a1d5c278833b06824bc42734225813223a20faca3913b903ce26790c101e6417c2e5822d03ea11ac7c68e2312ee325a0fac217099e03cc26586590c1a17a4107833f147207d425285b683eb085c26784cb0b96088411686590c1a17a410781f5094616da0fac4fd126503ce267860d044a102431e81f5042e0894079846b10ce081c47c8ebc844b132c04c80f3045a089c11082250eea0ddc1ce829102de03521cec099042e03cc11682250eea11ac711839c8eeb132c1bb84ff061b44c464b4225845a085c11281291b7242bc1868757025213c42418db915964a1c273918311c6321492f8d770c921dd2186c46b0739089626588e90eae325a079c4cf0c1a083c40484090c7a03cc18681f5844a087c8f040f3899618ec267860d0bd2244c08f81191c4600bc07981a103e9244e04f8c00861b085c267880909961834204863d0c7617a451c830d061212944b4891306720be2489c217187e244c08b4969899e1834204863b0bd21124489c04b12d10c3610b84cf1012132c51c860d0bd2083c5838913061a07bc17c8dfb06710c3610b8867041e133c265860d0bd2093445a8a1b1bf6128c1864a1b89960ce450d4b07899e18342f4848313bb0ce47584913921635cc0a38e029013085c267860d0bd2083c04c822d044e08841f88913025213f41848b0903422c1c40a83f105220a2c223880918ce1dd48c189dd1d792c261078217044e08841f88913061204a427e84cf0c1a17a42248b07809637ec4b4c3390249244e2658221045a083c27e8913126725a45844913842e089c11083f11472133c30685e9041e2c1a474cdff24be3ae448988e912652c1e1f084a3067200ba551c98b08c226924bbc33520b9180e22d89a88b6f4754297928e873b3e3457e436d88b616da19cc2ed1ea10a96301897681332bc489f84cd069a0a94551801d15e236cc19c857901320db475d409989ee2c3c04c8b070fc60f7c1308f2086db222c00e834d03aa07dc119854316263ea4084836d0c3a0dec3a58f7f05f628a41ce885a960f17ac1a6824301322fcc1d7817486732c1c57842a595e20a94116821f042e44fc13084cd1fc644fc58c89f4854b2bc489f84cd069a2bc410b8aa3003a0ce45888b1904360a9258cc099162f0f7c25742a5a49a20541524b11869a44fc10b84cf1b66084c1138221249a026440a83df1e022bce1038f8d155d0ce6578913f099a085c1078af1069a2c1c0f984f71546007458781f70442004477192fb06722bca587c01f01312c2602b801095472bc41a68b0715862a8a583d13f099d27f62eb89fc960718ec6454af39aea38fc0a18e0486a721bc1a94af1869a2bcc3318af095ff00a400a820095e72bcc2674afd840e23e44858ec495e70d343308af1991a4302572cf25105a468a571c577081107d61bb809f22ca07d40be91c107912b8614e82fc82a7054c4d44a93952632446f74ad19dce362c1fa8eda853b14a414e4abf9c5230fc08b4a3b85f20a2a342c61914750cfe2f48abe867b0cf419f822701ea1a140924ac383e241dc78f9206957f18bc32c8f0e90b7216c4a34ab58c1a197c2044ab18cbe276a552c46324312a8e33189db13e90e3e32e838e860f0c1c77545798af24c92550c26f1d1906d697681b4952f14f40da4495892a2c9a53dcff5250929a630684c312ae283c10092512141298e1ed83e31dc5055630b815494bf13cc6b14117822e11aa52acd9b0b7209cc6fb4a4d89760cda525c57b2555229e08788a6938f085c00d89c718de498c1244a418cc2323251dc2ed23c928e66dc8f32946f0f2420f4a3589fe047c56192849443459c8764a1b9e6637b4795449f8c62085c24f80fd09ce283e30685e913fb17842f2923c8eaf03f406a449f842e422c19d8b510eae127a4efcb0509062c2408c81f5005d273e1eb89f0938f0bb407a89a2937f11dc30085c69377462c39d49b58c763692479cbcd11e62d724d7c1cf04ed268e10b908a92f30144100415582aa422a4b7d02914510b1e16382d692d7472478f91cc92d3027400849658bda4abc4be44639f1e184c23149638026009c1f691e8916314c47e9407f80fe22c24abc02905d6083c8d245218a420a224a5c04907d9026e280809b201d22f604f83770a0230f445e817c9277246c032492d83c607bc93e82f89237006c2b4c1070ad1105e2eb8416874740341d149199f760eda2b4c8210bf226cc311874b187a04242c8809f145232b42b4490f887a35947a34901a3164a3247ac57f01a1230608f9120917b03dc8e148b78ba64082451cfe704012226121882d04c2111a101c2030ac92086298899a8cff1cac8e240a58cfe029478245f980ca041c00d8591104222242fc88a309fa17b479788ab8a62413a451ca290a623e8c83f8b908bf322442cc9087110a25942fc91fc912316644ab48218b22006c51487650e963dfc41048898a62006c4f9859710de075483a8a628e2301443888124910b0b744b448818e963dfc36c85a090f7) (ReplayFast.packedGroup 6 0x1cf239ac0b5055e4a72398c4610ead1a7e2698f148aeb006c09245558036026409f44e381ea24ca246c01b025110fe211886e87c7316462b8644849f17ac786417f82fe093c82943dba36a1e6a19ec1f101f10ba600e875c83c3078c85441c387e2070c69641859eca4c6c5f541338c120ba2020c3bf03d217ac00d8cb103e201048e38fe9095e2c5c28e85d5079e0f8c0c281e1029a04a419e89db07b604cc1cd8db11c1221a480e81fb0c023cfc4df8e17110a192451741338266158c05a82c920d90f6e103867902650cf658b83da83c317ac1df81f1008212bc8e38645087e0bf20c2c36f059e2772020c3bf0afa01041b7857480830614271857d1962175429e848d03e20efc2f58f0709f20f6c0f085490e2605345d58bdd0a3a14c4300856d0aaa1cc439a8f7f0d3e01020f0c57d09c614f400d83bf0bd612347838527196213e41ed85290baa178c0f88915067a158c1ad90bb20d2444c14280971111010600d8ebd1dbe39d4120822b047a0d6c0208d8f1d123a9c1888297028a07847ba84b6867b07c4271853d077e17ac7838cb109f247a42948463067a3c82246c57d091a0534267448d8afa0efc2464575a566123639c84d0830b0efc0c2814d0e724acc2be84d0830b138c29e85270a5217542f1857d03e207a465883bf0bd620ec00f84fd0e72133c6f48065030a15d4834833da04e0a1424641858ada006c31187491dfe0194084888b0eb2216c27e801b0c9a0dec19e822b0de60d1406a81851e691d66445875910b6167c4b7904315b11d66514879b15b91236246839523561d6414485b308ba116c50a49dd8c8a10fc148483b8afa1332271c1f117e615f41df85eb09a23c1c1edc14d09990efe31785db0c6218dc65881f11fd2081c20680070012327c181c291047e08f414f40078bbe174c317883b031a348c1cd8007047a0efa0f4c5eb013e07a478785db1aca3fba0f4d15313f218cc61e83771bb203dc03e809f0bd60c0c0f483db254e45941e4904118d10c0e61e83771bb203dc4ee83f105520ddc6ec807d187a03dc5f581f913f218cc04f85eb02ae487c24484e30df60c0a4fcc3771bb201f42eb81f107e227e40ab8a0f08263aba507c50109c927e68a983771bb230f407b89dd9e0a02cc063904122ee14644ee49dfa0823e424eec47122ed26061a68c8c85f3405482882f892ef10cc23584c707cd245648a820692eb150c1f3497389f2196c2e785c909ce317c276819b057625a6780921892cb006c5144933895a470a489c62b1ca1242e9968a2891fb128c1f647ed94aa1fb2474c01724ed15a6547856914fd21ce33186430a35205e1b885eb0c5e1974786477583aa467a3abc7570eea041c5ae47578eea2d7400d89ed15520b7481c8775003627b482f875711fa2d7440b80f91b3a07e459b91b516d51d5e3ab877516ba21cc4378b330b2e166c5a981f1130121ce9378b5302ca1dd45ae810710e60b7c084879b155121ce3ba8b5d020e1f7459b48098c122b8a3bac7570eea2aa22ffc5ff063245b47b447758eea0b742f48b4b03662ba43308873166e333c5a381d9101121ce16e887316be23a42618a5b16820e0c90548f98a4a15dc304897490e72aa43ba8b4b0c0e417c2be8d9710e523a63ba8b4b20be276c330887383662ba2404c1ab11f91dd62628b410eea131c59b47758036332c4f64757803627b22dcc6e51efe21ca2d0cf591f1e27e406540af802602ba190c32106b507f635886b50b4107a60fe81e9005d16de2f381c7020640c22c6c2970f310926124818084ab3efc0d582551629048e02a81228a1b430c942449f9ade35cc26b8d5488db02d40598398886b124c0e34427886a19121e6c3c920f10e5e32f8ef4867300545664225816a11b20fac2ad1a8904ce32c86070692031c0a9410188ae3ae2037c13300de133c079c6591cc101be099905f01e601bc08084cf0c26255c0798a0f0cb241742658e23072e0e5408f8119102a00bc91383cd14322be2080c613099e0894028804500a6090c7c692d3135101be099861312ae417c07984cf099617a450785cb20ba07d40b284ff250a0ce4130823f04722b94024818f02ee060404980fd12e6489c0808ce900de2a8c2138d0d028216e2037c3111cf23a6c7008e6d1b9e3a4c01f806e867303cc2678a0f099607d4942905d072e16dc50785e90c26255c6f6833919d107d607984cf20ba0e5c50785e90996184c4ab849f0b1a2c1427881f50092377428692048b1b127c04c82610c26133c32c80fb0ffe3efa24fc4cb20be163424f45b79bba04ec64b458d89fa12a42c6449f899603cc2678a0f0816127c6ee9205192e0ccc82e449f8c26283c2f4895703e90e761308249a2ba498a112cdb9024a3b8c922413381e6026426784cb044a3984525857b0c76127c09992af02a904ce730863b0af618344ab8a0f0132102c8a7896500560bb46ee813318b6092c8a08261031e02dc878422581e6133c5078099044a0e7426584ff099e0924572439d844a133c30680f301320e7493280451b7246021cec261099e18342db839d0c76190c204823f04720a422dbc39d099613f44c3439d899e132c507840b00923c94124c0b3232e2882112c09901e6133c3068957099608941ce8e230eea09243ab89df08d62bca124c4ff1002189c125824905a20a0c08b886715f9))) (q (q (ReplayFast.packedGroup 6 0x6c82884cd20f2203a043c65b01763bcc2d68f8f1a0a486478086bd02ca211c2d080e701d6023c188806b00363974307854f014a18c42f68483245a487c19083311cee3a646e5829704161abc1618d6d010e3a4205fcdb10fd901ae05d857b01763d6432d8ef30b5a01ac68292191e0223ec4238e5d0c1e02942e580bf02b213741928566817f02ec0358d0509de3bcc2d692191e023d64066408f81da4862035c0bb098e17a4779865b1cba183c0528d0509de18c40599217033649b492c84e90bc217949388adb084e01ac89782811e1e0e5c13c81e10af604a44f485cb0476015a035c0bb0cb6485c93686310bd213bc72e819b09d2109c93892590166029403584290af602fa035c0bb0166196c90b84ef1cba066c2748adb24da18c42f4842724e249642488423033a060c2638ef3014a134c082812d02ca0cfc79c8fab025631bc01883010c56055c0a8894f00d6023c6d4406b8d0e09b47248d4d00d638ca0a8c1451a6a34ec047868302c605446ab41579b1a0514489412d814a02ec32d8e5d098e13bc0cd925909d2485c93692710c6217a4213848d020b067458f80bf0c56325a05fc5cb22b2006c10e8f1f017d02ee05d9219020a054a069c93d0ae224da05dc01b0176486408280d3014a3414318812d1f1e184c1b28aa514a21d6442380cb01d6055c26685ed090603545658b05245a16dc190842a82af48647c78d050c261d64552884706ca196c08280d309de18c49778d9921f61904526412d825a02ec15c9219020a16ca096c01b014a0d6c05d80d324323414277812d0afe2e9c0ab81f315962c145288433031e214c121412d81764864082875f0259055e0598ba715962b6c582412d803602941ad80bb243204146828a51025a472c065412d81a6486427787590bae13948708a3f174d02ee90c8105014a341432d84ef1352169462f854d0036175c272925903360d6c05d812d0e9a01945ee412d968a0adc7cb80eb0b5d02ee05d89a90afd02ee4d485a518be175c27784e52432041406980bb174d0416277845908b62aea069c0d32432196c0ab8467020a175c92c81b70a9a066c09641b7a432055c2778467020a175c27290e102a6006c682846301a61f8c05289850b660ae45d3835b0ff2090a0abc0d32432055c62f845b0209055e90c84ef0bae139400d8db920f104163ac85b318bd034e32d84ef01a6175c92c8171116d034e3ac81d2817f0a2c1bc40bba1c62c12055cfcf1159029605280ab0cb613bc90c80bb017e0d0c2a68393235e2d2408240bf8176486405284ef017e02cc5a480cd820a23ea05fc0bb243202940558db31a0a13bc8d78ffd20ba175c2729259017e0314096810521c21fac5d340bf814a341465985b28177486432d80bb23ee1cf42a682af01da0c3a05dc0bb1a0a0e441b880a50cb60e4c87d80ab235e002c5a491b72432414483c40bba43202ac05291af01da2c4c565880f06b21332052c0ab1b66196c27780c9016e031c90c845908ce104422d80a51ac502ae6d98d050cb613bc318836f155a123c05580bf0e5a13940668a19003602ec5d340cd81563414396841a8157123c31884ef0cb60dbc55682671b660e9468286470a22134c0b280d302ae242c1c8841705963f7406682b50c0e183c78e856f1dd6062c0db86a50d4619d438f850f1d4a02ac16042b589de0ad42728d0501a6123c0ab890b07220dbc32d8db3082e43ec354800b1e02211c0ac86310ffa17b417c42b59a0a034c247815712160e441b7865b1b66105c87d82cb16261aa4005815909de18c42e785d70906122433f84cd0256074c145862b002e0ad220bc4ef082e2842396c4ef12e63cba20dc4ef0cb6123c05f84e506de106c015815d01661cb465987ba817f175c24880bf09d9123e1b7865b09de49642748343091e3c24471490b8cb647dc20882ca91db43147a4488b97e603e23fcc48309ce2c1485290608b77181c3fc41058b76041242dc4af0a8a149c98d47f79ef63dac1e98b408fe725044938405120d151e8d985468f27149c206474d946623b238ac5eb2155162637c828c8b0b4954276458194022ce2216c111021e2702214c261241e05da052ca9d014a0c3e2eb830e880709841244367820e28a420189d7010627fc2168a1708f21fcc444885b1176052c214861f0e961b6438a8a2b0b1216141b390e506f63dcc4e54429880610a43c944039216160451781070eca1d2477f874b0e2a275c2168a17010627fc6708fb521a6272c50e8a0b029a222c201874d1456409427d81492221160651781070eca1d2c3728a291ca6020c4ff842d13da1fdc1e989f703d216043a6488b9ca628bc4eb842d0bd63c0c1bd837f0012279c4458f47263e1d32445ce530bd63c1c3318efc867b07a419e474d945e17cc4eb842d142e020c4ff88bb029628ac38b871d0e9a1ad430f8ff1111510b6729842d122a03e2216c42d143a22240d588ba885b28a4444932d09e6394c31885eb085924560f8895481074524729888901061e8c51484fd0bda18c4996842d9bd23dba041c7a3098210b408380831dda1872041ca1705be04241ef88bb09fa28e4834808302da052c4eb488b803a272a42dc85b111328a472981e92659216e32e865b143a279c0d688ba90772244511475d809603dc0b7812482ff14041bb809f02fe307a3accc5f0576) (ReplayFast.packedGroup 6 0x17b41e49165038e028c2f684ff0c32048c003814d00361d1c49683c922ca130423541358d6e03be2b780ee808f04d402341c781a2304a09ac1b50042130c2bf40478146001c0da84810bda18640918047038e008435b8c7d20f645942618ebb003a2f745eb85711669028e05181b5098224aa023c62f008e0a7a051c0210016028c31989808147001c0da81230c3212042f68c7d0d6e3df405140ef99fa08d410640a38902102c31d89808043001c0f790250042028c27e81231b3e130465440a3836a266a010c007090218d48518021004e00ac051829f043a001c240863521460084013802b01460a7c11b8fc0814708e410f8a9e8043120401085db0c3202dc63f829f01460cac25f40a3846e159a010c5db0c3246a47e1902525260cd421482390acd001e05180070986008443791f4800f12a40a6800701de0a44130895a81df053466081b50bda03bc1308439026a191414f8fed064a002209ac1cf009e048c30c84810bda18cc4388135024618cc8058c7c81df001c0e790df055225aa003c0a3036a053424082250c6a102c1818311056218bc21c80091a4603bc00342b184ce0e94167828905223c7c130836105620eb42c6829701ba3cc2112c1cf029a028c0da84c3198208941448353024631f42ad8619090217b40108ded10e208f43424225829a33040e7812318fa156c24085ed217206d426180a3044a367c6f68352844b186409a91ab0689073e0da84c30afe06d40e7905e83d715bc17341cf839e028c0da84c305b1073e0f580a300423ccc0a684811bda0e9c61e8123098206d430c85ed18fa1ce429781cf21be0a2421e8867076224aa0f5c14d0246028c26081b50c3212042f6831d250a102c31a905f18fa0bb40f58019044a487c13b431d814606d42618123063a0b662b782d8863b18642f6854b18f90b660a684810c6a08342058049074d07ae0da81230c3217b463e854b024631f405181b50c32053424085ed250a03441d3801905d9028e05186192525028e25681b50986053418e841505b218c431a83c5002e07ac05143c58bb60e9c14f820d065647342b742d9882a04d430c814d090217b416c84fd12ce0f142ba42d985b2028a20ac31d098205340da811f074e105420d916508d627ea214c29f18ea002220dc14d074e048c30c85ed0836027c3368a36883713fc0a6819902f9105608f84ff026e04d40da81230c3212042f68631245a329c27280d520f61aa41ddc1cf21bd0c7609a831d023e12040a683a7198206d426181230cda17b41dd43cd9ce2357c1fa8e728777168c2bf431d836a130c18e83bb06a60f1627e81ea877704d42ba431d89e2259a0dac123029a0efc63e8527077607c466083c5026a1c8418e84af036a012c11e8a44836b048c1df8c7d03e2053466083c5026a0c7426081b509021c542618b0f081618ec4c08fa6878b048c24083bf0e2a07c41e28b0f1f6e130c8fa43c582460efc260814d03e20eec2618619090217b42558929155a12bc115834d047a0d143328b0d072a487a1ddc123077e31f4294814d090207c41dd83e5078a102c02582fc878b130c31d84fd020a47d21ddc12309020efc38a8c7d0a4e05340f88cc10e42130409a8685074e130c1dd8227095e2c6458b84ad11e611ac6b843bb83e21482176c52f07760b6600b89ae8247178c0918fef05b105a60b487f285d715bc75d42e5848e0c8c12642d99336048c17682eb05ca178c24084fd23d2106c010802f024a441491584150789048e09182eb05da0b6403d802f07b2177c18e899a85b3130409184ad09520b647998ca91dc50b6617582ed02463ecc0a684ad0952060426184811e960bf40f8846b05b223cc549878485b30b9416c83cc82470bac0a6812288370534240809d1bda014417e4417815a1992208c53910ed0f3600e886f0c46075454589f2878b0bb46048f04874f09843cf8f24872f2d340d588fe870b17ac531854114050dfe74c83a71d510d968d8918902b90d6e80891f503d227d21aacc4d189e19121a1c8a712b10cfe05a8fd4866310b4462811311510c865d18abd06fe2bea187cad71096289217fc0d1047a3e3217cc5710ead028651c80a0859b006c50e42af994223b426c82fe83eb0abc0fa42cb80360d6a163c35100360b06261806e85730d3c14f42b589f64be2140c5bd1ec509b631889de84170f1447e41f380d6464a043c7c5010d078627991fa804b00a401241d386ce28b2023c0470eb5030e2f680c2837f08d41aa41b788b6486a0c1c1150709058e90585c52259055e00e862282a327241ae812d83aa04248098b0e820b07c402080f8819b18242bb8bee817718f431d82c6814b0b9c19382cc811f050c6ba408789fa14ea035c087011e01ac5658b0508664862035c08f01763bcc2d6865b1cba34140359259033625a2035c06b09121332047c08f00d6029435e8666811f021c03580bb0cb6397430780a509de05647c4808f0bca139492c90e109ba2c1419990050999023e04380bb0c1e34147c480a5011e0334231843722fd033604780bb1f12021c77985ad0cb639747ac860f1a0a18c447d83cd0336190487d408f80d62b2c40784cc810f006c04380cd0252120c04740cd810e01ac05281bf011e120c266408f8176196c72e860f014a402492c408781763bcc2d68d051f1e4864780808700d6)) (q (ReplayFast.packedGroup 6 0x2b1c2c98aaa82ff02d405b880282fb1664509416f81f243cc33d888a82db12ec883416984d609cc72f4123824609bc1398cc2824732541358c9882433434733826f1cc5047e2199202823318545f74115820e4042085c5c50e0503be83a898881c70934172832c819f027c8e74079821205fa039cd310eba0352038c07300e2188c083807080e71fc400d874b0db231e41b3807180e220140d4807280eb1b5c39240738f0e221c0388073100a06cc430407380e601d203bc06b21d101ce1bb916b00f201cc03b8631190e033c61480e31871033e6438fb90c62027c80c91ab04ca0024064841c80eb01c400d865f098e131406780750f5d033e3de811302161fc203ac07500ee1fec41387950fbe31e40e686db03b61b0c41592bb13b61f22038c071110e131c00580cf06e213ec201807900ee45ac3188c8707120ecc071d05704d9033e0388887019e002c071812101de1db43c89063022213bc5d987b481df048406784c50cc603bc1b78119023e0452077c07500e61dac07787968243378c643411f8bd219bc03a807302262ecc3fb877f0e161a84539411989f2418a08ac07500e61ddc40c80ef861629ca071c071110e131c00580ef0f5d033e00584c7019e1ebc07180ef8ef6043c08587de81c7002c263826701dd033e133800b098a131c2f480cf022a1db47a3837109f6100c0714115898a002c0678267098e044c085877101df0dc427d840322d6038e03b8c8705c60e22067c0cf0d3a1b1438280e3022a3c42071cd150f61033e03a8073022205b2038c0e300e2221c00d80ef019e1ef403c8075023213842e084db09be047c2658849236e06ac3be411f80f201dc261883d092e1f7c2ce8c790dba1a342c7882e82331c5c38e86d10d6a31e4695887502321f8426187de823311ec2818f78819f01d403c8077145612645d98719079e1a3406781110eda0dc408c87ab0a0230b4514862f0b221f043dc901f0fa221d208cc07900ea12641e987a881df1ed4077883f098620a408987e502172fc463c40ef8f6a198403a807701de20a440987e518f2073436d86dd03aa1b14344835d035604243bf810b003e21442c8884e821713fc03c80731036118421883cf247e177420540ef99961f92071c07110ca2134071884108f601d403c801b09c2287438e86b518f22b3a071c00b098628745c280cf82262eca038c0cf110e19842f4863100e2223443087f101c61f5400d80ef106a130c04c40ef80ea01cc3de8c7903b21b7c53b878681c701d403b82e107060dac36d86b50d8a1d9c35f88450016130c3de911f1069033e03a80730036033c07187bf0fea31e436f868f01de1e2c539816d10720424582810b0bda13c479787a082171664436859b07be208a077c0ef10da164443f40ef86e2197439740e38bd219740ec81ab0f0d033e00d807500e6219450e8d690f0636cc5f687ce812317b426840478026161a010c09f1335003600684ff029a05ec0238007012200841cd409181c60086010800d029a120451a81210232024406782cf0215033e65a885e8123130427f84ad001a033c077846b029a120451a80910232130c65a81b5023e2b7c4fd411f996a12b408f905f098213fc256800d019e03bc235814d090228d404884c3036a034208fc021024204642618481029a003451a80070bda0a742a2802f05de44a40da410b800e053424085ed0c2a1f2c17781c5258503be04f81171c51038e2618047000e0b2c0328a671d51024679280e302f900860068007090218c42e98295001248ac57b400d89860244090816f0232047c03e8007090217b4010800d0c2a217c077913b053e1f2c17781c5077503be0a68007008e02440b78021001a03bc032839b0216299c676410b80fa024408f811910be1854090816f000e12042f687cb05de07143d340ef8b1202b2006c021012205bc08f800710ba01f4023814d04ce081c07781b5024605a489d810b0ade3b1c71f8dd11d3a3acc5138ec100ba061c14d800c82d303bc0918021000e217402381bf02d1048e2608021012205bc08c84ff008e001c0a681a108d6048c7c88d2d0e721be420b41bf80fa03bc0da802110cd06d6189857e82d3081c557412381da045a077c4ad012100862608007059602440b782cf029a0a3400382cb012205bc7f182cf008e053437c83b90c6640540108235046e17b4132905f016a0324560892901a10246260800710ba048c048814d09fe12049428019026a0f74261800710ba03ba09acf2501c60602091c8b3252503be2bf81ea8123120494284c30982001c61e809107d607c4235885d029a03e41d388f30e45024661e848125ae4a12023c4c3000e18bc0a6804700ca197439c886f03e2001c02380650c5e05347a7404786b6120430880470cba03bc2f683570c5e053432e8739024602441678ca482471204167828b1ea6428a077c047000e03bc167862f029a197439c84c10c22006c24085ed06ae06fc83b8397230a09dc1468d03046e0342077c62f029a011c32e873909821844003848125ce03ec57b88f308d60ef494f8e571d7e05a46e7404789823e9a010cfcb0521001e0da84c30042001c1a6857f05d5001e0108007036a130c0918619090217b40238237026a011c00384c3036a008411b80ef014613fc30c8123036a001c0238237029a006c3a3892d046a) (q (ReplayFast.packedGroup 6 0x17342b385e906aa2f741c6820708b616cc15d84ec871b201c68f435599e208dc0838d1e835b16440d642cb87ee1d5a031c0671a3e018c60540918122170a0cec63f0c8218e42f78c19028e05141f184e318e502460ce809105aa088c1138cfb06be105416585c90c8218e42e7838d076d067620a85cd0b9206742b342cb8b9218e440e40918122067611e8cf08123024420a87d90dfe0b2c16b80e9033a10743ab86fd19f633dc1fc8c02859717342e480c90e69067637f87d90b9a17240768a5123360b5a048c41d082a18fc32086390bd217b42f7842b0ee60e840cd819d05960244632851b24da05049158354882f105c63243a185923abc2d583a0885710ac20e86fc8857105431c8e5d083a33ac2f4806514cd10a62f48090883b107409b80c5082a18fc2e685d10c7217a42f6821713464b6c11e914d09a23e9428d441d882a17a410b841d012218fc31c851a883b18fc2f585ed01da107405e896308dd10762e685c914a215aa20ac415083717a42f5857e86ab04a41aa4417828a300a20ac5eb0bd210362b78d1e87d72f4c2cf8bd8878b17f41c18f60875b006c04c438fa2aa2872096ccd3025a3fea15ac261241e267a13bc663077e0ad20edc01b20be2e2c03581cf0bd2196c31781db071e0eb427d8f0f078a01dc13b43ad8036274432d806b0b7622bc07d814b1ca90e3e2e5857b171601ac0e785cb0ada13145be8b8f08f6180428f8ab705ba442c33541db97160e3c1d681db13210eb600d8890871f172c00d8e6b04722bfc6378dff028e35b213bca2913e209dc69341ad835a2e44298905f075a0f5c00d8a290b7634ac886838f11090eb60778be2835b14c47d18fd3035a2f2a077c3ad01de00841ea8af5170a06b448843d5803642641b343c9803636c204dc09b04010c2e1858970875b006c0ec833d02ff006c30d81d321323702077c0ef075a0e9431784fb0cb64be482f80ef00360eb431784fb0cb64be40bf83c586ee0ce41f391c3187505fe31780ef09f6196c1d692f90c36006c1bb83bb00d63e3c0bf85a10afe492c50380d104c2483c0c043bb89f644da1d6c01b01de4c84444895485db075417640ef8776196c01083ad003618bc077837925650eee1d281570e96006c1d683670776421c2cc85b913290eee30d92ea81df03bc1d6882481df006c1d6886f03aa03bc0ab874b1efe22e417d40ef875a03bc43743b9846e02921d6c01b074a007492587d30e7e0e540a68f8f0cb613e467a83151e02146a18ac4f912c5025e7ac865b062a3e3c03585a11e02025c4db86fa81df075407743a5804201921cbc01b06cd0e4631786050ac509b613680d083cb181c87e899a8387257c4a689830f6e225a090cd0d024229646e14021804219740828db30385076630d932103a5070e0f2879d1972070c32e84f9262e29720e1c79d00420e440e185eb03b2079424b83970e5222fa1cbc45d04b90e460f28391251a125a1c8c1d900421e7440b861b072e0e44268439783b2197401080b7016a149457c41e580421e7440b81c31b6607940ea83ac83cb006c05081e4872317ac00d862f11160b7c0f39169094a45d20f2c10700360e943e183ac81434ad444584fd161e0f7c05041d98036070c30981070be218743a586e50baa00841c490db03b20754084888b03c907663a586e50c261754010801b07121e740ea8817003e10341e783968043430401081d90cba0b3c638402183b200840ec81c3073e0b3c1c883711ea61a6c148439f86e20e7c93941d9803636cc48d81d90c3615bc2b4893700360d9c1d9c6230e963dfc67342d39236186c1b3856913de24da0ecd0c110d60dbc0ec8f590c1e197416983b91fba2d244cd42d385a63ff20ecd0c1003619746d9891b0c5e0dbc45f873903b10ec630d857e84bb006c317825d0841076643781d503b1078603584ce83b327cc83a81e083870ec40e181d913350c6e083886f03aa334c0f0c31b14f9070e32e84f31e5e336c2e785c903c2139c27690471fba0b4c62881c31f990ec60ec90c085db0bb44aa43ad80360e221d2c61b0c4218743a587491efe0e941e7838921ea074c98883b103aa239c1d643b18b2a1ecc86c43ad95ba0dac5d443a58c3a1d2c37283978c3643d40e983972452165449f43978c3643d40e9922911490e2630d8a0503a507660ec861b00d613420ecc65d0bd6076430d806b25ce133a1a5c34b1da90dce7278d8a83ff24cc0ff403d99b600f21b5c60125a10d863178351098e01ba1a9cb19152e222a1a5c7371da50d168b88ff6865b2b9c3a0432b87ba1e4a18ec72305ce0fe40588d428627085c07e92908617165456e430389f20efc1e842ed93920dca175c5cd0bd6338a038c071106d0b96038845085c701c423242e180e21a4a16cc0710cad065e0388196856301c435c400f80e2003a154c0711fad0a7654d8ace852b133c00384d084ef0f544e741cf8c8e073a137c19b20b909b63158f8c84cb487c2498264844b29444d441eb9786131430381cf0cb207ac5cb83591b6629c42c290a683d72f845e141cf8036285c3ab81cf17020f5c88682dd1591073e5e184c7176206ac49286590c5e200486d41cd924a071e83f8b80838b26742cc8bb8837f16445df41b58c3e1d2c7bf81bf05f60d2c0da41bf8c3e1d2c7bf89c911b241fc55941b5820e187c3a58f7f1392) (ReplayFast.packedGroup 6 0xb4e01d8a4c858f00ec48742c180761bba15dc03b06ad0a8e01d82a2856f00ec25e42b580762b4a153c03b25950a6601d92b6852300ec19b427380762392138c03b075d099e01d873284b700ec560424f807625f20f5c03b0ab907a601d8ffe83b300ec90041cf807649a20e6c03b1e1d072e01d874e838f00ec8b441c5807642e2060c03b018106fe01d8de8837b00ec0e541b580761caa0cec03b1e5d065e01d8644831300ec2f3417d9c8a05146bf417986464aba0b3ca0d021e247a09dc8150276121c2054021807603040bc854310cd007e00f801b004207540f88388803f008407c801f02ce222c58b87c5152d059e01080f9003e07a4096c01b03b1007e01080f902ce041c30d801b03a6007c0968a4282cf006c0b3861b03a624444f78a6482cf006c010810720260e94877861d0ea21a2c30d81d30fba24fc49e908f128d056e279808480430084032414b8076428c2fa402180424302049c03b1e8d0086010800b05a50086010861b09a2003426740218296033c27d86630042056c0848093059e47dc468846f0a35056e083816702b6246c8218ad4819f00ec331836f019e3c3c04f922b1f723f145ea82fc82cf246c0108bd88297056c48d8021020e052c54083b31271052e083815b02ce0ecc01d815b02ce0dbc0be86ef010a13e46f48de31236041c51e814b04b6323c1208c8082fb246c18d4167820e246c465893505b61d943a587491dfe00ec36c85f306de1bbc46e808519c24b641c192890b1613520adc91b0016288a091c60d081100f60ad803c82331d5c08c846b0a4504567c6875681df19841b8824f0ba643f2050ce6106a218cc3d282c0810b06fc5dc8085014226740f48c208143099c86d409987ae1d5a042c08503522492042c0851615024606e82a8803f041c8ec801e810b436c0df8115013202445e080211786021400e80a0813302445e08099060621bc0ea8021178617cc042801d036902865628923021e410a04ccbb1010a02445e081570e923bfc0108bc30132028432581bf177a15e45dc409981de14440488bc10042235c0428091178200740108bc310660ba4153809904ce055c3a986ad0e961b6400d8a171592249442a82dd2086457c1c384730a2a059c06f81bd06d10286077851101222f0401088d68133048c00d817d014202620bed09d1451048e00d8123133a02140488bc102ae1d2c36c8021178600742cc8ac512460b74821915f02ce09c41b4412382fa254208ac091072e2f02077c0911782006c1b380850132001c0e280a181222f040108bc30be6021400e801b036a0754050886e813302440e68bc08123021433080910132276c3ab8ac9124a2e044f08bb8813302142618099069e19844ed8db310b2235c67c82c68133006c50b8085098e1d5c0f586470cc2276c7308207003604a4262834f01de313c7038099176a2e043c089e10fcd03be08781131211021604280ef178217e45dc40ef810a2f040488a75124a041c09681c68123006c50b40858036285c04284c5173202445758a74812302142638b80810b0214261860b0036285c04890fd177102463ab8a7517020b6c1eb910c810b2e640428bc315322f0c0e78607012243f4538409182620d6471c40858036021404889c502624af44e94091810a024408788c7257e2362048c5070bfa06ac46381311ec61b0438684b8810b006c50e892114de0b6c67386c10d9a0f14567406381ba062c154403b80c617ac2f4803b0afe090411682390a9e021201dc03b0bd617a484b840c810b018c0488261193a335c73b88f1185d00ee01d8cf100c6024431f86410bd217b42f7823504c2100c1488a01031216046208c4904e626e201dc4290bda03bc6788063012218fc32086390bde146c075920f046a09041148261056a20b4148886f087e111c6338085111e312462983e3188231146cd853700750366075928c811700740ab869107fd018e3ab8c0b00c6345c08a8cb7011632ac11b8cf08117048c08a8063012217ac2f48247048615fc651854f0122036494d86af0ce20b0c80085eb0bda17bc1f383391c56108c0458c55186a050c1f78c6b1a2631d42268d1b032e34020c4c5ed0bde04a208ac1151a3e08ac67841238122337208acc0b00c61d5c1fc8d16810b02440918c2b184609a4613406380c617a42f5811480c70a643ab8189057602442f585e90bda02142bf8c1b048e1d0c7108062810b067404281890576024484b82eb151a090c6a582b70b62105a0cec0851fb60622042c189057602442f585c90c7217a42a48085183615fc1808327071902162e486390a920a6415d80910bd617a40ce857f060233742f485ed09a2021465185c90c72152422d85ed01de0d540738ffd0df90d56048864105220d541398c3486ab17ac2f488ea833b1d5c0ce806285d717242f4822b05d50a6660c8c150742062c2f585e9183215fc2a782bb17ea02445ff8bf911e201c45f4845324e2303a0c4c29905762fd4603809117fe0d542a7818907762fe4478807117d249c4607845318290eee60c83a18456300a14cc299071b17a42f6876909990a661c685ed0bde0e8407a8129221e05940488cdd1a020a6461a43a1828e31521c6c2bb19450d5620d8d1e810b1904048807f0c7e173c8f385eb0bd217b42f78315077621bc04242bb8c7233c410e85c9046e))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c2c68faf05c1020e06d81c3218204b4083801f003a006c1ed80828387036c0078ad4837f3f445cf415982b202120dcc3eb17a106d61bb809f157d068e241808481b704b4083801f003a006c06d83df03aa079c0fb819902123e04041416f801e05ba0bfc00f003a05be083801b15aa1e6c041412d93360cf43ce410d820e006c30d810c81f3007c0ab874b1efe04b4083801b0c360c2c07c90c082a3006c176886e825b007c0968107000e2bc2096c34d1585041e1ea8107072e04b43cd8ab6825b04b40bf833d079104be0078bd8821b0c2c07cc15103a5037e007861b126e074c4408b1c81b705bc07c92b5198a0d4a05fcb05010901e62868188801f20841cb893b02ae1d2c36c8f7f13661644007807915b9003e00785311f45003e2c883971276055c3a589b3001e001c2dc8b90801f16445d4800f1276055c3a583970db23dfc4d985310b222b7403c8fa2801f24ec0ab874b0dca1d5c80d83971efe16445c8800f021202fa007c3970b2224ec0ab874b1efe003c05fc35d15b9003e49d801d072e04bc0ab874b017e2c141e780db0a66075c0ee85910eae3dfc08685f70e923bfc3aa89b305e619a423e8add03fa22c41b782c1179621e452381a321260fec00780df05c904be25880bf0c36078445540bf872e24ec0ab874b1efe1d240428899139204bc29980be825f06d449d89b3000e04ba0dac93b02ae1d2c04286e50eae445c66f419989fa47a400841738bba0baa095c4e50109033e06a8084817f17dc42540bd987e21ba03dc3d30ead01de13b80cf133501d618d926280e70c24039406b80522cfa02cc5df0ca2331a013c07525c9008e27c81be8043009c011875704da00842be8027258a172a013c0210afa172c26280271532008c3ab84c70036016427c9151063a012411a91d280b3008c01dc65f0a35008601184c70cbe008437880230c0e0d646cb875700762c0c11f82fe80773ef44d486070e7a0e4c011887306b2250c035914308820792010c023098e197c37880230cbe36ec0118757004200ec7e3826c8077008400d84c7025201ec2e584c5004e26a4303873d00461d5c03580850cbe27ec11d82350452146c27c8077007602fc3298c470ace34dc0698db11c2900ee00d8129111e263c01d881100b2070a03bc0230cbe146c27c807680f7008c263801b0cbe18ac6dd804d825236c46ff402786a226a401385cb0ab2131430380230eae197c4ed8957009a08b4376826c809b009c2f18f8f098a131c3038341240a205419c804c804f197c01184c7004e276c37840278c5e006c30384c70046009c1a8804d80461d5c303873d04da0984010865f0036131c2e58dff047208fc7d581211b76223a013c757038e470c931826c8047009c32f8e610045009e0358027098a131c00d90511e5226a422d86070c5e197c02685e300f6099c86e815280f7006c094845b0e7a145c317807b01ee0f2c28b80c1012605cc236844708dd01ee00d81290e7a01ac0f9910f07960e7c2238dcc809b071c0c4812b002e0bba013c02713523ef4303873d0eae00840358085009a11a405e807b0dea09849388f01037209bc64b862b05ce03ec1fb81471c1901364d4845b004e01ac02683370f1205dc0cc8351192d013630389a908b6009c026833722fd03ee6c38d8b09ae355a05ec177163e01f4780404d99ca3ff407391ce8077006c4cb8b8b12a6332c4b64027804e0084303801b0c5e365c1bc80c0804f26a422d857b02a500860138021046a08e42e54021804e07c4263801b004e008428b862f0cbe06d403f812900d6131430382fd0eae02f4026862b0076076c07d8d370fb637fc0a38d6a807700844d48027098e145c317865f036a181c03584c505fa02f422d8315007502f600d862f07ce0ce4174831508c60bba03fc37723890136026801b069d0136263801b025238541af80210cbe009c28b89a908b618bc0da899b0077118c01d40239352116c0a94021898e009c00d862f0cbe008427d8377036a4712010c0270c5e131c3ab865f004606d40268287050609fc27c8ca5016e0a043038757098e009c317826d004225d40e5821d255e054a011c0270c5e01ac2628607098e0bf43ab807f04da0f9c02a8339004501fe0f8802780fe0b4403f802700d6131c26284fb0a2e190c0fa86070c5e02f4132828e817b1d5c13089d504d9009e05e8027050a076205ec65f017a031c112851a804f1d5c263865f0516004c01380af064e0fa4237826c864f010418a428b83ea032c7c7826f064e0ddc00d84c70252131469b8357122100ee03586070076111a069c0d30ead01fe03f8607051613142638fbd00d60d521abc8bb123a2bac46643558c5e09920edc4c703b50c9e3178c6c80ff1d5c03f8517098a13ec27c887d09ee0c9c140407f80fe131c2628261064e0cdc1aa432780d6181c32f857d156232c4193824686ab1d5c130828187ce09b203fc07f0cbe0fc40ce804104c2131c262806b0c0e197c140862b0af6090c19384630a350a0600d84c70cbe2dbc1aa8db10036394c03580850502069c544859114790d562858af4869f131c6d8433781ce180c237407993920d740ea807884bb01ac042403b80760972193c03b0721038e01d80e284cb00ec1324323807649d218dc03b25bd0c0601d842685fb00ec21a42eb807627f2174c03b18ed) (ReplayFast.packedGroup 6 0x24342b741638a0e0e040b141bf836e11ac27e890d12ee06fc22f856d038a365c1ac84a30986181c0e1820720b604ac23d85090e4e07564d68ebc838b06dc48681c503aa06fc0db890d20b611ac27e89770946130c0e1812b08f6142489641d5837e0c440db81a10c0e196435d41c596460be458e41c3974a0be45d041bf836e070c4868a7f05f206fa0e1c1b706be15b4261801b16de0d44235863307be01ba0dfca85036e15b46948bc903662c8a0dbc4c70ade0f7c01e4133899a197c26681330811067e1fe875683330ffc3ab417f87ea1d5a034c0690ead05e61fc875682eb0fcc3ab416f89a6107a0b4c4d31e0905862698160810b139c042416789d202120afc4eb0109055e203808482ab104c042415189ea0212097c4f1010904b62778084824b1224042411f8c620212086c19b06c9041e3088344820b0f0c08f40f989fa46fa071c595003d036e06d80e31b7a09a46e240e382d22a8206fd20f0816132a06ec01b0c5e073c1f640db9cbe36dc1358e64801f003c0b340d5801e0d0a068c00f02bd030e0078dae8183003c38940bd801e1e32052c00f120d028e0078944813b003c5e64097801e28c2045c00f11c1021e00789488107003c4674073801e00f4181901080cb003c4c64057801e27d201ec00f23e9007e0078be2803b003c808401186b6003e07c8065001e055c3a58f7f00220432007c0f9001e0074041801100360de400f829911dd007e07c81570022020c00d812f01be14aa00ec1570e963dfc0a8801180220d8c4374011820e020c00f80a300ae07c491b80730cb618f40f7801b147213f400884451dc6078c6fd803d046e08bc11a821d0eae034418384ad010e022c2728085003a185c8ed851d01b9007611a800f003a03e433b80e307721424190408b8872319c1464087846a08dc10e800f003a1594777867701c619241dc4073820e007c04184fd0022028c28d92368023015c0f8803d046e041c041801f014648dc10e81ef03c611a423380110c2e43fc8ed817910d615942d0851d2056037418980d48023041c00f801d246e020c00d8a39001e08dc3ab81d502ae1d44340874b1efe13f433b80bd1bf63b8c23180e300e600443fc8eeb0212021417d8509141101ce11a8237043a041c00f81570e92007427e80f9001e12b421983b905ce1394190832f096a021201ec03d003e007475d403d807a015c0f883b0807b041c00f805703de006c0418a3909fa00f42228ee3014607c491b82210c2e422c04b80fd014900f6083805703c607bc041801f014607c40398199044208e414f8233246e006c51c861b0a324a5c060857f04fa21ac8928a3b1dc6118c01e817480e7088400f80830c36160c0aa857e80af041c27e8087003e055c3a88681003a1d5c05e807307c20274224845f00ae019c0454057820e0f8400f8057021205fa05ed1e90dee1112039c107003e021c06184fd00e6007430d829501b602f42bf8105024a44ec106873904f20a142df851b079e186c2bf801f02ae1d44340801d0eae003c22f8463080206e40a38e1e824b186c04380c3020e15fc06d801f052a13f4039824718c23c92082c61b010e030c083857f003e0a540398679036e16ca071c00f0106006c09640bd8c36030c043857f0106041c043830909fa4bdc08380db048a006c041812501ee03d425280870612007c51c8ee30c360a5427e801d01461d5c07c800f041a091c06882bd0592118c0cf87d706f60ca41398085089e147405e8afa81b7041c00f861b052a006c0418a390186021c00e8757041e084c01780e301b60c2407a80f71d7608a4192819f11e9038e04383b081b7041c00f820f03320f3c0ab87510d0200743ab80db00ce0ff206dc0db0036020c0838a39003e083c6fd80c3010e0074106852f01c5036e00f801d044e088c75d40c3820e021c00f8083003621ac06180db14723b8a06dc107003e030c2f28087003a37b4084816e8187007c043886b0c36030c04e8295020e13f41f0844908d2006400f82170c2e020c082906900ae120c37992588187041c00f861b052a006c0418a39010e085c30b80a301b6217c0618161012e0292096c70f1271036e0838073003e186c14a8083012e028c0438617042e00f418980a481ab496404240a5801e055c3a48107025e035404284b5037d00f60148083020e03e400f82170c2e13f436a902b0ad6147406e8085007a4a1c28d8a5f08660662039c0db0c66041c03983d907c2007c3c78087041607a428e82170c2e3b8c31e80830146186c14a8299014a03f406a808501bb003c0df80bd82ae1d2400d800f0bee12d418740a5820e007c3c7807307c20f6477184ad0c7a18cc06d808704160e9c0e28217003a268c948837b23560a2411e80a480e7041c00f80db042e153c31e80bd0c66021c082812d0fd6037431e8633020e1d5c27e8083003603046dc807308820bfc1e68ad1134210843b7818b089601c2096c107003e085c30b85e10bca15ac384845b018211c2082c10709fa483c7998b0504c241a206dc08701b60376083801f0106028c91b40db803e18f400e800f0c360a6410381b90afe3bba043c107003e0c4404180a30eae13f400d861b196204141ef83bf010e0cac58c863d099e129405e80c115ca34c43948f8d05fe0f343b78ad100961d7406e822b1e6a29b44d0897f0896)) (q (ReplayFast.packedGroup 6 0x452011c023028e35ca061c00d0a020dc433083bd076e006c00580090806440411380c30c5e047c15c88831fda23440bd9051150d030e00680ef0cc24b04695800b0012132c305801b06e2140489b80c30a020dc400d800b02f60c6c88840c3801a19841db83bd055a066c06580c302d204940aa812a8187003433083b703360a9c08182a312310306695800c815b02b40058009099502b6006801b0c1643f4729406d8a0a0492035c00d0c1612fa023c5090a0a245a005c00d06b2002a017c02f0019002e0068661191a002c006806d098e0ed2022d087126d002e02284ad00da002c02383df1bfe255408787e8808f003403684c702390116006806d001601ac312857b008e030431b80c3015a02fc022832281931cc44d240ad801a01ac31580c10c6e131c02380af0016030c003806f06de01b411f8b030af608e4064840b090a121c0b080ad04c21ffc0688121056618b40f6801708d63c9405b8419084a2412068c89f112a224c44d88a1113a0b6c28f82ae8193003403580c1008e030c315836f047e2c0c13087e30609030e006806b0c4a43f2060c00d00d6011c11f862b13c5011e006806b0c56131c0038047018211ac0d084fd0276325a060c00d00d618ac08a4047801a002c0368047000e030415c83ac81830034005806d0cc201ac3158c8d0afa1c442bd84ab11d2131c06082d5216e045c08a40c1a26602b2035c00d00da002c69483591a56365c2e585d70baa030403580ad160615142058f9b0e2223a4104406b801a365c2eb83591a5634a4036800b098e001c16a80c322764984118920f1bda12bc2358dff00d60e3c08780d31262144c76140c3801a0d6469480070186495464b800d01860eac6cb85d3068d030e00680c11b2e17542eb8d2b06b234a4036800b136a102c2a288e90e220382060c00d06b2290205ec00724ae441c205406d801a0d6403640b185963622051c0a302f205d46c140a381463632052c0a502f205d46c240a59b260b2c77040a382fe3b72036c00d09fe0dc4330806d116e1022036c00d0cc218ac036923e8143362c773817f1db501b600680a109fe19842ee840b258201b2050c00d09fe0dc43308c2d014218ac960882d053d028600684ff06e2198445b8d96813b35b403bc0771d75025e0068acf034e2da408d809382b6418a045c00d005e1f42043c0cd001901de0bc8eb680af15ec006403d80fa01da013cf3b004e14240a480ce8047380c40a9182803b068c097401182b6059a006c03d003a003402b83bf0046027400881ab014502160ad819c80cb3ae472a84d71d690146756804b82fe35b2006c01101a1001e261801d0986001c7db803c800f001c028804b0f8a0f7c00693010a8a03d4042400d800e00342c184c3090214fc11c8745046e0a7c38a820701823af2025c4c300ca07c4003c00700962fcc042c5d52525012e261803c801b130c00840078956001c2408c9b001a0534195804b07be07e442e81b11f3e031c5368446809700340a68084801b12ac02583df07ca001c42e81b10166006c79a800d1a65012e60b8007193603d4255880d056e2b7c0258ae10362217406780c70a4e2a1c223808589860192003c4c3000e015a03bc08102bd01ce70d8e1d09ae37c202cc16d01090026004805900ad01b6907829e80b301cc004c4c706b2006c00484fb06e2100c58986e3053e09c2007c1291bfd0026263801b02520d646ff80090036003c6d8401f821632ba004c109239e01dc33184fb0a360dc40bd8093029218bc2e982511f6200240cd88830716195402c8fa508a9003e08484c7001e007c00d80c2803f130427b91cf06e20984186400f8036131c08484c109ee198c28d834d001e03f4930816d027e033c20580b3018e49b40ed825b058e038c06a400f898e042400d84c100da28fc2f081a3003e021c007808b012d021e51f86630bba48fa00fc4870bae13dc084801f06e207cc0bd406d869a042426384a300da303400e406d8cc613dc28d926d0386024c036400f801e14240434097828e05046a8408d9b2a2bbc6ac408b846a0904207801c810705e4058406d8036131c061401f8036007c26381d2803f131c08484c10036003c31784f7021e02f41d68083026200741e880d50c5e13dc1e891b9098e02f426083ad04ba198c00f82df014a05bc202806d0c1e0df4481808b04a638c2036c4c7017a18bc03685551c95021e04b810f010d01ae0a08e3a805f0d7c25185250c120f741f2856d17de0844017806b0312071c07f8fd911f2087c64b406b8c664372016c1c5098e24340e281b7098e0764016911d014100b60e281d903ae077427f856d036e18241af802d019202dc22d90330bb6217c861806b1a5610f48e48c3d05ae0232016c1c503b2075c0ee84ff036e1824263835f005a176c296885f218601ac21e8471116a207c05a8371187a097c046c4ff098e052c06d897b03662692016c1c503b2075c0ee856d036e18240c784c706be15842b3802d037a06840e1808d031106f61ec846a811b13fc0178103038e01ac21e8176805b00b40de81c903823f0c04686ea83bb06dc0e2860906be15b47ab8dfa83b7438434c41d9838a06dc304856d1b2e0714263825483af071426383e108d5071600e83df036e32c403241c38c5e43841d18008825f04bc09541bf8bc2159a0dbc1bf036e) (ReplayFast.packedGroup 6 0x984116823f047239dc02780539c723ab42568051828237fa027cdcb1d3239ac217829711b5008e00d8c971c460454003807f0032191c00b81a1067e269c1b68ea91aee19240114019802e0064081800703dd006600b84cb013e03a408281d900fe013c11f837f003209049074019803207640578261047208fc00b837f04823c9402882b3002a03140908a3b02d205dc1da405182ce2c7c0054019839206f400c848b1e4a041c05a8232809f03a404d8eb7020a06f403f805500a2014c0274055839206f40fa85730486014402a80dc809f3adc0de801b03c201446ff833901ba013c86681690181026e00b809b01d104160748017099606f409284be81b303640f04103813e005c71c8131032103a604f801701d101ae003806a81ef2f3c235916f1d6d01ae00b801b0a0201aa074c1b3179d02ee0d98bc8813f005c0958183039218bc2cc85970266002c0e6819a81370cfc0d081c9037a01fc119409585b60e0488c8f450eea17fa03fc99b0382015c09d863d0c76005c07480950136027c03f8e29095a060203fc057012a03a400b809b03b20cfc7d2807e8137070402b813b0c7a18ec00d809b067e03b412d88c1040209343f181348137015c85980bb1e4a026c0b781d70556159205dc1c100ae04ec859863d0c7602d47c384ad026a02ea04ac0e90382015c09d801b01ee117c0818105012a3e1c7118c00817702ec04d410588be070402b813b003604143e69251105a453c711809b042a02ea082c45f0382015c09d8deb04c2028a04dc0570036092c12682110135040e0e08057027618f431d809f1c5245dc1e18da3030103de07480170382015c09d863b003601ac00b8eb7067e03a40e08057027618f431d801b01da100c125824d0422228a076c0ed02dd03a600b800a81c7005c265407f8382015c09d863b1952006c61e806b2186083a036c0171eba2f2a035c09f117a01fc0da402180da01aa00bc017028238e200bc01b012e005c00740098ef20cc41c080090222067200bc0170cda0084071801b01b6325a071c0170042027404280970036325c0ff810501ee056442b849e8043008400b866d012e071c00d80e3027617541048545192e44544bc80e081c7008400b80c310ee025c006820701de35da01dc261012e063c07140178076005c006882d1f363aa2071c10307cd00ee13084fb012e003400d8017105a02d4074824906ee07a469c826504bd008604b80e2802f02bc04b800d0312005c11f913b002a216c75480211d59005e006818904c213ec04b801b00761f8c07582491e4a31fc1bb801725fe07a4131812084d33ab44168d6c84cf3ae475e86491d51057e0fb80c702a5042e08589d902bd099601287cc84bb140c2848bce804b030c0f3802484b7070402b8f5684b3030c0c241ef834e06cc5cd40b19db202c477440ab935607345b8405380a60372010c1e5013207ba004c00901550036010800c83eb07d40064255869e0032091c1230019094e1b0800c84a309bc006424780121b5205dc00901750916553800c84830024236423d80124caa11bc0090549054e0a9800c846700241a44231956a0032079c0f3001908be404800c845700244dd422780121252112c00910f5088e00486fe844300241ba42138012126a107c5d900190836004892a8413484c00641fd93b600320fdc00918b507e60048fd2829f00240a741f780121aea0f9ce61001907be004895c83db002443441e9801209620f2c00903f5078e50c800c83c326a400641dd9fd600320edd05d001907662e5800c83af002439d41d39a8a00320e4c6590019071e32f800c838b183400641c38c1600320e0c609001906f6303800c836f002446141ad801223da0d3c009160106760048af483370024576418980120e6a0c1c009163905be00482d682cf00241cc415f801227aa0adc009164d05560048a56829718ac006413b88120032099c00912f504be0048a4e82570024597411d80122c9208dc6270019045e314800c821f002446940cd801a088c066406180c22442085c009137a455a02cc00d06a2217402c403b801a13ec01d4103952a012419c87cd1f66342a077c1b901321322071c00d098a15ec09940db9266388c00686250a7a071a060c1771b6102b607a9263000e2054059920e812f131c00640938012279a042c4c50019018600481a915e9010e1a8800c80170954004c00d06b2003404b800b001203040428043015a006c3308129220215f46d88061122224dc49e88cd128e166404c85fb0a3e0b6c4528c4f1bfa171c1f384790125018600686610012002c880857d00c2002c66f80990b22002c00d80431b62128438586b1015a202c04bc00d0086025c89f81ab01c5025e00680430036002c09480db189e44fc00480ad012e2e1206dc00b00860f22042c0850356036a071c0ad0036002c46f893712220b7404c8db12129036e06a80431f450356865800c810b0034010804301aa021449740d5810a00340108607008643f47aa4085801a0354010800b159e02b45c286070cc2060c04281e481ab003401080430b9603542be908081ab003400580210359034e2fd85fd1749030e2be800c808700341b88661077a0b3c00680c30cc20dc41de800b01a6010c074920f133e08fc88040259c420092069c00d01860024330800b220215f4068c3e708d6))) (q (q (ReplayFast.packedGroup 6 0xc004801b000e094a009c00f00fa004c040802104160052010c0d50005003e00780070042003c03e808100ca0072010c003001a07243178009003607f4037400f80060034004800f0212008408a833f005200c40198335192d00ce00181d903a6157c2d940318006076c001800d09960024342803300420454014847101ce003c084801b00620434060403180060034014847101ce068423581d9039218bc00481c500360c04112817714a612fc0a985590521008600181d9047208fc1308021045a39da010c003001a036475b804f000600340058e691d2e0594010400f8006003426581d90012006c0078dff24c608b4342400f9bfe000c0ec80c3003644540948003001a072431780d1022a073419f897904be39ac007802988b60782007c003001a0cfc0768243001211c40738121046e076c19a84108007003c0048003038e07f44c380290036000c04b804c8053002400181c703fa07cc1188029045a00ec01a833b00a200c201ac261010a006c05680fd02ed00c60048003012e071c0f981fd046208b411f81c500360cec0c680750012000c0e381fd03e6025c02580ef008d00a60148031013200d2018c29f0062000c0e3800903e6003c01481fd003620ec2118085038e006c01b80ab133226c428f811312e235241b586c0806f02140698009046215b404281130b322e8423b849d0e0e1c04340870d033e051425b4031801e002400181c703fa31ea007c003003600c412a8003012e006c00740318052002400181c703fa00d404c803719de00c201bc097038e00ec1f3829f039900d600181c7001207cc10381fd03723af2014c003012e00a40308003038e00240f9809703fa081c2648cff006307344cd40298006071c004809703fa2e22001c0030012085c02b8029255e268a014c0090006085c02b80310f8e0a7c01481fb006900a6004801b017204dc0144035801207149544033801205cc25d8b508063000c00580310012006c0578033000e07cc319806e8067015c13080090246271c6004031a026087c04340298af201ba001c009003600a400380310006098411c80328007000c6b64031800635b40058035047e08b40188e76806b00a413080070012006c019c1230c7618f4005839d180100c674c81651cd6008614b826100120c443cc86af0586064c6e540038006019c014801b004200d4018809d022a036c6ff4031801200cc01c80370062000c003801b08d63ab421e843b132636d46549115070a388a010c053005200248128067000e006c02d89331bfe36c48ef825908d6008202dc067022a11ac221825880a700a400490251d72001c00d80771d7a0404036806b1d5a11ac02d8dcb221e014a02dc2cb1d76046c0c580d7000e006c0a38dff025244540b2800300b6108c0e680890d060ac414982a104be3a42035c01b00d501b6033801b00d901de033801b120201b608a806b9c46014e0a38dfe80a3091c38d404b9c6e05046fe40479c820504703402b8192262a014c029005606cc095402b83de00a42838eb88053081c0ea40258366069a010c0c30139006607d81791dca3bac26b8e5a802b01940ab4009802a006c00c8009015a008401281c3010a04ec1308c010015009600a92610011008611f8261047229149304009802a002401081d9039206f44b0862f02da161409c81e101fe07ac15140098032005400d8025010a025c42e925724aa27946ff80091d5100960108019002a00940039255027e04f405980c7034200ac8d4804b023620041064025802a217401080190036132c0a68025036203d40948e23034248ac8888151014203dc2828b68804b0064265814d002a2174010800b02f614040a88a8301ee2da423585050141008600c8015004249840ee824503e2001c0a68049105a149c61f83e8804300640f8802080470c042354021a026030c12b4019802a005c0e3808524c204f409f8029018a088c860822f0432030c1254017a1aa06cc1134015802a12c400c80c3002e008c29285450042243426540218032030c0118021010e087c04e4023803200840f880c3002e0094023804b067e008a025ceb7009601dc1344047804a006401081f1018602d42d780ed0139009600a84b1002e132c01080190186076463f826101d6462c7cd80f904ce03da010c0190186404c8568046802b006400a81a70042404c028402381da16ba010c01903e2089c00ac01901860054292854520260704010808b095a2fbc71f8e05043e023a010c019002a404c0f380c3045e14942a3863d0c7618cc00b801b01c6002c3a38119056a1fbc12c4015802e02ec00c80c303b200845d680190186076400b80070386009409d80f70c7618f46548259002a008c028805300d61d0c10d837e80d70764125822b0e99014e0ec8f25043e462c3a640518032030c0038025008f12bc8a780e1043202d441640238032030c0f883a701c100860238019002e064406180510042008a028c01b03662872010c0c303b2025401089ac808f0064061801b14d6282c011859f1751008e16d83811e8637e43ba84a6803300640d9806c8033005c00c800b03061664099859700d6066a00cc0170996001c01180530fc6006400b818f017e09840288da71bbe38f40b5804700ab068453d40518046014c3f1805080a73adc02a8ebb02ea014a02aceb70046) (ReplayFast.packedGroup 6 0x2df2003c0011ec61b0436681312576468455c40059ec61b2434b8cd505b6210c84f909508ea0b6c0028085007e02640d981a910c62db45e3893102b20612002c2db000a04b401e803f01322d945d081a9030a056448e40058366004a001c0010006006c0068007001200140de81c91e7a011c2358129004100160008009001a132c021826100090026000800d0996006c00180070392089400580090082005a004c0010c5e006c00781bd000e073c4a58008801718bc0e4843b032d00260008003003604a46d880328007000400684cb000e000c8f781bd0c5e072400485011e7a072c02390048013000400781bd000e000c00691ef01ba072431792f9002d001e00680070342003c0e481bd03ed001e000800d099600241308003000e05dc00540078002006c0de903724c5001601d8a450f39000e00781c9037a09440fb4001800a00040de8019001a007400a81e117de2924658800304f600e4530802f014e013a002c02300320004007800d0c5e00d4003880101862d6c012802700220a740d9802b14f22e6c00292ba804f0064000800f0c5e00d440080c316b600340038027131204c45cd40278366009600c80010c5e00d440080c316b608f2008c0190002003c01a80c3001a004400381bd0b0a3932011c001003618bc00c8035003a008c400847e8047000400d800d0f4500760618019803200040de801d009200d4130803b2276128c15d8d5a803b000400781bd0032005401a80070b0a015c256801d005a0b9a00ec001000e003c0de80350b0a005402b8019095a008200cc0150002003c00681bd006a015c00e801913f5007600081bd002a015c02281bf000206f400a8057008a2d54057800d0c5e01e40054019834207da00ac001037a00d4007815e80232d6c2354001801e00040038025002200540c787e304c2000428881b30356015400e4015802200dc00a84ad095200b4173804b10ba1a7c0398147011900560038011000214440c481b30356069c00c801d09fe005405e850302f9007608781ad257e06da00cc14f000e084c00085110022005428184ff017a0dca00ac035023e033c00e80bf02e2008a008c007006e00040c48011094612940b68487034600541098503004e098400c81611a6e053a013c0a505cd00660c48001006e004425184a502da068c242801504c23fd454a80c708321eb43988a1e802b00a472381411c15004601b80010312004427f84fd0952005400c804304c200ec0dd84af130d00560d5814e8023001c01b800100a2084c0088009035612b40a780210096217409f850302ee00546ed80b30965008601380310e4500460088007006e000428880450aca008446a80de80a300040c48050804323544164011806e0004010840b0022014c6c481471c25014e2898031028e362a028cecf0a263b42013c72301060b9a008c007006e00040c49261105a011405a80b70b6a00441a58ed1174a141c0d9811c8043001c01b80010a22062492b84ad0012010c06f803b04c2011405a80b70b6a00441a580208023084c0f68e85063e04c42838a908003000404b82208003025c0038b9b012e0b3404b9161159e2f3c2fe8051004e00042fe847b04ba1b8432781d10ec500065e782f1159e033c0a48011245e1b6c35a86c30ece193432784570002062c038922314f10146097921119a2033c33986ce809f318c1da403f80f64432000c001001e167c54440018002167c4b24001807e013c2a8805f00b200042d385a90bf60e0402891a100a61b9c3748f7f0d961d047b185390286067a027c00105b600fc7a08535009d01662cc8001800200fe2cf815a8003167c2a78647000200fc0b1911f135a025c264400185b61b0436286cd00023d0201fcba9223e001c26440018b52169c000805f007e46842a8838105b61ba43b183a91bce062c15f859b04ea0bd43638681028a06cc1718198807f0e0436786c31efe1ba484640058d9e1b0c7bf86d90dd20cb2000c59f02b60b6c2d485fb070200fc02e8001000a02a492e91990d86077c37486ab058a0ea201fc38105b6169c2d485fb00a23d048d08553040a154402c819500a61b9c3748f7f0d661b2c17b874101e200fc0ef86a705620b6403483c1033d014e02983a880b33d14029c1870121014633e86c30ece1ba432780630751013e28f82db070217ec18c86d30d16155a026c2db0ec21d8c7bf89cc80070334001404b80b2000a023c127000501161148002808708ec001403b846a000a01cc21d000500de0a58002806b045c00140339c2600c670a81791a85008601080299d9205d476740219cfe374c73788f11d3d006600c802102ea05fc6c040219afa0b2c76b40199d9635e40bc8ecc802b0064773401395d62e6a008ca1d04421a54567400f8086000a004c0030296028c058400380060764061800f004200a400180090022090c19a81da801f000c00481c50052003c00a83390f9a004c317824f0666076a010c029001e0054001800d0c5e00244a584cb03b60f1c16940118006072400481c500522584007801b09c60044010801303ea3abc06580e502ee1ffc0224029800607840048003005203cc1ca80110b6500a600180090022074c95c833a8023000c0f18021001e00541f380110006078c0324021801e005419c83e700060724317825102ba073486040158026)) (q (ReplayFast.packedGroup 3 0x6bc14d82a915ce2ada004c001000e0014089800303c9001e00380030015001e00080090622000c0028007001a04c46d88a2f09f6007c284804b0312390a006c007010a282a004c00f13950016002800f0036272c000801b000a27fc00480850036003c00280031452042c51789c3001a04c47bd87011dfe1b3432683170b3a080c814400d8012021400d80051415002e007810a8013001400d8007943a06cc0494005800e00140078154800f00240038005001e29ac6658a4280130014000800f14c9001e0d98085000a003c53c4005800200140ce82db212a0f3c11381dd03f100160008003000a001c0d98b85010a) (q (ReplayFast.packedGroup 1 0x14003811300062e540008007000a044c0ce800914ca23240008005000e044c0ce804d20963da422b82db10621b3c3618f7f0db21ba417a83a9034a) (ReplayFast.packedGroup 0 0xdc00d800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31091 : (runProg 6 (evenMask 217) (s31091,get4 s31091 0) p31091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h35 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s31091 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4455 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z915,Z5380,Z915,Z915⟩,⟨(R Z1844 u44 44),Z5988,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u57 Z3032 57),(R Z7132 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,Z5498,Z1113,Z1113⟩,⟨(R u121 Z2112 121),(R Z6256 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3353,(R (R Z7605 u35 35) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),Z5006,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R (R Z5622 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u126 Z2394 126),(R (R Z6574 u35 35) u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3707⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5255 u56 56) u100 100) u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1560,(R (R Z5765 u56 56) u120 120),Z1560,Z1560⟩,⟨(R u54 Z2722 54),Z6854,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4544 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1000 84),(R Z5404 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1923 u117 117),Z6040,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7179,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z294,Z4932,Z294,Z294⟩,⟨(R u7 Z1145 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6368,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3458,(R (R Z7705 u35 35) u99 99),Z3458,Z3458⟩⟩,⟨⟨Z485,Z5029,Z485,Z485⟩,⟨Z1368,(R Z5643 u117 117),Z1368,Z1368⟩,⟨(R u57 Z2518 57),(R (R Z6648 u35 35) u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3752⟩,⟨⟨(R u16 (R u12 Z759 12) 16),Z5292,(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨Z1604,(R (R Z5804 u56 56) u120 120),Z1604,Z1604⟩,⟨Z2837,Z6903,Z2837,Z2837⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4595,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1016 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1971 u118 118),Z6114,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3206 126),(R Z7256 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4952 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1203 u20 20),(R Z5558 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2269 108),Z6448,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3563,(R Z7761 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z5052 u117 117),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1391,(R (R (R Z5677 u56 56) u100 100) u120 120),Z1391,Z1391⟩,⟨Z2596,(R Z6738 u28 28),Z2596,Z2596⟩,Z3837⟩,⟨⟨(R u65 Z840 65),Z5317,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1668 1),(R (R Z5835 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2945 57),Z6980,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4311⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4663 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5460 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2041,Z6188,Z2041,Z2041⟩,⟨(R u126 Z3303 126),Z7510,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4977 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6512,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3596,(R Z7809 u111 111),Z3596,Z3596⟩⟩,⟨⟨(R Z650 u93 93),Z5216,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1464,Z5711,Z1464,Z1464⟩,⟨(R Z2660 u99 99),(R (R Z6811 u35 35) u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3882⟩,⟨⟨(R Z888 u20 20),Z5346,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1756,Z5868,Z1756,Z1756⟩,⟨(R u121 Z2961 121),Z7044,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4387 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4461,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),Z5384,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1888,Z5996,Z1888,Z1888⟩,⟨(R u121 Z3046 121),(R (R Z7138 u35 35) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z269,(R (R Z4724 u56 56) u120 120),Z269,Z269⟩,⟨(R Z1124 u118 118),(R (R (R Z5503 u56 56) u117 117) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2121 121),Z6272,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3378,(R (R Z7617 u35 35) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z440,Z5013,Z440,Z440⟩,⟨Z1337,(R Z5628 u117 117),Z1337,Z1337⟩,⟨Z2413,(R Z6592 u111 111),Z2413,Z2413⟩,Z3713⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5264 u117 117),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1577,(R Z5775 u117 117),Z1577,Z1577⟩,⟨(R u54 Z2729 54),(R (R Z6864 u35 35) u99 99),(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R (R Z4112 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4559,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u54 Z1930 54),Z6056,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u108 Z3116 108),(R (R Z7220 u35 35) u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z303 7),Z4937,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2173 108),(R Z6392 u111 111),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3489,(R (R (R Z7734 u28 28) u35 35) u99 99),Z3489,Z3489⟩⟩,⟨⟨(R Z489 u76 76),Z5035,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1374,(R Z5648 u117 117),Z1374,Z1374⟩,⟨(R u121 Z2542 121),(R Z6664 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3760⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z5299 u117 117),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5811 u56 56) u117 117) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2843,(R (R Z6910 u35 35) u99 99),Z2843,Z2843⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1020 84),Z5433,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1976 u118 118),Z6126,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3231,(R (R Z7265 u35 35) u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z332 71),Z4959,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1209 84),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6460,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3569,(R (R Z7769 u35 35) u99 99),Z3569,Z3569⟩⟩,⟨⟨Z599,Z5056,Z599,Z599⟩,⟨(R u84 Z1422 84),(R Z5686 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2610,Z6753,Z2610,Z2610⟩,Z3858⟩,⟨⟨(R u65 Z849 65),(R Z5323 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R (R Z5844 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2949 121),(R Z6993 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4331⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4683 u56 56) u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1077,Z5476,Z1077,Z1077⟩,⟨Z2071,Z6200,Z2071,Z2071⟩,⟨Z3318,(R Z7523 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z366 71),Z4982,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2345 u111 111),Z6532,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3616,(R (R Z7825 u35 35) u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u16 Z654 16),(R Z5222 u93 93),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5732,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2664 u99 99),(R Z6839 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3923⟩,⟨⟨Z897,Z5350,Z897,Z897⟩,⟨(R Z1760 u100 100),Z5954,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7058 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4468,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z947 84),Z5390,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1898,Z6008,Z1898,Z1898⟩,⟨(R u121 Z3056 121),Z7147,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z285,Z4730,Z285,Z285⟩,⟨(R Z1128 u118 118),(R (R Z5507 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2128 121),Z6292,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,(R (R (R Z7645 u28 28) u35 35) u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5018 u56 56) u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1341,Z5632,Z1341,Z1341⟩,⟨Z2454,(R (R Z6604 u35 35) u99 99),Z2454,Z2454⟩,Z3722⟩,⟨⟨(R u7 Z720 7),Z5271,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1588,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1588,Z1588⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6872,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4191⟩⟩,⟨⟨⟨Z35,(R (R Z4577 u56 56) u120 120),Z35,Z35⟩,⟨(R u84 Z1008 84),Z5417,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1946 u46 46),(R Z6064 u28 28),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7232,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4944,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,Z6408,Z2189,Z2189⟩,⟨Z3501,(R Z7743 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5039 u56 56) u120 120),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1378,Z5652,Z1378,Z1378⟩,⟨Z2560,(R Z6704 u111 111),Z2560,Z2560⟩,Z3786⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R (R Z5304 u56 56) u120 120),(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1650,(R (R Z5820 u56 56) u120 120),Z1650,Z1650⟩,⟨(R (R Z2873 u117 117) u120 120),Z6926,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,Z4279⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4635 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,Z5437,Z1025,Z1025⟩,⟨(R u7 Z1987 7),Z6136,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3258 u111 111),(R (R Z7276 u35 35) u99 99),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4965,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u84 Z1220 84),(R Z5571 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6484 u111 111),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3575,(R (R (R Z7779 u35 35) u99 99) u111 111),Z3575,Z3575⟩⟩,⟨⟨Z621,Z5200,Z621,Z621⟩,⟨(R u84 Z1429 84),(R Z5693 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2620,(R Z6761 u111 111),Z2620,Z2620⟩,Z3862⟩,⟨⟨(R u65 Z856 65),(R Z5330 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1713,(R (R Z5854 u56 56) u120 120),Z1713,Z1713⟩,⟨(R u121 Z2953 121),(R Z6999 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4350⟩⟩,⟨⟨⟨Z194,(R Z4694 u117 117),Z194,Z194⟩,⟨(R u54 Z1083 54),Z5482,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6224 u111 111),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3322,(R (R Z7539 u35 35) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z396 1),(R Z4987 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1288,Z5610,Z1288,Z1288⟩,⟨(R u126 Z2380 126),(R (R (R Z6542 u28 28) u35 35) u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3656⟩,⟨⟨Z684,(R (R (R Z5232 u56 56) u93 93) u120 120),Z684,Z684⟩,⟨(R u126 Z1542 126),(R (R Z5740 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2669,(R Z6843 u28 28),Z2669,Z2669⟩,(R Z4067 u93 93)⟩,⟨⟨(R u84 Z903 84),Z5363,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1764 u100 100),Z5964,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z3018,Z7066,Z3018,Z3018⟩,(R (R (R Z4411 u56 56) u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z5396,Z969,Z969⟩,⟨Z1919,Z6022,Z1919,Z1919⟩,⟨(R u121 Z3060 121),Z7158,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z290,Z4927,Z290,Z290⟩,⟨(R u7 Z1137 7),(R Z5513 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6358,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3443,(R (R (R Z7690 u28 28) u35 35) u99 99),Z3443,Z3443⟩⟩,⟨⟨Z473,Z5024,Z473,Z473⟩,⟨(R Z1363 u28 28),Z5637,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2497 108),(R (R Z6636 u35 35) u99 99),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3738⟩,⟨⟨(R u71 Z742 71),(R (R Z5282 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1600 u93 93),(R (R Z5793 u56 56) u120 120),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6893,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4583,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1012 84),(R Z5423 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1957,Z6080,Z1957,Z1957⟩,⟨(R u126 Z3200 126),(R (R (R Z7250 u28 28) u35 35) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4948 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R Z5550 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2214 u35 35) u44 44),(R (R Z6424 u35 35) u99 99),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z3545,(R (R (R (R Z7751 u28 28) u35 35) u99 99) u111 111),Z3545,Z3545⟩⟩,⟨⟨(R Z540 u76 76),Z5046,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1387,(R Z5671 u100 100),Z1387,Z1387⟩,⟨(R u54 Z2579 54),Z6720,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3823⟩,⟨⟨Z811,(R (R Z5310 u56 56) u120 120),Z811,Z811⟩,⟨(R Z1656 u80 80),(R (R Z5825 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2877 u117 117),Z6957,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4291⟩⟩,⟨⟨⟨Z88,(R (R Z4640 u56 56) u120 120),Z88,Z88⟩,⟨Z1046,Z5441,Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z6164,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3291 126),(R Z7367 u111 111),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4971 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1235,Z1235⟩,⟨Z2313,(R Z6496 u28 28),Z2313,Z2313⟩,⟨Z3591,(R (R Z7798 u35 35) u99 99),Z3591,Z3591⟩⟩,⟨⟨Z632,Z5206,Z632,Z632⟩,⟨(R u84 Z1438 84),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2640,Z6777,Z2640,Z2640⟩,Z3868⟩,⟨⟨Z881,(R Z5339 u93 93),Z881,Z881⟩,⟨Z1743,(R (R Z5861 u56 56) u120 120),Z1743,Z1743⟩,⟨(R u121 Z2957 121),Z7037,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1104,(R (R Z5491 u56 56) u120 120),Z1104,Z1104⟩,⟨(R u57 Z2089 57),Z6240,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3333,(R Z7592 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),(R Z4995 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5616,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2388 126),(R (R Z6560 u28 28) u111 111),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3668⟩,⟨⟨(R Z700 u80 80),(R Z5243 u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1547 u93 93),(R (R Z5750 u56 56) u120 120),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u84 Z2696 84),Z6848,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4081⟩,⟨⟨Z907,Z5374,Z907,Z907⟩,⟨Z1837,Z5978,Z1837,Z1837⟩,⟨(R u57 Z3022 57),(R Z7108 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4420 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4458 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z5381,Z917,Z917⟩,⟨Z1871,(R Z5990 u28 28),Z1871,Z1871⟩,⟨(R u57 Z3033 57),(R (R Z7134 u28 28) u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z247,(R Z4720 u117 117),Z247,Z247⟩,⟨Z1114,(R Z5499 u117 117),Z1114,Z1114⟩,⟨(R u121 Z2115 121),Z6260,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,(R (R Z7613 u35 35) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z430 65),(R Z5008 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1326,Z5624,Z1326,Z1326⟩,⟨Z2402,(R (R Z6576 u35 35) u99 99),Z2402,Z2402⟩,Z3708⟩,⟨⟨Z705,Z5258,Z705,Z705⟩,⟨Z1566,Z5768,Z1566,Z1566⟩,⟨(R u54 Z2723 54),(R (R Z6856 u35 35) u99 99),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1001 84),(R (R Z5405 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,Z6046,Z1924,Z1924⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7203,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z295,(R Z4933 u117 117),Z295,Z295⟩,⟨(R u7 Z1146 7),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2164 108),(R (R Z6374 u35 35) u99 99),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3469,(R (R Z7713 u35 35) u99 99),Z3469,Z3469⟩⟩,⟨⟨Z486,Z5030,Z486,Z486⟩,⟨Z1369,(R (R Z5644 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u57 Z2524 57),(R (R Z6650 u35 35) u99 99),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3754⟩,⟨⟨(R u16 Z762 16),(R Z5294 u117 117),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R Z1605 u93 93),Z5806,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2839,Z6905,Z2839,Z2839⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4610 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1973 u118 118),Z6116,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3209 126),(R (R Z7258 u35 35) u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4953,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5559 u93 93),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u108 Z2271 108),Z6450,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3564,(R (R Z7766 u28 28) u111 111),Z3564,Z3564⟩⟩,⟨⟨(R u12 Z548 12),(R Z5053 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1392,(R Z5679 u100 100),Z1392,Z1392⟩,⟨Z2602,(R (R Z6741 u35 35) u99 99),Z2602,Z2602⟩,Z3839⟩,⟨⟨(R u65 Z843 65),Z5318,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R (R Z5836 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2946 57),(R Z6982 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4312⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4664 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5461 u56 56) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2043,Z6192,Z2043,Z2043⟩,⟨(R u126 Z3306 126),(R Z7512 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4978 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1253 57),(R Z5586 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2339,Z6514,Z2339,Z2339⟩,⟨Z3610,(R (R Z7818 u35 35) u99 99),Z3610,Z3610⟩⟩,⟨⟨(R Z651 u93 93),(R Z5218 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5714 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2661,Z6818,Z2661,Z2661⟩,Z3883⟩,⟨⟨(R u84 Z891 84),Z5347,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1757,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1757,Z1757⟩,⟨(R u121 Z2962 121),(R (R Z7046 u35 35) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4388 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4464,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),(R (R Z5387 u56 56) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,(R (R Z6002 u35 35) u99 99),Z1893,Z1893⟩,⟨(R u121 Z3047 121),Z7143,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z270,(R (R Z4726 u56 56) u120 120),Z270,Z270⟩,⟨(R Z1125 u118 118),(R Z5504 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2123 121),Z6276,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3382,(R Z7633 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z443 12),Z5014,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1338,(R (R Z5629 u56 56) u120 120),Z1338,Z1338⟩,⟨Z2415,Z6596,Z2415,Z2415⟩,Z3715⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5265 u56 56) u120 120),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1584,(R (R Z5776 u56 56) u120 120),Z1584,Z1584⟩,⟨Z2732,(R (R (R Z6866 u35 35) u99 99) u111 111),Z2732,Z2732⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4567,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1005 84),(R Z5414 u117 117),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1931,Z6058,Z1931,Z1931⟩,⟨(R u108 Z3117 108),Z7227,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4938 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R Z5534 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2175 108),Z6396,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3491,(R Z7740 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z490 u76 76),Z5036,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1375,(R Z5649 u117 117),Z1375,Z1375⟩,⟨(R u121 Z2547 121),Z6672,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R Z5300 u56 56) u120 120),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1634,(R (R Z5814 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2868,Z6920,Z2868,Z2868⟩,Z4271⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1021 84),Z5434,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1977,Z6128,Z1977,Z1977⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7272 u35 35) u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4960,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R Z5565 u93 93),Z1210,Z1210⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z6468 u35 35) u99 99),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3570,Z7771,Z3570,Z3570⟩⟩,⟨⟨Z609,Z5195,Z609,Z609⟩,⟨Z1424,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1424,Z1424⟩,⟨(R Z2611 u118 118),(R Z6754 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3859⟩,⟨⟨(R u65 Z851 65),(R (R Z5324 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2950 121),(R (R (R Z6994 u28 28) u35 35) u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4336⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4684 u56 56) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,(R (R Z5478 u56 56) u120 120),Z1079,Z1079⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z6206 u35 35) u99 99),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3319,(R (R (R Z7524 u28 28) u35 35) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z367 71),Z4983,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),Z5601,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2346,(R Z6534 u28 28),Z2346,Z2346⟩,⟨Z3619,(R (R (R Z7830 u35 35) u99 99) u111 111),Z3619,Z3619⟩⟩,⟨⟨(R u16 Z663 16),(R Z5227 u93 93),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1473 u61 61),(R Z5734 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2665 u99 99),(R Z6840 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4055⟩,⟨⟨Z899,Z5351,Z899,Z899⟩,⟨(R Z1761 u100 100),Z5956,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7061 u35 35) u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4483 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z948 84),Z5391,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1899,Z6012,Z1899,Z1899⟩,⟨(R u121 Z3057 121),(R (R Z7153 u35 35) u99 99),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z287,Z4921,Z287,Z287⟩,⟨Z1129,Z5508,Z1129,Z1129⟩,⟨Z2131,Z6352,Z2131,Z2131⟩,⟨Z3388,(R Z7647 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z456 12),Z5019,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1358,(R Z5634 u117 117),Z1358,Z1358⟩,⟨(R u16 Z2463 16),(R (R Z6630 u35 35) u99 99),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3733⟩,⟨⟨(R u7 Z722 7),(R Z5273 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1589,(R Z5785 u117 117),Z1589,Z1589⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6875 u111 111),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4578 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1009 84),(R Z5418 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1951,Z6068,Z1951,Z1951⟩,⟨(R u126 Z3195 126),(R (R Z7241 u35 35) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4945,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5543 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z6412 u28 28),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3505,(R Z7746 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z531,Z5041,Z531,Z531⟩,⟨Z1379,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1379,Z1379⟩,⟨(R u54 Z2567 54),(R Z6708 u111 111),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3789⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨(R Z1653 u80 80),Z5822,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6927,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4280⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4636 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,Z5438,Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6138,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3259,(R (R Z7277 u35 35) u99 99),Z3259,Z3259⟩⟩,⟨⟨(R u7 Z337 7),(R Z4966 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,(R (R Z5573 u93 93) u117 117),Z1222,Z1222⟩,⟨Z2295,Z6488,Z2295,Z2295⟩,⟨Z3577,(R (R Z7780 u35 35) u99 99),Z3577,Z3577⟩⟩,⟨⟨Z625,Z5202,Z625,Z625⟩,⟨(R u84 Z1431 84),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2626,Z6762,Z2626,Z2626⟩,Z3863⟩,⟨⟨Z859,(R Z5332 u93 93),Z859,Z859⟩,⟨Z1723,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1723,Z1723⟩,⟨(R u121 Z2954 121),Z7007,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4358 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4697 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z5483,Z1088,Z1088⟩,⟨(R (R Z2082 u100 100) u120 120),Z6226,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3324,(R (R Z7547 u35 35) u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4988 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,Z5611,Z1296,Z1296⟩,⟨(R u126 Z2382 126),(R (R (R Z6544 u28 28) u35 35) u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3658⟩,⟨⟨Z695,(R Z5234 u93 93),Z695,Z695⟩,⟨(R u126 Z1544 126),(R (R Z5744 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2674,(R (R Z6845 u28 28) u111 111),Z2674,Z2674⟩,(R Z4068 u93 93)⟩,⟨⟨(R u84 Z904 84),Z5367,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1830,Z5968,Z1830,Z1830⟩,⟨(R u57 Z3019 57),Z7083,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4523,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z997 84),Z5397,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1920 u117 117),Z6024,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3071,Z7161,Z3071,Z3071⟩⟩,⟨⟨Z291,Z4928,Z291,Z291⟩,⟨(R u7 Z1139 7),(R Z5514 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6360,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3446,(R Z7692 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z476,(R Z5025 u117 117),Z476,Z476⟩,⟨(R Z1364 u28 28),(R Z5639 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2504 u80 80) u111 111),(R (R (R Z6642 u35 35) u99 99) u111 111),(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,Z3739⟩,⟨⟨(R u71 Z745 71),(R Z5288 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1601 u93 93),(R (R Z5799 u56 56) u120 120),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6894 u35 35) u99 99),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4586,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),(R Z5424 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1961,Z6084,Z1961,Z1961⟩,⟨(R u126 Z3202 126),(R Z7252 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4949 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5551 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2219 108),Z6428,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3546,(R (R (R Z7752 u28 28) u35 35) u99 99),Z3546,Z3546⟩⟩,⟨⟨(R Z541 u76 76),(R Z5047 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1388,(R Z5672 u100 100),Z1388,Z1388⟩,⟨(R Z2584 u58 58),(R (R Z6724 u35 35) u99 99),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3830⟩,⟨⟨(R u1 Z814 1),(R (R Z5311 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1657 u80 80),Z5827,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2939 57),(R Z6972 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1049,Z1049⟩,⟨(R u71 Z2013 71),Z6172,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3293 126),(R (R Z7381 u35 35) u99 99),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4972 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R Z5580 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6500,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3593,(R (R (R Z7800 u35 35) u99 99) u111 111),Z3593,Z3593⟩⟩,⟨⟨Z638,(R Z5208 u93 93),Z638,Z638⟩,⟨(R Z1443 u76 76),(R (R Z5703 u100 100) u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2643,Z6794,Z2643,Z2643⟩,Z3875⟩,⟨⟨Z882,Z5342,Z882,Z882⟩,⟨Z1744,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1744,Z1744⟩,⟨(R u121 Z2958 121),Z7041,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4368⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5493,Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z6244,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,(R Z7595 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4998 u100 100) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5619,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2390 126),(R Z6562 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3675⟩,⟨⟨(R Z701 u80 80),(R (R Z5244 u56 56) u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1553,(R (R Z5751 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u84 Z2701 84),(R (R Z6849 u35 35) u99 99),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4083⟩,⟨⟨Z908,Z5376,Z908,Z908⟩,⟨(R (R Z1839 u35 35) u44 44),Z5980,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R u57 Z3029 57),(R Z7128 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4431⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4459 u56 56) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z932,Z5382,Z932,Z932⟩,⟨Z1879,(R Z5992 u28 28),Z1879,Z1879⟩,⟨(R u57 Z3034 57),(R Z7135 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z267,(R (R Z4722 u56 56) u120 120),Z267,Z267⟩,⟨Z1116,(R (R Z5500 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u121 Z2117 121),Z6264,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,(R (R (R Z7615 u35 35) u99 99) u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5009 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,Z5625,Z1328,Z1328⟩,⟨Z2404,Z6580,Z2404,Z2404⟩,Z3710⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5261,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1568,(R (R Z5771 u56 56) u120 120),Z1568,Z1568⟩,⟨(R u54 Z2725 54),(R Z6860 u111 111),(R u54 Z2725 54),(R u54 Z2725 54)⟩,(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4548,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1002 84),Z5407,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,Z6048,Z1925,Z1925⟩,⟨(R u108 Z3105 108),Z7204,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z296,(R (R Z4934 u56 56) u120 120),Z296,Z296⟩,⟨(R u7 Z1148 7),(R Z5519 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2166 108),(R (R Z6376 u35 35) u99 99),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3473,(R (R Z7716 u35 35) u99 99),Z3473,Z3473⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5033 u56 56) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1372,Z5646,Z1372,Z1372⟩,⟨(R u121 Z2535 121),(R (R Z6652 u35 35) u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩,⟨⟨(R u16 (R u12 Z764 12) 16),(R (R Z5295 u56 56) u120 120),(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1606,(R (R Z5808 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2840,Z6906,Z2840,Z2840⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4611 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1018 84),(R Z5429 u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1974 u118 118),Z6118,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7262 u111 111),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4956,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5560 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2274 108),Z6452,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3566,(R (R Z7767 u28 28) u111 111),Z3566,Z3566⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R (R Z5054 u56 56) u120 120),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1393,(R Z5680 u100 100),Z1393,Z1393⟩,⟨(R Z2607 u118 118),Z6743,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3840⟩,⟨⟨(R u65 Z845 65),Z5319,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5839 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2947 57),(R (R Z6985 u35 35) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4667,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5470 u56 56) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2054 u56 56),(R Z6194 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3315 u120 120),(R (R Z7515 u35 35) u99 99),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4979 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),(R Z5590 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2342 u111 111),Z6516,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3614,(R (R Z7821 u35 35) u99 99),Z3614,Z3614⟩⟩,⟨⟨Z652,(R (R Z5219 u56 56) u120 120),Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5722 u56 56) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2662 u99 99),(R (R Z6822 u35 35) u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3885⟩,⟨⟨(R u84 Z892 84),(R Z5348 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1758,(R (R (R Z5870 u56 56) u117 117) u120 120),Z1758,Z1758⟩,⟨(R u121 Z2963 121),Z7048,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4465,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z5388,Z943,Z943⟩,⟨Z1894,(R (R Z6004 u35 35) u99 99),Z1894,Z1894⟩,⟨(R u121 Z3048 121),(R (R Z7145 u35 35) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z271,(R (R Z4727 u56 56) u120 120),Z271,Z271⟩,⟨(R Z1126 u118 118),(R Z5505 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2125 121),(R Z6284 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3384,(R (R Z7636 u35 35) u99 99),Z3384,Z3384⟩⟩,⟨⟨Z446,Z5015,Z446,Z446⟩,⟨Z1339,Z5630,Z1339,Z1339⟩,⟨Z2423,Z6600,Z2423,Z2423⟩,Z3716⟩,⟨⟨(R u7 Z716 7),Z5266,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1585,Z5778,Z1585,Z1585⟩,⟨Z2735,(R (R Z6867 u35 35) u99 99),Z2735,Z2735⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4574 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1006 84),(R (R Z5415 u56 56) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u54 Z1934 54),Z6060,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3119,(R Z7228 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z317 7),Z4939,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5535 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2177 108),Z6400,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3498,(R (R (R Z7741 u28 28) u35 35) u99 99),Z3498,Z3498⟩⟩,⟨⟨(R Z492 u76 76),Z5037,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1376,(R (R Z5650 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u121 Z2548 121),(R Z6680 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩,⟨⟨(R u16 Z774 16),Z5301,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1637,(R (R Z5815 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2869,(R Z6922 u28 28),Z2869,Z2869⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4623,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1022 84),Z5435,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1981 7),(R Z6130 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7273 u35 35) u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4963 u56 56) u120 120),Z334,Z334⟩,⟨(R u84 Z1213 84),(R (R Z5568 u93 93) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6472,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3572,Z7774,Z3572,Z3572⟩⟩,⟨⟨Z615,Z5197,Z615,Z615⟩,⟨(R u84 Z1425 84),(R Z5691 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2612 u118 118),(R (R Z6757 u35 35) u99 99),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3860⟩,⟨⟨(R u65 Z853 65),Z5326,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1706 u99 99),(R (R Z5850 u56 56) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2951 121),(R Z6995 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4340⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4687,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u54 Z1080 54),Z5480,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z2078 u100 100),(R (R Z6208 u35 35) u99 99),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3320,(R Z7526 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z370 71),Z4984,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R (R Z5605 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2347 u111 111),(R Z6536 u28 28),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3620,(R (R (R Z7831 u35 35) u99 99) u111 111),Z3620,Z3620⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5229 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1539 126),(R (R Z5735 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2666,(R (R (R Z6841 u28 28) u35 35) u99 99),Z2666,Z2666⟩,Z4059⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5360 u56 56) u100 100) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1762 u100 100),Z5958,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7062,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z950 84),(R Z5393 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1902,(R Z6018 u111 111),Z1902,Z1902⟩,⟨(R u121 Z3058 121),(R (R Z7156 u35 35) u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z288,Z4922,Z288,Z288⟩,⟨(R u7 Z1132 7),(R Z5511 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z6354,Z2136,Z2136⟩,⟨Z3390,(R (R Z7671 u35 35) u99 99),Z3390,Z3390⟩⟩,⟨⟨Z459,Z5020,Z459,Z459⟩,⟨Z1360,(R (R Z5635 u56 56) u120 120),Z1360,Z1360⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6632 u35 35) u99 99),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R u7 Z723 7),(R (R Z5274 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1597,(R (R Z5787 u56 56) u120 120),Z1597,Z1597⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6881 u111 111),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4215⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4579 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1010 84),(R Z5421 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1952,(R (R Z6074 u35 35) u99 99),Z1952,Z1952⟩,⟨(R u126 Z3198 126),(R Z7248 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4946,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R (R Z5547 u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2212 u44 44),Z6416,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3517,(R (R (R Z7748 u28 28) u35 35) u99 99),Z3517,Z3517⟩⟩,⟨⟨Z535,(R Z5043 u117 117),Z535,Z535⟩,⟨Z1384,(R Z5661 u100 100),Z1384,Z1384⟩,⟨(R u54 Z2573 54),Z6717,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3791⟩,⟨⟨(R u16 Z778 16),(R Z5308 u117 117),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1654,Z5823,Z1654,Z1654⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z6949 u28 28),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,Z4283⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4637 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,(R Z5439 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1993 7),(R (R Z6142 u35 35) u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3260 u111 111),(R (R (R Z7355 u28 28) u35 35) u99 99),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4968 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1225 84),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2308,Z6492,Z2308,Z2308⟩,⟨Z3579,(R (R Z7781 u35 35) u99 99),Z3579,Z3579⟩⟩,⟨⟨Z626,(R Z5204 u117 117),Z626,Z626⟩,⟨Z1433,(R Z5696 u100 100),Z1433,Z1433⟩,⟨(R Z2634 u35 35),(R Z6769 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3864⟩,⟨⟨Z864,(R Z5333 u93 93),Z864,Z864⟩,⟨Z1724,(R Z5859 u117 117),Z1724,Z1724⟩,⟨(R u121 Z2955 121),(R (R Z7017 u35 35) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4359 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4699 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1089 54),(R (R Z5485 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2083,Z6228,Z2083,Z2083⟩,⟨Z3326,(R (R Z7551 u35 35) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),Z4989,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5614 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2384 126),(R Z6548 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3663⟩,⟨⟨Z696,Z5238,Z696,Z696⟩,⟨(R u126 Z1545 126),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2680,(R Z6846 u28 28),Z2680,Z2680⟩,Z4072⟩,⟨⟨(R u84 Z905 84),(R Z5369 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1831,Z5974,Z1831,Z1831⟩,⟨(R u57 Z3020 57),Z7084,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4540 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z998 84),(R (R Z5400 u56 56) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1921 u117 117),Z6028,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7170 u111 111),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z292,Z4930,Z292,Z292⟩,⟨(R u7 Z1141 7),(R Z5515 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6362 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3454,(R Z7695 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z483,(R (R Z5026 u56 56) u120 120),Z483,Z483⟩,⟨(R Z1365 u28 28),(R (R Z5640 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2507,(R (R (R Z6644 u35 35) u99 99) u111 111),Z2507,Z2507⟩,Z3741⟩,⟨⟨(R u71 Z748 71),(R (R Z5289 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1602 u93 93),Z5802,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2825,Z6895,Z2825,Z2825⟩,(R (R Z4242 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4587,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1014 84),(R Z5425 u93 93),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1963,(R Z6092 u111 111),Z1963,Z1963⟩,⟨(R u126 Z3203 126),(R (R Z7254 u28 28) u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4950,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R Z5553 u93 93),Z1182,Z1182⟩,⟨(R u108 Z2225 108),Z6432,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3547,(R (R (R Z7753 u28 28) u35 35) u99 99),Z3547,Z3547⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z5048 u56 56) u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1389,(R Z5673 u100 100),Z1389,Z1389⟩,⟨Z2589,Z6732,Z2589,Z2589⟩,Z3833⟩,⟨⟨(R u1 Z817 1),(R Z5313 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1658 u80 80),(R (R Z5829 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2940 57),(R (R Z6975 u35 35) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4303 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4648,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1050,(R Z5453 u100 100),Z1050,Z1050⟩,⟨(R u71 Z2019 71),Z6180,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3294 126),(R Z7502 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4973 u93 93),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6506 u35 35) u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3594,(R (R Z7801 u35 35) u99 99),Z3594,Z3594⟩⟩,⟨⟨(R Z646 u93 93),Z5209,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1458,(R (R (R Z5705 u56 56) u100 100) u120 120),Z1458,Z1458⟩,⟨Z2644,Z6795,Z2644,Z2644⟩,Z3880⟩,⟨⟨Z884,Z5344,Z884,Z884⟩,⟨Z1746,(R (R Z5866 u56 56) u120 120),Z1746,Z1746⟩,⟨(R u121 Z2959 121),Z7042,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R Z5495 u117 117),Z1107,Z1107⟩,⟨(R u57 Z2097 57),Z6248,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3339,(R (R Z7598 u35 35) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,Z5620,Z1317,Z1317⟩,⟨(R u126 Z2391 126),(R Z6564 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3689⟩,⟨⟨(R Z702 u80 80),Z5246,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1554,(R (R Z5758 u56 56) u120 120),Z1554,Z1554⟩,⟨(R u84 Z2707 84),Z6851,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4087⟩,⟨⟨Z909,(R Z5378 u117 117),Z909,Z909⟩,⟨(R (R Z1842 u35 35) u44 44),Z5984,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R u57 Z3030 57),(R Z7129 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4460 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z938 u20 20),Z5383,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1885,Z5994,Z1885,Z1885⟩,⟨(R u121 Z3045 121),(R Z7136 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z268,(R (R Z4723 u56 56) u120 120),Z268,Z268⟩,⟨Z1119,Z5502,Z1119,Z1119⟩,⟨(R u121 Z2119 121),(R (R Z6268 u35 35) u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,(R (R Z7616 u35 35) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z436,Z5010,Z436,Z436⟩,⟨Z1336,Z5626,Z1336,Z1336⟩,⟨Z2407,Z6584,Z2407,Z2407⟩,Z3712⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5262,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1569,Z5774,Z1569,Z1569⟩,⟨(R u54 Z2726 54),(R (R Z6863 u35 35) u99 99),(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4555,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1003 84),(R (R Z5409 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1928,Z6054,Z1928,Z1928⟩,⟨(R u108 Z3114 108),(R Z7205 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z298,Z4935,Z298,Z298⟩,⟨(R u7 Z1149 7),(R Z5520 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z6380,Z2171,Z2171⟩,⟨Z3488,(R (R Z7717 u35 35) u99 99),Z3488,Z3488⟩⟩,⟨⟨(R Z488 u76 76),Z5034,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1373,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1373,Z1373⟩,⟨(R u121 Z2541 121),Z6656,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3758⟩,⟨⟨(R u16 (R u12 Z769 12) 16),Z5298,(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨(R u16 Z1614 16),Z5810,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2842,(R Z6907 u28 28),Z2842,Z2842⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4612 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1019 84),(R Z5430 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1975 u118 118),Z6124,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3211,Z7263,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z331 71),Z4958,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5562 u93 93) u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 Z2280 108),(R Z6456 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3568,(R Z7768 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R (R Z5055 u56 56) u120 120),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1421,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1421,Z1421⟩,⟨(R Z2608 u118 118),Z6746,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3854⟩,⟨⟨(R u65 Z847 65),Z5320,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R (R Z5840 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6990,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4320⟩⟩,⟨⟨⟨Z141,(R (R Z4681 u56 56) u120 120),Z141,Z141⟩,⟨Z1076,Z5472,Z1076,Z1076⟩,⟨Z2058,(R Z6196 u28 28),Z2058,Z2058⟩,⟨Z3317,Z7520,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z364 71),Z4981,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),(R Z5591 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2344 u111 111),(R Z6524 u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3615,(R (R (R Z7824 u35 35) u99 99) u111 111),Z3615,Z3615⟩⟩,⟨⟨(R u16 Z653 16),Z5221,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5729 u56 56) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2663 u99 99),(R (R Z6832 u35 35) u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3886⟩,⟨⟨(R u84 Z894 84),(R (R Z5349 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1759 u100 100),(R (R Z5872 u56 56) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2964 121),Z7051,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4467,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z945 84),Z5389,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1895,Z6006,Z1895,Z1895⟩,⟨(R u121 Z3055 121),Z7146,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z272,(R (R Z4728 u56 56) u120 120),Z272,Z272⟩,⟨(R Z1127 u118 118),(R (R Z5506 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),Z6288,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,Z7641,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z452 12),(R Z5017 u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1340,Z5631,Z1340,Z1340⟩,⟨Z2425,(R (R Z6602 u35 35) u99 99),Z2425,Z2425⟩,Z3719⟩,⟨⟨(R u7 Z719 7),Z5268,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1586,(R (R Z5780 u56 56) u120 120),Z1586,Z1586⟩,⟨(R Z2745 u61 61),(R (R Z6868 u35 35) u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4575 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1007 84),(R (R Z5416 u56 56) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1937,(R Z6062 u28 28),Z1937,Z1937⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7231 u35 35) u99 99),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4942,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R Z5538 u93 93) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,Z6404,Z2187,Z2187⟩,⟨Z3500,(R Z7742 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z493,(R Z5038 u117 117),Z493,Z493⟩,⟨Z1377,(R (R Z5651 u56 56) u120 120),Z1377,Z1377⟩,⟨(R Z2556 u117 117),Z6688,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3776⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z5303 u117 117),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1641,Z5817,Z1641,Z1641⟩,⟨(R (R Z2872 u117 117) u120 120),(R (R Z6925 u35 35) u99 99),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,Z4275⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4627,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5436,Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z6132 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7275 u35 35) u99 99) u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4964,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6476,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3574,(R (R Z7777 u35 35) u99 99),Z3574,Z3574⟩⟩,⟨⟨Z620,Z5198,Z620,Z620⟩,⟨Z1427,(R Z5692 u100 100),Z1427,Z1427⟩,⟨Z2613,Z6759,Z2613,Z2613⟩,Z3861⟩,⟨⟨(R u65 Z854 65),(R Z5327 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R (R Z5851 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u121 Z2952 121),(R Z6996 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4343⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4688,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1082,Z5481,Z1082,Z1082⟩,⟨(R (R Z2079 u100 100) u120 120),Z6212,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3321,Z7537,Z3321,Z3321⟩⟩,⟨⟨Z387,Z4985,Z387,Z387⟩,⟨(R Z1282 u93 93),Z5609,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2377 126),(R Z6540 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3654,(R (R Z7832 u35 35) u99 99),Z3654,Z3654⟩⟩,⟨⟨Z683,(R (R Z5231 u93 93) u117 117),Z683,Z683⟩,⟨(R u126 Z1541 126),(R Z5739 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2668,(R Z6842 u28 28),Z2668,Z2668⟩,Z4060⟩,⟨⟨(R u84 Z902 84),(R Z5362 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1763,Z5960,Z1763,Z1763⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7063,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R (R Z4410 u56 56) u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z952 84),(R (R Z5394 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1908,(R Z6020 u111 111),Z1908,Z1908⟩,⟨(R u121 Z3059 121),(R (R Z7157 u35 35) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z289,Z4926,Z289,Z289⟩,⟨(R u7 Z1135 7),(R Z5512 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,Z6356,Z2145,Z2145⟩,⟨Z3441,(R Z7689 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z472,Z5022,Z472,Z472⟩,⟨(R Z1362 u28 28),Z5636,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2491 108),(R (R Z6634 u35 35) u99 99),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3737⟩,⟨⟨(R u7 Z725 7),Z5279,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1598,Z5790,Z1598,Z1598⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6891 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4219⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4580 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1011 84),(R Z5422 u93 93),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1954,(R (R Z6076 u35 35) u99 99),Z1954,Z1954⟩,⟨(R u126 Z3199 126),(R Z7249 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4947,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2213 u35 35) u44 44),(R (R Z6422 u35 35) u99 99),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3519,(R (R (R Z7749 u28 28) u35 35) u99 99),Z3519,Z3519⟩⟩,⟨⟨Z538,(R (R Z5044 u56 56) u120 120),Z538,Z538⟩,⟨Z1386,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1386,Z1386⟩,⟨Z2576,Z6719,Z2576,Z2576⟩,Z3806⟩,⟨⟨(R u16 Z782 16),(R Z5309 u117 117),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1655 u80 80),(R Z5824 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2876 u120 120),(R (R Z6952 u35 35) u99 99),(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z4284⟩⟩,⟨⟨⟨Z87,(R (R Z4638 u56 56) u120 120),Z87,Z87⟩,⟨Z1044,(R (R Z5440 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z6162,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3261 u111 111),(R Z7357 u28 28),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4969 u93 93),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1232 u120 120),(R Z5576 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2310,(R Z6494 u28 28),Z2310,Z2310⟩,⟨Z3589,Z7789,Z3589,Z3589⟩⟩,⟨⟨Z629,(R (R Z5205 u56 56) u120 120),Z629,Z629⟩,⟨(R u84 Z1435 84),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2637 u35 35),(R (R Z6772 u35 35) u99 99),(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3866⟩,⟨⟨Z873,(R (R (R Z5337 u56 56) u93 93) u120 120),Z873,Z873⟩,⟨Z1726,(R (R Z5860 u56 56) u120 120),Z1726,Z1726⟩,⟨(R u121 Z2956 121),(R (R Z7020 u35 35) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4360 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4700 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,Z5487,Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z6232,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3328,(R (R (R Z7590 u28 28) u35 35) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),Z4990,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5615,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2386 126),(R Z6550 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3666⟩,⟨⟨(R Z699 u80 80),Z5241,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1546 126),(R Z5748 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2694,(R Z6847 u28 28),Z2694,Z2694⟩,Z4079⟩,⟨⟨(R u84 Z906 84),(R (R Z5370 u56 56) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1834,Z5976,Z1834,Z1834⟩,⟨(R u57 Z3021 57),Z7107,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4542 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z999 84),Z5402,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1922 u117 117),Z6036,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7172,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z293,Z4931,Z293,Z293⟩,⟨(R u7 Z1143 7),(R Z5516 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6364 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3456,Z7703,Z3456,Z3456⟩⟩,⟨⟨Z484,Z5027,Z484,Z484⟩,⟨(R Z1366 u28 28),Z5642,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2509 57),(R (R Z6646 u35 35) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3750⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z5291,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R Z1603 u93 93),(R Z5803 u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2836,Z6896,Z2836,Z2836⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4591,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1015 84),(R Z5426 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1968,Z6100,Z1968,Z1968⟩,⟨(R u126 Z3205 126),(R Z7255 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4951,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1196,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1196,Z1196⟩,⟨(R (R Z2241 u99 99) u111 111),(R Z6440 u111 111),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3550,(R Z7754 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1390,(R (R Z5676 u100 100) u117 117),Z1390,Z1390⟩,⟨Z2590,Z6737,Z2590,Z2590⟩,Z3835⟩,⟨⟨(R u1 Z823 1),Z5314,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2941 57),Z6976,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4307⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4662 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),Z5458,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2030,Z6184,Z2030,Z2030⟩,⟨(R u126 Z3302 126),(R (R Z7505 u35 35) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u57 Z1245 57),(R (R Z5583 u93 93) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6508 u35 35) u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3595,(R (R Z7802 u35 35) u99 99),Z3595,Z3595⟩⟩,⟨⟨(R Z649 u93 93),Z5211,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1461,(R (R (R Z5706 u56 56) u100 100) u120 120),Z1461,Z1461⟩,⟨Z2646,(R (R Z6799 u35 35) u99 99),Z2646,Z2646⟩,Z3881⟩,⟨⟨(R Z887 u20 20),Z5345,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,(R (R Z5867 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u121 Z2960 121),(R Z7043 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R Z5496 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u57 Z2099 57),Z6252,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3341,Z7603,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z427 65),(R Z5000 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1320,(R Z5621 u117 117),Z1320,Z1320⟩,⟨(R u126 Z2393 126),(R Z6568 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3696⟩,⟨⟨Z703,(R Z5249 u100 100),Z703,Z703⟩,⟨Z1557,Z5761,Z1557,Z1557⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6853 u111 111),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z4091⟩,⟨⟨Z910,(R (R Z5379 u56 56) u120 120),Z910,Z910⟩,⟨(R (R Z1843 u35 35) u44 44),Z5986,(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,⟨(R u57 Z3031 57),(R (R (R Z7130 u28 28) u35 35) u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4450⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31091 ok31091)
