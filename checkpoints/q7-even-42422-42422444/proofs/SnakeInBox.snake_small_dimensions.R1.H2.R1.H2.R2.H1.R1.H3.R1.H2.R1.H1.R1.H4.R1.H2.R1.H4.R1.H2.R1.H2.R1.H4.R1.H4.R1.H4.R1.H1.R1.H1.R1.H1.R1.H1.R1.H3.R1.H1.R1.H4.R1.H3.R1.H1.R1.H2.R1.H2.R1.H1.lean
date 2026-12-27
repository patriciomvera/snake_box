import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s33242 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1105944) (lf 972878685991010346) (lf 90117)) (node (lf 1368103) (lf 8634103132980131954716) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 1035947767908483158) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 1071964470836232200) (lf 2007219) (lf 2007219))) (node (node (lf 95118293082253) (lf 16643981323) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 8412724198492798189612) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 1130484879725854732) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529086) (lf 936849886958714892) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117108525670547) (lf 1026915279751708696) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956079) (lf 128655746220096) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332287299617) (lf 138001460478000) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457321) (lf 738672804677025814) (lf 3457321) (lf 3457321))) (node (node (lf 990878240020267148) (lf 1144040757645852696) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687899719) (lf 8265123235300205346880) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 972859988789870600) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539291) (lf 118759604551712) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1204363) (lf 139647037456408) (lf 882809992917844030) (lf 1204363)) (node (lf 162730942447652) (lf 8633895976193365557292) (lf 162730942447652) (lf 162730942447652)) (node (lf 14698586323) (lf 9150593986731289870426) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 828743704692031500) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 136348502523976) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 119858981978166) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 936830094608564244) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 7010456383720266088468) (lf 3514795) (lf 3514795))) (node (node (lf 100615985488019) (lf 14630469656) (lf 100615985488019) (lf 100615985488019)) (node (lf 9371810785588483047582) (lf 126458065109076) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789635) (lf 1103496271069052996) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 972859988790083606) (lf 3391797) (lf 3391797))) (node (node (lf 1302679) (lf 8264961085922410414108) (lf 1302679) (lf 1302679)) (node (lf 48933703852101) (lf 1117009263874179144) (lf 48933703852101) (lf 48933703852101)) (node (lf 893029) (lf 118753161641992) (lf 893029) (lf 893029)) (node (lf 3457383) (lf 7969759141945038684196) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630683653) (lf 11543863340) (lf 7969885257028256448574) (lf 4630683653)) (node (lf 1053936882281627786) (lf 8412580083304722071596) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311307530389) (lf 9150639028225121796196) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144050661371723958) (lf 7010456379322219577356) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 3288604689) (lf 1008926172627337306) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091751) (lf 8265096208204882935862) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869909) (lf 1130512368456482842) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 738671705970737172) (lf 3293455) (lf 3293455))) (node (node (lf 10330573015638421454868) (lf 119852807815192) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5033730115) (lf 139652607492186) (lf 5033730115) (lf 5033730115)) (node (lf 130307497681093) (lf 747674506507681800) (lf 130307497681093) (lf 130307497681093)) (node (lf 3547567) (lf 972862187813208090) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 8486367050803601473564) (lf 2885984291) (lf 2885984291)) (node (lf 981897982089117834) (lf 1117019159478976584) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943847) (lf 891803990382395400) (lf 16040943847) (lf 16040943847)) (node (lf 3408249) (lf 7674737337554715590692) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1630343) (lf 589835) (lf 1630343) (lf 1630343)) (node (lf 846771849111306380) (lf 8486457131592242069548) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104419557713788950) (lf 16845832200) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1007725) (lf 828752500785184780) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 10469212184) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 8486511180285328752694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101288655) (lf 101166076616740) (lf 15101288655) (lf 15101288655)) (node (lf 3293467) (lf 891813891221798932) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 123151745466392) (lf 18143888236565) (lf 18143888236565)) (node (lf 5704851525) (lf 981890277923422272) (lf 5704851525) (lf 5704851525)) (node (lf 16040911075) (lf 882786895388639240) (lf 16040911075) (lf 16040911075)) (node (lf 3342673) (lf 90163174998048) (lf 3342673) (lf 3342673))) (node (node (lf 6778298403) (lf 9371900838335818137628) (lf 6778298403) (lf 6778298403)) (node (lf 12249124497688330010636) (lf 9371927890719907987540) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 1941713) (lf 104465953177608) (lf 1941713) (lf 1941713)) (node (lf 3383707) (lf 972878685722574886) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 9328721944) (lf 108863999754288) (lf 548875)) (node (lf 100617059360931) (lf 9150620974244193681436) (lf 100617059360931) (lf 100617059360931)) (node (lf 1712209) (lf 1053965465221333078) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 1071965570347876360) (lf 2023603) (lf 2023603))) (node (node (lf 774698310208405636) (lf 105562176553024) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226791) (lf 9371954890327439704108) (lf 12819226791) (lf 12819226791)) (node (lf 53332287234073) (lf 1130494775330652172) (lf 53332287234073) (lf 53332287234073)) (node (lf 17114718399) (lf 8781559983183671934988) (lf 17114718399) (lf 17114718399))) (node (node (lf 116558702747794) (lf 12214255640) (lf 116558702747794) (lf 116558702747794)) (node (lf 11732696719070564040734) (lf 704584) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12986944727638820388896) (lf 138004682096688) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244331) (lf 6125057705276382412822) (lf 3244331) (lf 3244331))) (node (node (lf 990895282651824268) (lf 8043555121041219354652) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98531217821735768159698950) (lf 8412724209487914467392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962027) (lf 101165404733448) (lf 131407411962027) (lf 131407411962027)) (node (lf 3440993) (lf 972886377069330464) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597587) (lf 10469212171) (lf 909834889216999492) (lf 1597587)) (node (lf 25841543503907) (lf 116559775957036) (lf 25841543503907) (lf 25841543503907)) (node (lf 14698569875) (lf 8634112174264247173210) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 7453151215494289850380) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 1053958868151468043) (lf 1433759) (lf 1433759)) (node (lf 169328146415636) (lf 128655075131446) (lf 169328146415636) (lf 169328146415636)) (node (lf 104576584816600607743361050) (lf 1130493676490096662) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 7674539170375017906196) (lf 3227913) (lf 3227913))) (node (node (lf 100066162565254) (lf 15704342552) (lf 100066162565254) (lf 100066162565254)) (node (lf 1441187619047604256) (lf 14630469718) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 1130517868967493702) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 972878684648833046) (lf 3522869) (lf 3522869))) (node (node (lf 35736342732825) (lf 105563585773596) (lf 35736342732825) (lf 35736342732825)) (node (lf 12101460473106039095364) (lf 125351037157448) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726117) (lf 90163174998024) (lf 15906726117) (lf 15906726117)) (node (lf 3457387) (lf 909817289648767012) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 1008900880973791243) (lf 8781541999571487998020) (lf 13221601413)) (node (lf 26941055131661) (lf 954857684640268332) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237781) (lf 9372063010803357253738) (lf 121510599237781) (lf 121510599237781)) (node (lf 206716307161176) (lf 7674539165976971395084) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 13959831692) (lf 1117012563684425818) (lf 13959831692) (lf 13959831692)) (node (lf 135802102669479) (lf 9150539923744552026166) (lf 135802102669479) (lf 135802102669479)) (node (lf 794717) (lf 137999849668640) (lf 794717) (lf 794717)) (node (lf 3277077) (lf 7969732111551181389844) (lf 3277077) (lf 3277077))) (node (node (lf 10404098780955983101962) (lf 128649974579224) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 6644359235) (lf 136354475212896) (lf 6644359235) (lf 6644359235)) (node (lf 130307497435301) (lf 882782497342062600) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342663) (lf 828753601236353050) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 85767678918684) (lf 11208532131) (lf 11208532131)) (node (lf 5436432453) (lf 1144050653250650184) (lf 5436432453) (lf 5436432453)) (node (lf 17114718439) (lf 1071947978161569800) (lf 17114718439) (lf 17114718439)) (node (lf 3506553) (lf 8781587017975575740452) (lf 3506553) (lf 3506553)))) (node (node (node (lf 106507) (lf 704523) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 981879282807259180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106603593) (lf 134703462531080) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056429) (lf 7453232280287582666764) (lf 2056429) (lf 2056429))) (node (node (lf 12013756563) (lf 981870486713761816) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 8634103147273783115830) (lf 12886417590) (lf 12886417590)) (node (lf 17114603679) (lf 134702523793446) (lf 17114603679) (lf 17114603679)) (node (lf 3178785) (lf 7969849205141493235732) (lf 3178785) (lf 3178785))) (node (node (lf 51129505521677) (lf 139646433148952) (lf 51129505521677) (lf 51129505521677)) (node (lf 6778691653) (lf 1116998268757803072) (lf 6778691653) (lf 6778691653)) (node (lf 16040911015) (lf 972858889278226440) (lf 16040911015) (lf 16040911015)) (node (lf 3473749) (lf 972867685371379744) (lf 3473749) (lf 3473749))) (node (node (lf 827429) (lf 1144000075715493916) (lf 827429) (lf 827429)) (node (lf 1695823) (lf 9150593983432754987092) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 114361557975048) (lf 974931) (lf 974931)) (node (lf 3506559) (lf 7969876236634862157862) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1106053) (lf 9060401176) (lf 891820483057057840) (lf 1106053)) (node (lf 1035923583015338118) (lf 9372062967922403770396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101206673) (lf 1117018059967332438) (lf 15101206673) (lf 15101206673)) (node (lf 1859795) (lf 1071975465952673800) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 1035933476472012864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 9371972904725949218860) (lf 4362477613) (lf 4362477613)) (node (lf 103971162662587912732344344) (lf 675621316220600340) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195139) (lf 828744804740546580) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 981884780365135896) (lf 1237015) (lf 1237015)) (node (lf 140200686117039) (lf 15435874376) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709890961617) (lf 138004682702958) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391789) (lf 7674584207470803320854) (lf 3391789) (lf 3391789))) (node (node (lf 4228128799) (lf 8633850931400998748188) (lf 4228128799) (lf 4228128799)) (node (lf 126457663250566) (lf 9150639008433912496192) (lf 126457663250566) (lf 126457663250566)) (node (lf 9224444023324234498218) (lf 972862187813158920) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3375461) (lf 828753601907441700) (lf 3375461) (lf 3375461)))) (node (node (node (lf 872488965) (lf 954848892238331932) (lf 936857586492899398) (lf 872488965)) (node (lf 10994736874783047434250) (lf 125355869110316) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933972254741) (lf 8634103170363527299168) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 6051207673089068548108) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 123154362794070) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 8633941017687197483062) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853147) (lf 1130507970141470742) (lf 14832853147) (lf 14832853147)) (node (lf 3195149) (lf 765693303332274196) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 105558888153112) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691421881) (lf 15704342614) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876069) (lf 1130517869235929162) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 7969885235038023893014) (lf 3277119) (lf 3277119))) (node (node (lf 53330676293657) (lf 119857237147676) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663051) (lf 1117012562409111624) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 909817289648668680) (lf 15906676909) (lf 15906676909)) (node (lf 3309935) (lf 882806693040783396) (lf 3309935) (lf 3309935)))) (node (node (node (lf 882795696851353733) (lf 1053936880133685292) (lf 8781623065464292442182) (lf 882795696851353733)) (node (lf 11068532859376786292772) (lf 1026915279751938092) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002018649834406036) (lf 134700240912392) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16711884985) (lf 101164465258508) (lf 16711884985) (lf 16711884985))) (node (node (lf 3422724115) (lf 1117015861950873696) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 1035927976699150390) (lf 100617327796375) (lf 100617327796375)) (node (lf 761885) (lf 138001460477984) (lf 761885) (lf 761885)) (node (lf 3277079) (lf 7674593213570546450452) (lf 3277079) (lf 3277079))) (node (node (lf 120407194837147) (lf 981901273039798296) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 136354743648356) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365607) (lf 675621309442588680) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490121) (lf 972862187813339162) (lf 3490121) (lf 3490121))) (node (node (lf 11476983971) (lf 1053928081825792028) (lf 11476983971) (lf 11476983971)) (node (lf 5033730061) (lf 1053958868151484500) (lf 5033730061) (lf 5033730061)) (node (lf 17114718383) (lf 909820588183601160) (lf 17114718383) (lf 17114718383)) (node (lf 3375485) (lf 891803990382477350) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1155211) (lf 14630871130) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 1053936877918928940) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 134704133701640) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007261) (lf 7969759128750899150860) (lf 2007261) (lf 2007261))) (node (node (lf 1946329107) (lf 1116978477548142616) (lf 1946329107) (lf 1946329107)) (node (lf 136352328261814) (lf 9371999931821271629878) (lf 136352328261814) (lf 136352328261814)) (node (lf 123159933730974) (lf 1130512369261789222) (lf 123159933730974) (lf 123159933730974)) (node (lf 3293473) (lf 7453376399873705295892) (lf 3293473) (lf 3293473))) (node (node (lf 10478164982626875768844) (lf 1026943867054456856) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 116561454579844) (lf 8412670166292385923136) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407143297191) (lf 738672804676943880) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 936839987327189024) (lf 3424599) (lf 3424599))) (node (node (lf 125905692565667) (lf 8634058096983858167836) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 9150611997831264501844) (lf 5302214727) (lf 5302214727)) (node (lf 1007667) (lf 891817184522125320) (lf 1007667) (lf 1007667)) (node (lf 9060401163) (lf 7969930279830390702118) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 1597573) (lf 123154362794008) (lf 1071965570347876400) (lf 1597573)) (node (lf 3288653861) (lf 819749695953223724) (lf 3288653861) (lf 3288653861)) (node (lf 6107603027) (lf 1117021358502264918) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 6051198665889813790732) (lf 2040053) (lf 2040053))) (node (node (lf 1433745) (lf 123154362794056) (lf 1433745) (lf 1433745)) (node (lf 450611) (lf 9372062976718496792620) (lf 450611) (lf 450611)) (node (lf 136354476007636) (lf 1130496974890811412) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260675) (lf 6051225691885624573972) (lf 3260675) (lf 3260675))) (node (node (lf 84022336846697872777953286) (lf 12885426200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864796144030826654) (lf 14227783764) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181475939) (lf 1130522266477199422) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 7674593214670058078230) (lf 3522861) (lf 3522861))) (node (node (lf 10671579287) (lf 819740898920677404) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 981901273039798344) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 12348293128) (lf 1941613) (lf 1941613)) (node (lf 3506533) (lf 7969741127546529169444) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1409392645) (lf 1053928081825431559) (lf 972891881070067792) (lf 1409392645)) (node (lf 129204361715875) (lf 139649520484396) (lf 129204361715875) (lf 129204361715875)) (node (lf 12544200348022960848916) (lf 9150621011627589025888) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130743) (lf 6051225687487578062860) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 128652189450326) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 1035927976699035702) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410684874907) (lf 1130494776270176282) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 891794094777696276) (lf 3162383) (lf 3162383))) (node (node (lf 18143619751945) (lf 1053947873035026456) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953567416) (lf 125358956118106) (lf 12953567416) (lf 12953567416)) (node (lf 13134568224772871192612) (lf 675616911396012040) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408193) (lf 855768595756744730) (lf 3408193) (lf 3408193))) (node (node (lf 87046201075363972919787536) (lf 128653330300956) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979639883) (lf 1144037459110920264) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833839) (lf 765703198936973320) (lf 61030076833839) (lf 61030076833839)) (node (lf 3391859) (lf 972878685588357156) (lf 3391859) (lf 3391859)))) (node (node (node (lf 319495) (lf 954863182198259723) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 1144008871808401452) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 137999715434504) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 936825693675978764) (lf 1007707) (lf 1007707))) (node (node (lf 5570224147) (lf 1117019160754192486) (lf 5570224147) (lf 5570224147)) (node (lf 135801968320663) (lf 8412697182392592056374) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 138003205521440) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 101165002260500) (lf 3162395) (lf 3162395))) (node (node (lf 981871590655615114) (lf 1053958868151468056) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161633475) (lf 136355146301546) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 747678904554258440) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457357) (lf 972878684917268506) (lf 3457357) (lf 3457357))) (node (node (lf 15235113123) (lf 8412670146501176623132) (lf 15235113123) (lf 15235113123)) (node (lf 5436383245) (lf 8412697198885266473044) (lf 5436383245) (lf 5436383245)) (node (lf 140203773452463) (lf 111055640854536) (lf 140203773452463) (lf 140203773452463)) (node (lf 3473789) (lf 882806693175001126) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1155085) (lf 15436177510) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 8412697176895033917484) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882073) (lf 138003205521416) (lf 66526426882073) (lf 66526426882073)) (node (lf 1810621) (lf 855785093665898508) (lf 1810621) (lf 1810621))) (node (node (lf 5704458261) (lf 94562832187416) (lf 5704458261) (lf 5704458261)) (node (lf 12684992669) (lf 119859653066816) (lf 12684992669) (lf 12684992669)) (node (lf 139652608147614) (lf 1130534359494672422) (lf 139652608147614) (lf 139652608147614)) (node (lf 3260711) (lf 8781587009179482718228) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230797) (lf 1035953265466703896) (lf 121506572230797) (lf 121506572230797)) (node (lf 125358554259588) (lf 1008911876090413120) (lf 125358554259588) (lf 125358554259588)) (node (lf 2040039) (lf 882787994900283400) (lf 2040039) (lf 2040039)) (node (lf 3359067) (lf 104465953177632) (lf 3359067) (lf 3359067))) (node (node (lf 1026915284114751620) (lf 8634085118581622439964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448519) (lf 9150639019429028773972) (lf 14027448519) (lf 14027448519)) (node (lf 13651140118577370775602) (lf 891820483057057800) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 94567060045848) (lf 909820588183650346) (lf 94567060045848) (lf 94567060045848)))))) (node (node (node (node (node (lf 155653) (lf 196619) (lf 7969903260431649685546) (lf 155653)) (node (lf 3691372583) (lf 9150611967044938924060) (lf 3691372583) (lf 3691372583)) (node (lf 1695943) (lf 1053962166686400598) (lf 1695943) (lf 1695943)) (node (lf 2056439) (lf 909835981346619400) (lf 2056439) (lf 2056439))) (node (node (lf 95118293049477) (lf 16644137080) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 8486511174787770613804) (lf 11745452199) (lf 11745452199)) (node (lf 48933972287513) (lf 1130485979237498892) (lf 48933972287513) (lf 48933972287513)) (node (lf 1720444884832141374) (lf 972878683977744396) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 117108525670533) (lf 1035922479140667416) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956063) (lf 136352327729216) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401323098192) (lf 138001997414448) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522857) (lf 101165136347158) (lf 3522857) (lf 3522857))) (node (node (lf 990895282651873428) (lf 1144050653250650136) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 56630687948871) (lf 8412697187890150195264) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133265261609034) (lf 84664543035400) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3318163) (lf 891820483057057824) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 774704900767711243) (lf 891817192172601406) (lf 1335435)) (node (lf 162730271342600) (lf 9371765739143089799212) (lf 162730271342600) (lf 162730271342600)) (node (lf 14295916739) (lf 9371954915616207143002) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 7010429357724455305228) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 136348770959432) (lf 1302663) (lf 1302663)) (node (lf 100067571941522) (lf 123157516910646) (lf 100067571941522) (lf 100067571941522)) (node (lf 12765696388745191374922) (lf 972858891627593748) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3383707) (lf 7231817312605183361044) (lf 3383707) (lf 3383707))) (node (node (lf 819742003734659206) (lf 15033171992) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1144019320927797406) (lf 128657088397396) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369789603) (lf 1103500669115629636) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 1071939182068629526) (lf 3424565) (lf 3424565))) (node (node (lf 1564831) (lf 8412535038512355262492) (lf 1564831) (lf 1564831)) (node (lf 44535120437257) (lf 1144030862041055304) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 130849265942536) (lf 7315693613) (lf 7315693613)) (node (lf 3359083) (lf 101166076002340) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630814725) (lf 94562832187403) (lf 8781541996272953114686) (lf 4630814725)) (node (lf 1053937981793255562) (lf 8486367059599694495788) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510330785989) (lf 9371999957110039068772) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 7231817308207136849932) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 1026940570868416602) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091735) (lf 8412670160794827784246) (lf 105015777091735) (lf 105015777091735)) (node (lf 761947) (lf 1130514567479771162) (lf 761947) (lf 761947)) (node (lf 3326223) (lf 828752501322055700) (lf 3326223) (lf 3326223))) (node (node (lf 10330573011789929414664) (lf 123151745351704) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5570601027) (lf 125359358771296) (lf 5570601027) (lf 5570601027)) (node (lf 15906676933) (lf 765688905285599240) (lf 15906676933) (lf 15906676933)) (node (lf 3162439) (lf 6272631660065350516762) (lf 3162439) (lf 3162439))) (node (node (lf 2886000675) (lf 8633941003393546321948) (lf 2886000675) (lf 2886000675)) (node (lf 1053955576127045770) (lf 1144040757645852744) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17114718443) (lf 909818389160312840) (lf 17114718443) (lf 17114718443)) (node (lf 3424633) (lf 7969885242734605287460) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4899151881) (lf 1138760) (lf 4899151881) (lf 4899151881)) (node (lf 1062952877763674276) (lf 8634031084182186917932) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12618104419557713690646) (lf 138001460477960) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1007709) (lf 7453223273088327909388) (lf 1007709) (lf 1007709))) (node (node (lf 10403111059) (lf 85766739034136) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 8634085132875273601078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603739) (lf 138001058660388) (lf 17114603739) (lf 17114603739)) (node (lf 3375389) (lf 936849887495585812) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 125351037157400) (lf 18143888236557) (lf 18143888236557)) (node (lf 6778593349) (lf 1008911876090298432) (lf 6778593349) (lf 6778593349)) (node (lf 15504007335) (lf 891794094777597960) (lf 15504007335) (lf 15504007335)) (node (lf 3375445) (lf 101166075904032) (lf 3375445) (lf 3375445))) (node (node (lf 368677) (lf 981870486714236956) (lf 368677) (lf 368677)) (node (lf 12249124504285802479628) (lf 8412724220483030745172) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 15973843152) (lf 107764488110088) (lf 15973843152) (lf 15973843152)) (node (lf 3408255) (lf 1071957877524906022) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286739) (lf 116557292929048) (lf 111063023042608) (lf 286739)) (node (lf 127005338427555) (lf 9371981903129110954012) (lf 127005338427555) (lf 127005338427555)) (node (lf 6510223433) (lf 1117015860944044118) (lf 6510223433) (lf 6510223433)) (node (lf 2056419) (lf 936859778536783880) (lf 2056419) (lf 2056419))) (node (node (lf 774704907479523466) (lf 105557948629003) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040452263) (lf 8486529189186280128556) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 137998104920076) (lf 66526963769369) (lf 66526963769369)) (node (lf 1148555360443678910) (lf 5682272796012252938260) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 116558232961156) (lf 100060390408216) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372719) (lf 14630469704) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305049) (lf 138001461477438) (lf 15101305049) (lf 15101305049)) (node (lf 3309867) (lf 6272631657866327261206) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 8264916049926136627228) (lf 1302559) (lf 1302559)) (node (lf 113263053914246) (lf 8634085138372831739968) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407411765419) (lf 855768595756695560) (lf 131407411765419) (lf 131407411765419)) (node (lf 3490145) (lf 1071965570347876384) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597603) (lf 10470121500) (lf 936856486981271620) (lf 1597603)) (node (lf 10994466657705893576714) (lf 11543429164) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981901281160872082) (lf 9150639022727563657306) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800663) (lf 7674512144379207122956) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695903) (lf 119852807929863) (lf 1695903) (lf 1695903)) (node (lf 20669825044) (lf 136351656640566) (lf 20669825044) (lf 20669825044)) (node (lf 12765696388194831515674) (lf 1130494776001740822) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260681) (lf 7969687075554907602964) (lf 3260681) (lf 3260681))) (node (node (lf 819742003734659206) (lf 16643981336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028272) (lf 15033172054) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 1103500669249847366) (lf 15772442819) (lf 15772442819)) (node (lf 3359031) (lf 7305793441184017317910) (lf 3359031) (lf 3359031))) (node (node (lf 53328528777241) (lf 10469572636) (lf 53328528777241) (lf 53328528777241)) (node (lf 12101460469257547055112) (lf 128649974693960) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726061) (lf 101166075904008) (lf 15906726061) (lf 15906726061)) (node (lf 3506539) (lf 936838887815643172) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074183301) (lf 1026915279751708683) (lf 7969930296323065118788) (lf 11074183301)) (node (lf 24741897609229) (lf 94563771940908) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 137998104625160) (lf 119311307415701) (lf 119311307415701)) (node (lf 25233924184) (lf 7969687071156861091852) (lf 25233924184) (lf 25233924184))) (node (node (lf 1204243) (lf 1026943869403299936) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 981884780365398070) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321693) (lf 138000118136864) (lf 6510321693) (lf 6510321693)) (node (lf 3162391) (lf 747678905225494548) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 136347495497752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 139653010145376) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 891789696731021320) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408201) (lf 765696602269892634) (lf 3408201) (lf 3408201))) (node (node (lf 11476967587) (lf 981870486714122268) (lf 11476967587) (lf 11476967587)) (node (lf 7315529803) (lf 981901273039814740) (lf 7315529803) (lf 7315529803)) (node (lf 16040911055) (lf 93461709930504) (lf 16040911055) (lf 16040911055)) (node (lf 3539321) (lf 8781623046772594769956) (lf 3539321) (lf 3539321)))) (node (node (node (lf 221195) (lf 1138774) (lf 221195) (lf 221195)) (node (lf 1062952877763625100) (lf 1008900880974135340) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 66526426882133) (lf 108859906113544) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056413) (lf 7969741114352389636108) (lf 2056413) (lf 2056413))) (node (node (lf 14161240211) (lf 1026906483658555416) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 9150611981338590085174) (lf 136352328261814) (lf 136352328261814)) (node (lf 17114554575) (lf 101166210834470) (lf 17114554575) (lf 17114554575)) (node (lf 3211553) (lf 7305793440084505690132) (lf 3211553) (lf 3211553))) (node (node (lf 10478164982626875818004) (lf 1008926169741606936) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125908377182403) (lf 1144019866924679232) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781959) (lf 1071938082556772360) (lf 16577781959) (lf 16577781959)) (node (lf 3490133) (lf 91262686642208) (lf 3490133) (lf 3490133))) (node (node (lf 3020201989) (lf 8265123215508996046876) (lf 3020201989) (lf 3020201989)) (node (lf 5436465227) (lf 9371954912317672259668) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 118759604551688) (lf 974899) (lf 974899)) (node (lf 3539327) (lf 7674737338654227218470) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 9328836632) (lf 936856480001851440) (lf 1138821)) (node (lf 1035927981061849222) (lf 100067101294636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123159329751184) (lf 1144039658134208598) (lf 123159329751184) (lf 123159329751184)) (node (lf 1859763) (lf 5534689831825006821388) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 116557292929096) (lf 1187979) (lf 1187979)) (node (lf 3288702993) (lf 9371981911925203976236) (lf 3288702993) (lf 3288702993)) (node (lf 136904298930389) (lf 693635714730115092) (lf 136904298930389) (lf 136904298930389)) (node (lf 3219847) (lf 7305586274501646270484) (lf 3219847) (lf 3219847))) (node (node (lf 47830433718291) (lf 1026920777309929496) (lf 47830433718291) (lf 47830433718291)) (node (lf 140200686117023) (lf 15704342600) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709823844560) (lf 1130511271360757822) (lf 123709823844560) (lf 123709823844560)) (node (lf 3440941) (lf 7969732112650693017622) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 9150359765465805717532) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 9371999937318829768768) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9224444023324234301610) (lf 90162369658888) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391845) (lf 7231871364596804927524) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409359877) (lf 85770967367708) (lf 972886383511928902) (lf 1409359877)) (node (lf 96218878664867) (lf 126455380754476) (lf 96218878664867) (lf 96218878664867)) (node (lf 12544200349672429731908) (lf 9150612004428334268512) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 7986667575) (lf 6272568601973985820684) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 125353386082390) (lf 1140957193) (lf 1140957193)) (node (lf 65424633159703) (lf 100061330079798) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569931) (lf 1130522263792844822) (lf 14698569931) (lf 14698569931)) (node (lf 3244301) (lf 101165002129428) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 981890277923356696) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115624304824) (lf 16643981398) (lf 106115624304824) (lf 106115624304824)) (node (lf 1603340847750594628) (lf 1130534361910591562) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3309887) (lf 738675003700281370) (lf 3309887) (lf 3309887))) (node (node (lf 87045020344130017658339344) (lf 123155772080156) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6107553867) (lf 1144034160575987784) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 936838887815544840) (lf 1957999) (lf 1957999)) (node (lf 3342703) (lf 891813892295540772) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1105927) (lf 12214255627) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 1035922479140896812) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9002984002601856041108) (lf 137998775795720) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521802424) (lf 855760899175350284) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5570207763) (lf 1053967664244621323) (lf 5570207763) (lf 5570207763)) (node (lf 105015642742935) (lf 1053942375477067830) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 138001863180320) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 7969741118750436147220) (lf 3408153) (lf 3408153))) (node (node (lf 120407060603027) (lf 1008922871206674456) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 139653278580836) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 693635708220506120) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162443) (lf 855785094605422618) (lf 3162443) (lf 3162443))) (node (node (lf 12013854883) (lf 1116978477548503068) (lf 12013854883) (lf 12013854883)) (node (lf 6241738765) (lf 1117009263874195540) (lf 6241738765) (lf 6241738765)) (node (lf 131407411994831) (lf 12348424200) (lf 131407411994831) (lf 131407411994831)) (node (lf 3391869) (lf 909818389160394790) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1269899) (lf 15301640203) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 1116987273641639980) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348761) (lf 138002668584968) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007229) (lf 891789696731316236) (lf 2007229) (lf 2007229))) (node (node (lf 1946361877) (lf 1144000075715018776) (lf 1946361877) (lf 1946361877)) (node (lf 16644571321) (lf 12885491776) (lf 16644571321) (lf 16644571321)) (node (lf 139653010899102) (lf 1130514568285077542) (lf 139653010899102) (lf 139653010899102)) (node (lf 3326241) (lf 7674737328758622568468) (lf 3326241) (lf 3326241))) (node (node (lf 86322065875085) (lf 1035951066443415576) (lf 86322065875085) (lf 86322065875085)) (node (lf 125357547602052) (lf 8634031095177303195712) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870067985174806694) (lf 747680004065902600) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490135) (lf 972868784883023904) (lf 3490135) (lf 3490135))) (node (node (lf 125905692565637) (lf 9150566931048665137180) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731147) (lf 9371972926716181774420) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 909831583300042760) (lf 811091) (lf 811091)) (node (lf 85770966892568) (lf 8781623047872106397734) (lf 85770966892568) (lf 85770966892568))))) (node (node (node (node (lf 1204359) (lf 125353386082328) (lf 972888576092618800) (lf 1204359)) (node (lf 2617548809) (lf 8043600165833586163756) (lf 2617548809) (lf 2617548809)) (node (lf 6107619411) (lf 1144050653250650198) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 6124985642184786214924) (lf 2007269) (lf 2007269))) (node (node (lf 1695889) (lf 126452897726536) (lf 1695889) (lf 1695889)) (node (lf 417827) (lf 105565330604086) (lf 417827) (lf 417827)) (node (lf 16644776148) (lf 137998641790996) (lf 16644776148) (lf 16644776148)) (node (lf 3318163) (lf 6125012668180596998164) (lf 3318163) (lf 3318163))) (node (node (lf 84023517438318590189256710) (lf 589848) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1144019871287656622) (lf 119860995244116) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7181492323) (lf 1130534361105285182) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 7969741119849947774998) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 7822239228152575868956) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 1008922871206674504) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742821) (lf 107756703186952) (lf 7315742821) (lf 7315742821)) (node (lf 3539301) (lf 828755800930730020) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483134469) (lf 1053928084040663068) (lf 1071975470918910040) (lf 2483134469)) (node (lf 783720904639398026) (lf 864785691287486508) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544200349672429617172) (lf 9371999954911015813216) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114783975) (lf 6125012663782550487052) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731785) (lf 136348502523990) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091763) (lf 1116992771199664182) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224362949183415074970) (lf 1130496975293464602) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 936830091722489876) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233365) (lf 1116998268757737496) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953551032) (lf 126458467762266) (lf 12953551032) (lf 12953551032)) (node (lf 1603340847750348836) (lf 693631310173929480) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3440961) (lf 882790193923620890) (lf 3440961) (lf 3440961))) (node (node (lf 87046201075363972785569808) (lf 136349911810076) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 99740291233317385788735498) (lf 1053967664244621384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 91262686642184) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506547) (lf 1071957877390688292) (lf 3506547) (lf 3506547)))) (node (node (node (lf 581639) (lf 1035927978913873974) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 954857684774584364) (lf 103915460059277) (lf 103915460059277)) (node (lf 47834326425623) (lf 137999849668616) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089211) (lf 972854491231813644) (lf 2089211) (lf 2089211))) (node (node (lf 10134659219) (lf 1117021359777448042) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 8634058111277509328950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 138004682096672) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 891794094777827348) (lf 3195163) (lf 3195163))) (node (node (lf 981870491076804746) (lf 1117009263874179096) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235375299) (lf 139653681234026) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 81367081844744) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490125) (lf 7969849208440028119066) (lf 3490125) (lf 3490125))) (node (node (lf 8338730055520019054755) (lf 8486457122796149047324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6241787917) (lf 8486484175180238897236) (lf 6241787917) (lf 6241787917)) (node (lf 9372022478413690945710) (lf 114354578391048) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3506557) (lf 891813892429758502) (lf 3506557) (lf 3506557)))) (node (node (node (lf 3020136461) (lf 15704342539) (lf 3020136461) (lf 3020136461)) (node (lf 7449468971) (lf 8486484153190006341676) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332425) (lf 138004682096648) (lf 53332287332425) (lf 53332287332425)) (node (lf 1126034063100707004) (lf 882806691430170636) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1946329093) (lf 954857684640038936) (lf 1946329093) (lf 1946329093)) (node (lf 105565801250972) (lf 123158187999296) (lf 105565801250972) (lf 105565801250972)) (node (lf 1843297) (lf 138000118186026) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 828747003898052630) (lf 3309863) (lf 3309863))) (node (node (lf 103914386137229) (lf 1053967664244621336) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 1026926274868330560) (lf 1630279) (lf 1630279)) (node (lf 2040037) (lf 891795194289242120) (lf 2040037) (lf 2040037)) (node (lf 3391835) (lf 107764488110112) (lf 3391835) (lf 3391835))) (node (node (lf 125355399856260) (lf 9150593952646429409308) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712335) (lf 9372062998708729348180) (lf 1712335) (lf 1712335)) (node (lf 2023669) (lf 909834881834975240) (lf 2023669) (lf 2023669)) (node (lf 94560952975371) (lf 972870983906361386) (lf 94560952975371) (lf 94560952975371)))))) (node (node (node (node (node (lf 286725) (lf 1138712) (lf 104465953177648) (lf 286725)) (node (lf 6912663591) (lf 9371972895929856196636) (lf 6912663591) (lf 6912663591)) (node (lf 16040714439) (lf 1117012562409111638) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 936857579513495560) (lf 2023651) (lf 2023651))) (node (node (lf 6346382602072256233604) (lf 17046683659) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 8634085127377715462188) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865689) (lf 76974068596748) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783983) (lf 7453376395475658784780) (lf 17114783983) (lf 17114783983))) (node (node (lf 85771907383428) (lf 1116987273641295896) (lf 85771907383428) (lf 85771907383428)) (node (lf 11732417495893667069982) (lf 139650862661696) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401323098144) (lf 138002265882672) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162411) (lf 972859988789952534) (lf 3162411) (lf 3162411))) (node (node (lf 990895282651873420) (lf 6715389547731715719196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98530627489893313900199942) (lf 8486484164185122619456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261609002) (lf 747682203089190920) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375457) (lf 936856480001851424) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597579) (lf 774704907143184412) (lf 972881985465417790) (lf 1597579)) (node (lf 162730942431240) (lf 105564659515436) (lf 162730942431240) (lf 162730942431240)) (node (lf 14295916691) (lf 8634103167064992415834) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 139647037456456) (lf 1433735) (lf 1433735)) (node (lf 20669939748) (lf 125356540198966) (lf 20669939748) (lf 20669939748)) (node (lf 12765696388745191374874) (lf 1130488178931875862) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3178761) (lf 7305604288900155785236) (lf 3178761) (lf 3178761))) (node (node (lf 86871553228934) (lf 15301640216) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 136353669906516) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 1130514570432561222) (lf 15772475619) (lf 15772475619)) (node (lf 3473717) (lf 891813891356016662) (lf 3473717) (lf 3473717))) (node (node (lf 18144022470681) (lf 8633895967397272535068) (lf 18144022470681) (lf 18144022470681)) (node (lf 48933166948361) (lf 119852807929928) (lf 48933166948361) (lf 48933166948361)) (node (lf 892973) (lf 747687700647411720) (lf 892973) (lf 892973)) (node (lf 3391851) (lf 882795691481890852) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 954857684640038923) (lf 7674737355146901635140) (lf 10000375941)) (node (lf 1417261) (lf 8633941012189639344172) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 9371999958209550696550) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161176) (lf 7305604284502109274124) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5436219409) (lf 1026940571136852058) (lf 5436219409) (lf 5436219409)) (node (lf 135802505339063) (lf 8486457137089800208438) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241869853) (lf 1130534358689366042) (lf 6241869853) (lf 6241869853)) (node (lf 3195157) (lf 7231862348601457147924) (lf 3195157) (lf 3195157))) (node (node (lf 10330573015638421438472) (lf 125351037042712) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5033746499) (lf 126458870415456) (lf 5033746499) (lf 5033746499)) (node (lf 15906676901) (lf 76969035268104) (lf 15906676901) (lf 15906676901)) (node (lf 3227975) (lf 828752501724708890) (lf 3227975) (lf 3227975))) (node (node (lf 3422871587) (lf 9150449837458353291292) (lf 3422871587) (lf 3422871587)) (node (lf 1053962173398212746) (lf 1117021358502264904) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943823) (lf 936839987327189000) (lf 16040943823) (lf 16040943823)) (node (lf 3449251) (lf 7969903257133114802212) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760533807327459983364) (lf 14227767307) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062944631225090188) (lf 9150539918246993887276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 134703328296968) (lf 1777753) (lf 1777753)) (node (lf 893021) (lf 7969732107153134878732) (lf 893021) (lf 893021))) (node (node (lf 12013723795) (lf 954848888546885656) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 9150593966940080570422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101288607) (lf 1130496976098770982) (lf 15101288607) (lf 15101288607)) (node (lf 3440925) (lf 972878684514615316) (lf 3440925) (lf 3440925))) (node (node (lf 15944730714125) (lf 128649974693912) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899512325) (lf 1035933474257174592) (lf 4899512325) (lf 4899512325)) (node (lf 16577847527) (lf 909808493555515400) (lf 16577847527) (lf 16577847527)) (node (lf 3391829) (lf 882795691481792544) (lf 3391829) (lf 3391829))) (node (node (lf 6778363941) (lf 1026906483659030556) (lf 6778363941) (lf 6778363941)) (node (lf 12249124504285399777292) (lf 8486511196778003169364) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1007735) (lf 108863999754248) (lf 1007735) (lf 1007735)) (node (lf 3441023) (lf 7305793449980110340134) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548883) (lf 116553869885451) (lf 118759604551728) (lf 548883)) (node (lf 127005875298467) (lf 9150638988642703196188) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502259728) (lf 1144037459110920278) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056403) (lf 972888576092618760) (lf 2056403) (lf 2056403))) (node (node (lf 774704907278172292) (lf 105562176667712) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040583343) (lf 8634103141776224976940) (lf 16040583343) (lf 16040583343)) (node (lf 66526426767385) (lf 1130507969470382092) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162371) (lf 675621310113693716) (lf 3162371) (lf 3162371))) (node (node (lf 954848892909928580) (lf 954863182198259736) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372703) (lf 15033172040) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305041) (lf 108864000188486) (lf 15101305041) (lf 15101305041)) (node (lf 3326251) (lf 738672805482364950) (lf 3326251) (lf 3326251))) (node (node (lf 2214846491) (lf 8412490002516081475612) (lf 2214846491) (lf 2214846491)) (node (lf 1035941177349128326) (lf 9150593972437638709312) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207851638955) (lf 891797393312530440) (lf 129207851638955) (lf 129207851638955)) (node (lf 3514795) (lf 972891874627551264) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 85766739034119) (lf 972885284000301124) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 119858310889516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 9371999951612480929882) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 7969660049559096819724) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 119855827861590) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 864791188845625398) (lf 1499191) (lf 1499191)) (node (lf 14832853203) (lf 1130496975025029142) (lf 14832853203) (lf 14832853203)) (node (lf 3326217) (lf 738671705165398036) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768341) (lf 17046683672) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223028256) (lf 15301640278) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 972886379418288198) (lf 15772442787) (lf 15772442787)) (node (lf 3162431) (lf 7674728322658879438870) (lf 3162431) (lf 3162431))) (node (node (lf 53330676293661) (lf 116558702215196) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101460473106039095304) (lf 136347495612488) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1941733) (lf 882795691481792520) (lf 1941733) (lf 1941733)) (node (lf 3244399) (lf 972867685371478052) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221666949) (lf 1026915282369413164) (lf 8781623064364780814404) (lf 13221666949)) (node (lf 26941055082509) (lf 981879282807144492) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 81372115009544) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130777) (lf 738667307118886924) (lf 16712130777) (lf 16712130777))) (node (node (lf 1543675923) (lf 1035951068658057312) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 1008906378532274230) (lf 105015642841255) (lf 105015642841255)) (node (lf 761941) (lf 16844718112) (lf 761941) (lf 761941)) (node (lf 3211543) (lf 828753600833699860) (lf 3211543) (lf 3211543))) (node (node (lf 10404368998033204142090) (lf 139646433034264) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 936825693675814920) (lf 1892455) (lf 1892455)) (node (lf 3424585) (lf 828755800259641370) (lf 3424585) (lf 3424585))) (node (node (lf 12013838499) (lf 1008892084880998428) (lf 12013838499) (lf 12013838499)) (node (lf 5436432397) (lf 1008922871206690900) (lf 5436432397) (lf 5436432397)) (node (lf 16040911023) (lf 101166478606344) (lf 16040911023) (lf 16040911023)) (node (lf 3187075) (lf 828755801064947750) (lf 3187075) (lf 3187075)))) (node (node (node (lf 352267) (lf 14630838362) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 1026915279752052780) (lf 1433647) (lf 1433647)) (node (lf 48934106603545) (lf 138001997414408) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056381) (lf 828755799320117260) (lf 2056381) (lf 2056381))) (node (node (lf 7748434236364146507923) (lf 1035913683047514136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 9371972910223507357750) (lf 136352328261814) (lf 136352328261814)) (node (lf 17114554527) (lf 138001058676774) (lf 17114554527) (lf 17114554527)) (node (lf 3244321) (lf 7674728321559367811092) (lf 3244321) (lf 3244321))) (node (node (lf 10478164982626875817996) (lf 1026940568519524376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125908377182341) (lf 954868679890862144) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 693636807732150280) (lf 16577781927) (lf 16577781927)) (node (lf 3539285) (lf 101166210138144) (lf 3539285) (lf 3539285))) (node (node (lf 6778363941) (lf 8412697168098940895260) (lf 6778363941) (lf 6778363941)) (node (lf 5436465223) (lf 8486529211176512684116) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 130854232637448) (lf 1007715) (lf 1007715)) (node (lf 9059893259) (lf 7969885243834116915238) (lf 9059893259) (lf 9059893259))))) (node (node (node (node (lf 1204357) (lf 119852807421959) (lf 972885277557686320) (lf 1204357)) (node (lf 1035927981531652230) (lf 819749695013699628) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728595) (lf 1117019159478976598) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 5682263784414951669772) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 9060401224) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 9150638997438796218412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354476007636) (lf 1130493676355878932) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227907) (lf 7674521155976508391444) (lf 3227907) (lf 3227907))) (node (node (lf 47830836387863) (lf 1035927976698888216) (lf 47830836387863) (lf 47830836387863)) (node (lf 140200551833775) (lf 16643981384) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 1130512370872401982) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 747680004737122326) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 9371720694350722990108) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 9372062987713613070400) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224435015574619766954) (lf 91262015504392) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3424613) (lf 7305658340891777351716) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483101701) (lf 85771235803164) (lf 936859785516154954) (lf 2483101701)) (node (lf 129204361732267) (lf 128654404042796) (lf 129204361732267) (lf 129204361732267)) (node (lf 12544200349672429731860) (lf 9371972933313251541088) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 17114800375) (lf 675616913140924428) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731789) (lf 126452897726550) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 1008906378532159542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569883) (lf 137999044313114) (lf 14698569883) (lf 14698569883)) (node (lf 3260685) (lf 855765297221861396) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233367) (lf 1008911876090232856) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115624304824) (lf 17046683734) (lf 106115624304824) (lf 106115624304824)) (node (lf 1603340847750594596) (lf 972891876976427088) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3350935) (lf 747682203089240090) (lf 3350935) (lf 3350935))) (node (node (lf 87046200935750735069642768) (lf 125354795368476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6107521091) (lf 1026943867054456904) (lf 6107521091) (lf 6107521091)) (node (lf 69826438324327) (lf 972867685371379720) (lf 69826438324327) (lf 69826438324327)) (node (lf 3482023) (lf 909828290805055524) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73735) (lf 12214951990) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 1053936877918814252) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002017000365523092) (lf 137999044263944) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040507) (lf 882782497342226444) (lf 1040507) (lf 1040507))) (node (node (lf 1812127763) (lf 1117018060974129252) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322663) (lf 1116992771199778870) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853205) (lf 138001997414432) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 828755799856988180) (lf 3490073) (lf 3490073))) (node (node (lf 711654513434574986) (lf 1026937269984591896) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161600707) (lf 136354877866086) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 81366008102920) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 891813891624452122) (lf 3342667) (lf 3342667))) (node (node (lf 15235080355) (lf 1144000075715379228) (lf 15235080355) (lf 15235080355)) (node (lf 7315480589) (lf 1144030862041071700) (lf 7315480589) (lf 7315480589)) (node (lf 140203773485263) (lf 107756703318024) (lf 140203773485263) (lf 140203773485263)) (node (lf 3416479) (lf 972868784883105830) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1400971) (lf 15301959780) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 1144008871808516140) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882121) (lf 134704670638088) (lf 66526426882121) (lf 66526426882121)) (node (lf 1941725) (lf 909804095509233676) (lf 1941725) (lf 1941725))) (node (node (lf 46731190542357) (lf 11543085080) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559213) (lf 116561118134336) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465285836958) (lf 1103500667102363686) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3211559) (lf 7969885233938512265236) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186389) (lf 1053965465221333016) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276495052932) (lf 9150539929242110165056) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892581) (lf 82466593488904) (lf 1892581) (lf 1892581)) (node (lf 3178841) (lf 12348424224) (lf 3178841) (lf 3178841))) (node (node (lf 94569074278532) (lf 8412724189696705167388) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731143) (lf 9150621005030519259220) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 936853181466918920) (lf 811059) (lf 811059)) (node (lf 85763786211339) (lf 101166478655530) (lf 85763786211339) (lf 85763786211339))))) (node (node (node (node (lf 1335431) (lf 126452897726488) (lf 972891874627551280) (lf 1335431)) (node (lf 3288653833) (lf 8264961094718503436332) (lf 3288653833) (lf 3288653833)) (node (lf 5839151171) (lf 8412724223781565628506) (lf 5839151171) (lf 5839151171)) (node (lf 2007253) (lf 6272559594774731063308) (lf 2007253) (lf 2007253))) (node (node (lf 1302667) (lf 128651921014856) (lf 1302667) (lf 1302667)) (node (lf 417811) (lf 12214403126) (lf 417811) (lf 417811)) (node (lf 16644833497) (lf 1130507970007253012) (lf 16644833497) (lf 16644833497)) (node (lf 3350935) (lf 693635709696950292) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279848181766) (lf 14227767320) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1144019871287656606) (lf 123159530176596) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15504023779) (lf 1103490773510832196) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 765694403246637078) (lf 3309873) (lf 3309873))) (node (node (lf 1302683) (lf 819740899860201500) (lf 1302683) (lf 1302683)) (node (lf 44535120453641) (lf 1035944469373550664) (lf 44535120453641) (lf 44535120453641)) (node (lf 893035) (lf 108856349032456) (lf 893035) (lf 893035)) (node (lf 3359079) (lf 7453250307880231714852) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630618117) (lf 1116978477548142599) (lf 7305793463174249873470) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 864785692227010604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510599237843) (lf 9372063005305799114848) (lf 121510599237843) (lf 121510599237843)) (node (lf 17114783927) (lf 6272586616372495335436) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473609) (lf 136348770959446) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 1144014369366540342) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 137999044444186) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 972858889278324756) (lf 3244303) (lf 3244303))) (node (node (lf 48929945329673) (lf 116553870278680) (lf 48929945329673) (lf 48929945329673)) (node (lf 1597507) (lf 128657491050586) (lf 1597507) (lf 1597507)) (node (lf 15369789637) (lf 76967961526280) (lf 15369789637) (lf 15369789637)) (node (lf 3506497) (lf 891797393312579610) (lf 3506497) (lf 3506497))) (node (node (lf 1335331) (lf 139648446742556) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 1117018059967332424) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503584176538181550126) (lf 101166210138120) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3252619) (lf 7305793448880598712356) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1237127) (lf 12885426187) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 8043735273822407524396) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426780905495) (lf 138000118136840) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 6125057699778824273932) (lf 2056427) (lf 2056427))) (node (node (lf 10403094675) (lf 774704900767711256) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 9150566945342316298294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 1130494776941264932) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 972858889278455828) (lf 3244315) (lf 3244315))) (node (node (lf 981871590588432522) (lf 1144030862041055256) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 139654620758136) (lf 1613893) (lf 1613893)) (node (lf 13208400238163494748198) (lf 101165002031112) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178833) (lf 7969885237237047148570) (lf 3178833) (lf 3178833))) (node (node (lf 1351717) (lf 8634031075386093895708) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802479684) (lf 8634058127770183745620) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1958125) (lf 118753161773064) (lf 1958125) (lf 1958125)) (node (lf 3539325) (lf 909828290939273254) (lf 3539325) (lf 3539325)))) (node (node (node (lf 80999653353768227677749252) (lf 15704612970) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 8634058105779951190060) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 1103463281961631756) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 891813890684928012) (lf 2089087) (lf 2089087))) (node (node (lf 5704491029) (lf 94563771711512) (lf 5704491029) (lf 5704491029)) (node (lf 1564735) (lf 125357211287616) (lf 1564735) (lf 1564735)) (node (lf 53332555800609) (lf 1130507971483648042) (lf 53332555800609) (lf 53332555800609)) (node (lf 3408169) (lf 7305604289999667413014) (lf 3408169) (lf 3408169))) (node (node (lf 121506572181645) (lf 1144039658134208536) (lf 121506572181645) (lf 121506572181645)) (node (lf 56629748359235) (lf 1116998268757917760) (lf 56629748359235) (lf 56629748359235)) (node (lf 16644882660) (lf 909809593067159560) (lf 16644882660) (lf 16644882660)) (node (lf 3440987) (lf 108863999754272) (lf 3440987) (lf 3440987))) (node (node (lf 1026915284114751620) (lf 9371954881531346681884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 1008926169741606998) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 936856480001851400) (lf 2007267) (lf 2007267)) (node (lf 100064618266648) (lf 855785095679164458) (lf 100064618266648) (lf 100064618266648)))))) (node (node (node (node (node (lf 155659) (lf 9060286488) (lf 107764488110128) (lf 155659)) (node (lf 88859811120685952352403462) (lf 8634112140179386712092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1958095) (lf 1144034160575987798) (lf 1958095) (lf 1958095)) (node (lf 2023635) (lf 972886377069330440) (lf 2023635) (lf 2023635))) (node (node (lf 702640716170477700) (lf 17046790270) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452267) (lf 9150593961442522431532) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769417) (lf 1130493675819008012) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114783935) (lf 7969885229540465754124) (lf 17114783935) (lf 17114783935))) (node (node (lf 954848892909928580) (lf 1144008871808172056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96114251527134608588390430) (lf 14227767368) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401323032608) (lf 134704670638128) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195179) (lf 1071939182068498454) (lf 3195179) (lf 3195179))) (node (node (lf 8117414155484147122316) (lf 7822194192156302082076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 9150566950839874437184) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288167125515646877738) (lf 765696601867108360) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408225) (lf 936857579513495584) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335443) (lf 819740903416971292) (lf 891820490707484740) (lf 1335443)) (node (lf 1400875) (lf 11543314476) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 9150612001129799385178) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 7305577262904345001996) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 981901276328181844) (lf 1695879) (lf 1695879)) (node (lf 20669939732) (lf 126456051843126) (lf 20669939732) (lf 20669939732)) (node (lf 12765696388745191309338) (lf 137998775877654) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3211529) (lf 7453178241490100633620) (lf 3211529) (lf 3211529))) (node (node (lf 100065692762246) (lf 15435874328) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356162593) (lf 139652204838996) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 1103496271203270726) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 936849887629803542) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293663) (lf 9150404801462079504412) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933703852041) (lf 123151745466440) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941739) (lf 765702099425329160) (lf 1941739) (lf 1941739)) (node (lf 3441003) (lf 891802890870849572) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 94563771711499) (lf 7969885260326791331908) (lf 11074117765)) (node (lf 26941055131685) (lf 9150449846254446313516) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237829) (lf 9372063008604333998182) (lf 121510599237829) (lf 121510599237829)) (node (lf 25233924214) (lf 7453178237092054122508) (lf 25233924214) (lf 25233924214))) (node (node (lf 14026940557) (lf 1053962166686400523) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 8634031089679745056822) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 137999715434528) (lf 6510321749) (lf 6510321749)) (node (lf 3227925) (lf 7674584206371291693076) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 126450682888216) (lf 1269787) (lf 1269787)) (node (lf 5570617411) (lf 128657893703776) (lf 5570617411) (lf 5570617411)) (node (lf 15369543845) (lf 101164465094664) (lf 15369543845) (lf 15369543845)) (node (lf 3260743) (lf 7305649328194964455450) (lf 3260743) (lf 3260743))) (node (node (lf 6644097059) (lf 954848888547246108) (lf 6644097059) (lf 6644097059)) (node (lf 8634058124478159274122) (lf 1144042956669141064) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 972868784883023880) (lf 16040943791) (lf 16040943791)) (node (lf 3473785) (lf 7969930278730879074340) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1138699) (lf 1106006) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674252) (lf 9371900847131911159852) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53332287348821) (lf 138001863180296) (lf 53332287348821) (lf 53332287348821)) (node (lf 208915397443676) (lf 828753600296828940) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 14161207443) (lf 85767678558232) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 8486529194683838267446) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114603727) (lf 137999849750566) (lf 17114603727) (lf 17114603727)) (node (lf 3522845) (lf 7674701299961603538964) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 136347495612440) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1053947873035092032) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911047) (lf 936830091722391560) (lf 16040911047) (lf 16040911047)) (node (lf 3424597) (lf 891802890870751264) (lf 3424597) (lf 3424597))) (node (node (lf 303109) (lf 1116978477548617756) (lf 303109) (lf 303109)) (node (lf 12249124504285802430476) (lf 8634085149367948017748) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 974947) (lf 111063023042568) (lf 974947) (lf 974947)) (node (lf 3473791) (lf 7674728331454972461094) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557561364504) (lf 130854232637488) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 9371999917527620468764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101206735) (lf 1035953265466703958) (lf 15101206735) (lf 15101206735)) (node (lf 2056371) (lf 972891874627551240) (lf 2056371) (lf 2056371))) (node (node (lf 385055) (lf 981890281211904064) (lf 385055) (lf 385055)) (node (lf 1071961176664260774) (lf 9150611975841031946284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103972048137830297584173128) (lf 1130514566540247052) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3187075) (lf 6124994653782087483412) (lf 3187075) (lf 3187075))) (node (node (lf 116558702747780) (lf 100061329932312) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200686117047) (lf 15301640264) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101272273) (lf 118759604838488) (lf 15101272273) (lf 15101272273)) (node (lf 3375405) (lf 828752501456273430) (lf 3375405) (lf 3375405))) (node (node (lf 2214846487) (lf 8486276978811053899804) (lf 2214846487) (lf 2214846487)) (node (lf 126457193447558) (lf 8634103152771341254720) (lf 126457193447558) (lf 126457193447558)) (node (lf 9224444023324234498250) (lf 936833390257324040) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3539297) (lf 1071975465952673824) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1089541) (lf 85771235688476) (lf 909835988728627270) (lf 1089541)) (node (lf 10994736874783114616842) (lf 123156845821996) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 51133264076821) (lf 8486529217773582450784) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986798679) (lf 8781316788803793485836) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842271574581133446) (lf 119856096297046) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 30239992635415) (lf 8043645207327418089526) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853195) (lf 137998776008726) (lf 14832853195) (lf 14832853195)) (node (lf 3178765) (lf 747678904554356756) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 954868679756480536) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926222913568) (lf 15435874390) (lf 175926222913568) (lf 175926222913568)) (node (lf 8634112179769926238370) (lf 1130534361642156102) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244351) (lf 7674737329858134196246) (lf 3244351) (lf 3244351))) (node (node (lf 35736342700049) (lf 10469687324) (lf 35736342700049) (lf 35736342700049)) (node (lf 12101460473106039078920) (lf 139646433149000) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1941677) (lf 891802890870751240) (lf 1941677) (lf 1941677)) (node (lf 3285391) (lf 855785095276511268) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 1053936877918584843) (lf 7969930297422576746566) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 1008900880974020652) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002018649834406084) (lf 137998641561608) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130745) (lf 747674506507845644) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812111379) (lf 1053965467167572064) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 1026920777310191670) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241820701) (lf 12349038624) (lf 6241820701) (lf 6241820701)) (node (lf 3227927) (lf 7305658332095684329492) (lf 3227927) (lf 3227927))) (node (node (lf 10404368998033136959498) (lf 116554004594712) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161584323) (lf 128658162139236) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365639) (lf 972854491231649800) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457353) (lf 891797393312710682) (lf 3457353) (lf 3457353))) (node (node (lf 15235063971) (lf 1026906483658915868) (lf 15235063971) (lf 15235063971)) (node (lf 6241738821) (lf 1026937269984608340) (lf 6241738821) (lf 6241738821)) (node (lf 17114718415) (lf 882798990016725000) (lf 17114718415) (lf 17114718415)) (node (lf 3219847) (lf 101166210220070) (lf 3219847) (lf 3219847)))) (node (node (node (lf 614411) (lf 14630469643) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 1035922479141011500) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348809) (lf 138002265882632) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007277) (lf 7453250294686092181516) (lf 2007277) (lf 2007277))) (node (node (lf 1220629) (lf 1053928081825431576) (lf 1220629) (lf 1220629)) (node (lf 16644513974) (lf 9371981917422762115126) (lf 16644513974) (lf 16644513974)) (node (lf 139653010899150) (lf 1130507971215212582) (lf 139653010899150) (lf 139653010899150)) (node (lf 3277089) (lf 7969876226739257507860) (lf 3277089) (lf 3277089))) (node (node (lf 10478164980977407000588) (lf 1053962166686400536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125358554259650) (lf 8043735284817523802176) (lf 125358554259650) (lf 125358554259650)) (node (lf 15503777959) (lf 82465519747080) (lf 15503777959) (lf 15503777959)) (node (lf 3359063) (lf 891803990382395424) (lf 3359063) (lf 3359063))) (node (node (lf 6778298373) (lf 8486484144393913319452) (lf 6778298373) (lf 6778298373)) (node (lf 7449747535) (lf 8634103163766457532500) (lf 7449747535) (lf 7449747535)) (node (lf 1007699) (lf 882809985133166600) (lf 1007699) (lf 1007699)) (node (lf 1138695) (lf 7969903258232626429990) (lf 1138695) (lf 1138695))))) (node (node (node (node (lf 1335429) (lf 119852807421963) (lf 972886377069330480) (lf 1335429)) (node (lf 8486322024707295297670) (lf 7822239236948668891180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839167571) (lf 1144040757645852758) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 666609712812425228) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302673) (lf 9328836680) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 9371999926323713490988) (lf 1466419) (lf 1466419)) (node (lf 15034163412) (lf 1130494775867523092) (lf 15034163412) (lf 15034163412)) (node (lf 3252619) (lf 7969669061156398088212) (lf 3252619) (lf 3252619))) (node (node (lf 47832447000599) (lf 1053942375476805656) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200551833759) (lf 17046683720) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 1130517868430622782) (lf 6913040483) (lf 6913040483)) (node (lf 3506477) (lf 828753600967917590) (lf 3506477) (lf 3506477))) (node (node (lf 4228112407) (lf 100066027552796) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 116554004594760) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444022773874507946) (lf 3221487624) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3457381) (lf 7453232293481722200100) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630585349) (lf 981870486713761803) (lf 972888582535184458) (lf 4630585349)) (node (lf 129204227498147) (lf 136350985551916) (lf 129204227498147) (lf 129204227498147)) (node (lf 12544182333624451366932) (lf 8634112177562782056544) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130791) (lf 828744804203675660) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 126453166162006) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 1026920777310076982) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698504347) (lf 1130493676758532122) (lf 14698504347) (lf 14698504347)) (node (lf 3293453) (lf 882786895388737556) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346057) (lf 1026926274868150296) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953567420) (lf 123159932829786) (lf 12953567420) (lf 12953567420)) (node (lf 1603336999258325028) (lf 666609712007053320) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375425) (lf 101165404782618) (lf 3375425) (lf 3375425))) (node (node (lf 87046201075363972919820304) (lf 126454307012636) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7181393995) (lf 1117015860944044104) (lf 7181393995) (lf 7181393995)) (node (lf 61030076833871) (lf 1071946878649925640) (lf 61030076833871) (lf 61030076833871)) (node (lf 3359091) (lf 936849888569327652) (lf 3359091) (lf 3359091)))) (node (node (node (lf 188423) (lf 100064618414134) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 1116987273641525292) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834291348) (lf 16844587016) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007723) (lf 891789696731185164) (lf 1007723) (lf 1007723))) (node (node (lf 3422740499) (lf 1117019160485757030) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322647) (lf 8265123229802647207990) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853149) (lf 138002265882656) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 7305676346494193844244) (lf 3522841) (lf 3522841))) (node (node (lf 8043492070650799079562) (lf 1035944469373550616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 139653412798566) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 738671705165299720) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391821) (lf 936849887898239002) (lf 3391821) (lf 3391821))) (node (node (lf 12013887651) (lf 8043735265026314502172) (lf 12013887651) (lf 12013887651)) (node (lf 7315529797) (lf 8265123246295321624660) (lf 7315529797) (lf 7315529797)) (node (lf 140203773485231) (lf 108856349163528) (lf 140203773485231) (lf 140203773485231)) (node (lf 3441021) (lf 855785095410728998) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1663115) (lf 15435874315) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 8265123224305089069100) (lf 3154468903) (lf 3154468903)) (node (lf 48934106505241) (lf 118755510910984) (lf 48934106505241) (lf 48934106505241)) (node (lf 1941693) (lf 972854491231944716) (lf 1941693) (lf 1941693))) (node (node (lf 1677893637) (lf 864785690750451736) (lf 1677893637) (lf 1677893637)) (node (lf 12953559197) (lf 12885606464) (lf 12953559197) (lf 12953559197)) (node (lf 139653010800798) (lf 972868787232243750) (lf 139653010800798) (lf 139653010800798)) (node (lf 3227943) (lf 7969930269934786052116) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186381) (lf 1117015860944044056) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026937276495052932) (lf 981890277923536960) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16711999717) (lf 101165136265224) (lf 16711999717) (lf 16711999717)) (node (lf 3277145) (lf 108856349163552) (lf 3277145) (lf 3277145))) (node (node (lf 125355869642914) (lf 8486511165991677591580) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448523) (lf 9371981933915436531796) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 972881979022753800) (lf 679987) (lf 679987)) (node (lf 85771235328024) (lf 891806189405732906) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 1597575) (lf 136348502523928) (lf 1071975465952673840) (lf 1597575)) (node (lf 3288637449) (lf 8412535047308448284716) (lf 3288637449) (lf 3288637449)) (node (lf 5839151123) (lf 8634085152666482901082) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 666609713886167052) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 128652189450312) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 12214517814) (lf 12282388643) (lf 12282388643)) (node (lf 136354476007636) (lf 891794098334777364) (lf 136354476007636) (lf 136354476007636)) (node (lf 3449251) (lf 828747003763834900) (lf 3449251) (lf 3449251))) (node (node (lf 84023517546408279781031942) (lf 704536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1144019871287591070) (lf 125358553464916) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15772459235) (lf 891820486613844036) (lf 15772459235) (lf 15772459235)) (node (lf 3375413) (lf 936831191234248726) (lf 3375413) (lf 3375413))) (node (node (lf 12819095703) (lf 8043600157037493141532) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 1053958868151468104) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742765) (lf 114354578259976) (lf 7315742765) (lf 7315742765)) (node (lf 3424615) (lf 7674611236765148987428) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2483200005) (lf 11543085067) (lf 7969876249829001691198) (lf 2483200005)) (node (lf 1053937981860438154) (lf 8043645201829859950636) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311307530437) (lf 9371981942711529554020) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 828747003226963980) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957257) (lf 139647037456470) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957911) (lf 8043735279319965663286) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321755) (lf 1130507970409906202) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 6125057704176870785044) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233353) (lf 5771952152) (lf 48930482233353) (lf 48930482233353)) (node (lf 4765294659) (lf 136354072559706) (lf 4765294659) (lf 4765294659)) (node (lf 15369789605) (lf 738667307118723080) (lf 15369789605) (lf 15369789605)) (node (lf 3522881) (lf 936833390257373210) (lf 3522881) (lf 3522881))) (node (node (lf 2617548835) (lf 8412580074508629049372) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 1144039658134208584) (lf 129207314768067) (lf 129207314768067)) (node (lf 110621361574202983892762670) (lf 882796790993436680) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3375481) (lf 7969876235535350530084) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1368199) (lf 1105992) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 8412670155297269645356) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104419557713788998) (lf 16844718088) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056411) (lf 738667307924226060) (lf 2056411) (lf 2056411))) (node (node (lf 12013707411) (lf 819740897712504856) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 8412724203990356328502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008927827197329564) (lf 137999715532836) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277083) (lf 882806691967041556) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 119852807929880) (lf 1286173) (lf 1286173)) (node (lf 6778560579) (lf 105558888218688) (lf 6778560579) (lf 6778560579)) (node (lf 13208400242012120989734) (lf 855765297221763080) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244369) (lf 747687700647411744) (lf 3244369) (lf 3244369))) (node (node (lf 303139) (lf 9150539909450900865052) (lf 303139) (lf 303139)) (node (lf 12249052440094292082700) (lf 9150566961834990714964) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1958097) (lf 130849266073608) (lf 1958097) (lf 1958097)) (node (lf 3359103) (lf 936849888703545382) (lf 3359103) (lf 3359103)))) (node (node (node (lf 86321394720901) (lf 16644104312) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449468967) (lf 9150566939844758159404) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332377) (lf 666609718919331852) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884832141422) (lf 909828289194442764) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 83418980732527781374738436) (lf 981879282806915096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823350956087) (lf 126456722931776) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332555735073) (lf 1130514568553513002) (lf 53332555735073) (lf 53332555735073)) (node (lf 3424553) (lf 7969687076654419230742) (lf 3424553) (lf 3424553))) (node (node (lf 846763051944411276) (lf 1053968763756265496) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 47834058006599) (lf 1144019866924793920) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 936831191234035720) (lf 1925227) (lf 1925227)) (node (lf 3473755) (lf 114361557975072) (lf 3473755) (lf 3473755))) (node (node (lf 125355869642884) (lf 8486529180390187106332) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695947) (lf 1026940568519524438) (lf 1695947) (lf 1695947)) (node (lf 2007251) (lf 972885277557686280) (lf 2007251) (lf 2007251)) (node (lf 196615) (lf 891813892698193962) (lf 196615) (lf 196615)))))))
set_option maxRecDepth 524288 in
private def p33242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19748a9d16b0bb532960138ca4996b1bdc146865b03160c8c1618cb48def1a3c0c586f7196b1c148878027002a32960fa8cf28e0b32d4652818d194d1bde347818b0cbe196c1618323015a13e234bc7cd0e091a4e0d184f88d1f344405e821d0d260fcc1fa868e8d27344405e9187043a030402c8275231a317403680910d761af434986970e0e1bdc8a9915d0492312c0389154a2bb0164688827500da024435e86970dee1aec34987070386196c11685810d1e155410382ad0e3a0c9418d515599e619a40239154a2a7070c036805904ea196c1229149045a1604637868f22e615548ae9153040d463632e8075050a08fc8a4825919e5461e05e821d18ad46160e18555040d45be3de86f699e7086410e8c5890731bb4354c7bd0d5104a602e81288d1f197c32e8c6f214e31b205ecd1104ea456432d80bd22de461402e819f05860c6c1918325013e02b41428ce50246057465c8cc9031a33c4336866b0cbe197432d802901b60f1c64b818319e605842c0883901221ae434784f50dd213ec0db5185a2b245bc05e8cab230a063c664516f8cba019c035806d197233940cd916e817b02f462d5185a2b232ac02b8d1119e209d404886b90d7a1a3c34b86e90d9e33248c3918500ae197c32d8119055a0c6c19281b9231713ec2775189826606ca8c3c13318b533c632f865d07e60fd467990a719e1047e02b809122c6047a8c2c0cb01aa44ec65c518381560c8a8c0c077078945fe06080bd18ad45f6152917ba1f6191a044c071011132d60c7819319691ac63e786b0a0ef17e433390770f6d1a8e35186828deb1bd43e78706a2e70fdc8b9474987e60fd4692469d8e92024434e86c2a2f31af40485177867e02441c386bd22eb1ef43a2517380e2197c32e83c4a2e3197c32d84f8a2df443c1428027048545b632f865d07e60fd468290a71a050576039815ca2bb45741f78c72a2d70fa438e516980ee0fdc0575167a2c602428b0d161012145963de86cea2c71b3c3de86bca2c31afc84c8118a2bb09d48ae871d81221b0414a869b8d361c728afc06b00da32ea8aec0c5017a31ca8adc1c9008e07d28acc2890cda196c0d1831f06460b0419d4c958f9a1b2a042c07102be05840428045192944ae048912b0d49455e144805f0582083a36fc7af0dbd446e336865b012e446a8aac5e3018e02228a9c325055a0c6a8a8c071010d453e0c98118a29b1f3c36d514b83460c7a8a4c66d0cd219748a3c26704d601d41429142a28b09ac8a1c1cb04851d0e3e68742a2831b6c89cc7cf0d75344689c8d10a27f1ba40da513d812244ac374415980e6056289ccd09227231ec0d1865b06460b0410e8cf8a277066c88751399a120a2467c821d18f544de37587cf0d8944d632e912f80ea44ba846c07721191bee34d86faa2671f8c3d2c7d50f4944c6161812282bb197c0ae512f850a08fa0fbc1f7002e07fa896c07302bb038c0ae512b8f9a1ae2894c0450109449e32d81a30645449632d9123812e0264191512180be0a2488fc1c9041d4476225810aa2370cec18f46818c421a0488cd0690c89445e030834b071d445600c9113805607d2351c7df0d461f463e88666a22323f423a88f8a21f197c835c07302b90c76310906a86370c74054831aa21b197432d828d0bb6442e055831ea2131724345510783a6075430b5105886a1a863b586490d421f2286fc4c921bd440e26581ab0a0944063118644a1ff188487150fd854e43ee3e087218faa1c8287cc7c10c911a7e34f87c30c8943de3e1869f0e760caa87ac62f0702117a879c1a3063e43c605684f6a1df18e430c82e70ca543b6848802ca1d718b434150e983620cb2395c7e10e55439e2d3867aa1cb140c3b287d50f0d438e32a8682a1c31a7c39d5093854e1c8e33390930e45437e2058502a1bb045c15b47798dca1d9e3e287668dc71de43f086e2a1b7196c31a868aa1b31c9c0a286d58d421b5286bc06308ee360286ac38100c63792869c5e321a319d43288512a19f1f843bc476388be1d8c3b7c7e10edd43368628616a1971b94864c7c50e45431e2ee867aa18b009c014852ea18718cc239811708c1430617b867aa17f0a1411d50bd850608f285dc6452173140c85bc7c30f8a1e2285ac4692167105c21950b1802a42be0148370a15b01341bc50ab8396095c11d50a981be0412841c3532105429e03b83fd06a60f1a852c0db0209428e082802703f5428604b809b09e11cb63e6872ca13f196c84ec2f50cf5426e030838aa1331ebc36850978a764256333879521271f143eb5091839a073c30b508f80c20ff41c5508d87fe0f1a845c63509dd422620380aea10f186431a8652a10b196c32e8b5aa10701dc1fe83c0a103143433d507f80ee0d3483f44f387f20e36030834b071913be27980ab09dd41fe1fb83c0a0fb0be433d507b898619641db859d20f3128c333877920ef1f843e85075850e08fa839c1d1047541c6323853520df1f043c9c7d50f2541b633387150f6a1f62835c6470d0241a63df90678fc21f7a832c62508f21922831c0eb02ad4186243864aa0bf189c324505d88461094016505b8bd60a9210bc1d10506085a82cc4bf0cb2106c2514b6388de102c8294b5f96be11c423a8b6296bf2d7c2438b78a0af415c55984871599415e2388475156941565be8b8d08de2da2829c3810751) (ReplayFast.packedGroup 6 0x1d161fd84f88e631cc469283eb0bbe34a2398c3f107da177c6984707880e13e237cc3f707891b2e36583c68d83024436087830f6216f2367c3eb00aa0d1436746db80aa1b3e1ce83868d97007c05746c3848e02f235ec0c704d51aee03a865d050e090c015865f08020f1a2b8c56f072102168ea808487771b0c04843098af20bca088c44b093d021e2c083ba810b0444042808722b23402043c111010a02ac054809d0cbe1974043916d1a120c2468183f1078a3412184c65b0cba15c2043c19d0222467c8af808519f609e40c5805501221af43de86cf033a021465e8111233e062c02a866d0cd233340d08caf0266035408c86cb055a057c0b081631936322c88f82631949021608891d7010e04448cf91590f7202140ce915f03160154336865b0cba336c37c80910d7a332c19b87bd160a2c043a285810d75021e0428cdb00aa0674088808522b2467c3dc8cd122be062c0438ccb0b021be404886bd0f7a1d1418486bb8df202ac04e80550cbe19742da8cd7214e0f1c66a833d069a0e1c1cc8cd2861302140ce8111233e457c0c5805501221afc3d7873106120ab48cf866d0cb619a488f8cc704c6091c51c4087a2be332c0c580870e0e1f3c35d86f90121021e148822e810b0674088919f22be062c05480a300aa19b43348c8922b2178c19b87b9010a09141318267039245cc108820f0ade0ab435980910e3a1af419387bd197e021c3678133236d1ace3a48d2f07e234ca042c111233e02140998139010e1b6c51286b3048e320a36dcc9919591ace1248a24810f06846584085833a04448cf915f0cda19ac10f8085034201e401881850db609245128cbf1962021c0b186b28db706740d08111233e062c65d86db195902160ce818b012e06846468ca9196e321c04286ca991b044405480a319191ae635c8090990704440d081331906456c6544a25864e2892646c1c9042215d40fb4c89a3ae04423dcd1d904e633f2397c72f04fe0a04677472f99f209f468d411182220684655821d195d1be632f865d07e60fd48e946d18faa1ee42fc41118da2044410e8ccc8da33324088c1a302210e2e025810482230e2c08886d0871704440ce838b0266062c02a8cb919de03548db86f9235a1b3c644815f02c21ef464b872f194a3274672830584f20c12088c111033a183c30182e5071602ec8c58cb90df23224646815f02c2325c6528c9d033a32e46778ce504f20914676806b031601543368ce7066e0bac66e8cf919e21c7266ec0ab0152196c32e85790bb5327612c8cdc991b067465c81330176062c36546f9833a32e409980bb03161b6e0b186cb81aa01ac36d814887170c9437c91cf19bd021e32f865b23ba345c0438d13074a346428784ee810f067465f80d5026602ec0c580ab012e01541c5811b0d961f343748087036a13ec2094087812e02740b08163193a021c646438b8156028c32f865b09de143c68c8459071634528eec0ab01460e741d18d150716344a8e7c65b055a0c6c8c5c111043a473a36dc65f0cb61b6c3e786eb231606d266fc3250cb61be4156831b026633bc17f892c810f011404346f98da21be266eccdd043e339a37cc1a319de0c9c67346d1833a087465e818b043a04cc05d805500d646dc36887af0d7e1be410d8cdea3b715342ed4cdf831602ac054865b0cba337c0e182770122081c8b6854d0bb634228ecc27904de34022b8c5710bb5447e05480a3223d475e05580a90cb619742b485daa3ab02ec8bf8ccca3a7335c8538cd4a3a31ebc39851cf9a020ac46575139801e024489c86908e171e0c3854cdf8cba337c67d914380ea450a64cd1cb1931473604886bf0f5e1cc418251cb81b64722093c05d024d472602e81a10249471e0e58266a38b036c37b51c3808e09648e0c1cb03e946fe35d8090a28302448a08148a33f01d48cf51bda3460cba8ddc1c922ad32ce6538cb2824701740cf81228d67015405986b2a373190c17946b380fa019435486b2a36f035408c51b5897e106c252422b80da08aa8d9d19104421c043e351b1a21e03740c451af85220cba870d0e10dfd467e32e919ea35b015405d818f036604648d5d1650dd946a62ba81faa34f01841fc838b86960e2a8d2c70b0f061ada8d1c7c30e7546861608336a33f07441418242a33b1f048c8519ba33603cc07c89dca337256407e88eea333191c89ec6670f821f543e947018f6a1c0266cd13d036d329e66c8ca7027e314a66cc137026a315a659ccb319b204cc63c519780ba036c0935195a16e14128c9c19d221d464631086468ef71f543bd47c38f8a1f0a8c7c6c10121463627c918787f6144a3b2c7d50ec9457609682a6a10b19748ae9084a2d71974580515d85fe2aa2341c62b0d0544c6039865d226145560cd8322a263090411f80270152443a0aec19902b91f7e3f087df21fd1b1636287cf0d4d02f68ac80bd19da0874630512784de09c467241ff880e13d205ec1ff017a0a348949127058232ac6648c5b026623d2893c1ff017a0a3489351298cb6067c1618322996b037489d4ca5812e027489441ff8cda19ac0ff801522761bdc10e8cf318ae314c023804b030a312c6278167025a23720ffcca503fe1bde02e819f226107fe89a8ca52276457c37b828d22fe32d41388059043a33cc62b8c5311ea04d463c865103fe0bcc19285750cb6)) (q (ReplayFast.packedGroup 6 0x4816037806d23fd480e89e864899f301ac03481ad02d91a7e67c869f0ef948061fd8411015d47fe28c8586a3fb10642545155850a45528fdc06f07e61ae28fcc01503e944260d9910900f947de0249150a3eb012c0fd46af8072015c05a91f30f66325435751f382ce01f28f8c5250b1d47361398327239947be26d8188a3db00dc1cc83870e9201928f5ce89202e0e948084e8987320e7c80a4e859d12155474251e980e6139c27180af0036055a8f3c19901c6055266bc4b519ad479603e91090369478e0cb82b102314786024808899a314b466851df894213c28eec3fb09ed476633e84f8a3af14bc30b51d589ba19ea1abc35706aa185a8a0c06d04f245028e9c3f90725473e08591b789ba06128dac419094546b6375914d029146ae0138104a3270e9c03286ad23171d8420651858af60bca8b9c045011142fe2d390bea2db169c8b5c5c30b25458e25f87b6a2bf09ec8bc515b815a104a8a7c1a3063145160229150a27f0be42d78268a113068c844511f8b8a02ba88dc0292135442635886eaa1130a3484450eb88060e4285fc51f0b2942f62d38594a15f0d2c855c403213542a606a8148a147112c857810aa11f151c1b9802b03f542161fc909aa0eb14040da400fa132003a839c5e10cf5418e12f825d0cf541562bd81f69a670d2c84d45498a9207f4698c02b06e534be30c867a9a531ae489f4d25886203fa68dc0ff0d931b240074d19808e454268bd09103f9345634c871e84cb1a2418f426184ca19dc1304d138a8e0dd2688c0c71a130fec2094d05818e104a681c7730bf1340619282ea99fb067c0944cfb818e454266fc7bd19be041429f80e10c2e0b1432782ee998f433c2514c8b8a8e07da5afc0c701111f86022808c8fbb199c3edc73f06591f661a8834f0c2d1f563eb878b0a051f4e3ad87d68f9f036c09242e38266334a16dc2db0c120b8a351c6550d451a761f8869c810f01bc04347cd80de322a3e2c05b23090c7632a831c8f7b012c85147b596be41523d9c18f198d1b6e1f686da8f63012c0fa46818caa1a023d7c65521d51e7e04c911a80cb015403245878cae161a2c2c6570b09160e32b85828957196425544a78cb2129a251c659094505260358148845b01b4116414b80d6052a0a7c06b029d0e1e02d838680fb01a403e438580b60e121c4c05b07110536035814c840f0164103411b80ae046a08ec0570239046602b8118846301b4118467f8caa19fa254c6590951129632c84a4845f01b411747958f8a1e7a3b8c7c50ee11d363e2874c8dff1f1437f478d8f8a1e523abc7d50fa51d4e3ea87568e231f5438846958f7a1a52363c7bd0d8d1ae63e686b88d1b1f3434647418f9a1d4a39fc7410e7d1ca63a087288e331d0438c47038e821c0a373c7410dcd1b5e3a086d68f171e343c547738f1a1dca3b5c78d0ed51d6e3c6875a8ea31e343a847a98f6a1ea23d0c7b50f411d663da87588e9f1ed43a747978f6a1e5a34cc7e10d311e8e3f087a28f3b1f843ce47358e6a1eca3b0c7350ec11e0e3c187b08eef1ebc3bb46ef8f5e1bba348c7cf0d21199e3ee86668faf1f6c33347d38fa6199a3ddc7d90ccd1ede3eb86668bf31eec2fc46998f6e17e2007c699001d1a5634a800e8d231a44007468d8d1a003a182c1950609334e06a8057229d1cc60c68cd28d671cc4359457187f215c267cc65923691a0e32a868299e342148b54cef8cb64422673c0752179339603a90be99bf012c8544cdd80ea42aa1e0c07707810236038808c841f017c10743c380ee0f0a2c8c65d0b21084e02f82128423017c108421580be0852121c075048508ee03a823a847b01d411e423f80ea08fa66dc07520e5090603a82408d17196c34544518c3a11422cac65d0b2912ee32f84ba82570174095408b80e2022a092c05d0249152e30d854a88af187422b44538c3a114a227c61d089d115630e84548b2719742c945978cba165a2c7c65d0b1d194e30c865299af01cc831415780e6055a0aac07302a9056e039815a871f01841c7439180c20e4266ac353211d085e02f821698f7021463d4c79810a31e2639c08518e531b60428c6c98cf02146334c5b810a316a62cc08518b1315e0428c5698a702146294c4f810a313a625c0851895334e03580cf02c20522668c52b00591c563da871483030bd4131417f830219e40bf4ccd8a8e0dca665c4fb0cfa13ba1c9c06107253326328849c8e671e0c39947558e6a1d5236cc7cd0db100ee03480b7049a00ec03e4cc7819a04b408c4c61810a3182637c085076e31ba655c05700b232aa65fc027232532f60e48c978516318e02f8c968d7f021463180850d7e31ba65bc1c903f5317e04b809b09f11afe3368337010a197c32e8c5f0d7e315a658c07520e932be14385da995b02a427c4ca980ea19b4334865d228a08fa652c3fb0bc532760428c5e9937021463746bf864e2c041db8af881231afc0484c55810a31524d4c99705fe26a264cc0af0042049262ec08518b91b263d786c8992f15a410847498e861a9234ec05500de1a7436746f980ee1be22b8c05f0ae11cbe39787491a2132368d581b899170d140434c89809e0dca512c09122c6046a042c65f0cb6021451284f8990f0b4c1914c838cbe19741e3c077078d289633483fb0f73101c2f1474984ea09fc67343c580ee197c32e83ff0789) (ReplayFast.packedGroup 6 0x17c02e8dc71e3604cc7b9530d80be004400e81fb103607a47cc530b80be017498548b3802200740fd805f00ba204445981e92617369409b8f08912b4c2c98688b109122252986c47308ee2262985c819100e11bc408530980ba35c410c8d74903b377410c92e71b691ff640e87fca60f37ac09a8d76a6073a449818d5d00ba4c160968d76a60701746cc8e91a60604cc09c8e90a6073acc0978f02a603006c008810aa4ab49543c252ff8e7e1faa97ec721054d222644c88070362222297dc13302723a52446c8b103622232977c65125dd2076102881ca5f319ec26e8370a5ef135c33d52f585621ff2977c0a7012a15e4209806120624bbc979c81d100e0e0440852f180be36f47e7821f1f21226e10e821b1f45215e42b820511354bbe02e8f271bd204cc7bf52ed80c2379410d8fb2a5d7087480452e9802200740fd52e78af607ea972c0a7012a104a971c0f9249d4b860cc8124a5bf042c08292dd89ba113a96dc019003e0094015905d08a54b662028392a5af15bc9424c878512321a96ac09b01321a242ed52d3869a0f028d2c0cf02ca052a370c63d0d151b7e25a906a800b441c1074003849200140a4800300164692002c6e10dbe1c2c35a822b000a01f28d2c26f23494b461ad8616a54312dc841470d80b61554037858103864a84116870d0e6a16ea950c293254216ea967c36d0096152a966c2f9030a47bc06e906a8eff1ea43bf52cba59623ac07c89d8a59703cc07e89549933017464c52c980be084401180ae8dc71f043c9853282db1b8c0b652c78b4a0f72961c5a1258548ee228845708460dca29cc367247610dc2f985f70a724aac153523b8ed21db43cb872924754b1628c8532a53717a42f5929aa5870d8c29952c18b0644cc33f51738cee19d40c291730305491628f90bf248a163a95fc5170b4214cc1ee875b0f314af628f82350b214a8e2d2807b07cf1eec3ac83e69ef312fc2514f0f85fe0cb2730c049011921d66de8fd907323f6a42acfcd1fba16047f14841a552019a3f7d0c90549019e407884110aa3de404f80710026008c10792bd0406081443c857510ea07e40f28dab1cc202cc78780731e8a01dc7da88790fde215404f809d00ce0ac47d78323032619f42e492a31f754af6420807100ea3f3473382491f9d4aee3b7846081eb133c07a929ca0ef18c428d907699df18ec67752b983ca14ea8dbc07100e646da95bc36125254ad61518616a56749b42824e798b4e39e22fcc5f90ed610ca958c4cd24054abe7598e9f02c63882426c07700ea2132428c2a70e521f2c324484d8b42167442690bf10a109a6038801300ea008c0fd8268a55b14d4955c7970e494aa617a8f5380e201d47a952a7853203cc15352a585320a9a417c2f700e201cc41752a387e61b02950c783231d48fe75681631c31473e1d983b52271435e91f8666901f203c177482f89b60612407c80f05ee473a413c3b70945203e7bc880f2542209c0798804904f209c3fb92a3106a045c86b882ea5474a54050809d092613c294ac07700e6135494a480f901e4a869508854901f4a8c07980fd101d4a8e3fb80f910614a864158021002604147bc880500e201cc94f811710d54a7e7458e1302c63a3286ec63321b94a7620b846d08694a6e21a9299854e4a5e394876ca39f01c4010801300e6473c0bf5295884212ea8b5c013004607d27bcc09d004204aa2b0c5610c2d3d4e2d782669e731eec3cb85329d6b004c01181fa9cf301dc03a916a9ca739e47a94e419c823de475a81651ca539067208f389c93059c0b08e48a43b48743db5293a46610ca948c67906754a3e2e185e29d431e4c3ab85ed0a69390675081671c813de60b081631c45396e0b28e5a9cf339e40b18f78a51b0a0c0e88210a517179c2f9845ea513075c0ec8616a50f01b4137918ea50b0724108528396be0be48a8528182ee096c046527f816e030469e527d8336055293dc405072149e60e5823a8fbf1f7c3df506fa0de191a93bc5190a7149d689e905ea4e70f042cb527185d2194a8d2c249234949be025810aa34b01f48d2822aa153064c854526d8f161f5a692c0411a4949ae03a8285015d1b161d284310d8a0192934c0cd01aa3852362c6c501fd499e2d78088a4cb03a48354a2580ae2892931c04f24c3151c0fd525f809e00b292ec52724b718fc30b525984de0704123822ca4830664071812aa2cf0ff4920411d831e459c08e5257a1921cea92ad0670cfd494e1028fd6a4a3145c29a524f882e119c21a47e98f161fa2926c4d90cf5492e26c844e821f03740aa4109821e0054084524989c20f0a923c421089d49161438cdca487124c917524186a60e4a91fc6e702dd48f632f867aa4770aa42fa8538a47316b433d52378c320de617c85af0cf50dbe1b7801906f148d6024834d06e148ce3b587d6a46312fc282522f89aa1084228522d8b364812915c7650f2614cc2f98432a453108422a522783ba0a92912c4710a09488e14c82ff056d161e3dd87a90b0d48862fb82a6a20b11ac882521f8a3e163a8fec06b00de47f420c877d243b1d9c21a521b8c42192290cc285063d485e2918521005933e62658cf8a42b18142a55213a402178a8fec4c123f948462e880aea347468c196520f81fa05ba38cc71904a5483633385e50c91482e3ac877ea4130bf4903c5c30d15))) (q (q (ReplayFast.packedGroup 6 0x194443f831d00c201746bd846500be37046f282b31b3a063c061865109c61ff431286450f821efc390876f264e018402e915d1af52076030806f00d6380c25b8d8c8ffb014c3f6881f1022208431291910f7e419c3b790e30cfe117c13e82b107de107c8b0431d88ca0acc0e3806100be017418e83a307324c04249850f1fd63cbc7c38133103e204431286450f821efc390876f264e086c154431d838e0acc18e88008fe33dfc1ce8f7c8aaf112c980431d8036004488e806100ba0c741ce8f831e550c762878f2d02663e12159c8b30566071c18e839f0aae1fc218ec2b30e8e1ff446880a70146017418e8d81103a235446688b109ee117442d864500c2017c3e08793119617242b948d5870222c240ec0a7012a37fc1ca933a8fe30e6402f86fb9fd2087474442b391660184159831d1c0d0ace15980a7012a018418e904707464cba159c7470ffa234415981c68aaf017c00e93408aa717ac153431d8e8e1ff418e88d088b71f0439092a485670acc18ec47511610ace05380950826007c008837108960c74030801d1c0e4cfc10d82b2863b018402f8fed262e3faa159cfc3074e3f0213fd28320e5071e0e380611ac6017c767821d1db5071e0e3827f25ca0e641ce92e884ff071c1cc839f073a1d1c02e85531dc63bdc3288ebb01764bec650805f1da23b8c02e8e9500a620443f6881f0702116c22e837f0c8a1efc159831d04fe09f477c8ee70d024cb22a9c0a70146018402f805d0a1a143c7778ed31d2e3af409992f30aa648bc22884f90c0e184430a85730d123ba417292f48aa7017c689881c868f007c00882af86e615d497941c78e8e071c3fe8895093a35a20e3c05f1ab201746a88d5d014e014c6aa818f11ae35a42878d6725ce0fb41ca80c30ca20abc1c0845b08ba071c1a3831d00de01ac6b28d53069312dc969434780be35641388d5a863b063c048918f0dde1bec18e41c79ad235743288c4d00be35640df81c70566355c3c887bf0a8e14dc32288d4863b063c10382ad022e0bc419281b88567071c0e28698855f313402f8d5900ba354402987f111760abc159827d056245e408f9175001a035c06c83890aae154c6af42b3863a35aa157c55504fe45e48ba8389001a0d241a3811f05660abc6afc6450d321efa46bc135119f1164408431d9abe0c7434488be91970d7428a853d0a4a232c467859b0a651d1e053809509f6102c46b907d0826359a003c74722ea42648bc8007023541f627d87fd264641f2999c7250e02088a981d3290cf541f620588d726664c0c00d8011003a4b946388db31c1e49bc224810503f61ec42a2907ca677104c70753398a32166c29a5333814e025446b841326654cd632583af0ea21f22999c40b1bb6017c10c8dc4a653041417b82f291af22cc999839f11ae192c3e0872126520774155532980be4ce246bd333073e0e64994840b0ffa017c00e933b11ae4cd499e9341a6724cfe2a391f4a67b412c2ef904ca677017c00e857523ea4ce699c821b043e3f5299ccf99266f08747d65335873e029c04a805f0aaa104c7f853338ffa4c8c030933180be3fb410e9016a65f104c827532d8d122082995c72105554ca620580a7012a018499484131de54ca6205839925ca4ba6776932926564ba4763532b80be086c768532980be3b442a3821b1d8d4bc61cc902a9a27007c0088d129e7b226c9784e578a8e4ba2722ce451e7a059472b4e4582ce058472253278bee17ac22f4f8382663e0a91cc61b24714c96310867ea647121c23788baa62310fc24a4891814e007c44846c180be371c0298e1125de09fc360485b80be371c02e8d810c7a1a1431d868725de216c6fb5303814e028c32d865f09e9360e3e08d3d8e420a9269dcd3b1aaa34dc0b18d529a7734ec69e81651b0534ee0b381611a754bb600f80110a860dca459c7fd093922462d383c28ffb22cc3fe865110be4c0c976839d072a378c2258f7311214bb6328806100be3f6c2bd92e925d94c0e030801f00224c0c9888de4a607007c008839d072a4c0a990c88d1bc94c7e3b28787263b131c28252b98b464ae2989c2f506754c461ce83a30af60dd48135303a63a378a973c06125ce3bae1ce83a31dd54b9e0308d619ac60e546b04f7380ba4c0a446c39d0746409a42dc2b110b522262d8909e90af16c433d481d9da6086c764480781f210ea3fec81d0ffa22544038011003a3dcc10d92e7262120763fe8895103a22246d0481da1de017c6e38011003a215c98947fd912a22cc02f8011003a22343fe881d1b8d4c4e0fd8f31a62636d23fed0ef0ff92236030805f00220074446839d263e3fb2446c0611c0e2234448c57925e522366d080611c0e22341c088910af22332448c1b10af222423fec06100be0e747988fed0af21ff2798c06100ba0e7479881331f114c7e2bd821b03f63f0a98ec57b06e93c2622c8f08a3db0cfc8f6531b80c2017c6e093199f2a087c7e8531780c2017c1cd83a71b81215e2bb8856a61b4aac15252ef80c238442aa8e0691674bbc4598895261a017c6e38011003a2072986d30d04360874008801d0af607ec7d6530d8af64c32459c57b25de004400e81fb11662254988931584364c4e10c8ddca62301747898db502663da2987c21d027a3b02985cd750262356a459c011003a07ec7b9930b116611cc0f488ca9ee7) (ReplayFast.packedGroup 6 0x2352360c06900de39a2029c00b00a604bc40040a582ce058472540538016014c13f8131119d014e13f88c300a60dfc40840539186002c3f68da100be371c63582ad056237dc029827f1c1e0e542058dff11222062029c18f00be371c05380a300a6377413880c101221bbc05285df09ee19f436040a5814a028c04a84fb037206d4192815f02c20c848f48d9098d71fb40c780cd00a631ac8b080c11bb931ae02f8dc704e2377246bc32f0a121e2c39e48c3801604b46d047b38c0e18541724203801603bc7b982028a23318433d42038a22235c6f4827f07da002c02e8d77019a017c6de80a5014602540298d990fda063c061840b1032230c8b291e30f663784156820301221bbc0dc81b5064a057c0b0832123d23622101c05f040636f2461c05d1aee063c02f8dbd00a6006c3769179036a09f40af81611186378246bc0a7012a104c02e85111aee09fc6cc88d70a1e37aa46ad2ed014e0254008841325061ff433d451184fe0e6402f88d50a223f6246ace571e79233628784128a23087480343898b620dca13fc06107123ddc13f838900c2017c10e8f6e871309fc0058139100109fe0308c6d001601746348d7b019a0e246358e071b3a04b40c7811b22ca1bb446688d51c0a144468980b504fd344e28884fb00c201746bd818f025a31a463681b502ce09fe13f8d4a91ab13ec030805d1af6063c066812d0236459437680950022030c46a4d0180da070c3484c6b80c201746bd8131102122463fe8512901700e40b280fe8ffb007c00884d906e10e26030800b00ba35ec1c4812d1b390e26466880b09b2002c0308de5119a13ec6ce8c6b1c0a030c1c48c6918da19ec97688911bf20f24701438980c201746bd818f019a017c6e080a50146014c1c481b50dda45943d991e3055a1ff46f843898146018400d815f02c20e22405c80b00c2007c008837106c237e2635c00b00c201746bd88cd1b3a04b4077850f00c20044703847508d2207c405850d0af648ea46ac1b502be059c8a88d4a91a3184422a48cd80c2379403088951992381a465c0611b36367c1ca8d9c918749f46c448bf80ba35e41ca8d7e9177427417948b58f8e192a458c57500c64bca43fc729055521b66ae8ee1073a3b8a433c8671bca0e948134867873e0e5c6f1485b8c4a192237dc1ad0a11071e87e8646823b0e7481c40d9874e40c2005c00b01b204741cf839900be071c37d47fd86620c620e3c1c70016036408e839f00be00743fe8fd5267e086c7d647fd838e002c06c811d073e017c00e87fd267e087c7cc47fd843a03623a3c5a303da0aac386d2ab0a7504760058061023a4cc406c411d81b20e940e3800b003a1c3408e806100be08747f2411da67e0472386c06100be00748f58fd1267e0ace10d8fa6823b087498d40d980160acc0e38061023a1c347038e05074203646fc470d8e1a383c1ca80d91bfd1c361cd839701b237f2361c7df2321036606c8512823b002c030805d023a37946bb8deb11ae366208ec2b3038e002c3a3811c871305546c6411d8e1a14342ab8061023a0e24361827f1a960e5c6a4438980be007411e827f1a824cfc6a282191a7d0476386806100be0174029801f0022007403483891b8235cc6ca83970bbe116409a818f016a36fc6dd8dc906e64cfc13a83f50af6369408e824d055a340438e43898e1a018400e83890ffa4cfc6d7881d8432375a3fec011003e0dcc00e933f0bbe15d49848459116a15546ef82191b6d0e2603085df07121ff46fc85551c011ff603083970ffa375a1c4c0610bbe0e246ea83971bad0e2603c806900c20174029827124fe1ff46fc8d791b36380422c8135031e0fd45128007001a0e223fec07924fe018402e801d072e00f46bd8d9d026a063c3fe91e5048a09343d88dae8ffb028c030801b0022057c0b1810d1b1a335c925470d814e14342ab806100be0174029801f1c0e31d46c08dc71b42063c13f8d4f00d202d43868dff0bbe37749778e1104e20fd41dd87350b7615fc1e183d11c191c3602f8dc7003a4cfc798427f812a004413f46c380c231d4634839718c9155e05380a322e1142e09a831d831e06e213bd17b254908f600f80110c3a186c1ba40d9803e0044226837080170acc28781c705660c74005850b01b20e5413b823d0aae378a13bc05f0aae36fa11ec01b002208f488e827686cb1b0c62e427784be006c0088c670cf61944994423d87da01742ab8d791b36063c11e8dcf04ee17744488e011bf61c346ea423d814a00742d785a70479097e00d80110c3a042a06cc2b30a16071c18e801b002231cc6388de90ca24c0c18e81c705664c042258dfd0882142c12f801b002204141b284b702e603647054365814e025400f84bb22e616ac1e1425f863a071c980844b1bfa367c053801f0782382c3fe80a7003e0f04705806f00ba35fc0c7805f1b8a0254029801106c60d941e88d4d02e602246c78ddb04be16c406a8271018236cc46181bf239d1ff604a801122a203661e88d4c80170c740308e0510ce002c18e80611bca1944232887f0c4a19143df876f08be106c43640d7a5161562005c31d00c2379432882b31b3a030c02e8d7b031e017c6e08c6b00a6138c40e87fd117622fc31091910f821efc83390e30cfe09f415883ef023e45e400580d701b245bc3688551040d1ff618e80611bca)) (q (ReplayFast.packedGroup 6 0xf9290ec35b069a2242902c3710a9547fe07e8f42a3fb13444ef51f3835a1f728f4d2ab055147961b4805ca3c711f47a1d29b1e85473e2ce8dbaa37b188c323519f81fa4a6c85b519d87863be61fb8ef8a2e307a49284d01881634028aec3f7078510e639387290ed6199c2f78438a2834c7c4544f79882e4872619cf7918651fae2d0920286a70d4c1fe83c28fb71f6c3f548998016226288ec6570a32166c88cd0950a69360e14c8d82a21303f435d5105835a06a44b850b79e36192284cc07720ba113c228834d020200b2159c077005a04141594e5b9cb626fa83ed07d176a12344b8507d890e122c4a25013835a23ba7fcc2f51a5d1e9e3d3878d25893f9e06e8104914b002c45248a180162282767c2ff1d9d2276005889c9b0f18946c34fd3804e00a412180ad078d39d605480ab1ce93f4601480190215061e937906b030d3e7614c82a89f2f03e41534f85a37a19227c1c59b23fd3de62338c109eef0d6c1e34bb389022eca7b9c76b0f313dbe20082871ce93d2e31d85729ceb090c01583c68fcb39d43f24bab88d612045d54f438c921f0439087651b913d066c1864a9e7b195473145538eae1edc3e090c90aa6191a798c1ad02e13cbe91984389e5b19446cc4f2ba1920aaa78fc71f0549374623f8dd09e374cac3e04f1988323de276dc4171db53c4600c81fa9df310042f14eefa16e192a3efc7df0c913ba61c085589dcf0d9c85a4edb81fa18948824ed38e520a9a22dc45b20bd3b463b6872925493b3e8d1905e9d1307cc2a54e758f864642731c7572339396e0d589369caf03f4725c43b1bf74a5c15548938016224a6efc1d10506090a6ecc47b08fa119c5d64dd188f6119c49f4dcf968a16d45a545878cae166c2c34dc9a44210d22c3c5190b0d370e32a8621240536ee89e864a9b3718949014d8788e2480a46ac1ad11a935ee26d92cc800709cc0014d7989a24a8a666c04f1999353605a91e49a9306548a047ed817e1fb2680c363257d1a7605f869c9017033c4054cdb898e4b8a66bc0591a01332633b9244998b031c9334cc3807247ca255c41b0955330625f84a6810f0fcc04347cd87e21f323e2c27b0f89141e25f8506912b074c44a427f833a09fa65dc19d119d32e62d592bc990f166c93b4c51833e321a469c0e325c1231e17f87ae9153131c9274843818e4a0a35dc4c123f9180e035865d0cbe01bc66190a7198201b465d919f19721aec662860b0c06210a427c65f02b600a432e815901560f1c0cd86be8f5716a490f46df833a1b7a38cc28519b91c5e0ce8cd68e1f0a0c66d41fd8b4e07f2360d18107861084159c34d08a907f633a859900d601bc034806d03fa213c2d688d303da094c389870f0e2e4324867875b094e0f94463835d06d222a42108c5083fb1664034806d0cae07f415986c103ba199c38c87aa8d8301b40378f9d1ff201b4037821f1ba10ace2d782b3013208fa159c5af056607f42d68cc903ee01a40378e630d82086473a4d39880e339e14380ae99930acc044804700de212e4258cc91b6208747d44cc98432086c6ec484b9f2e3f4c10f8dc283fb16b42d7806b00da0ffc1e191810056006425b81fd04823d0c7a5821f1b0d210e2aa857310ed1eae2cc806f00d216bc2d6884b240a1eac3ad83e506c6210a427c5af109d31ae0f6825298a3115407782aa931b0724107498381f24a72465c4930ca522fe18786e0917707942d192509167088c92887930df922c6013801503f5225615e821290430724109481f818e022a40dc40703461a2427a481180960432052c0a51cb63d023fec4d908a11fe631786250c56311a3f9ce911aee3a4409a8d988dbf03ac36f47ed874e140420646f780c6260a087c19d021d1176294802c86f3188463543478ace4b62159c1d119cd0abe98c821d056509fe1ff84b709e908f607186f6812b078c0f4898c810b136c1bc406188da11cc23c8be880bb168429940538c46145c371864680170174030805f00a609fc0058085073e3c6c10e8f20810b01746298d8107360e5c6bf8d7925da1fb469c8d75112a01746c08c5118a642046b78e570276059c6b887f3049a0be43fc4061810a014c13f806100a60174042827f25ca0252101c2191ae1018602e805f073a4b940308f191cae086c78840858a1e014c042805d04fe025603080951cae35c204ac05d00a602146ba805f043235ca042c05304fe01741ce8f1f00a6017413f839d00be087478c406180ba22fc1cc839d1e59014e13f806107320e74042805300be3f9c10e901280a7014c459850f00a5018604280530016080c030812d1992143c465406180a622cc029820300c2194440f4061810a014c232827f001603bc030805f0c862044979849b08ba136422a86450c0e18443df857320ce16cc33f85c91041021602984650406002c1ae82af0ca20254096881f266a014c1018651093a0254005805304061944096881f08ca09fc408845d0c8a1f043c987fd010a194411e835d1162206c95c92ed11761fe204ac053001609fc1578095068d344e2608419086502560538095025e23346cf4c6ba23219fa157c27f0016007c0088c6b025a0aba635c27f003e00441b9839d00be36542a38d930432365a46ad26d0a11233e25b815691870b1415d8616912307d42a548198c3a186424a480182ce02d488447ed847a) (q (ReplayFast.packedGroup 6 0x2cfc5a493a916294fe62618af8a7ef136c69753f581be038430b514181f2450242fc2a105b9002e005885ea7d72c5c9f58b26a7d316ac17c82630aea07c49f485ab05f2186c32e85c7042215ec33d84dd27e14fce7a08c3ca7e3125403082f3270d4fbe3208616a7d7102c9f54c39840a30e29f6c081030935ee05780811af54e0e1799382a68b191c8c89344982f188c60b52b188d64ac29f5c36108f6412a9f4c61b27cf16ac17c865d27c7136c33d47e58fca4c925d9cbb317c14f8634b86e8a663020413352ff8b56197426d909c949b29a4526847711fd2eae266933096eb2eac5ba492f925e11ac497848512612db60f692fe925f2db423c892e88db4f8c9f0848308da2eb25d5cb7d08da24ea5d2c481091a253a52dca5b1496123447e4a5b88ea11e447c4a49949212042358a4a9493296c23a8a4897332eac5cf847517a12dbe5b7848108d62e925b7cbcb08ea2e625b0cb6f09022d829f2c367243d4f8e5e9895b08ee2e829f0c94b08d2259a9efca6514e611b448253dd89861eda9edc36325714d460f69350a7b3103c27c4c158c523052924d24909753f2e17982da9f8b3e847e285811f953eee7cd8fbb0b023ed22c1c5190b054f5e2619202a7ab130c5ee53d3898613345ef532388324c8a9e8c4dd08a14f3e2388acaa61b4c3429a445d8a4e11729aec35d26b91f7e31087de8f4f1e9c29a52bba5761efa905c0631b551a7e238869e916b1c4439c47a78f2e22d22c2c7a70b09357e3138d5e8efb1dbc3df44a58efa1292663d20b07b9308e663879097d7308c5f553cda77a13c2365c0770d953e5e14c8f96a797131c25f8be0a7931d443cc53558522094292ad2550a091f6e3ed86828b0b14642c2425383da4d54129527783d249da3f7c5f70fdd4f1e32c865718494f1614390daa7870aac9e0c7210da54efe102855aa77b101c86d477d8efa11829ddc3ff09e11dfe3bf8582a7731e643a883aea76f240408b8a6ca76b18d49384a8d8b3a2a329d5c35707252e9e0c18185008a042a4b0d3ab172e11cc49e494392c22e9c23689428d3f189434f53b38156104a9d8c739235d4ebe3be9058a54706c49518666a75b06c4959496188d2120c4b053ab88de12244a750e588f6439485a53a986c2102c23d93a7a1ca344a9d2c1e305223eaa861c41b2185444e027911306e14e8e013802b085549fe07c927ea743026c27b539f8eae1f8c33f539d8caa195c624539b87fe0f0a384c361216908ae0e086950e1208aa9cccc2d1b754b9e24292e6a72f06c41974bd7899a2f5a9cac419076e11ec1b0840b08660f743ac8768a727189c8cc53918b4a167451046a189020d843508d12a71f16942ce8a62a71b005c015837097af13242618bd6a71717a4949525b8c36147492d537189922e6a616c65718594836906872926e20a92542c59d0b4a2a129c4cbeb090e2e8a94dc2990c4e0ad26ecc2910655018694d8dd926f6256c0308bd2a5374e2c94d9388a7172f345f4847517354e265db846918154e1e7f08deb043a40329c2c6210c4e188c5775383824a0b6a448c02b00321484448538187fe46029bfc49d089d4df6482847314e54dee2458471090e24fa9bcd37908f212345d35379928611d44b05377899207f29bac3b712c94dce32c865718552b6e32c865715b548363e5920ca6e317c42f59202a6df02b4278536d81fe44dc0da52c7869a0f0a3e9c7d3258d4dae2ce85a5152d4da620592c6a6cf11c42438baea6cb16742d28a94a6c70a5c15253618b5a34ba9afc1e305494d7620a844ea6b746443df906725dd4d660ee917ca6af42440fa53559e561c4a616c6550cb230b29a9c1e324894bb632c92eca283119c8a0477d8ee21df29a8d19120e341c43e085f51a794c362f5930ca69f03bc2328f1b9e36192a0b5c1ab02d54d369559250a69707b453d534985fe1a0a610d349184213144fd5349897e132c4f9534780c60512603c6210c4a301a9a2c6230c4a305a9a1c4d50842113c917834d268301341b9526d8b5a49b2544c1e3151129ae28d92d0949f293c23a8a6aa5c7166c97152ffa55a0aaa3d7c4d1099227ea27ec2ff268213f419692ff0f5d4d0617f905f0f7e419c3d7533f899213444fa533d899213444fe533b899230d299ac4d50842013c0258454a43b16b490e533189862f82997c5ad25d14cb62d785e2a1ef43dc323532989863cf2837c59b20de4b12991c41b17a54c7e2648f3ca267488489992eea6371e5c45d53198b461d5a98bc41718094c260f69096a607083c2b9530181f210d282dc72920b54bd623d836708651cee3c6873aa5e7188c90152ef8b6a18a433f52ed88324a4a6afc2991abd48ae1b4922aa5d33be48c04c238982131c61152e781f23d0a972c5a10ead288e5118a75022e241a971c59f14814b869869250a5334a6421d52d1870211d432487c70f421562966c2990c621a62774c51b0b6a3ba295fd2ab05554af631f82e0a5471cfc8d7529b88d612045d3528381f2238a6c1cd8320bd49fe94c8982a4fb11949015277853249dc39282a4a4ef14643cb8534a4db48748ce5267881216cc2f1524f808e0232922c299054948ee1ac92d0a46707b432a887f90fe199a3d4c7bb0f524882731c6570b3a398a90ec02b00324872910c51b0b6a160a90fc5190cae3ce2546c5a10b4a2a321f2c7d70eb6) (ReplayFast.packedGroup 6 0x32c66b871aa0f70bdc65f81829123320c35f422d8aea029c17b85ad0c361834308867b09ae05ec04085ad0aea18440bd8337103608b237ac359078108b6684932c82f7470c02381f501122d7c01585e311221654a1040a78dea08b426e80a70b5a186c0bd845520f618442a5417b82f6506a83dc0470c3608b426e80a708aa1834210906318be02227fec4dd26fd3d064958b49162a06c412c46f58c36029c11685ad0dea127426e844f18f7183433d4bb388424dfa5d5d10d0cf63be464146f5845a1374053817b0bd3127422b422d8dea16b4053822d09b631ec232851316be011c2a5851f0aea3d047fe936b16ba2eac6168bb30eae1f0432385e90c4641ec6224ffd8b5a029c11686f509b631ec232851316be011c2a5851f08da029c11686f518f611947a084db0aea144c2078b5f008a46443df906716de2e6452484f925de167c0d082f31e7a1fcc26089569e83136c2d6861b0cbe13849f181770a262d7c00c80470786152c30884ba98f71bd411680a70aea16b430d8c7b0a96182c290851f27c605dc7a08ffd22b13fd67fa87d0a44704e448d515996ba4dac5d593989ffb3d04616915926ca3ff260ac7f918294566a1385a51b8613342618b1a9ffb4f4c5928ffd1f37501c9494f418c22136c9244c7b8dea08b40238b5f09b6126c28947c58512084237ac22d0f8a1bd244ec28d0bb51f1602393a101111bd6053889d0dea1f142d6861b0a96184426b865f273650b425d489d8dea08b405385ad0a3e152c3f880470112025c1de84f6912712549f5462d8c5a488a37ac575112622740308dcf0de92fae68885e2913b224c1168899a7122fac616936b1b762d72449c7c5045a029c2d6851f0a96011c3f888918112026c1e047f18a3e16b43d58595039650ba3e2c22d014e16b444846f597ae4ea212cc7f11b3108b605385750b5a186c12282f91f36224c26d93e30cba182c32f854b211a09648868c9b0d7e31742f18c9d18f60c6c8ac826f23a616041568c5b18da070c3e286f50459224e0308f410a3e148c7cd808300e213bc940802d114a227444988a1113216742638dc2a503135c9404f4180c216b4053854b04b24fa40f88f9b01060be42ba80710c363d0432f84d720e612549f58dcf114200b4940c42902a648f69cd84ba9e8307745eb8f4127513ff699193169e832f5c7fe8f4097bf4c8c98b8bde9f370be42d6861b2836018430d85ad014e15d4290854b03ba09649f4920b05f248f45eb8f9b27522f5c7fe4f9b97ae01e47cd520b89ae13ba7fecdcf0bd630b4a0892029f373e6c7a082a50e3e3fd6833939527e13e6e9f9940b1e824be27bac5ad0c3644343d540a78aea029a6e6c63f283e185a6a4d3fb16052c1632487c10e222c1414885a504a92ee65d18bc717862ee426386570b3e4bcc5e440a78a8e029c12294250b5a057c30d943909b6178c2d9928122ce0d3477c91e1258e320c05894330b164f8c289817702f611941798d4906f237345b4893b1e8b078c9054dcd92560a447ba4d4985e63ff46e68f9b048e3edc6d58fb31e8a3b0c02a83ed019e35227cdcf75125937367cd8ff5043e37327fecffd1f5e091c80252198b5a0904a1787aa913748646d5889b1f2150e6053824523c24e8604b93a0a6f74dec9bc422183c608829e5c487160d2fae9e58beaa86f0b84a1ac0e70c2d50ce04c8097063d50c6a1085e29513091432587c90f16437c544542f8b2a171c11d40a7814e16b49409167284a178c2d982f327fe241e52c8a93120e435453a542d82ee19eaa15c7c70e9e50a65138a33145e2d8c5155427a8460de2a0fc29f283d4436886867aa503029ca1285ad2502178aa12c04916bd508e51985b514694a06053928100920224a10c0990136176a940c53d014e16b430d865d0f5616542ef85c50b8e4a029ffc7e5146d4a0611d802b009247841b8809709ba19ec94084dd09ee144c27c843f0975486690c93fe814f151c05353e9a7d21642a0fc2a1005950761458210a21b443435f53f18cfe18a45aa52f998922f249ce92f8814f0be42d6861b014e4fc491a834d09ba48f4846541ba7c60bcc63053f1a7e2137417c85ad0c360bcc288541989ba108425d8173245d505e0d885098992102c28453f1814e012417c85ad0c360dc4015826327e2090c9f182850d7d4fc617c8263251a4fc2a0acfe11f72504e10d8deaa81b067c18f4dcfa3220de43e4878b1b9e1324a068502a82316745ad540f8826178a6e7cdcf168d503632a86212406102c2ce8b12a72b2d642da8b54a5f3167420583e6995f192c3e4878b0992140c2058b1696eb16749ca40a780922dd417c85ad0c36197428f87ab0b2232e49f19235046e137465780a7093a426290cc21f043236f2657d23501020be4024807125a6002c26e80af21320544225818296eb0be42d68b7504c616b430d8287195e090c05584010056486435f92f896eb0be42d6861b0cba4bdca00492f925e2dd2a04c41b21e9500e26e905d005a0404228540185f2186c2d5865d281219ea9c4d40328024e22a05cf4117f54fae9f58b4aa813136c2775407964a0d8458a4bfb97920d845fd54058c2a0b7254fc2ff153d500e5e48bfb08f630f2a00c48108fa2ee27baced91eea04e46e949619ba225829ffcfcf1136374a9fec2a30fb1042e026810aa7f70bfc55553a9964a))))) (q (q (q (ReplayFast.packedGroup 6 0x61c3328291235e37640f191b31cbe09447608da903220c040e18231816a08c409c93e1036945be0c384cd15e944ee90d87c10eca28a42668433082e28aa5adc65716b532be0f1920c802300445ae8caf16953e8632c8b40802315d40084e658992130c59b4be98b8216425dcc01d00be07d444d4b47946e4d945818b491256132495141518caa2d6459f83b702a100460088655168e4d9458a8b491767102c26487d4968f00440be8fa1168e4d6c5a240118a3e004444c85ad17d22ecc00f8b031cca1eac3f885df16922ee451b4ffb96062d245dc93fe9ccb0d741d88a370fa72d2432a8b150816169426487d297732c5420593a497672ee42d6851f0a96004444c8bb2977322640088bb91cca147c2d68ffb224f13d42c84ffb844e078c90d87c10e2216949aa4fa18b4a4c7a732c35d003e22640088bb924361f0473283b109ea1eaa738c5a50f6d39963a98afb15e613249b44bb98a3e16b45dc8be98a962ece5d991c297730d74a15921a8f4716b4886415196b2167c3e887a324422d52008c01116ba00440a88575273a4d947fa84cd09922fa23cfc5ad0f3d1c1628f8e651185054628f801f014e16b43829113203605442ef849505e645ba382c5750a3e007c2d688c31772005c80d87049ccb16b42a5804d17712fae03b9126977316b45f5920497572a247fd8e7704963eb2544ca89048e09347384a899cca09247d0422d993a1afc1168c58802315d40088bab26d628e45448bb8975713d42d685e31127373c8ee4011802200ac00c921d03ea230a008c5751132007c2d6861b00221eac5d58cc91185004628f85ad246a004489d911302a2177c449513b803e15d428f85ad240a005c382d13b283a0bcc44d4011a46a147c05385ad0022054427ac5b306f1054689d81cb0b21004638280770a3e16b42a59205002e0044026913b0bbe171c0bf815109e949260258188a46b16b477c4a89951248342668b26a36319ec8d88184a41748741e151dba382164244cc4dd09b6018426d91db09ba135c25e85751131476e26e84d7196b470c65a513b8bc6164420980990475373e04b93b2913322646e79365164a501c9768b3e996b406c38288c289eb032405741878b4a370a00fc0a70b5a186c17b801f09b64f8c0c28189196a0cda00fc2f7014e16b430d801f09ba19ec32e865f030e452413386bf1cea3be427a41878b5a13740c35129a43a0f1a05ed135017a092462e41878c360bdc33d860b2252476c2a5401f85ee029c2d6861b2276007c33d865d0cbe476c8a482670d7e39d47e98186a3f3072c12051db85ee06140c48cbf0f61470e3f88705203716b42e28ef90f55007e26b866b22760bdc05385ad0c36406c0f8931304ce0cdc14282430a3e0bbc16282bb061a185c8e185c50bbe0324935801b003e10aa8e1d32d0f560fdc37a516f9d0640e41ec902ca2b30264056940ea2a7066c835501ba2763fbc937913b1fde135c053817f033a41aa7f7c02723f1301660283b7183138367f78e0d043a406a89dc2f7014e16b430d920b0cf6182c2a591298aae06140c48073197e037465a804d0d7e449e1a6802ca21b0d3477c83c0a0f741ec5868481163941ee23e93ca9e0b2cf42da8b3a99af42342908beb869a152a461c7ab0b5a147ca17879f802e00ac902436586ca3af46b481331d2d1c1690e83c086cb081c6c081391e09081e096812f1b4105ee7f48dff043a4052088c2ef2625029e05382f70b5a186c08884dd0cf61974305865f02f6152c024932f0d7e081c1b28c590cba137417b8c9d045a098c3978285197e44a40c1870508961a3c359c5df0a25081e053861b0b5a0bdc08884dd0cf6197c32e817b265e029c30d85ad05ee137433d86bf0c16152c024820706cb4c4c3cf8088840f029c30d85ad05ee137433d8c9b00de1afc305854b06d631642ba865d064a32748bf822d048a0204131872f19ae4a3465f912918b61c14655838f04e21acc38e417b814e186c2d682f70222137433d88c302f6081c3cf8bea840f029c30d85ad05ee137433d8c5709f6470c62e806d0cba1834192815f2376327462d912722fe01640e1836502e647141778705055a0c2c34781b70dda1ba48b786b9040e0fa48ed4beb808e4c4c04448c3814e186c2d682f70222137433d865f18c205ec64e8c57118631540c6881b0d1d230e30684dd02e60d962a3845482f7186c2d682f709ba19ec32f865d265e1afa088c0a705ee05ec08884d709b616b41b2472f84c60cdc38dc28504850d9619b881b17d505f6a1187e4822316b42ba82f7064a01c40af861b0cf6182c2ab8c590a9648d435f8c9d18ae45fc0be818318aa063408884fb036e1bc434d822d048a0204131829521124a34397422d8cba44bc1b24111822208b20bed2350d7e42c489d417b814e0bdc19285ad0c36011c8e1817b09b64f8c2a38c570cba318462e85750e3601b40b98c55031a0bbc937802701b607d4629824500ae327419b826f22fe1a3c185915282f7151c05382f70b5a186c0bd817d0cf6127c116c06118f105ee2ba80a705ee186c116871b0cd6135c0bd9313066e14fc46182ee99af02b41468413265905ee02385ad03ea148c0bd471ba386011c17b83250b5a186c33d865d0cbe319c6308c5d189e010483d81f5048a4cbc64e86bf193609bc8dd834118b6060c8bf913b052a) (ReplayFast.packedGroup 6 0x107e066841f08c13dd62c583c29edf140c204932c9e8313243ab4f0581fa4a92748d2bb10b506ce05d81b3107320e4032455789ba4302051c5570146006c33d82f702a9361e6de85551bc9330e2e187aa91a323442a54be98b4e2fa22c1c59b0b0532d632d9238995f162c7b74c4b8b364b1260bc0b51985305632a8fa096b719545ad4bfb89aa491a5dcc65720ed2d9602b916096c306448e6400780ae001a5a3c21b261d2c161d1803700c91fa628187e921c5041e02690b1020d176631d85d90d151c26266870894870cec33b85e2947b01341b84a3ba346191a51cc0f310a1241e2e7921091870c4c18880ae914306b4265850491333b946f5812f1e51225e040826a8ff3164438785728fa701cc0388184816f131c8724003816e000a3d1cb650b6a2d9a3cfc479091a225a382d14d0d4d14463108c1487a70bdc8f74231899a4dc20e1c4c91b0d029e210842520d5007e84686be8023007c179801105f216b430d80a70a2105f60c4818501ba49ba053c01105f2029c2d684db02fa07c40e1823082fb0be40be432b9fae086c6f04303a3021afa180c5230f3d08c61338243013202b4143940e8387135ca00417d8b5a09aa0a8c7f9182d00462ba861b0b5a029c00f8899002211940e18303283605f4450823124da2d7451b830102a10c0e0be846d00210c06210922f02ea12ea0bec01102fa094658b848d125908c62d6851f04a24a549179247009a0dac28984e50461079e2e385e282fb070c00884651132007c2d6861b03ce506c0be9295084248bc923804d02ea0dac17984bb0a2613949cd851f177208c6a0192010472171c2c8417d814e22640e181e704a205f43f285a51e7a130c78241e78022029c0f38301149208c41e98b98846316b428f854b0fe21f942d985912382012c118430183ce00441818a490b4a3cf419584cd27a9079e00880a72226079c1808b9914920f4e2cf832b9e7a1f942da84cd16410c0638288c3046312dc0bf41e7a226004400f8cb503ce0cac52441e796c20c042d29328838700440e18b5d26ce2d2a0e1c01108ca22640e181e7248e01820f3c655003e079c1188b4683cf070c00f801108ca22640f38421245e0bcc1e981750976459c1de937b160613dc6e78f4087a7004400f835d11323dd411883b10fa64df454341e780c200420e1c01103ce070c181c5ad0a3e470c2a541e7803e00440f3830304634dec00841e7a3861e8c3d585b30bbe4dec7fd41c3a6f60c0a008c575002100767488d99260a3572008c01116ba28e40f3801f002200749b58b5b16ba0f4c93682311132070c1ae8906914b018c1d543d396ae2d0431193d68607054451b41c3884212ec0ba845480230074053801126ca43ac32a8ff516b22d5458a892b166644cc031838107a6352a0a8cb3f09860542008c01f002200749368231038610b42d684fb1132057ca138303084212ec0ba8379245e16cc27ac50f0bc50c0e27a921b0f961cfc3e387010f821c8438886210b4a0a446ec91af0606078c85b82a504aa089414e80b5007204e49b647efa26e03fa27ac5a527f2370a180ca4326b629120e1c1c30fdd02f664e80bd189508c630d85ad0022007ca0d41c3803a004400f86210c921f043d2871109f6057c0e1916f030e169414881e304aa08c426683d324422c820e1c6210caa28d45148a2b0b3a4ac200ec1c3003e007445280111132029c12882f309ea0d741808a9917921bdc0f185471b5513d694a85ad0a3e152c3f8933523820ef427a85908603070c00f801d0b5a147c483854b0fe24874180490786d60c061c789070b4a192c3e3874f16ae2c5c31181e3160a48341808b34920f0bcc48341c3803a007c0e18bfb03ce28e20e1d01b0a3e16b451d91130fe2459c0e18b9515322f24623829111ee404251dc54b071a070c5ca8a991792311c14881e31f4e23de1c08c1a8387070c0f3cb270b4a133465741c394ce2a4c52c84cd22021f043b290b514e900760e180110b5a147c44c80a704a24a540f3835d0a961fc499a91c103ea0ef42c8801d09eb171c2ef83db8192139405741e78386007c2d681e707b628dc3f8916716062d5458a829116660e042a3901087b7147c2a5836b146e0e3c5aa8b1503c623dc599430187b6414a0f3c1c3014e226400882510b5a147c0f3854b09ea4cd48ed41e78b5a070c28f836d03ce470489341e783860dac00f80110b5a029c0af81e706020cae0f182f306551a0627a85e286570a447d14301871e2bfc57981e311ee2bda0f3c38f0602188432487cb0e7e1f1c3a784fb1466289c51d81e706560c0c51583810756087c03186811a9a0cba340c2f31cf90cae31086490f961cfc3e3874f0d020cac2d9821f0bc610241d74a3b945623de1c082f31f650c0651d8a43071e28f417990d511ed09462d6851f2386152c3d1901b0f56177c289844b09f206740bf41c38a3e16b40e1854b0022077427d801f02be0c04a03857f04a228a41b08a2686030c043f7c7ef146d0c062bf84fb02be44ec128d16f030e08c633291910f961cfc3e387010f821c843888621216e0a9414d8291235e376412a822504a20644180823083870d74008801f014e444c38281c323661fbe32a8b250b4a13340f187b70fde3e6a8d9ca6514ae0bcc482806301f235720e1c57f09f6057c90d87c10f961c4439f913b22de)) (q (ReplayFast.packedGroup 6 0x144c2498229215e358c1c0807907a613ec25288ed1ace0f346b2834d2736169c2e085e2894b0c9405a818f036e1bac8a68d67215e044c1e68d6507fe4b4c25084b702963282114c513215e119403c83d3016a0c9427d88e31392274c1148d671ac60fb42528d51031e06dc8c586f2894b02d446991c91aa6032c0c681b70dd645340a584a1079a35941dac3ff25a508a6312882d016a01a427d8133076a06dc37482290c4a1f7c1bc921b05021efc35c876f07ea118a1dac62503221f7c114c9d509c6272c20d8e908233024403c83d3023208a40188325076a143c1c4837b1d2e3a2c09f818d03650ed60c78133036508a628783891ad2354409a88e2823301e41e984a5234e02d403c83d3012201a419284fb023206340db86ed0dd61ba435886811ac600c403e824500aa063426c850f07f60e24228922f1dea3a4c37a813f01aa3bc447483b507661a5435c81bd045209b411d8ed68d030c9405a809109f604640c681b70dd6453403c83d30712143c340839f21523a5a340cd691aa204d422c88e68713136428781a108a210940924119a34e354c752839f0a1e3aaa048c15f02c6059c08c83890122469c3408c9106f63aac1cf8ea49923143c08c4681823202440af816302ce354c252c50f06f713641bd435186a20dca048c38902be058c048844b021e129419890af0d023622511d28919c91a060b18a23073e3d52252c4d902be187408c8163094a41ca2a0c6811b2204cc77f437b8e2e1142048c3890232059c0b1815f09b2143c0488451234e1c5c7528d53073e3aaa048c15f021e13ec192815f02c60e2408c850f1922024408c81630a8e0dac8428540812301341bd8547020a032c06d8090992301341bfc37300520412048c50b012204cc09a8d90812302d4034850b00ae063c0dc86ed0dde459408d854108b20dfc7ad8f5104e602422a0cd8d1e8e087c7a7450b9ada3bfc1cf8efc894b213c62a4389992219dc08c84d9094a112c222804d064a13ec2a083371926068c334861d1ad61a1c18792b90712142a6b5c3fb09f216b464fd3430975324e252804d02be3f9a2a0c15f1fce1502248c45909213246252844b009a057c19284fb021e32442a0c16302be041406d86810a81324626c8163094a057c30e810f18aa42742854a2382be4a8a47cc34507e20e1a41cc03100c91a0609f81351ad9150605a8d911dfe00c40c78133107206e2252c119094a143c3fe450b80f623e2252c0b502ce058c0af8079064a13ec21f84250e2e354c7558031027e019435586ef0a1606e494f818b024906961fb92c68233136430e85130926112c08c8541034a16bc03d8a56834b187426c85130926112c08c8541215e059c0b1815f194206740d285b11921069626c8513215e112c30e849302321504252816302ce328446980b500d20c940d2831d1ac6359c02d83ed0bba35ac6ad807b04ea1c722a0c167189e42bc0b1815f213a2c54650819d11a6056425b84a5063a1502252c07b12090c7609992fb02d30e74749411982ce1364289844b189e124c85783250c3a1a040b4867b213a0c740b3815f09f60674469815902aa138c25b80cb094a04642a0cd67079a359208cc167016a150474a8119055a288a2a0c39d079a3bc2252c07b14b10c760b38163016a01e403483251d4a3aa474f805b07da0cc474e8e4104e6064404891d11fea0c1a0b4c68109b2144c225843f08ca42bc0b3816902c6057c03c861d063a129464984e309ce4ca498b81a5189e42bc7528ea91aa64c348e4930f004e00a40729323061e18f416386171eee390474d85410a5e3a9c13e854d0d39324e2cc835d1926179c2f58625054e1c943cb85430a66304a649c59909b249f42894c9182aa313600a9304894b3134649813311a6324218ec59902ce05a464f831d1b3625a218ec16702d2058c0af80b5064a13ec27193291aa63284018893f00ca250431286ab08361294377831ca65313a42718158a64700a400a85a906e532867528ea9073a354a64fc6591942327c626839d129a138c4a0468189b2144c23281690caa1884340931f8b32480a340c4d90a2611943405317803a234c74f4119a5f6046474a530f834204a2986ce8b0266354a511c07b144532360668c8ca60b00a41b952b9805600a49fe4c8d831e04b40b380390fdf1fbc0dc4119831e323408c51e9a3d24ae297ecfdb0562408a97cc2f90b564fda4e0c9f711da06c44e05075818641d20e8c1d10506083a979d161042a039c054812aa5db0d349cd52c587de140a889c5a922250ad602b8059057106062d78180801f0ae415a8057001d4aee1458214a56303e497e52a382ce058c772810f1eb141c683885e7261941c68388646a52703f42678f42a48f122c85b467f8c4616d433f52358c2212ec1ad939a856b0ad415c81970235414e32f9052a4430ffc1e0521194924f7a8f7cef90b8a163a8f1c5c50b21476e1868338a39b1e843f351b385ea0cda8d1c4d11b7545be0278bea82e705cc0ab5161a20e084a1c6c56f07191c1601980cf02c202ec0a5870500c944ee1f88345070944de067818d0295076611f823b03b2163a899c0e319751b1601986c4a24f143c68451138a3e1642880c5c30b214396102855ea1ab1d943a55077861e0bba829c4d71a5d406e0998f129ff716bc84f4ff5855a0bba7cdc4c723c5) (q (ReplayFast.packedGroup 6 0xa249438e23032e384c10982c71c410f961ce86db0d9e0f940c58e2886b30ffc1ac433d8582388213fc21d1a6d062e1f6818b0f5a45d41c3833d067e1594712418b831609d406283ed0b7616f42bf867d0e160e1c8ba875f081a13ec9cd827f005238540ca81931c46384c169812a8e170cf49cd4565876a12dc70a8ccd032a064c70c8e231c26159410c8e1a8acb0b4c2b243e5867e3894004833d04ea03141f6805b0776463c3b087350e1610341f285bb0a9a155470d8ccd1c3249649468e1c87cb13241a2833f18fe16741f24565831604a22b0c5650ac137666ec925726bd3296057890719493cde79b8dff073a412a79bc3950732383a77ac6571de93cce246848712a53ca62d289009e4312142458be2812302449574f0395fa0bfc5524eff95fe0bfc5534efd9f02366409b8f029a9335245ae4e8da0be2bb271ac5170ab938c609b813d027e3a324c3c0bb2311091e4c3824b048e38d24c3ce3104923c3247dc8fb01e603e44c348fb91f603f446e4ef58cb22cf2778c3c91c5132de30d8cb6819b03345b24ed7809a043205fc0bf2325289630d861d06dd235e26588d6801b2894003800d07093b4e47680f913b512c60ce84b102b13abe07481549d5b0bfc54e4eab8836117a753c655162d3a9625783b4863b195c43e40a5814a0c72418c4d1099a20c274fc4db1b3521c632c88709183130c26488c09d3b01c403a913e914f133426188a68eff0edc2ce877f09453a6e12582491d813a6626591f29d2f48fc74c4e4d9c9a3ccc0b28eac9c9f05947274e458e4249120dbce45036d350e6a18e971a7e091c6a24e978492092c6d44e9589962352749c09f013a019c18c4e8b89a612ea744c07700ea42f272ac1630369372e012801306e5350e6a18da7049a372a728d3330551390e33b928e9c8300ac01482a29c7716bc6974e0b89ba0bdc65a4e038cae167426887569beb166c93b4df3989641bc3cd85eb1da536e63328be89b37196c33d4b379b362cdc26589b09b37131425f89b29b23132426889b29b1f01d403b90be9b1b16c41b68e889b17132c3ab4d859a7a17d429b41c58b4241c20dfc1bf038a0a926bfc62722f64912540c1e903c62a026bec5f505491d263a4913a9927168c6494d6d8a2e3ce2582c0bf160935ae2cd921e9acb03e44ef4d638b5614942c846318c624efa6a9c0dd197534c630e82f923a933660f2933886b30d6425983c699430b74170819f286e0492649c1ed20e1308e30b8573220e308a648cdb3073e3f02646c0171a61308e14482cd041d2fa60f490709397101c1ff91f085370a6c153483d8cda19a4131822c906b18842d193509067187432f84d50cf520b631290ba904f03340c7936c901719d433c82668fdf07a451847df8982106428c836900ba0edc6114763809a113a379d0b3082e1d8a34ac41b104d03fe2928be881231a5404880fe8de301145af46b789ba115235ac5c123e11a6e339867103051a560b380fe8d03059c0b08e3a8a93181ca024541850e090a252c3f907210ece1d9816502c239521d9ce4302ce3cea0dbc1b71c4d0e260b48e1a863b38b475581631d790a5675181631d6d06de75c81631d4905a674d81631d5d03fe72881611c7d02460b28f36811f07a40f18a1e80770c9426c84fb0c3a02d404880ff089605a418e8cb307660bdc33d84a506f60e2401d824d0d6a1adc377869b036e023c14a450b85ee0cda252c04d0b5e15221edd307027e04cc79443b381fe112c0b4831d012213ec1d94389871204fc0998f2087130e246ba43b3809a02d41928105021e032c340854086f70dec09f901a871304d46ee437b9b6a04d46b84349842a08441649106863b024418e88e080fb00c403e431d89b203fc22580790292187428982f7033a17848d8411b81aa046a13ed3f5020908a684891f482d3472c07f414985ee061208cd289047503fe26c811901fe04ec0a4851307120d920a4c11901fe04ec05a809100f20f4c01c842d09f60c946468169045201a428790af0292234c98791c9004e0c740c681b70dd61bc4374914d0d621ccc89b807d094209142d283b504fa37a41e68de684fb130c156806905860b1c1a48e0b1bea0ecc13e434980d20f347018df307da09f6182827d0d720c1c6e1883c84fb09b413e823b1b710c766c68d891b1e016c1f682c3058e362c6c2819104fa33620a4c32509f635fc0a4818d1ada06ec1e68d7c83770ffc1a44149816a06dc375914d079a35f41ff92d3094212dc8d28d6c81ff02d4048807907a6046401c842d09f60c9464681690452239c0dd88f10dda1bac36386b101fe01f4068814911c508a619284fb085a124c877837b261e35b46c0818d019e04ec3f74169885a13ec19280b50232323401c807907a6024426c813911ce06ec37686eb0d521b1c358883901fe202c03e80d1029223c4249851321de0dec8d3930f0a15052623a86250c8a43ec9af41198122136408c8513092608a41ed90af029206340c78ca111a605a474a4149a15e01e41e980b5064a13ec0db86eb229a238418e88d323923284065814887b7136405a80910232144c2498229215e01e41e98069064a13ec6b38d6300b60fb434a8d51031e12940db8833106a1ba435c826d079a35941ff83db25a51a5685780b5064a234c8e48ca101961a060c691ad036d129626c80910232) (ReplayFast.packedGroup 6 0x18943138acb0c3e1a2c18a84e9115e22b45f485990b36366c60192011c851ba63128bcb180e1a7431286271596187c345830f16ee0c5417e84e909ce22bc45685eb1bb21c8c53480fd0dd11c8e603869d0c4a189c565861f0d160c3c5bb831505fa13a427388af115a17ac2f28dd914d235ec4f184cf2126166490946e99af6278a365d2ab0a6d1a7660386250c46172460045bf8052006408245bd81f203cc4eb4565833a4eea25cc7f311310f96303861505bd0f6ea0e859087770e042af438d9e6e0e8c7034385898616741db8cc70d290d462d387ab06a2163a19fc3db1df90cf614c8a38860f16c42a543058e464d4a171c46b05050b7624e8450851702240bf4283882e0da4266843284ff0a6495887c120c909e62d788328417068c27b41b98c26181416e418b821200720b9c0dd02e50026060800881973bec0b18e36805f242449682ff1231006e00d9177003600bc39a8e228037006c0658e290372062a065c3f3019506e61fa80cb819638ba00dc01b2316386c017c33d1a6e44847a8401b9c3e006c69b821f043a00bc70c81c91c3500be01780991a6e08741078e1a8037388c8c58e1b003601ac70a806f1c5201b470e802f0136320463e928d1c42158c31f82bd0c2e12e437a401b855a46247098197005e02c469b80550d7245e437491652312384c0cb8d3700363d3c70b8e1f05c60c9c183418b99aa389a02fc56724f500be70f827f1c3e412c69b805500be09b414582831c5e387403681b91c560fbc1058e27073a087c70c81c907ca00bc2a685bb0b0238a4931818b070a3892017c02f1a6d082e0dc8e2b00be02b41c6856f1c4a459c77841b9837215c471341b99a6e06e4017ce1f005e20847a3402f9a6e017c1418e1d0512388c0178e168373017c1458e2f0506387403682891c4609b470f820b04f238a41828e25067e06e2182c0ff034909e67178e1d00da0d140dcc54d07ea412c69b805500363d3c10f8e1924c638941cc838722ea04948bc81971c25017e02f8e1f209634dc02a8f4f190231f40dc8e2b22d238a403782791c4e0fc41a2821f0bbe38647108e2f250a46ec4c682c7057a0b2413a854d0ac6388c7098617032e45e48ba8387073e0e647168e250f5a19449884279837238ac02f8f4f07f202bc012856f23a506e670f8d371e9e320463e81b91c4e0fb413c854d0ad215b42b18e2f04ea087c70c8e2107ca46ec4c682c70b76388c15e8e130afe185c0cb869d1c520ffc25986ca84f3387c8598d36837315bc0dc400da20e0842004c27522f1001e1f6818f026a0e6c22c800700120032003c1350736063c22c8006837344fc7bb402f9c3e09e403681b91e7602ec156805f00aa006c7a7821f1c4238641638b650392384c1f48305005e01941dd8e25009e1592017c3e900be006c01780371c4a15965f5838d1c520fc47134305864e0c121ddc3991c4e15bc875430580363d3c35286ab0e5a1bbc1828307930e1d7c70a41b9826615920a7c51f0a95047e1a5834681d716ac13540cb9a6e387c10e90bd1c35006e014911b1c4e053c70a801b07d20fc42df8e288037387c13f801b0196387c82591891c260a2471181970b79032e00d82831c3a0a2c717806d18c6387c82591891c26015c1448e23032e0eec3aa80eb0d721ba48c78733015a032c0138f4f1c2e0c9c08f819709e213e427d867d0372045c18340eb829e385488d8e27094212dc3e68e288037053c70a80eb0052005400d8021004e320463e820f0422158c6e64ff587fe16fe25b83c0829f387c0a7827f84fe386a0a7cff5029e4694013901b0512388c70f91930b7d406e0a7901aa34f0fec28784f0a34b446c71383f51c5e42f469b414f804e053c144833d041d2d863448c5e829f3fd470f854d1c4615a47178563029e446c71383f50b7f4624709806b00ae2d8470b414fa236389c71783f52312384c0c9806b00ae318c0658029004e3d3c1568e1f2096083c0e891bf231e02b470e914d0f06053c2509273078e38a42c091d90b7d446e201911a823f047c8c9c2ad0425462670f827f1c36388416391889feb3fd470b518b84fe387a8c4cf4f0251406e013821098c745dc1368027041e45dc6318e2f0502406a631d17704da009c63151779c3609c470f513f80560e3a85ece1f051615a4859d2851e8d42a605d813f00c90e161ca9176800f001c1c24f4f9a6e3d3c70d821d1c3d41c69448242a097030470b501b867a388a7bbc56f04213d3e7a78f771a6d3fd60608e1e9e9f3d3c70b4f779c2e04cc0d08e129eb7136422a4f4f9a6e3d3c7a8ce19043e387a7a7cd37017602a40e492d7250a389c2a685691c5e0fd48f692631c493d1e10f8e188e6b09cc70f45bd8a9a1cd471582831c3a01b470f828b1c5e015c13692870d721e0c37485bd015a02a433e84f709f6143c70b8e2d064e04d40dc4735850638740368e1f051638bc02b826d015a02a406283ef077646fc39a914d0b7616f42c0867d1c5213e425084b71c2a49a40a74b65864e1ae4374918f0e660ab416383051c2638540998b65130e032c3af4f3b831e064470982d31c453336169812b18ff0394a1a47ad873a0e7c715850f1c591d7e0af81548e17064413986b88db7159c8b346cf8fb2497a2b2ce21058e384a1f2c27f1c36072406287ad22ea1e0c1fa805b07ca153494692851c3a)))) (q (q (ReplayFast.packedGroup 6 0x13646cd5253810a0222926d0cf0d29491e2698722a45313549144203840635ca78ac21b1e2948fe6a18bab026e091a915c4a10781487e250814aa41f0a6493f52058b3a46628fec65927b947d6238885aa3e7145c3654bb98b3e2ee26b6c5a11ad947be225810aa3db18dc329501985fe494a791cf232032116480f4f2f843e371a143c58f0b2a0a1c08c4601850a180275dcfa30ca23eb221cc439054e17c42fb8f2e9d2f18442274e598cca392a726c4dd08ad38e671c8e9682cb39340b281631d75393600d81611cb138e6726816702c238e2001c1630005476626984d90855391e034806f1c8d12ce25983ff0de9475626c8456a3a3197c30b8429084e00b28ddc68b09f1400e036806f200546c61f7840c9daf204476b854a9f1f10442f14f758caa2d7269cc1371f1d10062008f74937b01d469c49a9935226f202ec51700b946b68e482e4a34b13348fe45978a560efc2cb517982fe062426b915284df01b41379178a33f4dec5db847312952eb69bd8967175a1224605410f8dbe043c2588450990706741ff910f0052320a86ac5a10b4a2a3a360c5bf0d810ea623490b521aa0ea28c9c2f91375463e28b92c2a317331c2b951898e4244fa8bbc3670bf145d60ce8158a2e712249a351698b4214d2756cead162d45963c588a09e77168479d513f8f0e06c4282513981e6248a89bc9ab01e6246a896c4010781354609a8d50a23f01c4130511ba51a0982880c021020943b62d08d7ca1cf00a400c810ca1cb4394155428f90420a3a85ed0bd0dd943964de80fd164d42f68b2811a9acb16f407e895092b7256c0798d6492b7256c07e88f0a167184c71150a39d5e43340aa50998cf219dc2a5814f2469425678189ad01f22382781c0fd01e6247249cc939171627e40d4897485534a5c154460f9e062d4a300c6090c02183c30a907082470394091477d9a6e12ea22fc625083619143be845e832706340c94e2f8b4238ba2adc6290ab51c160c68704800f030c0035075898e4bd234ac4c30d2941b62d391ee9ea302a49b74195899e483a001c1950005390e26c8e42980f17f47a849878cba261a169c2d3180d34462868d10817b452405e50658cba4be241cc0b31071412e0b09136a08b169c88045118cfa14420a8c64302a140c62d78e048d6b169c35a4199833244b280dc0c723ed404e2d7872e99bf012c66f4f778b4e50ba7b5c5ad24093d8631292d09e6f133c8cf4c6b8b4631aa129c5a304a5395626e9098840f04c410341e78b4e079a0a8c62102a1381617a826a88db24fc23645858b3616125bac4c116e934062648d0099cf0d2c1aa8454880b163c2ca840519cd159625b85649bfb012c8764193816a395208dc19302350b46014812705a20b641ab407d849201f20cbc057032e463a6fcc049069a0dca0cdc19b24d50e361c68f37073e0e6c1cb8dfc871b0e346fc83a5074238126fcd045074e37e21c6c38d208d3d7e99090309ea31814309860b11313d3e081810108b93d1e144821493870d2c1b94939927206ac0d889c29273404c49c4eef89163bbc8814f3b8f6e480c3c685e72585235e0d688d69e3b4f245b14f0b8b5e34c2778c40b1de13bf62e488be90b7465442d4efb8b5e07fc1354ef1a5860d8c9dc40d78702035a371d2030c8a17b4371473b91761cec8d74ed3836211fc98e4e578c660e048724e4389261142073c493024a036c07387fc9c6f0bdc19d4e3389b6144a717c4cd2455045626692b682270454089913890af186c42b4e2d8ca24c4a715c5af213938a628b85a1212a4b0a713c61d24990e361c6904e9a2f4cd468b4bcd85ea0cca0e7c1cf0a7e47d25d2c59b0b4629122adc51b0b6a156a5cdc07b09a241b412a45298a4a14a41214b978b4a362a4b0cbd5090a25a249fc93f08ea2e9249fc93f08f212145cb493f927a11ac49f494392c2250c5cd895308ee2f3267dc44b2159091e67d82471c65389672083568283045c0a04e1d809a428a528c0ef1c3a15ec2bc8a5114a607a495f92509c470b7c1708289001938867b68f17026636f270fc51723c938762d0857b14a1053e2d4814e9c331bf41114d7d83d214d63dd86670f2e1ca429a45dd8b4607b43c987210a6b35f429a431f8c42491a132c4872435097e238885a814f029c0bf41ff83ee07ec2d791c68147028c0ff85df0191028e70c826505ee062412f8265051a068c3448e19063e17740514265851a068c1324e1b831e06d218fc149063d386626b84db103507fe34481a3051a4224039831f029220bc26b81fe9c2f04ec83a4e1582763492382c1390e09384e2cd93e49b2f15a495d40d78c5e1dbc3ce80d69af718bc945855c9a6f06740aa4cfb80f2091c785824d1e39331e1ab909a99033b4c07e80f312ad31f62678e5698c7170c45f4c07833e0a2418c4c01961a06c45794b6587ee0f02362c0cf0d8929a60c28045030528e63db85ed0a65261e2d58ff8915f16842ce8c4284f30bd413c48ad808a33ea0a0c0f302824f04952489986ae0e3a3f9c5a50b4229e23e6c5a514fd1eb620092d28d9707a436582aa8ebf1d7c3d68d9704363daa3d6c21f043236523afcf611b2608747af47558b5e45ca39ac027002a07e2399c4ef0e5b068c67747238cba439a2e3c5c7223d1ba63128bfd0d3b18943118c010d3a15d45ff469d8dd2136430e8c070d3a) (ReplayFast.packedGroup 6 0x18f48d65249808e49229ccc3150ba21b829c4c4db21812f9626484cd17c9388e070810a83731814309860b0c22186c71180db024a02a40cf81b8a6ff02648fb537d8c462a4a198c3310cf50f6e94683da8373148c10881b893830844a0e8cb892e727040d481ad12e54dc60d68508a6df3464133536da18a4fd29b4cb2d08f224923d4c59d076e1ea29b3c97108fa25529adc5a11e81343e2d084c91a1d4d66269867aa6ab00ac00c81f8a6a3303c61788a917d90f961f2800ca68f0ffc99941d983b2164a999c42109aa4cbe3be80dd09754ca626189d6a6470bd477d53218c861272758c61d0cbe108430b4e9b80363a6c758531d88f21234584531789ee067425d5311935606b45864bbb8b3a16845dd4f279e4e04cc6f44083802a020c8bc47638ec61142986ca8d0ead42ee31084bf217525864b0846b08f2257268bc4211a2d4c1e1fc8cc6a607068c05752fb880e22fa97cc4bf23e92e6e2d28b9a9db7133c76d5297899e13044f64d178c3a197c68b4d0f9a1e480a926c6550cae310a8f8c657169d462618680ae8553105c07e82a9086945869518616a1a30a649ac4827825a209a82fca5116293ab61778e36993f0bf48d94bb585fa1b0a528cc9f176a0ca45878a5105fa46cc41a8a26993f2a745da8af312364be448d905f0f7e1cac58481170c592ed61948b16975313245864a518d862c5a4e5cead15e51a6e34d91f086534bec19489cb149f0b9c4e7c30f06711b06360939a93974a5c97d8635139e272c2108a51149e07dc30e865b175215e48b0889a975318d4276865b09aa108430e85790ca2428c64f49cb939e4a5c97d8329156e272a528ca4f25f60ca40fb8a51252d2ade30e84d90926421c55b83310d671acc86d4ab7a10e196c697907321a1294631a861d0b4e481c3398311042a0dec41983311135293e97d9297065209e432d82f5139e16bc71389cb8af24c0c4e549cfa52e187426e832905ee1c8c9838b0e93972adc4a289cf176a05045d44329a5f646241948b0f0af22bcc5868a2712362c440d8873a86532c3c8c4929725f618d426c849309d2039c52781f706510dee2e185a71396481a194caf31236289c0f685dd14a20a4437e87390c2a088410082e506f60ca2527d2fb149e4a5a8c4c65b252e4bec7858b0f249a4622983ca9d1bea2c4a8c4caf3139a2c3489b891b161207a4239918905554c0e9818a9ca49b196c78584e324994c1631a86bda40e068c35e524d8c6a2c24585913703d20aac27486bd0e3e493458946bd8b5e170c73c92070d7a0a1460053038cc62c245858b11083649fa97dcb15196f2c3c2d08be9161d19ce2d385c30c76149465b86b48aaf19cc2be44a98c3a155a0b6c16d09514be623c8b08a5eb480471949cb93961af20a0c1ab08e6050296bc247026e350a814d05d08a1273626889cc9e03068c9b78318939b13244e64e8186f63a047b481371e013a061bd8d929cff3a0473f83cd079239ea73fd02907b239fa740ce81206a0f4481552d1861e3a4c46152c789ba114422b842306e601240c450778a1641dc19d4a5188a2113c0778a5106ba1d1a527c493276920b625f882c9497293c2388a4aa57f49040c152b79c82331a8c5c6110c2a462a941c0fd25054ac68398e32a55f18948cc49bd8b3a1f72005c00b1379474600591d09bfb002c6fe4405801610127a7c00b1e9d066e005819a88bb002c22e45c78016171a367c00b0d9d45be005916e994b002c6524dcd8016373290bc00b242d230e00588c2920f002c4834beb80162faa955c00b28054a8e005941e9cab002c72a42b380160aca935c00b24d548060059200a113002c84440af801602ba016c00b00594176005905c9bf7133497349839bf6260a94fc1a9065d1bc640f85e28d3733542b945fd80160bdc26b85c30b4e39e439185fb0bfa13ac903858f118612dc34d93ed02921bc42f15297961e2c1c26692878b4243e63318d7c9c5f38bc87c527f83d2145c78fc299259a3c7a194c2fd0651484e2e4857c9e97090c2a082850d151fe629287f8996f33543fc4c018016484a4e5c2850cb607642598a228d7b45b460090448ce7002c67781a30b9218ec32d85a70a4a1ad407f89cb210612cc1e0926b1e961fe46118019196e19cc35e85e2a4bf169c29286b51396420c1e0802b26053b5e07e8ed7003547961b692cf08a9467e0468e61008a1152753c08d1cc2011c0a74bbd97420da45de4cf78a3e4112668c00b19a10a0e8f28f73050530062959220975b467c5d646639d4e1964585866309c62c32331cea70cae2c4c6008b15161211c42d385c30cc6179492f85e298033004579865716263a9c6318a9d1612170c2bc90db24fe2c441888205042a33dc3288ceaa4ff11cc48d4c01a4fe30045838b0d0cc617c448d80f908fe462415350e98b5619ea600c91b18022c34331913f08e62c22600c659161617c4390891b054e03bc9178465161a0c946008ea7250e2c5431a86571626198c282878f0e7e482487452878cb22c2c2f885e50c864a1c583891b24fe2c34245885101de4a2e24e922ea50f198c973891aa4ff196458584e31d4d41e632c907898ff31fc092527d8bc2144a93bc4d9093540ee8198fe10aaa40ea939c5a123f949a617a8856a4bf102485d4ecb8b561642760c48523fd356e7658d5b04363b0292cc61d24af)) (q (ReplayFast.packedGroup 6 0x502c32387c10e42119417692a501de12e201fc03f03c206bc4878475121507860d7803f08f21234559403f83c206bc01f86432422189c32387c10e424d4a0f0c03f035e078431386470f821c843e184652222167c95280ef245e0ae423a91fd12bd0ae68fe894083c34c740d7403f807e06bc0f086270c8e1f0470182b591ce11d447141e1835e123423c803f0c4e191c3e08721254e272201fc1af05720bc419786270c8e1efc39587c10e420be40af8299248a4a9415a803f03c2186c2d88e9f123a24b42178e6283c3195c4aa842f0b3a4e4a01fc03f0c8e1f043d286570a3248b483781e10da2034c1a186c91a490cbe31386470f821c8432b92a50b3a4e4c21784c912a50bc631386470f821c84232937b0c3a4a9407787fd0c1a021215cc1af05e2189c32387cb0e7e1efc39587c10e420a6492292a5026204ec15c8219065d0bc632181af05e224bc32182ed10b618748828085063600bc685485b926a11c449842f1835e190c49781af091611e45bc861d220a021418d865f27021afa0d7c1af14562ac448b82f10e022882178c1af1456245c558864b0f961cfc3e486d50f821c84178899713490bc60d78a2b122e0bc46fd8ac685e3190c5ee861d035e28ac32182f115d236e4522885a945706bc4948a2b035e189c32287c10e4250b49524a2b9456189c32287c10e4206bc9a98a34948b16bc17c80851d3e33c418d8d0a9457291431386450f921e2c3e08721035e190c7cb8a2b05e2473c5ee8be7282e2e7a515c6270c8a1f043908a451f2e06bc51582b717dd28ae31386450f821c843df872b220a28ac15b82ff1885291631386450f821c840d78b7326a629125b9c1af0c4e19143e087210c863d045c78bdd1f2e2dca7a0c6270c8a1f0454dc721056f07a492241af835e0adc484499783524a7c3d3c0f30f4e0aaa15bc2b7035e265a380c64b0f961cfc3e38701052246bc0f1822502723c6a4cbca9b0c961f2c39f87c70e023d0478d8a130522265c8d74f4183c6284a4cbc13904490ade0d782b70cae3d048d189969e83192c3e08e0326cd1e9e10f8144856f167432181af0f4e0bc48e78bdd15820ada3d3c1af1e821e9c6fd8ac29e83190c17881af0b5e192c3e082f90cae46c42ce8be91e822b7a3d3c5190b3607a43d34a2b8c4e491487b8219253506be51581af0c4e19143df872b0f8215d439090051c062382802c2990c4e4a9c8028117135d401615c8205136d28ae32181af05e240148e785750c4e19143e387a10f821c849a98a330a3608142ae8a27070228aa8e7c61b18c20212802c60f200943760818101242d40160d786430aea16b417893211f72504c7f08ecf842a4aec8ac4bdd85f22dee26e93e88c1f07746bf44fd85f24fa213fc21d200906be30781af0c4e19143e08721136a4a9c49241af835e183c31386570b3a500c90141af8c1e09fc31386450f7e1cac3e08721053206bc9af8a6d12024edc86e862d05720bf4548820519de2a2a0d7c6270c8a1f043909245254a00fc216815f0f7e1cac32182f1220a2dec32b91cf267618b427e8ecf104e06bc4b84b7b85f216bc8d8427f8c4e19143e0872104fe183c5ee89368c1f189c94042b78cae36ea13fc6270c8a1f043c9872104fe49549fd427f8c4e19143df872b25022dec49b827f022e0a64882860f056d4a0632287c10f2649560f49338a3633184713427f84fe2dea89ac4c917cd2f7695389be974747f45ee443786ce10da5b8c32917450a2e0949241232e025c145427f84fe2dc22dbc59f1b150e0e28d85b707061562882c65b1e15404e2d28a349cb750bc8828e5b1711391e1aa844e818b03148d8445f88e2117a03ec0b300f920b6238882c9c4711147114bbf80524a02167c329177d048e0358e4682270b3c091405780ae044a666c4bf24a9067e0cf8ccc95c70bd4809433d8c4e0cf2362c13d0d891c2e060870a8eff130c3bf4a23a26a288a42dcab1122e2b4c57181b110b54afe8cb92bea85f26fc47581b113e950b607989b89a270d843848d1317fd462e303918aa857123423a8964a68f16bc7135333a6664d1c1e154279dea2f5c6dd54238c2e1f642228a3ca83f23046dd541b88ea25a2a07cb43097e2ce29fcc4d127f1502e0939197084a1ff2a03ccfd06694f7626893dca653134499453ff899a4ffa994c4cd26514dbe3128627159d3cd60778465216d3bfe313862315cd393e9228aa4986316746184b5785ea16bc9b781808eab3bfc5ab4681833a1d521c4c3890d02393c79a5405899a130c5ec5403899a2c7aa00c4cd28014fc631193f0a80313444ec53ff89a2276a9fecae108fa2b129b3c59d13493c8679093668d2b2d3c5968695167143062d6861b21814fee9a98a40958313242668ac086670bbc19943238132025c191850aa5c713449fd49e189a213344f04ba5974a4b8c5c753fb899226829fcc4c913f14fce32a93f295e3195432b8af0a7e7195c50753f18c4a189c56853eda6de098a9f5c4cf01fa4a629f4ccb500214f96999922ea7c316942ce8a54a7bf13444ea4267818e099a9eec4c313d94f5e2648b42a7ab38cca1283d2a797130c55f45ef8bde10ca9e4c4d30ef94f060f18d8290a3189c14c80f9090a21429dfc48d090225529dcc65714694ece26684c314b94ea617c8856a74b444c85f85d507814e769468262a35b) (q (ReplayFast.packedGroup 6 0x144c2ef9439222610843208d2c850f053ca24861b0b520dac28f8d8f0cba4fbc6e08641050e512c2ef8d2d2225512e32e81e709ca04640649280a8934a3c2719438a88f16fc9994d35a7262b842438ab8890b1f0c8fe87c10cae380c24287569a5b288c19c4c778cc631dc696839d1a692a7e54f89cb07021d52a22c03f0c86510e1768c0b1135510633c826aa163198c4e68dba9417170c5054cc78c823ac2143c65d0c2a182414383c1015a026c0558119250117be17d88328baf17bc3ab45d58b52053c28f938d216250d42eb85d50476331a9f7c43f27dd50fe13191450132090a702ce0526ff4dfc12146f181165084378543d8b52147c9c683db2877126c5f34a0b8b5250e42f148f39bd63ee410f900c914b27a44798a0b07022292a1cc5df20fe1eaa685c15b02b2009c054823b1a1550de3108655126a440c8cc4a1f8b4a287a881c5a51461404e2ce90128ff3169c3fc4faf88e6440a195c32b1f5d50d688987ab047602b4969542f8bbe0e32379c3610de53a463128e90a827504c30b542d8f9e0b92a09c1db20b9407e046808b002a407a9fec4af22d94fee40f85129b8318442a5843f09352076157881d1b814f2e2ef80c9120d1a6e292869a916b20b41e59058849f22d412753b78b5e1a24600539f97220edc5c351d7a122475a5dcc417177109ee2d7827a86bf0d7c6dd528f8b4e4a3a92ec65b25123d2a2ecc3110bb10d7e92e919884570d7c1154cfd99fa46ca619cc3317e135b61b48d6ca72b01ec539536783a2226a0eac21303a2075482243bd8b86444c3d59367077a026420981e6a6cf49e4180823aa6bb196451653598156055299dc01d01221fda99bcf5124f13f560c48fd503051de632c892081eb1de407a53218702252a47bc8f717910a36146914a97eb4e6c9974bd397a62fd41c08ba0a63b13642894bbda13a2ef2685cd0b1ebd4c560558158a5ef19dc84c854b00e6485a85fd14f240d3c0678090da8a571844295837308a90b7e31e91c905bd0ece9d2834d217d0a561d98295003522b64568512a5e3195c5ac512f996244bc345529f893e01841b2501f812e05522eac019002e175c2ea823b0782165273bc5910b2614ac1e04e6b9cee353c10e8e6a9fe73fcc708821d203d4a6e2688e28a503171c2c849c5a52a271292ec6230c4e4ff27eac0491fa949562668b1ca45b06c40d489faa42316844925005a6864f92668d005127606c44fd49c599a23ac249dc93b200a27128f5cbc5076e2ec28f1c51f03b6331a7bbc4e5015d25de4bb88f0966b459c7bb802b1669473e49e83691289460e23b90328dc717943714fd5a30606227bdcd991faa3dea8d8c0c9015d460e044809720d545de9ca8b5ca26b197c97b4b358a563d7a54fca9f166944462c58240953f2a7c57b50f78caa4e7a5f0c6550cb22f82842c5a1210942761b1836117e142162d28a5ea00f4e4c576484d8b4a2132802c1ab03522e324bbc977035a24ea7f5c65f26b13f561cc8f7c9f0718dc24e4f7787264b648b380ad03b13d7e2d38f770b1d3d0601484d5077e1df2797c659167d3cb632c8b389dd716b42a54eb984c209ac2d590709d6f0d845f14c558a8e15f20aec18d031e31540ae8c529d47112c083411d823a34ea74ec3a51a753a6e10288ec9b7f06dc69d83990766006c6df81631d4538be8b392d90f5537167758eed07323bca6b0cd611acd36fe75b83991d71355e6ab82191ab104ce09781331d3536c626e836e9b4f42142b94cf399e6316a3fcc5c10ff10e262d685230a95047671c821b0711036606c811c9b2f335493d87aa9a17478c1e04c0b83a2365c8894bad981636f2522cbad26f629124dfc4d92139219e43389be99e337041cb8dbe998f053c5f590be823b40cc08e8dea98173f6c1ce8fde97cf2f9c98a93371b692f9e7ea8f2f1f312f766da8fc7073a3f0a5e8c04d06e92e8e7d9839d1f6d0d5e252835721092e7e1888ca496f32de46e2839b1b812de61cf83a71fd529c65388dc696e7371c7f6839d1fe12ba680490070732374a559d3f1240515ae2b58cc6956347ac10e8a719fd20e647f643578ad60d5a535cdb11b6e16046d34a6788ca0e941cf91eb043e3ef2482c90508ee29ca52acc7318ce0e54636488d9ebe22349788de8948b2914244846f12cd29164bb84771815036606c8de90736379206cc39f01b126fe4df902c9473018c0a14a3592ce302c0d589e69457195c28c9176911b22341ca8de2944302b48c149bf9bd60e6481949898dfa08921d4c3610751204e7968da09013197c26b88568f3f1e7c40984751011254e1b681032451252626884c31311250626884c3136124d626889b4926310840d7834d0975117692e845d1b9924be3128a6a922f13349e548d1899a2e8a460ca6314e21c2452a4897932203f4531485b899a44d2368c6470f821f0c3c98a388d9311ac717451586ba14542a546998b3e36ea318c51b0b6a18c2134c5af04d1160e264919884f73a7444b80ae845748b42c18f8304f608aa2dbc6090a82180434545338cf219dc468448ba52a2302242c4c913d510be9a98a6686871324595432f8f421572178c6570a3214cc9ae86988573380c4df41e18cae16da0d7c421247900fe0d7803f03c2245c23c8ad283c300fc0f081af285625220f0c1af0916121423c803f0c4e11943218c0917a2) (ReplayFast.packedGroup 6 0x4a5418e941e80a3190c02881df0076003c06b82f507c204ce2d882f504d62b8c00b838922a2406ca1840d7801e035c4e7813301ae003c2d691db02b104ce007805101ae16b401d86f104821d4c09941b99dd606e42994241a52a13841de415989ee47743dc40d7801e014401d861b0c8616b493680d7048e056432d939925f609048ba849d09e242840d0808b17562f9c27e8349042211141c443e1861e0cda0acc03b0b5a035c123926d00a2190c378824102b1091e11f8cb122b104ce099862126f9090624e93e482b312740a88bab0265035e2d6800f00a200ec30d864309b2035c32d9399061e18f445f84e909c608fc0ac85df0a2637041a482470a263a8c730824127de350c4318063023a1fda123ceeb08aa184ca1642418a26398475193ef023a209206bc0510b5a186c26c803b24da190c0a8822d06620f846e080d71dd611542909333048d035e32185ad00a2136430d803b24da08b419883e11b82054412080d7048f1d4c099cb5b1292404c8cc40d79d46054432287bf20ce16b437884d91262479c28785e30b664c9406b82471a8604cc49640d794ea2a4c06b8a588483054432287c10076090411f8027015202b40aa920b1d161cbc3a9c5a502a22d6c4a091988e5f2d6c4a48515a0261d5a1f0c03b0b5a1bc402883e10cda186c26c8513021e103c90593e509f202a40d0823f175613f428a8e971dd514565f38445069113f6052836511b90f862d68e271066335c35f405180a2003c321801107bf0c3c285405180762874028410790be472416d40518b5a190c028800f093e00ec1808241020e0c1e9cc81a584222f9a083c03b0de204240d240518c860f7c2d681070076152c291805105ea1cba028c03b020e152c29182410212014400a808d060d0146083800f0076152c309852300a24e64187821123590146084854b0a42148c3788051005a20c44268dc3110d041e321810707bf0bdc13b41078b5a4e3401d810705ea381413141079cc2041c9c6803b04820c1e321849b034b2eac47d8edd1ad2087c764403b80764dec01d800f18c613bc321814f060e0dac6c7800f06da4a8c32e842124b6069428f803b0b5212749458105004e0f6c5f34307860e41ec01dc00f00760f7c32e85a90c3626fc9c48a5b18c60f8423ec4d1056b0ad4246847913910f862d28f3d04a10f7e49f803b860e003c01d85a90cba186c9c489bf1d4e147c6c7906d077b476c19c830b059702bc164c411019100ee0078c63029e0c1c2d4861b0cba136428f836b271226fc753835d0aea054432287c70e9e00eca1c8d0b221a144c2f185951d4616cc38787e5023a03b645289d48077003c28f83070cba053c1b68d8f06d64a8c2d4861b271226fc2108eb105920b2c01d80271ebe2f9c75184b701d900ee007851f060e053c1b68d8f06d64a8c75882c9084219742ba81510c8a1f043a985a90c3613649c4877d23c60ec42c585e308120ef4332835d0ebe00ec1f043bd82a219143e0875306ba0f7c01d875e866b0c3c19a43078c86053c2ba943c83bf0bdc5bd400f88fa0ef400783070c8615d45bd82f927e2415c32287c90f16415c55181df0b4a284a1dec47d001e0ef401f82f70c3616b4180913509fa14540c044fd877a0c1c30d800f007e0bdc2d6913515b615d423e8ac127220d7a1dec3bd0c86282c00743bd801e190c26b84fd0c86003c23e83bc943b0c045714a0b829e282c008498b85f2135c9f448579ea208fa424c65f2181175632180108abf2c6c07c892088fb003c321827705ee00fc0a7944900210c1e0078643060e00447059443007d0c1e007864306020c1c17c827708fa00fc0c088090a2b3d44121447d85f2053c008880914150c1e18083070c36003c32183bd007e16b417b913517ae11f42ce907b1dea49d223ec301060e186c0078643077a00fc2d682f7226a2f5c77a939317ae189c9c78a850b4a191c23e8a7d0f8210643b28d5f0a2a10ca1dec14f00220df61de8a0a860f16b4007864304ee0bdc01f814f0a3e3d7c00884e3221909de2d6861b1d3e00420efd0df0992198c55941a58b52197425482f7029e16a430d8011226a170ca1c932d0ba903c632b9204801f15d400783010426190c177889a801f511400786430221003e0d28575001e03c4232885701f61794311862725c634d207dc6470f821c849a9935f25c617c48cc40f1834a003c85880f119524c7432540f1801e069432590fb060d003e0d2944b0b4a292c23285750b5a0694243848d150a262c50e88491506147c0a78627053209dc8de80ef01f603c43e0922f0e424434922858f03be16cc10287bf0e561f1c3d0855f1cae0df4007544b8b4a289c32585a519524c763e48d2d8f16437a68ac35d16c532a60d28a2e90af215c2438663139a4e4c50a485793162874268862704ee4e4c0778659245e29da183c1e326a64b8c90642878a3634520d2c4d9288a186c0d282f50b62215c7f5865d0c16335c18386bf04c6449414291f7195106962ba81a50c860bbc1c482131135069632182ef288a31842d6861b00ce0a1c730836d0a7a34b4a25931d0bbe0694a26891b26ce23cc52d942b03c63eeaa26d40b0c8209f425c544ba7de103c20888c3067134b632182ef0b5a34b444d53ef8bc613a49e54d2da57613d2143d4451d4e190c1778575029e136430d9449050e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d7c54540fb81ee003c9b7800f220603ec51840f7801e03dc03c8475117e138c77e85b3169e2d345968b39090b146c23ec41b0efd11d60078a31154a0f569b493c081ef01e400786430ce615f203cc23f00f2003c5a94079852601e4007823f136a24947778b4280f308fc03c800f08ea187407b83d488eb500449289b51d822c7a1eac2f50b5e06047138ddf19e632721ddc61d01ed0ece494847916610b66992926721750a4e5da850a81ef19742d589be80f308fc0078b53001e19543108a31286e440c8cc93d7001e0b648c887c10e421c4400784fb09ba10b417b815f03c60aac077818307a6234c03c8b0f124a095403180f70526364c4138d70868718fc199c6b519aa1fe216cc5a528063cf2169c6430af909de1b4836316e109466d583991f65091e24390de847f16845f4423185ee0cca0e0c3631d6d06e696581ed11f504ce720923a81db1684794405185ee44d201dc2f91011003e2ba800e80430dac1b6929525462efc90b8eb0801f03b402880210076190c007865b1e16018432d8f0b05f216b49ce80d7893e0bcca0a400f8b5a06e400780ed0c7a0144010864302662dec1188ef501ae152c299824701de122c426855281af16b40dc800f004203b431e81330c862dec1188cd700a24e6411f937b0c8600ec179836d06d603b488b842d03720144010800f0c7a196c0af861b01ae4a8c24e90031f7237ac81b900120664aac29e8055006a07041a2802703b6185ca1182df05a61b7c77284b91eb2033c68d40d7909a035a118cbbf252a254c90b92f71d620dac95141338372014432180610266190c07685ad001e18f4010803b0c3644d4118854b05b24262099c64b0266190c030859d284d08c602881b90c8603b400784eb24160184325835d0f8e1d3c24a9399047e08c4344825110b63f140f1942884a303b40079399060213ac1ae821107220942118c30101da003c9cc821109d60e4437085b300a206e4128885b17ca08c4497834284a3014432180610c961f1c3a787c10372404c2eb86b68373003c0768021029e147c2d4863d0cb6186c9cc8cf70b86163c75284b327520462028c02101da003c321803b00a209dc0dc939905e609440118211113509461b5836d0c7a4e6432d84e90c364bd4951843f07a9014600780ed09d218f4010803b0c36190c9cc84e709364bd4009802501263dac64c805082671f043b28ef5118216943e187c111a21d5a076c5d5004303b4010937a8243189431188b681db04841d9872f0076190c0108251093a04ca010c00f00761cbc07685ad0c36190c27484e324ae06e41b6917505e60eec0108071020a049499d43bb86d60db427384e9273216b405792a308fa3e3c2128b6105bd0486090937b0766048439783bb01da003c9cc85990076186c32184e924ae06e41b6836b254620949db847d05e6109416f43bb8b3a22e423a889e8243192c3e4878b0daa1f0439083b300760484076872f0b320ecc007803b0c36190c92b81b905e6138c8ba836b06da166466b859d077610fc225847d00e2024441d447d8c7a196c30d92a307ab14f430b43bba06e0f541e58e83203640e21d9c00f01da18f432d872f0c36363c0a7851f06da0dac95186171d6241741d9823706f5094632584850c864fe449c8dbb05e6333a090c59d1272094461b8623024109462848b6711422742090c93913f22e2c4ba80f18f4e3e12076c0ed04a2048407680f108fa3cf2078c59d0f3e11d458940ed8e5e048401d864302a219143e4878b0bde03b499e80f106ba182c1dd91988c17100461643bb8b3a0f5c5c98a0f0df630ea078c1510c8a1f243c583bb267a1f1c3a780f1188a2f1c5b18c3a81db17bc39785ad024200ec007864301da152c0dc860b1c4d03b6a08835d16b6054432287c70e9e468c07641b985e606e22f7c12102a217bc79e81510c8a1f1c3d084d102a226e44d789b71dd226aa2f7c03b0b3a19143e5873f0f921b543e08721160226e44cb8928880312745fd42d991a60146179805082430b649bd82d904a24644834812085b300ec32182d905e61fda1ddcc0d16fe2ebc9b889e885b3003c39781510c8a1efc83387c70f4200ec32182f30242053c1b6851f0cba363c1b592a30c3623cc418844b087e444c30b85b31136080416c801d12d226041dd894c82431cbc2f78887029e0db4321803b05e616a426c800f0a3e363c1b58235046e4a3482e802d20da0484a1c85e30b664c92090d14b05b6234c0908c99097610047c74887a22616cc3f24831a51a226a412c5a514b517be01d872f029e46e42f787ad0e1e226a3d6c51f0b521eb22f7c5a90bdd1fde24e88f28f5b16543d691128f73175c3e086450bca4e2a2ebc7650bad1e7e2ce8b308ea716748cd472f8076190c179849b08da23ca35bcb19160e2c841c082af075513f608486572336328a27bd3e123310f86259858e877b02b4885431d87020ad6157881d1b5d091e30890dd0d6d0146308860b216500ee01d937b00a100ee00780510076077e274939908ca190c236879f09b248042894133a7ca48bc5fd834d266500ee32180110076077c2ba813283bf01449bd80510076077c2328a5b0b4a0ad426884d927f6091c054823f03423cf496b941b1299091e028803b03be119426c926d27ca4632120ca85090e4f820efc64308da01462ba805081af) (ReplayFast.packedGroup 6 0x36e42d085e680f3083417c85af00f2137430e8c7b08a9083611c853108e901e611c853100f20be423a407980f2111430e82390ae6190c298820d05e63184081844b09ba41cc1b9834b01b22eec5f4420d8202040c30e88910b9a172c34d4079847215cc26e85310c861a04227860d041a01e478581f6841b137422784230c1a040c30e82f3139208343e992aa8d0346dc08182390ae61a043218531088222441798c610202187422e829708ca03bc87e864a9123040c03c8eb503ee24d40fd8f4f265a08346d346818c3a08e42b981030202110429886430b9a172c34d82f30b92172c2e6844111221a0404b94330f9e15a416d4681804a172c2e6861d18c23ff4057868127c5224622084dd0fa60404081861d1e9e4a8c0168dcd041a2244a0692bc8d3701e475a81f7128224d49918891010246222b9c8dd007d08e611c865d1e160d0a11cc8dd0a4a3a242e086b501fe169c32e861d0a62190c0e8857305d61a6c685844b1a2a00ac11c928919aa417c7c1888d0822103c7bb8b649a2b040c07f81d105d614c40fd889a9a17237429886b50b8203fc0e885a70d36137422a8c4d191a45bc32182eb26cd1a6e303869a8ae713749a190830ae6181c3b1844f191a39522c4c589286933ce2e0857c99cf33cc8fc905503ee00449478ce71a1133ce82a81cb03ee004429f91152432138c9104ce7813249e22fec5fd24f203c23cfc4c30f3d333e0f1887e9963406c2914ca9a56e426a5f2cc8d24c50c6604c809706312d1e2bd8328903b00dc0328b0501763dc21b2d3a3212104f65f2813d06ca086440e84591ae50d966d784591ae104f6157821f043a3c2209bc13d168e04dc747420786ca38c46548207027635ba654ce311aa235525f2cbe508b23c3478a8d749947299c5f283971ba9328691d915c91bf428468442cf9d36237a13bc277059d32660e88260988f48ec1e04c458132025c18c93cc987702648ad4c0d871a193c44c4c018736376a5f2c81d1f4d2f8e7a392bb21b5059669d8165073a06da5ebce7d1a8e0e6473d4bc7941e0e3a51acd891eae0e747aa493b948a127449d85bf071e40ca49dca45093a3e0449d8a35245a4c8437d425184a23ec2150c2a121992ed631e830f020d272630389c8975f43dc5ae4b9b93a62e6c52b4ba7894a49ec2f14b9b85222e6a5c9cd15029d05960b28f3f02ca39247544b8b8f8a507486d4b7f852a02941cb81b68a4716c429181f10a952dc63088d8d20b92dae2df92da96cf1d443eb4ab38c7a196c30d853d1565232e31c88ca960318ac97791cd1dd12b8e93c92808b1332c42c4911124310cd617b8334880b108432f861d266a4d5a1fec3fd080907260e483da8ff3108426a85a90a3e3ac43fc91e525452b6e65f8ba6958308449d1800c95670db421f836b22c105c686581709527283407e8bf894eb299407e899294b7168c9194a4b86522daa50ec2f50669284e2c08f9e87cb18e430c83e505b5283e2df8ce685bf009c14f82de941737146b049e998fe431409249d58a22438a4e8d2fb09e1273e24990ee9393184430a8ca0937f13346b649ab86c63c748c7499786c635aa4b9c5a312e517e623485f89307195459347d58caa1f524b9c1ed223117e620b862f0bf102de20580b6909f0da442748f791ee311a4b4c63d06f5254e14f80270c7a441c35b494d8b464c224a4c65d21d1174e6b185950ba61bd22edc0a90156176a4a2c075223d250649a8dfc83130624695493580563c42498d06302f908f68e2823d030523763218ead07c123460fb8078918325bc7d78c0291730bbc5e648b78b36362a238c62721a203c21f0c0f103ba0712078c00f047e01e41f080f1267e2bf445b86250c8e1f243c591990cb226d445c8471183922e60078079047e0f8499f80f115fa22dc31286470f921e2c4da8edb1172071c077922f08ca2284007823f16860f8611f800f126a003c11f80f1136a230431291990cb2071c07983e11e7a25f2460c1c701e6258a1f0c4e312d90cf630883e081e3003c11f80f100f2199419e48b99e4222845f148b7847e003c596433d9cb62d0c8fa8b2c81e3003c11f859d067a03c45a791030da22d4a078c8b7001e08fc4da80f1001e08fc9b440f18c42191c3e486d50f821c840079211035203c245bc23f00f2003c57e447188e2228219ec00f047e22dc552800f047e4da419e9210916f003c452c23f1369227e79e9006910f19545a947a9a87e09aa364c6250d911b4627485c31cf24e643d445e78da2179c2f28f3890b7196471446e3890e168479d83630dc5213e1b18b9c9077133426888e4904b25541b089448aa70d8c8e741c78aa617942f881c686ff11443b1837f089d202607c898284ef14c413b47f988423d022dbc1d70b6d1fde26a8930835f13540d743838c5e0e0a3f4c65b09511ea62d78c008f4f213c851479f8cae1ea2360c3ff0d811dfe2e0925e8e9f0be4963416d898a05b2397d13102311c4626985128df70c944b946b7861e46b2041c2f901050aa626782a88c1718ac3f445ef82be3592029c36300a506261cc8d2281ef062406e915280f301e407b83df01ee190c75645d7890247fa07bc0f700f2175c2f5c30f2365175e321811101ed11d65468be881ef08fc07b40fb85de0ce207bc079001e03dc07d8c631dfa4cfc54691f12332199c2f586230e52)) (q (ReplayFast.packedGroup 6 0xfd47ef8501215204fc35586ef03263d241a88fd9079a058a3d1c8751d990d461fa83d91fbd069e0d38f6d029b399c6de83f51fbe35846a986dd0dda0f647ec814d0377064c1e68f4902c706ec7ee414d87ea3f7c27d90a109420f347ee84b71e92058c0c6814c834f15ac2b080b11b7a354c1ac8fd9034e226c03280331abd069e1fa8fdf0ad63f6c6a983591fb20fb42b080b10d4a1ab43b0840d09f601247b68fcf07ea3f7c1f6805b0ac202c44458fd71aca3f8c52181a71fba35bc6fc41a784ea1d0c02d83b111f247ec1a8854d034e1e8c5258d6f8a8e226a6b2c6892741222e17e83270e160ce444543599b7a3f6c2b080b1006e019435286ad0d521d841fa8fdf1eda3f3c1f6805b0ac202c46748ced079210347ee84fb0aca3d24035818d0e1600241378fd71fc60d647e64d539eda354c6de456b813633a4676856b21d535862b080970d52358260bc3cd1ccd233e1e68fdc8ac3158404d88cf1a663f62467c3f51fbe0e8c6de460199aa3f642c5c3c91fb915861fa8bac86b3162c30083590ac24b5208fc3a5073e3f6408f8fda90eb057c0b18f4901ba233a1fac3f50bbe3f8a1facdbd018e399c0188f6d0162305c6b2887507ea01946a9ce210272472c76643f59aca3f6c1fa8fcf04ea36f402a80c71cce01a47b680b10d4a354c35c818d1e91359660b8fd9018e399c66a8d6387a23f726b0c8391c4204e46b04d538d4a305c7ec8fcf04ea36f402a80c71cce01a47b680b11aa61ae40c78f1707a23f746aac4b70331354e1fa83f31fb64a847ee4d519aa63d2260bcfcf04ea36f402a80c71cce00c40348f6d016242bc7ed83f5182e3f841cf90a90d4a354435c4c17a15e3f6c1fa8fcf04ea36f402a80c71cce01a47b680b11aaa46fc3588c17113535863e78ecc982f013c2a3837326aa091460b8d5f9d9a112c6854d559eda35460c6818f1e92234c78b4d498c6a453c3454d478eba1fb26a2d1151fde10aa307c60f001d350632890169a7f132492a400ba4d6002c8dd40bd817a1afa69dc15d18ad34d673a910e9a570be439143038e460c0c33d4171899603cc95381ab02e134a626d82f7206249249914d1b817634a256dd0c10af924c6458924912622b6c0fd453981f2396429c4931926207da68cd3e1227934567f8901d043a383a4e3d283138e03cc49e4d0b8a8e0dba66ec9a701fa2b2266bc13d17cd324601980be98f711dc87a4beb81562f76042841297af0fec9814b79802e46aa5b9c06d22bd2d5e5ab8b731b3e0e6c6d04b73873a0e7c7c64b579f0e36741d38f88951f2de45b940a3a11201c40514a55894213ba528c1e903c62a3a37cc02b0cba196c52886f90d7e0c6c892871b107a24d488a866d0cd615ec9f48b568df3197c32e8019005200ac8538beb0df229525e1d2e90d7d2946528802b15c6417c2bc821318b62a741028b1095c715ec58a4a5194a2196c58b8ae3178307740074ae3a3221f047228a9c9483199c82d9198941306c48a049cb898e03e423f913f13531c843b289a8866b0b9c19a49c98c4648124d4c2a70bee4c02478c577065122465ee8c91074e0e6c6d747d39b523e9c1cf8fac8d3746cc2a385df066e444c66e81cb01521ec40aa8dbe8d0334fc6a282191a8117f62bd85fd0c83003c58a45fd83ba032c2bd80110aea2c4458a91bd0f821c8489b82aa8b13191c8c8862317850cae179888c823b01dc2d6811d0a7e0cac88a908d06b70f04056809b0b110cae2bd82ef023a151c065835b0af600442ba9167179a0cac68c85fd139626a443a8ae917ae08746cc81631b110cae1958bcd007e19742bd80cb0aea186c04d83c11c82190491d432b819615ec195809b078248741778bcd1a9217f67eb827f84fe3782195c11d0a7e01dc2d6832b222a42341e080ad0b1302ac571432b823a151c065857522ce15ec8d982eb0656223455d8bc916d240645e0432b98c216b430d85df07ee104c37c911319723374840411d819615ec00885ad001e335c0a792d3013647dc08e903105d63524195411d8b5a335c0a780cb0af60044969809b23ee1eb4055800f06b6162400b802702560bbc082801d023a23c21adc57b00220ac6158802902b50ac698a83c08007403481290011d063e040018f5884630ba431c82f28197032c2e185ad0bc60ac40658cf70462151c903863519de18f410b83ff0c0e186c2fe82eb06b6143c286844f08da4e1a2fec3ff0d02373c2788c3b236617f2158c0cb19ee08c42a392070c6a0ffc31e8cef22ce186c94782b105d61a0461d91b324f11a0632d850d09c638ac88a922085634a3c903863519ee33bc31e821706b6143c274812910ce0ac21adcdcf09e2100424a8061270d08c6065851f19ee33bc1ff91670b5a152c00792d3096e13b4271823085630cfc4a54231a40e18d4677863d042e4a3c61d8413018e226c1758217046246cc11d8027271a04ac158844b06a72f9c09e8b32856304744d3899313ce274c50481e3070208147ca40cb99de196c2d6861b06a64e6c014834d06b6152c2bd83ff2702482c25b84af09da32d4831909f01964e649429382819733bc410812b007e0bac55591931ca62c5443a8f7b0562032a2f3cbc1179216d45e24475950206c411cc1e903c6290203cc2390ae618fc03c434b809e0124135420d89ba48bc9e88e4d084a3f5203cc07906ba) (q (ReplayFast.packedGroup 6 0x260d38fe0800f033c0038bad0002449a003c001224e354c01e8ecd1b7a00cc05d80650d4a1aa40678fdb0172399c0038f17031e0022003c0070172399c02480711612033c7ed80b31fba0fc41a28d53007a3b346de8033017601943528743070e18bc354805b08ca01bc0008ce919d633b4004818d017e06447a48fd701c6490484482d71fc61f642a7802d037a1a3406880d31a06107a004c07101663f741f8805b00de1ae40048fce800f000402283fb08263f640598fdd0a1e001a022cfd901660112067c0b31fba00048578fd9019e001a06dd31709dd033e20188cc81670ffc0678fdf1eda00f476680e901663f6c84192a109423d243828dbc816736f40678fdf01b63f647b6803d1d9a354c58286a50db202cc27d85650e623d22059cd53019e3f7c06d8fd9160a1aac37783ed00b63db40618077007a3b3400080b3015e09b4086814b1e910436035818d02c2346a074c0db1fb20e5466a8fda81b7058c73380b9019f043401e8ecd02e63f641ff814b1e923f840678019078236f425083a50e0a3db2067c1731fb2036c733800122a2057c7b6803d1d9a3f840a58f49019e354c69286c701d105ce06d8e6702c7000467491e11d4a4bb469591f6829712dc0ce8ff5005241aa06dcfe1007a3b3401c8f6d016a059c05c80db1e9212dc83f8fd90862355478b882709f6159206dcf6d007a3b340b380b91fc2033c0c680e90d8e385406d8fd90dd641fc8a6921e823712dc158411389b20dba05ccfdf017200f47668d531b7a0f647ec811310721a9435683cd0db21d847ee8cd51fb60fb420684fb0aca0ed47a484a120963db2089cfdf175a3354467410d87ee000446640db807a3b340b08fe101b636f2074c03d1d9a1b7439840db807a3b340c68e171fbe02ec3628fd9215e41fc7ed84a1073e1c12062c4a120fd02ce01e8ecd1aa606840ce8f171eda3d240b08e1a808b162c7ef403d807a02cc7ec80db018a3f6c1fc909b018a3f6c0598045007a052c1aa924b21cd036e0d98fde806f00dc85440c581663f6401e8001228a399c6b18001007a451473380451fc2052c27d8d53018a3c5c22c8f6d1aa242f40c940c5808a3f840598fd9007a36f4899826e816701147f0803d1aa642bc7ed80b31fbe406c73380c51fba36f40b18112818b42bc7ed80451fc236f41cf804501663f7c6de803d2036399c8578fdb009a3f846a988390d4a1aac64a86ef0eee0314216810d01b6037478b8f4908b2046a062c0451fc200f40a584fb1aa6124478b80db19760312059d0af016503161268f48816700f400080b3069a3f748fb8c1681673f6c6de80451fc20e6c05981731ccd02ce000803d228901160598fdf008a3f6422580451fb200f400091f7147a031473340b38a1e052a022c1b3007b33b4674814b007a399c000804524a500f60a584fb007a3f646de8f6d01663f7c13a81ba81670d447a481751eda36f401e8fd90296136c67680b31fc2112c07440b38166057c27d8d53000242bc7ed839f10721a9c35586b10dde06d40c88fd707f6066c7e6807d80fa3f3a1a8cf6d1b7a00f47ec804d029613ec6a981930dda1aa441c82751c3a3f841cf8fdb09e615d44e14275a15e2eb2074d23906dd00f60a591cb1e2e00f40af84fb1aa63db40c78d4d01d23f3a137cf49029613ec6a983a510721aac377824d83263db2124c6ff0f6d06ee6a988390d561bbc0dd4009800200241398fe321123f5a0d9c00107b24514733414b8366052c4a18fe08367052c24b414d9ade15f20a5c14d1fb642bc0a58fdf029a18047ed41a7874e36f20a6c14d1fc2052c7ef839b02c62c220b9cd5310721aac3778f6d0a02064c7a483cd1fea3f720b1c45923963c5a0a6c44b1fb211240a58fdf000233b424e83d91cce01148a292370111052e0008d08828b4dd44af4113873e1d2441c40e9848a09241268fcd19ce3e42070d0af1fb5037e084810501c2113a01aceb5128100c63698144800f0f247ef4001800215841fa80b11eda02fc0188fd91b7a001c40e80370d4a1aac36c86ef01d23d2401a8113036500d601a8e671eda03a47a481611d9a011400080df02960412074c0311fb20fd40a580011fbe03a465d858a806b00c47ec83f51eda3f7c04b80350b15052e0a68f4902be00c47ec80011eda02fc2b083f5016236f4003881d006e1a9435581b30db21bbc089c1b51f9e13ec19390a11fae1284089814b01aa3c5a0a6c0311fb200047b680bf0c1218542b083f51fbe02c404c8ce91b7a001c02a881d07b21aa4733835901023f3c39792a11f9a3f741f5826e818b0f341a68fdc817f06440c78fd702263c5a01ac1670f4500c67b6814d0092000444d81cd24c1001e00086130c12025c6748ced18fe3882000c1631fb2069c7f08dbd0062399c7b6813f07ea3f7c2808fcf00aa15840588097012633a4676856b1fb60fb41a88fe304ea031400380bf0eba3c5c0008033006a1c2c35c81291d9a3e447eb818d01b60b5c7a487d91bfa12d40b9435187ea3f7c2b58fdb07da069c7f08dbd1eda3f3c2b0809b06a242a400086db1fae1a245b0871104151b6e02a870b1a8d0d461fa8fdf0ad63f6c1f681a71fc236f47b686ad0ec21fb20b1c1a71fc236f47b6813f07ea3f7c2808fcf0ac20d6440e86ad0ec203141e48fe30db63f72018cf6d1b7a00c40d38fe10ac2) (ReplayFast.packedGroup 6 0x16c0a692690256003c8fc813d02f716b40078547005a178c28693811f1e103c0a692690aea15ec56d808b0a1e1a4c19c81850152068494282ef0f66113c2368e6b1c1a0f440bd41858b5a4f642f1414d8cb61a4c35f412b805a16cc2d68f8f0af6178c207805b0aea1434934812b23f245dc09ec4e902e64b441479200825716b42d985e30aea016c2bd8409005a45dc274920102560c44345835d242904ae5ac8b33070a2cfa02dc5b30b5a178c286850f081e15d42bd8f8f005a4e0430d813d05d600fc5aa814d1b3613a425292010006001c2aa90091efa40bc9cf8327204649ac7ff8581040a2aa2001c5750af60a2410b82131042005c0138389108641ac0958c9900060cfc02d894a829b16cc2d6857b0aea00b409e803f05d6178c20785e709f2143c0548215094a0534433413d8b6616b42bd85e30a1a143c2078575005a186c0b98011030a13e405481a303420c0c09e8fcb250a08446588260827b12946ef8257001e2d5409e8be6830b16cc2d685e302e6103c65685b30b5a3e3c2bd85e302e60044286840f0c362f5c17d8302827b04f4070c0e1183105ce27493992401058e562935314c104365ac8b011629038628d80d3183630142ce85b52581034e314862f183501f62ba802d0b66241c0078b5511b6232424288bc80cb14842a5402d8a3e363c836806502c6011c069802d03ce13948d8402d80ca058c30d80d3248e16b428f804f0bbe444c38c87ab0bfa104499a81730aea01f40a8857b0022072402580470032005483683911b1e126c2368a71005a47246df8ff3040e239c47288ed0aaa20ec37940d382c603848e1407d80ca058c02380e11b1e01f42ef810c80fb01942bd857516aa16b428f816302e6004402380e10032005483683910c36444c3d585e30782102492393350e32034c03e869b05f501f68d289df13ce01f41d4417382c6019400c851f20da186c67b85c30f560f040658719248d058e032857b002e15d428f85ad0a960f6c1b6846d2875038603281f30a3e16b42a5804904c208d4007857b04d6464c00c8d8d147a186c32e8085002a15d483683911b1e34dc16584e52872059407040d394ae274c03d8ba10b5a034c76b40e989a239c2032c0e900ca15ec2ba851f0b5a058c94780111d4e05cc2fe8595251a47040078a5713a601ec0f186811cba087472f417381d215ec0b1928f00223a9c2d685e31b1e0324844416380ca363c20885df22261eac2fe828517ad03a60328d8f01d210442ef87ab19722f5c2fe414b840e246a074c5ad0bc616cc947857b0aea2c542c487bf20ce4c9458b40e18af61902032c57b01c249dc070857b0aea147c83683910c361c8c287806502960bd4074414b8b5a15ec94780110bc6363c753810d8192171c27291c280cb15ec070850f251e00442d685e30aea147c6c7854b021a019475380c90b8e139441887ac80cb04342bd8575001e2d5428f80e10a1e186c391906d07220bd48c9825900ca047e8048fb3043e3792086c57b0aea003c5aa851f0b5a152c070850f251e00440f3906d0722363c32e861b09363a8c1b5843f069246149348ea7019200b40b2807d056903a62a3832a81c70e0459940e18aea038428985df22264a343d584110af6147c83683911b1e16b407183bf09ca02bc65c80e90a8e0dc4007922f0f9e0d4a074c51f2382152a071c5df0f56444c30d87230a3e16b4a1c83c10a96095c90e40e18b5a134c07080e30f56443428f857b0aea41b41c882f310cd038e26c84d30af615d428f906d072250bc2a387ad251a11b45f340e189a619e42bd851f20da4a4419b80e101c6170c27c40e38a3e41b42d691131f1e49aa070c30d05dd034e00a80291fde3daa068c1e903c62a42067ca0d140637d44d3403983d200e2066c2d5001902fe5ca8c3d035a284205dc62b082e119c32a92b31ef21f543eb90f70d460644061877307de0a04066846081730fec34940b5830a29a466240b38c9645943e44087840a001a03ec9e70702274a032c0650702252c0d48b6880cb259c0d48b7c80b715d4482814d251a4b5c49540559bda087480740459b0e37b201ec3a5074e3e942798faa8073078c480403789b603c2002c2150c760012019cec31db2087c6ae402d833a3fd42e387aa8013101c344889c800f3db40598fdd000e0fc47ed83f300be3f8a003c0091fc6001c7f0802d023e36f2016c02d1fae06440038fe101663f74037803d1d9a36f401980bb008a09cc7e74009805a3f5c0c880071fc202cc7ee806f007a3b3414080091cce00e405a80371b7a011602a8044806f00dc7ec80071fc2016c6de4009806e3f64003800119d233b403280091fbe0feca128bdd203501960168fd7050206440038fe101663f74037803d1d9a36f402a80330176011689590a8806f00b47eb82810322001c7f080b31fba01bc6de8055074a02ec8958036805b001c7f080b31fba00040d1802d07f649ac7e680451fb20d046de8055074a02ec01b86a50d521d041e88e6700e242247f18b73010e06340c784a11e92066478b40459b7a001c7f0804500b70e7c0704045807a3b3401981a3000200b41fd926b1f9a001c7f090a90d4e1ac40228e6702ce01f2022c6a50d2e068c00083fb24d63f340598071284a42245eb824510aa09b4117402d800e3f8401e8ecd1aa63f7c2808c911b79)))) (q (q (ReplayFast.packedGroup 6 0x3bc0e340d581aa2494000892b031a247c12f87c10eca070c48e891f0e12246a0e1c91f01aa249424e892b001e07740c6825f0f821dec39082ab054a03bc2f8922f124222d40e140d59256247c31282e3075206349bd849d01aa23741768d0e81ab247c12f87c105c6200c3ff80d5124248bc07781e926550356156825f0f821dec39090590d3e4be420d845f1d220d1466980d50d9a453439882ab053607bc34843a98c4a138c3bc89210c8e324c3e088f5220a238426292e485c7247c312891d127e19243e0876505c50e1e28b82b703d24ab21c2c59d0c42195c2c140df81be115a1b8c2e718c10d4648d83510af2240c0f488fd0a6207dc2bc90eb070201741adc6511f65017631783811f8636bc1d282b500ba08043c8879d1c690d4630c853106a213642498359010a1d3c306844f268224d40f48c5886b3136429884930af218642d7891b200a0dfc5e386070c1a184430a84250846194c715815b05d207a41aa85df16ca163c1ac91d50f7a037c8e588ad002e098488d871b05c90d66298934117ca406c71c88e086ab18644488be518190d4630c8351010a14c448d836306de319a1a9c935071d0d4648d891d11c20d9c26780fd03750d062d084c91af90cfe3c981e91b090cd602685bf020a4d0429e93f48657124c26c860d1c861d8c8528cb2863f124c31a84e9156e4bd4188d39924e10bc632e8f0a84f717fc13d42d78cbe34d205bc361016d0b56244941681cb138c98240e181ca0382165c4c123690b262458d3e8563166c178428f8a3e14aa13dc60d231509d617c827a84e7169c59a416b81e6132c0b5401f8cba197c37c801e84df15ec587426d961e242c55e8001156a15ec0088abb133203cc5e0831e849b30e4572422f8a8e47dc818420d9a7e175c58e41f59042085c0c041359e8e36546e3813b026a35648e28d7283a30b9c50e41c9974636aa0dec51f0b521fc490e835a8377168421c41b58c3622220d9cbfb269e48a20d3c1dd01e1064e77186511ded06360c681a716922f0458681a71692064c0d98b450c4619143df876f0f821c8415285f721ea2caa0d9c5750319069e2bd818c833719446e94193831a4de42bd8b48832307a414885dd131106360cd819303222d245868b4306c616840f4853b0f321d442bc8b45031a43bc232892300c60eac1c08b2a831b16841b18b4b03d214ec3cb865515f61eec6c88e650cbe06320c9c19116922c345a183630b42196c0c9819b066a2bec0c6c1e90a761e6c38187290556248c03180f9044a2c7414884dd0319066e5868b43154606661b185a103d21c3415b419393662c345a183630b4207a429d879b0e5244e41554191847e2d0a0c6d237145d06169ca89e682f74ebc8614151813a2744420412ba6b61f02090d2b92681038e17b820c81a7133404fcee71ee6463a016c1d12242098a000c00109c600b40908ae2805b04842bd857516aa038c2ba800121d615ec090861b0b5a3fac04f802d05ea0bcc37b8de4805b00b4090857b013e16b4095857516aa054487586f1153201ec37b8d4a813f034c2bd8121013d034e2ba81210af62d54069851b0b6a15643d087e725dd054650689d314222c044f3412b825605362bd80108243000427185d5000204840a6857509c616740a88657030a464479e817b0f7d06164f08961240505ee9ff90670cfd05360008421005a04f4a238f5a827b151c007412b89c60002090c00109c600040908421001e07742ba854702a2492c79a8f5a824300b45cc802d001e07748cd8f1a821b15d465e83012839038615f81268127133494e880706c22c2202dca0d076e27ca012c8e323fe24f2004c2990bf1000e1b08c7c800300b42d68575000213a42ed84f50af60004274802d034600248d985750bb6068405490eb00b616b42f1850d0006003c01f87e50a8e4a147f987b3089e2582001cb55012603847918003021a23da001cf8b064e410a000c0010b5a01f2000c5750af60024012802d0b5a000c2f189070d0a1a248d9800105e60b7ca0e8106800300fc17592bb000202f65aa82051555000e01280090af6196c2ba802d0b5a186c287850d02e648048408e2b007e2aac1758003010e2d5204fc02d16b1024e5c88b87090a2df203ec7070e8a178a004c57b001215d45aa805b005a2d6428d8b3308fa2cfa004c07d0aea00242ba807d097a00b402d803f0fca024c616815126d64662049c00f00fa136c927850d004a139c2749399236101f601693810c86024c0088c5f011602f491c807d05f5024e016807d007e15d40078643004a16b427384e902e64e64057928501264b542f140939fde4e0a03ec575001e009401685ad0c3647e403e865b09ce13a49c4924f0592241c96880af117e0a3a03ec575005a05ec2ed8706801300b42d686790a1a0cdc00485e2804b15ec2ba8013004600940fa809e804b15ec03e85750b5a178c04f8f530a8e143c0ee802480fb028404e84f90af615d4049805b00fa0774441812b024245ea095c2a50bea218c4358f6110f1016e02d80a1013a13e42ba865b0026008c2d985ad0c36178c2bd850f0a1a41cc04f81dd0a8e07d4012c2f9004a028484d807100e6220c09086470f821c8415580ef10562dfc431409f813e008c10880250142426c00788d9117a0c74451405b8b6600b49c085ad0bc63e3c2ba840f0a1a) (ReplayFast.packedGroup 6 0x24c466b43d9a1de4c3c1ec43ed821232041f683ef173a483c55c43ef80c611dc6b443eda7fe320448d891512ae0a641b0846925310f6604f8109040d052e1c6814a878731e4629845918d90d1e047833719ae100c461432b8c32196c31a8898852b15e4109428b824e33f400a828a82d3241c86d40e38aaa411a047c57901c5006e00d81f7011e3b1c1ec8ec4811f0254047820502d104ee14a8e9d014904d61c7911725b5038e04f8b09068e038c8778063026a0cac10280ef21de04ec1098027024e081a09dcdc702763652195c0f3133904d65848063068e038c01990ef026a0cac2df838f16f2084c1e18205133a2b3424481ab1b410f0e5848619079a316c32783348657018c30c8d69189e12243278acd040a35649798206826b2c2403180e3026a04246b48483163104d61a390ef026a0cac50c81e305560004392931b159d0cae26c80e321de261c56983c305561c943cb933906550f0e26c80e321de07a4195cacf065649a209ad0ef006613645848063068e081409a83c3003e0f6a1e1c2991612018c1028e510002080a1d5c1ab22e50d1e58490ef068e2b42071d0ef01c615e45688b09068f15ec0cc8c0e840707a4101425f9e8e142a0a2c34723a64cb2071c54d0756038c2a690ea81c700cc877814516120bdc30c83c3218248dc12f836f01c6193c09043c3a1de00ac10984dd09b6250c1e143d18af60dba1e1c57b126a2f9a1d5c54d028a2c241c783ab09ae15ec019854d161205141c783ab09ba136c4a190ef0c3236c41c6864f18762b041e68ab1040a37fc1b18ace87570bdc30c90c1246e097c1b7934101c5097e839838c828b0bdc877865d0cbe19ac37c8c79211a4afc64d8ca7028900ce1e8908704be00cc4a18bfb09dd097e1d581e90af60f4412f86530c0e421c1e18e3724964c4c08481f71d910f0e0f484ef1dca3ee45fd88b124dd0eae2bd8b0f078647b487783ab159e244c1c0847721d640ca1d5c3ab07850f462bd83d1161e47b488b83c3262607dc1f689631e8a29b21f6c1f70702460c01c8fb287d7296c50a43db85ea38ea1e8c3c30a2e0d7412f86ca879f448c19c43cd94e233c41d2839f1fc90f261e49051209a0e6470843c9879241241cf8e0087930e5c1d28e08878715ec329860700660f241e7825f23da421c87783cd048a07dc1e18aef187e034414c85a319c2424a1e1c655048a296c57383c306090f3e25e844f1a7d0f368f690ef154e00cc0c683cf03d247b484383d107b611cc4c083cf03d2097c99587e31f3a1c9c3b583db11520f2401991ed0ca61a0c17e8bcd079a29821edd1ed165d0f467dc88b104be3b9402583c90ca6181c96f43cf879200cc12f865323da422c5fd8ed126a10f365fd908a879300cc12f91ed21de0d74989857b079207dc1e68a8b14de294c0f4846f1f710f36989857b03ee43bc8f6825f00660d741e481e30e8e2c3c7dc846f181d0f265708c2f15060a640f691e88067194c303803309b238dc2bd837e80674c4c71b81090af607dc12f8032878716842d2857b15150ece1e1877c84bf097c1d991ed1c6e320212fc3b304be194c077860723da43bc229857b189a049c25c8947033225e21d9c25f075747b48778205000e3d1c19c425f8af603bc329860723da43bc1d58e4308a631340c6812709722454487825f12250eae87783b31c6e0eac4cd43b38af643bc07c836f121e15ec87780fd076638dc4cc43b381fa0ecc71b89a2876711a41b3902c875743bc07980fd12190ac607e89a283eb43bc2bc81f517cd0a76507909a845700040fb420383c629b20e1c5a11861010e9bd820307664dec2cd893f008611946b5835d03864752021c93f26f6080c232804317f60d7491780ef045637cca158b08845711e404f404389860eac9bd869d07920f3483786470f821e4c99c804308ca12f43df82b10f4a0a7423c88ab192608aa14ec7932672010c3d28cd9102a08ae14e83cf04550f36601847912dd0f262618b6e87574dec101c00126d1029e3fe91d508460dcc0ce8049014d063e48385e2826f2f9c15a8cd7091e1dd43a1913b109504c61d48137031e04c410143a99ab6355c10f821d1d7d063e09b930a8083371c6ff8d691b02353c020818f0d5e200410286fa86b3368c69c8f06868b08646d6431f86ce14e2176c0f908710b8e2d083690a761e6c39482a50be226fa14dc46f0fa9089614880630362089487091ae83df145c4b9409f81aa15ec492809f031a017449681c78caa0d0204fc91b01aa186404f8001124a0d8c0e384bd099a1344261891d11c22484695924311ea03bc3a341c792360004492836300ba24b432a80d5129a0d4204fc929013e0004492409f80ba24b406a836318961e4483392ef038d01760f7818d01aa201400089251236027c48e8493123e15e449390eb063e07a402e835903ed027e0f7818d01aa246c000892509c624842608579124e027c48f41ef853607bc493429b8af203520f7c91f03de249412fc9ab123507be2bd80d4838f15e449340d59256071c3e4878b01aa00040c6937b21be246a06ac92501aa24a4495859b17d1035649280d50cba169c12f863f03de0cca12fc5a70cba24940e387c10f26249c45d88f503df247c49583e10d9234c448e40d5838e1efc833891f01aa24b4495890911ba4d2448c41c781aa24b48c8892a8387)) (q (ReplayFast.packedGroup 6 0x191c312886880d701a4045877b00d601bc04681c510d221cc00784ab10de048e2a381b2811b01a40ee800f03d221ca045c06910ca37ec034864301a901b6084861d04f901a6036886f011a21a4035806f0836022c034816d10ba06a404f406d82462214271806d0319048e091806d80da05ac4148cf90dce1e3c4348faf100505ae045885c82471954440806d10520634000887310c215e494d8876811b20a4036c8810116023403640939e5639c2036c85d0126063441f806900da027c0d8829103c6093c8d740f587ee3412049c295012601ac034806d01ea06740d181231c7a32bc86d84ee81eb0a5404993bb211618640378069191e048c83592650dbe009c30b84f100d201bc0368e6f015a101c201852910ee3a141088e6881270be42d790530126180c785818d01ea1e1442e88651da6200a07ac86f219e01ac0378cc0812705e430c8d2b0125023626d808d20ca024e91b8603197e197c049871b04861afc05691808127180c037806d01250236037806d011a180c8988093990633fa046c08d012620fc26d886101ea1c4c3c693610af221cc8c7887681eb01a40368c6b000221ca049c803012621a423b8860812715e4430886900d601a443b90eb07023a1c0bb8f5c811b124c4328803107e0004034806d01f2094c439408b81162204002849302d6023417b809302de2112049c06f00da4194049865f0c06317464d8fd305ad024e26d9236811b022c440817102d60014232809305ea0232049c06b00d2208c3fd80f5108d023630c84cd03fa3fac04687f52212205a046c06b00d203e435d8093106e02343b640f581ea06520b8c08b11020014249886482d700142498865000a11940b5824510520bdc0b7c16f099a07f49fb416f80da180c8988c5c82d7133c0b586e521921d9c07e8dc882d701ac0348194811b1b9c0ca408b831a022c440886f100612fc0fe84bf00de01ac253806b0f021b9c0b58869000a01bc0bd849710a620a41b884a8811705bc4408171053a186400286510c9a169c028806b00d2023404582c11c7e455419c42c180d201b4736408b879e022a046c5a700a201ac034806d011a39b480f8f4c811b169c028865f0e1e0234054830d0a920462046c70f0cbe01ac034808d10be15240aa81191c7e207c0f3408d80d601a45118ce50852005c0aa808d1c7d0a76716800482e305c40c6806f00da20a443d84cb0b0e15ec439417185ee186489a827703f905be0c6888102de091414e882902e20b04084806d10a63c0c1738bb50e1e3b52160c6190cbe108442988bf05ce2ed44a98c9682e320a4034817110050a7630c82f726ee44d20b7d3770c320144414865f02de13547fc883e82df132c0358069058205bc14e86e4858303cc07e880c853b1d9c864800508ca4a9415385f7086a21640e88844852b135c32f9236851706c4918427789920632009c013220109ae185918884bf0c4c2d78b9e80b7024402d89d313f6102c81a421991222a3c10c821b17ce300415a4237a38e09aa107c2eb1cfd07d601585ab0a5a08dc097414b8cea098c33a937f04d504be2c8912d0b2904a658a87e5162d049e4ad8eb2820733444bb40e1802a009c8d440b589124aca053c211250a0e22047c2c101b1010616488791106272443e40338cce1ca415581e3146d006e8d0833a800b15e42bd800506de001405390ef003600cc4a18c79011e22c40fb926f07b6081c0fb8245000a22c493790ef014e30ec10a84a51b9e250c48d8ab107f613c46888da109ae0102047d0ef011e029c00d8033094a30ec05a40339b9e04a200dc0a7000a34fc047803321de18644a18c79020649048cb80e1024e0a2c67e8c0d004e00541f6808d138e084c00d4103800a040c45881f7126a49bc0a2814a820700cc327808f014e00144a18c7921de18640fa8103071a38941c74103928634fc48d8b0f03d23c4c7df8db5022e09dc09783ea800b15e40818005041e4b7417b90ef04be108c04784dd257e0e3c66b420f800a43bc04782f709ba4afc10785770a86445c1e184a8841f43bc1078c8d0529083e2bc8103000a43bc04782f709ba4afc88b8cd68207001426e8103041e151c227420f8206001430685450951040e00281f717ca4b743068f0a809f013c84740b9950200e40d58094800b029c8778619017219ac26a84ef1ea2083c0818be30ade0014478844311be0e32107c0b900661864335867921de4c3c19b8cdf020b081c04f4103806602e405384d5214213bc33c90ef261e203c1a340b9814e02e42108f5109de108c8778103131a083c0828b7908ad040e05c8423084a183414e83db02050a7604790ab21de4c3c66b4105811e43bc98790ab19ae2f8c2bb85d9191a083a081c1f70716151c22b40b98172023c877930f089e1d8c228810502061fdc25d898707fe3fbc1bf8d331816335a081c451089e029c30c908b09de196c19a40b98e2e1d8c7f38450814f0f6426c85130172029c1ec84d900022adc1bf84210e8902e605383d909b2023c877940b015202ac0d1829d236615e400081f7016b085466b40a787b2136430c82f71c66029c08183f1029202d4063808900a23a7c05c91b287e30bdc30c83d909b206740538101221e4ac2053c2f707b213648ea8e4303064f5430693a9014d0f6604790ef0c320f6417b84db261e15e4000825f21d6) (q (ReplayFast.packedGroup 6 0x1ac29f92851fde445430b86b70856026c082406b80024e6401080610aea035c012863d0cb6186c035830f117e029c29e8c7f021a0b92035c02500024e6401080610aea03ec2d6806b008d029e0538be681f7008c8b581a481af18f4000857521d603ec2a3861b0c2a077401080610cb64e64006938705761b8406b815081f7000401080610c2a196c30d85750c7a4e640068be6808f4e6465240258c7a00042ba90eb004201849cc8d3f0cb6186c18b86e10bbe13b40ce81a115821ecc5f38547071203ec1c68151008e081c0bf802482d300040108498820b16b40008105082613b40c74105804200042bd8495012e01ac7f7810482a350bc58a4105813e49bc09282f30971035e01080010af601840658d3f03961984906406b81320084000857b0aea0c04108806101ad01961b58064804315ec04380cb0b5a00042ba8ba70042041420288df0bc616cc1c58b0b098601aa082c5ad0aea016c010857b0002003c2a5849d0c223ff422982f312750086065805b24da15ec0438001020a008473091e128324282010c5750b5a2e9c62a926d0002003c9b28b5506ba0084100928d02a205a49b28a73150e2a5432b84c916ce2d8a0b4cbab1a861ed41cf82911ce63fdc1258fa682a3198c5b48a57176e0a4411084c90491008600781510cc62da452b889b0522078c1758fa9173600848f54151863a29cc5be81e3023f0a443e941058af6000424e406b9612198c9f092af00d62d52043c5ad0c76016c5d380cb0c7a00fc31a860700024d94936810509aa12ec92086871d9e0bac5aa8087000e093408f8381040a2aea08fcd0d1e4a4bf455d816917650416065805b24da18ec31e86350c0e16b45d382eb007e000408285471ffa493c46f820e820b04147da8de7043e402a082cb55180a47ac1c0811e80d72c245e2851b00d5016e02d836d0196000432d861b0aea15ec29e8c55001e075c0a886070c2a108421f8f5110ae220ca09821513a20684082415183ae15ec000928b0af6016c29e809f03ae0dac1b680010cb6186c13e8679088e0b7431e861702a24a8a16ec2ef280e12e213ec0010af60b740ebc05b0aea15ec62a85ad0fd20dac06580010cb6186c226844508962fd47a88b79066a084431e8a4505de505202dc5ad0fd2032c02d84d5084248a4997921d266503ee025838880b70dc42ef80fb061e15ec02d82ef2521016e07d83710b9e000406585ad0af644a432d861b0fd245d465a833104fa2cdc299924f03ae016a13ec0fb0b5a0dc4000815106261fa43f093ca81f70dc40008f510b9e0ecc27881a10aea029c07d857b0a7e0cdc33c85e90b5a1fa41d9865b0c364b3c13e40fb8b5a152c309857b05ca03ea1d9c5ad0fd2000406583710aea18d493d8b3703ae2c54000838b893a50ba0ebc04303ad0e2632d935686fb428465243718b5a00041aac8df0bc5075e77a81cba02636ea065c0010a3e33dc0e580cb1dd6470493c93351ea1032e2d681cb198633dc1b680cb19ca009c0eb910d0d0e27120e5ccc319ee147c1aa8eeb03963394065435580020df21a3c00f037a404a185c62508c50b7e4c8929314c50b5e16a87c10eae3cf47d042d585ae0b5400086470c4a464411f8c1285af0b540ef864a85ab4dec32542c983ee03c205dca410bca17c48be406980d202ea02bc06900ad065e0348196858301a438e4295880e1a241054259a056151c7db4253803a027a0e2c0010af90656273800a82d32b9456a846f157501762d18534807b01740f4803d1616065429881f70af205a487581c504a611dc031819116ed094e499895f05220e047d341c5961615e402e81e9007a0654875853103ee05a475d8253038a3f0a129c05d0a6207dc0f48ebb161615e401e819521d605a43288fb3038b0e041488b76832b0174526819511fe194402e8169147e07a429881f716160c7c52e84931ec606c453b419580ba29340f4853103ee2c2c47f80631b6900f62bc816900ba2c2c2988b8514f607b40fb819105223e8c3288ebb007a1f4a0b4c1690626093a0b4c1fd0af205a44e88be300ba07120b4c57900ba139c0ca81690822093c0fe86891485093e0028651067105a6968884102d10716298816d83ee226a0b0c2590ca22d5a03ac6511119017603a805d02c213a458582450a6215e41a880e50c32196c042863521d627a4328838d066a081a02ec29d00ba4f3403a816105d20aec2bc8b0b0cb614c487581e90ca20d5202ecb0b0c6a1ccc14e825303d207143cc878b00ba2be416a818c82cb41c49d1824280eb058429881fd05d2237c0b9807500e23ad41304161a10e05842ef90db0346469a0b0cb0b0af218d40b0816d17c6001c04b865b0c3243ac0ce81a1049e4414446833523ee00740b282ce82db15e418b816c84a702a49038317217d0586947853102c2093e585853106de15e4875888c82c32c2c2bc86350cb6186488289e921d62234626833502ae21b400e8259146a058447441fd8ca200120e2c5a106c6321c9288c2883670014938419b8ca2381a0cac2e7061e05b20bdc483063d05e6249800482e3018c1d7833f0e9505be00293b482db18d416f8b8b020d05ae1028a9b03d23862093c19b1bb9040e07c89a8811b16a43d584af0cf5022e88a8fef0765021e0438ad480df0bcc0848103024d01ae5d8847d178901a6034806b0f82) (ReplayFast.packedGroup 6 0x19243e0877b0b4e106430285c30b1e03de1d884a281b3022c31e805b019600fa06bc5170a363102045c08b01ae032c31a863b16aa18f456482050c3e009c5fc8a650a364d4c3928bd3065d035e04586350c762d5431e861f0196009c5558b3305324bc420b8a3716b20a1c9a940cb804e032a045c08b0c6a2d42045c08b0c6a18ec5aa85a1070d023693f8661070d022e31a863b16aa145c043863d15920a0c56a40878c6a0182033c6151d5e390491e405b811a04440468001011a003c033808b266e44549d2805b0aea041477a8b3706be09040e5405b80b60232033c08d020a0234007853f011a003c03385450fd1019e045808d001e3fbc033861b0cb60d946a292b480cf0234000808d0196187c021808d010e34fc31e808b1dea019c1a39202817b42e4325408f85ee03dc0a4408d811e023205bc8dd034e010c052408d85a6023467788410b92176431d808b01e21dfc468914305ea16bc996826704bd023677e82d28117022c047808d04f202dc3428d1701e102de04584e3117e237483e84e3031a022c45f88dd011e138c99f808b117e23749b786450f921e2c2818409251e178c8f8931e811b022c2718d3f011a17ac46e936f1e42063432287c923661e2c3448f6e814b360c552408f85ee190c83b408d91a2022e30d800f01161514028408b8116138c321849901160294046808f001d023604580a509c6069404640a589c641ea046c0cb09fa0232047c1dd1e35023669f88fb0d32466a045c4d5036a016a020c4d5084244547f7808b26b206ba01dc7530555009e03780650222009c29f81f103e60774000861b007600fc16a863d0f821c840c6804110fa2c4c59882a508160a5c41691d1167901060328111007600fc16a87c10e4215ec01381dd000201bc31e853f03e207cc2ba861b0cae0104046936323a10236732859d017500ee03780650af60234086803b16b200040c692f1162a2c9459f859d083211ec08a408d800204442bd80650f5e4bc40c68b59162a2c0c4dd8b330b3a102c23788d480bf017c2f1406580ca197400085b10c3601bc66185c31df24a3c209808d214101be037857b0222009c2a381dd0aea05340478b55162a2c0c4dd80a50f0e1e243908771054a17dc599846f21e902960d6840b26e2141c232847b167e2fec592408f800204440a6806f0aea4d143e4878b011e091c579408f9b22091c5849311244901be000818c80cb15d4013857b0222151c29f80011992095c6cb8cf71d96177c0328401051a12541c685fc80cb009c29f82571d9616cc67b857520da332417c867903e227042bd811103e600041e086f500520acc032831b0239019617c802902b609740ee849500c2439c052919306f204a2013c57b0aea000405e802705f22dec008830100c212541834027800206342bd800f162a15ec0078b330816009c05e80650dc2177c2ba90eb0af6003c5aa8001070211bc24e904e80cb15d42bd800f16aa04440008065142230f45ca8bc9183611bc9b887870f12380c3a68b9318910196000818d0af6003c0378065162901be007857b16650196000857b0aea003c5aa846f016e2c0486f87870f121d343b88b6328120d740a780d7080230aa013c1110af6003c00087af05fa009c032806f142227ec4f3840b00e311bc305406f800204442bd800f0f5e0bf4013806500e201bc0d6818c80e32e345ca87b516fa102c305406f800204442bd800f05fa009c0328575065a1cdc833806f13aa30f2037cb330e7a1e2c237850880cb2da45db89d317922c240d687da804f01bc17e81110af6003c05e80010f5e18f40a2806525e2052c013919316d22edc5e281ad1379019631e8d8f19861fe41da4027828a14f405e863d0cb615d42d8806f00ca0e3c000861b0296009c999844b2846237c15d80d8804f15d42bd800f16aa464c59983810cf205142d8806f00ca0e3c05e8027011e01cc038408f86da2acc814407180e206da013c5750af6003c5aa919316660e040a2853d017a0c5c31e85b100de01941c780010046009c14f8ab302aa3ac446f8169011e076a0b4c25b036d052e32d85b10c3632d40a5826308864a220a2c5b100de00042bd8523029e3bac308849d089e114c33c87a880df00042bd800f022201ba05ec57b02220bac2d880010aea3b3c6b785230aea084c007857b02220bac05e800682530b543e0872121c9044600085b10c364aa417a8169034a04442bd8575029a075c2f1820f03ea09ac18184df045e12745b58145025107d62d881d70bc605a42bd800100be07d4094c5b3093a50bc09441f58aea05a42d881d70bc6508428f8001029a069430d82f50e46137c6c692a903ea2dc432e811106d64a8c30b91b3058a4c4a107c5b103ae178c0b4814d05ea026c2e293ed0a82005c8a8823683af05a40a682f5000216c42ef81d70a4630ec107809b1df24fb43d58242841f4c4c2ef8111034a0bd400085b10c36104c8d980c722920b1415d9147188e1eaa0ebc169029a151c80d9030834b4c4c01d91b304f200040d282e70586042494f809e834b15ec17741a184e20b020b4c105022315ec088415181f2027a086d105004104162f5802481f719648b140d797f2380c4ef40a783da0172035c2991a7e279c5498bb914e900962bd81692732000431e80210b5a196c30d80610aea009406b80fb008e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2c5fe89e312be4a9c0d580f30e4e1b548b9414f82d219540a7818901e615ec1a089ec831319542bd8173868225b20a7c0ed029e24440028465254a34b4393414f81da00142328173133e045c0a792a482e70504550416981da0014232815b93d62b5c4b580f302ab4a9c08b814f8e4e1b5451c414b8af62ffa0a4c9f11182307a05ec3a101d9017e0a580bd18ea187430c805f18d203b45128c65072a056c63840bd817a052402f90af1a45017e33788190a1e017a0a4c0bd0c3218740a7814902b6341a0a4c0bd0292053e337805e8293187430d861901da427400480bd029e100c33885ff19aa143c06d40bd81da186c30c861d06de05540a483a307324274693850f1a7e02f40e0414981da186c30e836f02aa18640a4815b8a1e12520aac189074a0e7c68e414f8ae2087467a414b8c32187423641499a3a34841ce8c64828b24d484d412b9e4230ca08ac65118c103b60768115162103b62bc80ec822b03b42bd8b0f250e0524095811509862c2a08ac145097a0454076865f1a5e0be49ef4145968e03b2095c1450652009409541458256052452c82ad028904ae0a480ed02562d1c55e414982921994076857b161e289c8b881e90f221e6c8338729055644dc07684bd0c3234ac9778b12829304ac0a2c0ed0af62c3c45d879b0e52079412284bd022a0aac0fb8a9d028a2bcc1738ce31a5e0bdc89b41458322488c39d412b81da09bc3328386822b19dc33a866901da0454095859921f104ae266867501da2ea4583849324f904a63288fb0823b00143288677067504569b08b0e81db2c5465b800117522c5408a8129023a198c0768d1905a903b658a81150cc600fc19280ed0c4e13da094c11d004e2c3a08ecb15022a15cc16a87c10a62198c5dd8ba90ead045658a8cb7162a198c08a82d50f860474065800100222734738411d804e289a08acb150a62032c307826c81db09b402d8aac811b15ec5e74087810e14c41948d3f06ce466c0dd408793ba2c74298919b12b207a415587270daa0eac1944009810e03b469f800903d20232004c08701da002408282d50f8234fc97240ed8012045406cc105004e0092004c0d90116021c02d8009019604740768b1d15ea27645f681ad0c46482451d40ed823a032c076411d81160f8206cc575010e0ca4067808b1a7e036416a87c10f261d9408a812906ce04742194129810e34fc3718b1c823b17cc0d38536822b036416a87c90f160ca4076805b010e033c0458b1d15ea22844ec40ed810e022c19480cf1a7e3d0c07e89b481b3022c04383e101b22b0c56f82b11f35036604580870652033c0d38d8281af0b543e08d3f0eae023633080ba8117016c043808b047e04140658009240e42fc14280ff1dfe191c3e4878b251e102469f8f210a060632045c08b05aa1f243c580871a7e063483d850308124a3a045c08d004e022a067c4811e6502968f88756811b0b543e4878b0f821dec0438d3f008602342768ef5031a140c0528757079616745f782cb1849023604580872732023413a84eb031a3bd416a87c10ef61a54052c12b05a9023604582f904d24e648a185af05f24cc4652408b810e34fc16a87c1004a4c349dc8c9323e1021e0438009011a0b543e0808b273213a4273800109b60be413a8269015e492404081fe811b139c271805b020a170c90385a71cee13a418c800a8117138c045808d114e21c44268756811b000427181df02e64a3c54684cd0eae1ee41b493c6811700042718793210a022c3ab86590bda2f649618b0a811750142ee93b2810f03c411580870da20b543e084e326523bd43ab803b81e2077416a87c10e4200ea043c4e300121af408240098012022c04384e30c7a18ec06c808d090211ac5858b2f0cb213040528d6d08d629b456785a527250296004808b011a11ac06c80cf010e17ec9f383e11659023606c8009019e021c31e85fb011a4f9c1f080f103ba0292046c0d90012021c271863d01ae03b40468d83143d03b631e808709c6002406b85a10119035e06c80090116021c30f84cd25ce138c06b8f2d01da480a06bc1ed26ba1faa046d20d1b06245a004c087000218d404384e327a618ec06785a70c0a170c2c791670c7a411410b808d16aa022c1948bbd06de0e047f28d1f209215440698008811b18d404384e317be18ec5aa863d15aa0234608400995d6002460840cf823a18d431e810501b2033c57581e90229033e043865b0bf6021431a863d020a138c31d8b5501b2035c9b98bdf01164b3438f8f05019d047631a863d020a18ec5aa80d901ae021c271937317be294478f81158c6a18f4082808709c64f4c0458ad51012027a082c05b007d036600080868117021c000808709c618d431e863b01162d545ef8ac9011a2fc2045c08709c618f430f85fb00b600fc06c86490f821f0c390810515862f64922808b23f9041631e805b0c3e036432487c1007e021c31d85fb07c2136c6958329210a17740298a6081b318f402d803f010e17ec06c83e109b634ac6498a4881b318f402d803f010e138c2fd940515862f6432c8d7f2726022e0ee9085006e34ac07840878116021c11f80d9163d021e69f8087011618f411f81050c3e19243e087210eca036408e81151c9d04766898b0a822b0774078863d00b600fc2d385fb226a0be40f18a30820b18f402d803f0c3e) (ReplayFast.packedGroup 6 0xc46e803701da016c61a906100a71f243c58246806f000c46e864305de41f46308f0b24361efc833864301da0dbc24f902d007a0702001c0030526000c46e805b00be4bfc62182f50b5e3fac04291b3003e28848c08c6e800702dc02f82f511ba016c07685ab077625247f58037003e0774029862100061a844ec400380be0bd44a4803703ba0eec46e80ed000635fc5614053940a2fcc001c481000500f602f82f70b5e0b6489a801f80a615ec00f80571706015c00f893301da018c0458aaf00a605ac2bc8b84803f047c00f805f00a600f407482f701160014069849709ba4afc076857b1ff606940a5806314f207dc08b81e31ae1007e04580d301da007c56b80790332307200fc14302e2014c0028b4101da102c264807105fa034c24b808b01d2007c2548599053505c60a58052828703b4205811f00a60014232836302e1047e0698053000a119404580ed122225ac14c807912da07a469e878721bd034e02f8053000a1194074808b01da124c069891112a2257c14c8633099a1c2420b876d0e524d4c47f92ff12de28ac0d540d380a603a426d82f70116001495f849301da034c55f8bcb00c6045c3288d7681a703b41b0805301f213340028465100e1db436b808b00c6050c5948117154102c644680ec8117014c2bd805301162ce401e81e90b4230540588b1b139e399429a40b1816203b40698b288163014c2bc8b3a8117015c07680531266047c5c08489031203b402b8933023e2e0424480b1011603a426e805701da24cc0318b8500a62ddc1c0865102d3381c09ac38f222e391a08fc05701da24cc031808b170a014c08f849316ee11dc1c090eb1c0d047e029805701da24cc57a8483030d02c602b80ed1266018c0458b8500a602c45c088cb15ea2ddc07c83811aba3f441c78de48163015c0298ccb168200f40b9408b8af2014a02bc057013e02c40d8808b235e177439c40b180ae06340298579013e022c0f680b1023e04d40bd80ec826b22ec5ed411f8f361ca42af82aa8163014c04581ed0a620914249857903ee03b49ed879b0e520aac0778135023d022e045867d016213ba0adc48901d902c603c80b1013e29e40fb80ed00c607a40298a4d02b636d42498a5c8163027c076805301d20be426d8e3b18c2194463c84771651022e03c8053168200f459c40798af6014a02bc16900a7017c0748b3f034e2d04585808b021a441402980790c46066c4628ad914f20b549cc87c10f8e1efc3e187210f421dbc4b487f3184a4f1c3db851b281e13a40ef84e712da2ffc0578381125e31ec1c1841d01621574993830b0b7206fc15281eb00ad01e607481a716822cfc0459105035e01e46498a7a80a706bc02980e9034e2d0459f808b220a01e49a58d7e80a703a40d38b41167e022c8828b0b021a06bc3f98052835f03a40d38b41167e022c0868b38834f03a433e819b00222ce20cdc23f167d05562d08655212d05261b180ec81d303a404f414186ce03b2074c0ed01d22cfc4d880f3028213ec374848d034e42da074c14901d2278c23b857921d627bc1c0903300c6066a074c14102aa03a47218425239203a40a4820681d306bc07481a900c6204a0d7c47702aa05040a484d901e6018c2bc8b2f178e06bc06f804b0af62ffc0f491f3072e36ba0d7c0f306ba47cc0a540e982aa03a40d781b508ee2dda0dacb7901d2223c0a084d90292018c6f58231036a492c06f804b1b6a07a40f18b8316e228fa0dac05f18f20cd20d7c0f3029203a41f78b7682ab042407981490af6018c6b4857909062f645ed803d17c24a6a0a4c14101d21194249814902aa06a40c4caf5030f056c0b9c57b170505560a0849308ca275c0ad81888293050424981090b7a1944759414182aa27ac0a0857b13da05240e38b4082ab05245a08655028215ec0aa817312d505560c6814102d203b40a7c0f303d24f0c1d54149828200f40b4414181d22be40c68b3f0282055416a87c90f1626c459b81ad244a2ca20a0c14101962d044d88b37035a03b4243919504c90506074803f05aa1f040a08027004a2d046168b370eae03a401f82d50f82053c0a48b9714f9053e2ce89f08293132c731414181d200fc16a87c113623bd459e88b7167103a60a481870282053c59f82d50f8627ac02d8b410caa06bc0748a76830f06bc0a78b3f00b62d040008187145905260a481af829e2cfc02d8b41193e1b0a0a4c4fb0282053c59f82d50f921e2c02d8b41035e0e140a441af829e2cfc0d78d8f037a03c20d7ca2d029e2cfc02d8b41030f20d459c41698af62ce20a7c14f0282293c277414f828203b4002849305ce027c08480630b7a35720a0c14f028205561f0847115b105060a78141184e050456e81991615053e0a78141000230840888a7f15ba1f347978304829f016c5a080f103ba04446bf8001166e2b5c50d93cf030d05060028141092603b4232814f1596278c5e582990af64fac1b38bfe829f00140a0846502aa053c4748911053215ec154896d03da0d420a7c155000a03b4232814f0af62b640adc1e9063d053e2bd814e82ab00140a0849301da11944eb8abf12a217bc0aa414f81f2105c7cb920f0e4e4a5c3b58436828303b4002846502d2053c0ad8b41007a05040d5c57b12d905065a0803d028206962bd8ad882832d0401e8141031315ec4f6416981da)) (q (ReplayFast.packedGroup 6 0x234406a823f14621c0457e40a58c863ab401f4037831a016c05980370b5e029400f82f9034d029616a87c1097e08fc0528081847e00f62ce8b4e806f190c11f803f010204ac01f80811a7e08fc92680370f7e419c44f88af007a070a059c0b311a200fa059c2d50f82055c0c6405b80b6063406c80090166441408282d50f86138c00f8a8d23f902ce06c81050c864e6405984e909ce03c40fb8eb50b5e02bc9098f8e8167063402dc0d900120514021810505aa1f0402d823f220a057405982b882cb13b405740b3847e02cc4da415d847e016c50080b3171d05160a2810505aa1f040abc23f151a132405241458042002207ec0ef014748a400f408181023c2a035c4e300d6008407e8b2480d700842ba8b55004a337403589de811f0d84076408198c202041e286be810319ac32f808f1a76020464e80a30d1d030608880c103fa38da060c4db05ee34a471b8081105e091419282ef0a16006c11e826b07d2070462b815d193a316c65580c1034104ee23480ec82630bdc0c34125a32616bc0d341138ca20882073c44517a1013e07681e906c6013c6d680ed03d216841b1853b0f321d44204804f075e11943cd87290f1a14c41b782ab01de48bc8fe801e809f03b4031809e8047158c2b680b6803336dc6d785551165002e01180ed009e039c03a80232156006401590eb001619442bb856f03f2226a073c02309260f42027c50f004500a629e80b6804705bc01190af004613a431a865b009e039c092819b002a00a429e8376809f002c089802309d2013c27d8157028a13642868ea51cc2042432180c902760864098415789b6051209dd0db277a15a409d41458d66044e18a802309d215ec0898dcb240104ee5c582092591008e076804f210e001417484e9273215e427390eb013250bc20890db004602ba072cfbd073e3efa011c02322ae0882027d0550017196c005804f01ca143409640e581ca05f486d81a3001605142bd88b1024a24d4271804f0a1a18d432d8c89116224d400f80ed032a012c8ea842b02ca055c09d419583f6076c04280de82fb177c027413ba49604ea027c04f001605f449a90aa82fb15dc875404f801605140278098828b143c0a2416585f205f20a2c16521d615dc005816509ce05120b2c49301da15ec1b7807481330e34076400b813218d4130800b09c613a40ca400b88220264005413b821204ec10388ef11d61f7c4724099842e19d433c8263128a13a404c84e70451026610b86750cf21364131809909c618d432d80e502c908a6057926b2789085e10b80ed092615ec1b7857921d6143c03a408b802e005400c808b054610ac05b4221879a2f9c15a8ca314ce0e5c1a24217928a139c2748513018e02bc0028635062104de33a944082632f9c66b813702620ea407e88e68017138c31a84e909ce0984064800a841f045c9a041138226144a106c4230a4e05c2086c10d0021017e02f93e68267017c099416580be05920ffc05f06ad07d602f936c83e7017c712412180be04820f8c05f1a5507ae02f8334819b017c06641e580be431a0f0c05f17d5077e02f930683b7017c1b241d780be32a20e6c05f1941072e02f82a0801b017c00641c180be38aa01ac05f0069014602f8050837f017c92e41bd80be475a0dbc05f06f506d602f923a835f017c75c41ab80be3faa0d3c05f2269069602f845c833f017c198419b80be31fa042c05f0109066602f87a68313017c168418780be1c8a0bdc05f033d05ce02f86ce82e3017c611416b80be08a20b1c05f0691052e02f92b88287017c511411980be046209ec05f27e904be02f93aa825b017c831411f80be41ca08bc05f0fb103a602f909e81a7017c84840cf80be19ea05bc05f0c2d022e00b80190a5d01c602b864301da00040388009002201bc013808b0a3a033c32587c70f421f043908d3f01a602dc00493f31b7603a44d2935305bd03a62cf80e881a70024067864b0f8e1e8410689f913fa27dc31889a08117015c2ba80570c8601bc01380710012004407680010b5a045c2a581dd019e00249c286450f8e1e8404582df01d2083405bd293016d022e0678009270a19143e087211a7e4d4c04582ab15e2034c1af80fd0b3e269208bc13d00ad03a64ca898f0c62261205bc7c10e42058c05b80d3958e266c0f08a16816f1f1c3d087c10e420024102842f08b64d4c2ad88968117491410689a080df015c038800f1a16015c2ba800f00e2002403791151c5e190c00080ed092a0bbc433407180ae16b432180ed00e200842ba808b0a3e003c88a8e2f016e4b3c3d891c1039a331c09740b78a8e445491480b705de223205bc5df16ca1eaa045c04300ae00040388643004200440078041185a2cdc0e54071804e015e11f800380062bf455283d500e2015c2389105146101c65a98aa500e228c417f82991bb101c6038807988e22a92038c05700060bc401f4057800603b49df800900ae00dc3df906700e2244c463893680e3002401b87cb0e7e1efc39587c10e4201c457a8ac30c5a3c3c09692a480e3002401b87c1099a040a02bc00915da25f44288bf2806f486c746400391a223740768003006e03c40ee8057090e35fc56f405781e2077402d88dd00ae360c576405781e2077446e921b0f821c8402b8f37248a2b7c561840b04f242ec00f405781e207746c189a2806f) (q (ReplayFast.packedGroup 6 0x16dc7a5842708420cac00b805121b60ddc2ef80ed014b01d4a1740518042000c31a8197225e3d2c119829d052a3522010c0030c6a13ac32d85a70b8639e490384ed004241142c78229050a12bc259831901d20462010c0030c6a13b49038e7909d61844010822902860a7418c4021800618d490385a7032e4ff494780211a1203a418c4021800615ec0fb863527fa481c01085a7032e196c9478d090632067c44d40439ea242fa010c0d903a9000e06c8197008616b47678197031a065c06c80430196009c010805101da003c5ba8003003d01460ab80a5040a43ac095849500c23fb2001c043004e0084076840b01ca16b406c8157032e0d8423d800305d609645d384950bbe40ea001c0430196009c076836101ca065c0108d3f0b5a01440018e4a81cb010c01381e300a5010e0be81e902fa168406c8157269a05f415b804281b333bc06c830f0c76196c07383fb03ae0392073c57901ce17242ba814502fa19cc00793390f321d6c31d912f03ee03c40768197031a0d8c264840b07ba284c7e440e581ce18ec67780d90ce644bc2bc85c90aea003c0a281f70e5a0c3c0cb865b0bc2237c02880e5033e019c0e68fba81cb03b426a84af06de048c24a80e514d5039e06c857900b103662e4863b19de196c06c86b50a4a12cc66a817081b317242ba80e70b5e15e406c85e3032e3424063817d07f618ec007911d03ba09840df8ddf04f503660cb865b1a7e3c2c06c40e7861215e40a281f719de1724076863b0cb6226c2b1856f02e209441a780e702f6094a07dc0ed06de03ec7d28f93043a36b20cbc4e3001600040cb8557001d065e2bf84e3003e002c00784c3000205f44cb80ec832b009c2d0817c830302ec088c40b01d901f621281ca80b346cc088802d06de048c02c80c10b5e03b403e85e3032a06042be88b10ace20440708a0a832b16bc2f185b3022205f4113858519e6003a03ec0592552103c208819480b300b4076809f093e018402c80e10212018c6b4405985ea16bc0168061093e31e4067809f01da04446d8812300c637fa016c279005a01642f584ee80b300b413c82f50b5e13649a3818724b22f0c186807c805b09e417a85af032e13649a3818724b2003c45c86f9003e0bd419285af048a288401683c7193a316c64d827100b20ee48bf8d3b0581065e13c85af1172065c40d85e2832f09e446f4195a626061613582ee82a70a6c076406b82a6007a001c00300d505f60018b50824b000c0924033800600ca0b7c003175d05760018184817f000c05f415780062d520a2c00314a104ae0018bd28247000c5de410580063cba07fc00322ed03ee001909c81ef000c7ba40f180064352070c00312b5036600187ae81af000c59940d580062c0a061c003171902ee00189fa8167000c4c940a580062b22040c003150d01e60018a4680e3000c54c406f80062e52032c00316b9016e0018c1a80af000c61e4053800628da021c003155501060018b24807f000c4dd403d8006284201dc00314e500de00189e6801f000c5ac40098842007a001c0030c86003c0088643001215f2007c0090c8600dc2be40038076003c0328002807700ec16a87c10e4208fc45280f103ba0aac0798924807708fc03c40378196000a007c2c90002003c0f1800300de0b543e087c30e420a946c885f11ce1003e00080f103ba000c00480cb268a1f0439082ab11f60774004800301964d143e08721055603bc321928b019613ba004c0090aea015a004c63f00060ccc0048575000619742d580ff0b821ad4042800f007603c2004c009053e000c01b80ff047630ec0f3403b926a2d942f140378012000c31f82d50f821c8414b80ff006e08d435a85c10b56185432e85e31df2104c0639227035d002600483430005002600480030b56149431f865d016e00ec2e98037010a1ad40c380f1036a03848ec403b8b56197400780fe806f095c17c80f0801f02140d5825701e10026001857505aa149431f865d016e105400780091a7e08fc79087c90f161f043b2854d0afe221c0c685031b7600dc5f983d7086500de3e4878b0a0a140c06187bf0ede419c11f8621264a43fc14092c50b762cb43c1819708c1003e292863f0cba02dc20a82d50f821dec11f8eb1003e503c07b86b48007000c2ba8081007a000c00784dd109201c40018081001e00dc0c6842d007a016c321801f097e0444021803a801f00f40018111007e000c0078041010100fe00f8071007e131401e8053000500fe00f807105aa1efc833803700b6029401f82d50f8626e42cf80fb0319029601e8111000502060388003007a00dc69f805380b6044416a87c116b6145201fc991132a4bbc4c7403d807e000c013803d05aa00dc07680531509010e086938e807b00fc321805b006e000c01e804300770b543e087210c860b5c3ab8f3d131600ea021c10d1a7d00f601f80370006003c0ee80d70176048c59b403b8be2195c9af8a96806f0004001c0b300b600dc0018043047e304c31286450f8228147018c428007000c11f8b4e800708fc001803d0b5e00dc02d823f249a03c401d81dd116224d4040919d08424f2201dd1910f8208fc052940100764aba040c23f27ba020405d40a5847e380c4f2403d8b3a00dc11f933f1e7900de11f80a505aa1f0c01b801f007a47f201bc0370cbe0214059c6430086) (ReplayFast.packedGroup 6 0x135400f40918cbe007a045c29d00b1021e2bd8c8c808f011c7a3408389963cc203ec003064501d62bd810c80d3000c0a64067898e01a2030c00302b1011e14480cc8087025c0f040358a62154a012c00300ca15d407f851102dd00460018010804319945b6401d89a200fa001c043004a15ec0fb80ed004203640cb804704e6000c0338a8102c206c401c4003808600d42cc80470b86000c9cc81d9004a036413986350af607dc076801d032e196c07a81b7067a0efc25b800d02fe226c9a08112808f010c01a80250af62a32021c025003a44142bd836f01b2065c02190eb092e0262021c01d220a009432d923705f215ec0cb85df1a12031c86d81371df622c49378082806b065c0c68021006a0094076857b0086027c24480610992011a033c8910ca20722030ca3103c60892023c0470bba44fa023c7ef1d4244fa021c02501da15ec00e80d90cb616bc17c9237220a414c25e8b1f1642216c00f4035832e00840c689cb013d00960018035004a03640ab80f1008605f42f8805303c64b82021c003006a009406c8157032e05f428b814504ee446201ac01d02be065c0139105024a05f4082803506822c7201ac01d02be0494082802702fa03644df81568043008406a801d07be000a010c021006a07440014035803a0084882865b01da00d41b18af5246e12f406c8043216a2bda021c7690f2e387c57f4035803a00848828af50af6065c5c48043126d00862bd8003149e2bf40cb818d032e036400e857b00064e645278021006a169c2e181d907623404076403595fa063411c8ba524a21e6c39487990ed607dc07682a50bee41d48758af509ba027c57b848900c60e041ad81688043036457f401d8006007406c80250042293c2be4021808e196c01081e5003a0bea010c035003a009431e80d9032e196c546806700c22d3c04381e900fa008477a853480c3196c0cb80d90c7a007401280350dc222fc0338a8d05fa018432b80ed1cb61f745c48657013e396c05a40618cae196c0cb80d90c7a007401280350dc222fc0338a8d05fa018488e40679a7e2cdc03e802080c32a0411c8e990129011e33a801d004a4e6431e80d90cb601840fb857d0ca2019c3708317008e12b4006889a808f065c27890a10142011a033c01d00c20364012857d21d603b40cb85df092e111c03a406181b243ac00e8025032e019c2ef80ed03ee01845ab4067897a19d401a801d004a065c37088bf05fa019c26a835480cf03b44a1808b00ce021a045c1091cb64b2c75e40678cae166c7098af5163a3a649d688e480c302e44484035803a4e6431e85a70b86318c0ec82fb030e12bc0db401d81b2019c94784a50b5e019c2e1808b0006196c00e928f067a065c90388df006a018499780910b1a0b3405b409180ce000c04580610b5e196c00e80cf006a095c9478197240e237c997858d016e0aec44d40618b5e196c00e80cf006a095c033808b240e000c2e180610b1e12cc05b82bb059a226a030c5af0cb60074067803504ae019c001928f032e022c46f9399004e036430886130b1a1df425d801523ce0a3c0068c4d01da065c170811300c2048c24a80fb1fd2086c6ff403580ce000c00e928f1cf2065c045920711be03b49cc8bd7018e170c01380d9208a09848b685970c224a14644811b039e11546df80a50af900760338003011612c433c9399240e39e42e180270b5e03640cb865b012220cc00e84ad0bc6031c25280ed06de03ac942857d116200d46df80a5936e0dbc07680a50ca20b0c1e682070792250c475855301c502960038045043a2ba2048c06700064e640459207034639e42d7819706f9022e31e800280cf000c013806701b215f2033c067013e03b40cb80d9004e17ac875818d0912022c0528e5b01222d32052c51901da12240318ef0811726bc0a78b2c80cf17ac01380d9032e003c0768b4f21d624e4033808b186e302423b809187020142045c00f0912022c02883811661022e0a78a0680cf003c4ba897f12ca0e0423780519efa19447c4404393962bf2010c4d508421b043be401d89d64e640b24003800618d40cb806700423c0432d80d90af60074021808b01da43ac2ef80a50cb6014200ec197000600840338c450086036431a90eb01da15ec32d80c9210e4c3c048801d03ea47bc68480748123000c31a80d917c6001c84380210af6196c44d81f701964414220843d22ea0b3c0968090819724d445881bd01a60a8a021c0670042000c31a819700850326174806780064c3c4208021032e019c127831309e1019e002865101b243ac076857b01364ef41fd825f111a07dc67d81c9003a00e2028c14b06e9008600186350366019c06c80030ca2014406490db1d2613b431a8021019643ac076857b032e196c21084d5097606645df8e37063234240c7888d0cee04848f09178819313b40018021019618d4275857b01b2196c2e880670842135494a84bb015e06642ef81e502ee0322065c6350cb604cc9cd4067832e125a028c0030c6a036432d80cb00a207cc8e940518196065c03385af00a2000c2bd80ed1a120dbc61d80c7101603a46a48497285d032e03380030c6a036432d932d01ca032a033c021000618d42bd80d9220a108426a84ed033248d40338eb081cb07cc96c40cb800615ec1b780ed00ea0262028c021000618d42bd80d9037e)))) (q (q (ReplayFast.packedGroup 6 0x2bd40d480f3280207a4023c0cb00c64364155401589a200540468000802b005458e800100162f5432a894f03d203cc2d0887e802b071c0018bd480234c649d84005800200143288001002200140238015092d011e0088e37021200b402b8d5d1dc6011c88b84a51dbe0394771405b828206ea02bc001000638dc008857b0af24c4c02b81f706760ce4336889b0f8a31440e9818b03fe00e47d98fb101d636aa02cc3930161015e000801107a1011e6ae80e91dc1004600080050ca2004402b804726263982023c0470002004417a857b0b5e0d2c77d4047805a0004008800518c210fc2bd81f70672011c44d401180020164051817900210166000857900ae2de402c821300020014328857b262605b202cc001000a19442bc80570b7e0e3c05881790bc2476c03040578002137417b800500ae04546974057823a0002018c0f9020600c2025c13d02150126024804b1be2038c820404b81a603ac6fb4049a07e37bc073903c807b378481280e701c6408c88b902080770f440004037800215e41c84033807221fa016c5790001009e26c8011012900962bd8000803b003c004801180062952007c00f0cda004400084d90016124c2bc857b06fe323462686070c2a002482e8173036601248e4911b00d21eca008c0010cee1364249845701be492c5b5809916f2472c456804b0c0e184400481130af206cc2ef911b0b1e098438d87b2801f00042bd8001092613649a3860d06fd00060008027001d0006008802500f200cc57b800f0b4a000c037800100ea030c00e80a4804b003c0008033004a02540048059233e000c0088037005a01c402d8057017e00f4063811100f6321474a4037804a01640078067006e169401d80b301020194063878911ae15d43a687710f2a055c0648d7b043a03b201bc655003a00cc00480950f761d5c3ac878700ca00dc03b80bb06ba01ec05183e301de0ec409090d6806f007432a86670dce00cc0a9809302ba00dc1ae80fd0105019e03f85a50caa016400e87570f0e019402c801d0cce1cfc3dd8715014221fc14891af04aa059c0c04065807602cc07f808080b300cc03a800e80a701cc0354025804a003c001814d000200b42d2803b0166020431580ff018e1e243b8857500ce055a016c0030b4a01c2012c02d001e130c06b862b083643dc83c85b307621eac012402d80060192007c00f04ee00b2007c059001e014c0be803302464ce43c6802d24e60074057c0911e150166029803309b207c402c4053813e014c057817d00c60642016c00301ee00b2057c01101a90296088815280b3000c07b801d005b43b40be40118006016400880150002051401682ab000205f43928797029214ea049c01d0caa054c0ae83e680ef046c05d4011802203dc0be8341031900462ba8010805b00cc01680110aea03c2008c0590afa004400e807701de000c07b800102ae029401d81e3012502960648a45003a029404081110a061e1c3c487210ee24c9c15340a58b4a00746674077806615f40008077093a0462050c1e300fd01de001857d00022952033c0c91d55010605490f0806701040a8800300ee03dc69f806700b202840194069834600fa033c0d500ee34fc0348003014203dc020818d00ca1d5c17687e300cd01de02080690006028403280a500ee02d40578052816b000432a817d03e2021400780910a32130479c40af800219540be81ed099a425a034c041015e01a405a406781ae4d2403340b586d205f2057c041014b000c07b801d014202943db876701c222a406b40a5800603dc00e80a101c206343db8001219205f40f482aa814306542d280528137204c6cf80f51b39023e0478de301d2409a047c0fb01ca3792045d341089d02260668de480ff0444040407d8e7e4e5a03bc01102fa168404b84bd000603dc0be87bb00ee1e5c1d883b7001e1ad48b8815680ef136c00180f7097a1f4486784dd031a3c64020406b80ee007a01fd187017100d6055809b01420ff2010c4cd01b2023c21d401b8a2e00840f74019806a209200ac08b002a00fc00080e1000a06e40fb92cb01c20dbc0a48128802b03bc26d82f70306030403e811f09b60bdc07783d303060cec285819d105e005400c807f2112434c05a80a50309006600a80c1000207dc17b80ef07a6030426d81830676142c03e8089013604c40008a8d000620bc36f912305ce006c16282bb02fa051404f81a50ebe055c09794210272006200ac0ef09b60bdc0c183d301820674001801500d6022404d80b880fb0674000910f2262320c39a883c807f05e4077803f07a6136417b818300021b7c22a90af009202bc02c814503ee0bbc0e2837318b218fc03e820d0a1502be26c82f70306234c129407d8b961734077800309b200fc1e982f7105e060c36f819d08aa02bc05c850b009201f4048806b0576069201fc09f01e605e401f412383d205f2090c147003d046e6bc80808233002404a845082270fdc915410d87f6477a053c655014d041615780e717cd03fe06388a081db0eb407640fb872a03b207ac39b01d903ae1cc80ec81d30e7407640e7873e03b2072c3a301d9038e1d280ec80c7018c07640d9890603b2069c39701d903361d380ec819711dc07640c9870203b2063c46f01d902e625084f8816b1284835401f8976007a052c4e1003d025e26b801e812b) (ReplayFast.packedGroup 6 0x14005400f81b200160318004801b0094006809f01f2003401a82ab0e4e1dac010400d801200040128b1e801300240068655001e000400480790b42003432a8d7d0023130c003400f80020204514801b013d0036004800100062c9a004c1e905c5001e048802e800b133c0d480308003000c0048005000201540138007089e1144857800d0022004c007818c802303140138011007e0432008c0270086373c03486be801b01540138007089e00148578451001203140088c8b045a00340808025005a177c1fd80b9239202a4646821119ae0414597820300de36da006c08b03d5001e008808b000a183430a81df004e0024003811f014229541fd80b9013a003a003c01101160014306861503be10940048f0b2392001c1fd80b8800f015401281f70bbe00b405481a30f661c3c1088017010e2d7c0038049002a029c01c80d1064e0d6491f800d146500567408037064e013c03d40098022001404880950012015408c8015003e043c0ba811e802b025400480550ec6113c029809101160d34951802900c10016000803d0319000602a84fb112600040ad809e8003012c00880230156009c63c808b09f6002408c844f01de03b43e790af002a31dc00084ff07fe007c022810f0076033c0578599000a3a04019402398f213ec52a8027011613ec00480530232113c3b1820b0082036c8e5834d25460b940118064809713ec52a404581ba05d469b403d89b201d4289401d802200362a685b3001a007401e80250b4e07dc1398051007201140378daf0402032406982230dfa0cfc4b1404583ee1974022805501c603340738fbd00960ad402b928d022e164c062806106dd01462a6800d003a00f4139802503ee032c1018051027e039c7b34051803a003401e80250196080c2a6827303ee015403780591d0100f600e800d00aa153401e8025007207dc6da805104e63f0a028c0550a9a155406480e901d63e640288fbf251a50947d68a8911f900f600e8055004a07dc0318db5006b078c3f7401d801a16ac04f80550a9a007401a806300d900d61c88c070069007600e8025165900762d9800d0b56197402a854d0caa01dc2c78e8922ce00f44df8b191e16007203cc00b135900f628b8655029226fc3658b1901de00f203bc6110caa052402a89bf1632009c22880ef23e501b606480cb1c0d006e0c8873b0272006a006c0550b6a15340368027013e2cc403180cb001901be6d285551b5d01b6012865500da25ec4df895880db00945a78b230a2e050407c86ca800f01b400340238046001a032c163000d0166163800680af0af4003405580f2001a022c08b002100ee2a180ce8023004400340379b263da40718f64801b03240b44007800600dc0068045000e00ea022c02d18c20e441c78c07008a062402a403b8a1e02c2003c00d000e02fc01d4045805a3184022839080ab001c04580ab018e0152006c02d001901560cd82da808b001c05680c70175003601b8497000e022c52a80410122002400680a3020d00be04b80b4800f00b4003402b8362336c40480310eda087c03e4007805e0094015804503ee24d42d78c89000e02c496c85e2800f000c0178c3b1b9e474c2ef807f000d01160178025113600ae10a8213015a30ec0158c8d00b100be01b850f00ae0114016819700ca445c0178de501ae3782017c19700ca018c074802f2045011601b8057011e318404681f3215500f60138450800f001c13f8045016500de01b808300ed00de052803700ee022c03280b3007900de02a8089015a009401b80770116084c4108c8d00de23ca044c055042a022c03b40558112226c022802506a501160038055008a155497540898bbe015c04c8093222e02248194099813202f40668de2813340b40728dea812703d40748dea80df01bc6f280e3204d01be06980e71bc501b6036806f01aa03ac061406f81a6038c6eb406d9baa404407390148003026c06680e90001013600589da80973f1c0738fc080470af40114015805a01bc078801501be026200ac06f00ae024c6398025002a184c107401580ae024c078806f18e6012c00a8025004e388c0768011009a02dc0368895057e02d407040f180f2015a070cd1519ae0ad410180e0809742b429e804a81db151c0b540e181ce36ca06fc0151fa20e3a028c05700f23f1a002c005007100060288000810f021c000409b81360002002c00508e9035e0028a9e81ab049c00040c7800a0ef2061cd41000103061a88000817f232c00040bb87ca000205ad237000102ce0028754805f001401740a7800a08e2052d0870001028e00290f28143001417d40938c9e0002046c64d0001022e31c8000810718dc0004081800a2bd203fc005064101ee002893680f3194400040778ca6000203ac493000101ce0028afc80e3001457f406f8002064c0378ef301ce359a037d0af0002064c77680e31acd01ae00080910af6276452f8097246d019e00589d880cb001418d4061804e0024045811880af027c7bf8de902723c9c8e58ee2808f04449d34015804e04d2008c00505d1002e0028061163a015c57a800b03520042005c0010af6002c4aa895d014e0d42008c00100c22c742bd8057002a2c7c84a80050002002c4c18af5002200040f4804706a10186002801515ea13ec0d680c70212125c7818ebc80af20ec0028025002a)) (q (ReplayFast.packedGroup 3 0x40058005005a01349ff884f190206ea005c005001600b44ff400b800a002c016897880170004033800f001300b40388005801200140128072800b0004002800d0012000c012800b002634fc00a8017163e30d423f802b1825005e00082450c52007400b8b1d0362056c666806a802f03640008d3f02061e1c0c6828b000d0056000801300160094002800913ea019c50489e48027002c0128005001a00244da8001010a015463c80d9163d002e0128003000a003400488eb12fa002c02f897b0f3e001a005c00112e234fc4aa8dd1000e00640234005800200940af800b0012001406c813b12c5001604f800102be) (q (ReplayFast.packedGroup 2 0x140038001001200140038003001a1954007800b03d2018c0c88013002245a2003c003000a00540a08007130207a432a8017018209dc0aa4017899a0172003c0150282002c07c8017000e00143a38a32802f03e400a84c100b500560028b4c800300044ab401380022982007c00117d900360008bf68017) (ReplayFast.packedGroup 0 0x25005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33242 : (runProg 6 (evenMask 217) (s33242,get4 s33242 0) p33242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h38 h64 h68 h76 h80 h84 h88 h90 h93 h100 h102 h107 h111 h116 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s33242 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z3994 u29 29) u76 76) u93 93),(R Z7648 u28 28),(R u1 Z4 1)⟩,⟨Z917,Z5043,Z917,Z917⟩,⟨(R u71 Z2019 71),(R Z5791 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),(R Z6862 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z287,(R (R Z4415 u29 29) u93 93),Z287,Z287⟩,⟨(R u7 Z1149 7),Z5292,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2256,Z6032,Z2256,Z2256⟩,⟨(R Z3233 u64 64),(R Z6996 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z473,(R Z4778 u76 76),Z473,Z473⟩,⟨Z1562,(R (R Z5517 u29 29) u93 93),Z1562,Z1562⟩,⟨Z2472,(R Z6500 u88 88),Z2472,Z2472⟩,⟨Z3512,(R Z7188 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R Z700 u80 80),(R Z4897 u76 76),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1773,Z5625,Z1773,Z1773⟩,⟨Z2735,(R Z6760 u68 68),Z2735,Z2735⟩,⟨Z3741,(R (R Z7449 u28 28) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4046 u76 76),(R Z7733 u28 28),(R u65 Z28 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5218,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u121 Z2115 121),Z5821,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),(R Z6891 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4506 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R (R Z5423 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z6151,Z2295,Z2295⟩,⟨Z3337,Z7059,Z3337,Z3337⟩⟩,⟨⟨Z531,(R (R (R Z4818 u29 29) u76 76) u93 93),Z531,Z531⟩,⟨Z1604,(R (R Z5546 u29 29) u93 93),Z1604,Z1604⟩,⟨(R u121 Z2541 121),Z6610,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,(R Z7244 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4959,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1829,(R Z5670 u100 100),Z1829,Z1829⟩,⟨(R u62 (R u38 Z2789 38) 62),(R (R Z6789 u68 68) u80 80),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3789,Z7508,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4200 u29 29) u93 93),Z7778,(R u1 Z44 1)⟩,⟨(R Z1074 u93 93),Z5241,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2166,Z5858,Z2166,Z2166⟩,⟨(R Z3069 u107 107),Z6923,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z342 7),Z4624,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1372,Z5466,Z1372,Z1372⟩,⟨(R u62 Z2354 62),Z6268,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,(R Z7084 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4841 u76 76) u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1666 1),(R (R Z5565 u29 29) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2592,(R Z6718 u68 68),Z2592,Z2592⟩,⟨Z3620,(R Z7303 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z817 1),Z4986,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u102 102),(R Z5700 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2852 120),(R Z6811 u68 68),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3859,Z7547,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4375 u29 29) u93 93) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u88 88),Z5272,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2212 u47 47),(R (R Z5992 u28 28) u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u62 Z3181 62),(R Z6949 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4737 u29 29) u76 76) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,Z5489,Z1391,Z1391⟩,⟨(R u111 Z2429 111),(R Z6363 u28 28),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3447,(R Z7130 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z653,(R (R Z4869 u76 76) u107 107),Z653,Z653⟩,⟨(R u38 Z1723 38),(R Z5590 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 Z2640 116),(R Z6740 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3696,(R (R Z7400 u80 80) u88 88),Z3696,Z3696⟩⟩,⟨⟨(R u26 Z873 26),Z5020,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u38 Z1947 38),Z5767,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R (R Z6839 u28 28) u68 68),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3881,(R Z7593 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4004 u76 76) u100 100),(R (R Z7690 u28 28) u88 88),(R u1 Z14 1)⟩,⟨Z954,Z5049,Z954,Z954⟩,⟨Z2030,(R Z5798 u107 107),Z2030,Z2030⟩,⟨(R u121 Z2957 121),(R Z6868 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4422 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1172 71),Z5297,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2260,Z6052,Z2260,Z2260⟩,⟨(R u111 Z3257 111),Z7026,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4799 u29 29) u76 76) u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1579 u29 29),(R (R (R (R Z5523 u29 29) u93 93) u100 100) u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2480 u64 64),(R Z6532 u88 88),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3521,Z7202,Z3521,Z3521⟩⟩,⟨⟨(R Z704 u80 80),Z4929,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1791,Z5632,Z1791,Z1791⟩,⟨Z2758,(R (R Z6769 u28 28) u68 68),Z2758,Z2758⟩,⟨Z3760,(R Z7470 u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4067 u29 29) u93 93),(R Z7742 u28 28),(R u65 Z32 65)⟩,⟨Z1024,(R (R Z5225 u29 29) u93 93),Z1024,Z1024⟩,⟨(R u121 Z2128 121),Z5828,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3029 57),Z6895,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4575,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5427 u29 29) u93 93),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2320,Z6180,Z2320,Z2320⟩,⟨Z3353,Z7063,Z3353,Z3353⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4822 u29 29) u76 76) u93 93),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R (R Z5551 u29 29) u93 93) u107 107),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u121 Z2548 121),Z6636,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,(R Z7253 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z770,(R (R Z4966 u29 29) u93 93),Z770,Z770⟩,⟨(R Z1839 u52 52),(R (R Z5674 u100 100) u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2803 126),(R (R Z6795 u68 68) u88 88),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3806,(R Z7516 u88 88),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4227,Z7802,(R u65 Z68 65)⟩,⟨Z1079,(R Z5248 u100 100),Z1079,Z1079⟩,⟨Z2175,Z5871,Z2175,Z2175⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6927,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),Z4644,(R (R (R Z386 u68 68) u80 80) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨Z1376,Z5471,Z1376,Z1376⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6300 u80 80),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3417,Z7091,Z3417,Z3417⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4845 u76 76) u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1675 1),(R (R Z5570 u29 29) u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2605,(R Z6723 u68 68),Z2605,Z2605⟩,⟨Z3651,(R Z7322 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4993 u100 100) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1925 38),(R Z5707 u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 Z2856 120),(R Z6817 u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3863,Z7560,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4387 u29 29) u93 93) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R Z5277 u107 107),Z1127,Z1127⟩,⟨Z2244,(R Z6002 u68 68),Z2244,Z2244⟩,⟨(R u126 Z3197 126),Z6965,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4743 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5495,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u111 Z2437 111),(R Z6410 u28 28),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3469,Z7141,Z3469,Z3469⟩⟩,⟨⟨Z667,(R (R Z4875 u76 76) u107 107),Z667,Z667⟩,⟨(R u38 Z1729 38),(R Z5596 u100 100),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u116 Z2646 116),(R Z6744 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3712,(R Z7407 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5028 u107 107),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1977,Z5772,Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R (R Z6843 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3885,Z7608,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4014 u76 76) u107 107),(R Z7705 u88 88),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z5056,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u120 Z2076 120),(R Z5805 u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2961 121),(R Z6880 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4450,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1193 20),Z5302,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2264,Z6103,Z2264,Z2264⟩,⟨Z3319,(R Z7043 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z493,(R Z4805 u76 76),Z493,Z493⟩,⟨Z1588,(R (R (R Z5527 u29 29) u93 93) u100 100),Z1588,Z1588⟩,⟨Z2491,(R Z6568 u28 28),Z2491,Z2491⟩,⟨Z3528,Z7210,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z713 7),Z4933,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5648,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2767,(R Z6775 u68 68),Z2767,Z2767⟩,⟨Z3775,(R Z7491 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4084,(R Z7749 u28 28),(R u1 Z36 1)⟩,⟨(R Z1049 u29 29),(R (R Z5229 u29 29) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2151,Z5839,Z2151,Z2151⟩,⟨(R u57 Z3033 57),Z6903,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,(R Z4594 u107 107),Z334,Z334⟩,⟨Z1358,Z5439,Z1358,Z1358⟩,⟨(R u111 Z2325 111),Z6200,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3373,(R Z7070 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z550,(R (R Z4829 u76 76) u107 107),Z550,Z550⟩,⟨Z1633,(R (R (R Z5555 u29 29) u93 93) u107 107),Z1633,Z1633⟩,⟨Z2560,Z6656,Z2560,Z2560⟩,⟨Z3610,Z7274,Z3610,Z3610⟩⟩,⟨⟨Z777,(R (R Z4971 u29 29) u93 93),Z777,Z777⟩,⟨Z1871,(R Z5685 u100 100),Z1871,Z1871⟩,⟨(R u126 Z2816 126),(R Z6800 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3824,(R Z7523 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4240,Z7829,(R Z87 u68 68)⟩,⟨(R Z1098 u30 30),(R Z5252 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2185,(R Z5962 u68 68),Z2185,Z2185⟩,⟨(R u116 Z3117 116),(R (R Z6936 u28 28) u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z395 1),Z4666,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1381,(R Z5476 u107 107),Z1381,Z1381⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6316 u80 80),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3427,Z7102,Z3427,Z3427⟩⟩,⟨⟨Z629,(R Z4860 u76 76),Z629,Z629⟩,⟨(R u65 Z1695 65),(R (R Z5575 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2626,(R Z6731 u68 68),Z2626,Z2626⟩,⟨Z3658,(R Z7349 u88 88),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z849 65),(R Z4998 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1931 38),(R Z5757 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 Z2860 120),(R Z6823 u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3873,(R Z7581 u88 88),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4392 u29 29) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5281 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,(R Z6010 u68 68),Z2248,Z2248⟩,⟨(R u126 Z3205 126),Z6978,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4749 u76 76),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5505,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u111 (R Z2449 u107 107) 111),Z6424,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3473,Z7152,Z3473,Z3473⟩⟩,⟨⟨(R Z678 u30 30),(R Z4883 u76 76),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5611,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2658,(R Z6750 u68 68),Z2658,Z2658⟩,⟨Z3719,(R Z7418 u80 80),Z3719,Z3719⟩⟩,⟨⟨Z897,Z5032,Z897,Z897⟩,⟨(R u7 Z1990 7),Z5777,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2944 57),(R Z6849 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z3939 u107 107),Z7623,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4022 u76 76),(R Z7717 u88 88),(R u65 Z23 65)⟩,⟨(R u20 Z971 20),(R Z5213 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 Z2089 57),(R Z5812 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6887,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4486 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5312,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6124,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3323,Z7054,Z3323,Z3323⟩⟩,⟨⟨Z514,(R (R (R Z4813 u29 29) u76 76) u93 93),Z514,Z514⟩,⟨(R Z1600 u93 93),(R (R (R Z5542 u29 29) u93 93) u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2512 57),Z6588,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,Z7222,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z742 71),(R Z4954 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R Z5664 u100 100),Z1822,Z1822⟩,⟨Z2772,(R (R (R Z6783 u28 28) u68 68) u80 80),Z2772,Z2772⟩,⟨Z3782,Z7497,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4105,(R Z7759 u28 28),(R u1 Z40 1)⟩,⟨Z1062,(R (R Z5234 u29 29) u93 93),Z1062,Z1062⟩,⟨(R Z2161 u58 58),Z5845,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z3048 121),Z6918,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4608 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R Z5449 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2339,Z6244,Z2339,Z2339⟩,⟨Z3382,(R Z7075 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z557,(R Z4834 u76 76),Z557,Z557⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5560 u29 29) u93 93),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R Z2585 u58 58),(R Z6714 u68 68),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3615,(R Z7298 u80 80),Z3615,Z3615⟩⟩,⟨⟨Z783,(R (R Z4975 u29 29) u93 93),Z783,Z783⟩,⟨Z1885,(R Z5692 u100 100),Z1885,Z1885⟩,⟨Z2838,(R Z6806 u68 68),Z2838,Z2838⟩,⟨Z3835,(R Z7527 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4331,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R Z5257 u100 100),Z1108,Z1108⟩,⟨Z2198,(R Z5976 u68 68),Z2198,Z2198⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6941 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4704,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1387,Z5482,Z1387,Z1387⟩,⟨(R u126 Z2386 126),(R Z6336 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,(R (R Z7118 u28 28) u88 88),Z3441,Z3441⟩⟩,⟨⟨(R Z649 u93 93),(R Z4864 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1703 65),(R (R Z5582 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),(R Z6735 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3675,(R Z7358 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z856 65),Z5015,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1937 38),Z5762,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2869,(R (R Z6833 u68 68) u88 88),Z2869,Z2869⟩,⟨Z3877,(R Z7589 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4404 u29 29) u93 93),Z247,Z247⟩,⟨(R u7 Z1143 7),Z5286,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2252,(R Z6016 u68 68),Z2252,Z2252⟩,⟨(R u126 Z3209 126),(R Z6992 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4772 u76 76) u100 100),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u126 Z1546 126),(R (R Z5513 u29 29) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u111 (R Z2453 u107 107) 111),Z6448,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3503,Z7166,Z3503,Z3503⟩⟩,⟨⟨Z687,(R Z4889 u76 76),Z687,Z687⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5618 u107 107),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6756 u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3733,(R (R Z7444 u28 28) u80 80),Z3733,Z3733⟩⟩,⟨⟨(R Z913 u84 84),Z5038,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2010 71),Z5784,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6856 u68 68),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨(R Z3982 u76 76),(R Z7637 u88 88),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3995 u29 29) u76 76) u93 93),Z7674,(R u1 Z5 1)⟩,⟨(R u20 Z922 20),Z5045,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5792 u107 107),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2954 121),(R Z6863 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z290,(R (R Z4416 u29 29) u93 93),Z290,Z290⟩,⟨(R u71 Z1167 71),Z5293,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2257,Z6036,Z2257,Z2257⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6997 u28 28),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z484,(R Z4779 u76 76),Z484,Z484⟩,⟨Z1563,(R (R Z5519 u29 29) u93 93),Z1563,Z1563⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6508 u88 88),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3515,(R (R Z7192 u28 28) u80 80),Z3515,Z3515⟩⟩,⟨⟨(R Z701 u80 80),(R Z4903 u76 76),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1782,Z5626,Z1782,Z1782⟩,⟨Z2740,(R (R Z6764 u68 68) u80 80),Z2740,Z2740⟩,⟨Z3756,(R Z7461 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4055,(R Z7734 u28 28),(R u65 Z29 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5221,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u121 Z2117 121),Z5822,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z6892,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4508 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5424 u29 29) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2316 u47 47),Z6155,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3341,Z7060,Z3341,Z3341⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4819 u29 29) u76 76) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1605 u93 93),(R (R Z5547 u29 29) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2542 121),Z6614,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,(R Z7247 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4960,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1831,(R Z5671 u100 100),Z1831,Z1831⟩,⟨(R u62 Z2790 62),(R (R Z6792 u68 68) u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3801,(R (R Z7512 u28 28) u88 88),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4207 u100 100),Z7781,(R u1 Z45 1)⟩,⟨(R Z1075 u93 93),Z5242,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2167,Z5859,Z2167,Z2167⟩,⟨Z3071,Z6924,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),Z4626,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1373,Z5467,Z1373,Z1373⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6272,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3390,(R Z7085 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4842 u76 76) u100 100),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1668 1),(R (R Z5566 u29 29) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2598 116),(R Z6719 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3642,Z7308,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z823 1),Z4987,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1920 u102 102),(R Z5701 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2853 120),(R Z6812 u68 68),(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3860,Z7548,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4376 u29 29) u93 93) u100 100),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1124 u88 88),Z5273,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R Z2214 u47 47),(R Z5996 u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u62 Z3182 62),Z6953,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4739 u76 76) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,Z5490,Z1392,Z1392⟩,⟨(R u111 Z2430 111),(R Z6364 u28 28),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3451,(R Z7132 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z654,(R (R Z4870 u76 76) u107 107),Z654,Z654⟩,⟨(R u38 Z1724 38),(R Z5591 u100 100),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u116 Z2643 116),(R Z6741 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3707,(R (R Z7401 u28 28) u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z5021 u107 107),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u38 Z1948 38),Z5768,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R Z6840 u28 28) u68 68),(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R u120 (R Z2928 u88 88) 120) u128 128)⟩,⟨Z3882,(R Z7596 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4010 u76 76),(R (R Z7691 u28 28) u88 88),(R u1 Z15 1)⟩,⟨Z956,Z5050,Z956,Z956⟩,⟨(R u38 Z2041 38),(R Z5800 u107 107),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z2958 121),(R Z6869 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4423 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1174 71),Z5298,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2261,(R Z6060 u88 88),Z2261,Z2261⟩,⟨(R Z3259 u128 128),Z7037,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4801 u76 76) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1584,(R (R (R Z5524 u29 29) u93 93) u100 100),Z1584,Z1584⟩,⟨(R u111 Z2481 111),(R Z6536 u28 28),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3524,Z7203,Z3524,Z3524⟩⟩,⟨⟨Z705,Z4930,Z705,Z705⟩,⟨(R (R Z1813 u100 100) u107 107),Z5634,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2761,(R Z6770 u68 68),Z2761,Z2761⟩,⟨Z3762,(R Z7473 u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4068 u29 29) u93 93),(R Z7743 u28 28),(R u65 Z33 65)⟩,⟨(R Z1044 u29 29),(R (R (R Z5226 u29 29) u93 93) u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2131 u107 107),Z5833,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3030 57),Z6896,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4589 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5429 u29 29) u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2321 u47 47),Z6184,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3355,Z7064,Z3355,Z3355⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4824 u29 29) u76 76) u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5552 u29 29) u93 93) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6638,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3572,Z7265,Z3572,Z3572⟩⟩,⟨⟨Z771,(R (R (R Z4967 u29 29) u93 93) u100 100),Z771,Z771⟩,⟨(R Z1842 u52 52),(R (R Z5676 u100 100) u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2807 126),(R (R Z6796 u28 28) u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3808,(R Z7517 u88 88),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4231,Z7808,(R u65 Z69 65)⟩,⟨Z1082,(R (R Z5249 u100 100) u107 107),Z1082,Z1082⟩,⟨Z2177,(R Z5956 u68 68),Z2177,Z2177⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6928,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4650,Z387,Z387⟩,⟨Z1377,(R Z5473 u107 107),Z1377,Z1377⟩,⟨(R u62 Z2364 62),(R Z6304 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3422,(R Z7096 u88 88),Z3422,Z3422⟩⟩,⟨⟨Z621,(R (R Z4847 u76 76) u100 100),Z621,Z621⟩,⟨(R u65 Z1689 65),(R (R Z5571 u29 29) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,(R Z6724 u68 68),Z2611,Z2611⟩,⟨Z3653,(R Z7332 u88 88),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z843 65),(R Z4994 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1927 38),(R Z5753 u107 107),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u120 Z2857 120),(R (R Z6818 u68 68) u88 88),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3864,Z7563,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4388 u29 29) u93 93) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u88 88),(R Z5278 u107 107),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2245,(R Z6003 u68 68),Z2245,Z2245⟩,⟨(R u126 Z3198 126),Z6967,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4745 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5497,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u111 Z2441 111),(R Z6411 u28 28),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3470,Z7145,Z3470,Z3470⟩⟩,⟨⟨(R Z675 u30 30),(R Z4876 u76 76),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1746,(R Z5597 u100 100),Z1746,Z1746⟩,⟨(R u116 Z2647 116),(R Z6747 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3713,(R (R Z7412 u80 80) u88 88),Z3713,Z3713⟩⟩,⟨⟨(R u26 Z881 26),Z5029,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u7 Z1981 7),Z5773,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),(R (R Z6844 u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3886,Z7613,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4016 u76 76) u107 107),(R Z7707 u88 88),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z5208 u29 29) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5806 u107 107),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2962 121),Z6884,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4474 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1194 20),Z5306,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2280,Z6107,Z2280,Z2280⟩,⟨Z3320,Z7046,Z3320,Z3320⟩⟩,⟨⟨Z497,(R Z4807 u76 76),Z497,Z497⟩,⟨Z1589,(R (R (R Z5528 u29 29) u93 93) u100 100),Z1589,Z1589⟩,⟨(R (R Z2506 u80 80) u128 128),Z6572,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3530,Z7211,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),Z4935,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u107 107),Z5649,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2769,(R (R Z6779 u68 68) u80 80),Z2769,Z2769⟩,⟨Z3776,Z7493,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4086 u107 107),(R Z7750 u28 28),(R u1 Z37 1)⟩,⟨Z1050,(R (R Z5230 u29 29) u93 93),Z1050,Z1050⟩,⟨(R Z2157 u58 58),Z5841,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z3034 57),Z6905,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4598 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1361,(R (R Z5445 u100 100) u107 107),Z1361,Z1361⟩,⟨(R u111 Z2332 111),Z6220,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3375,(R (R Z7072 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z551,(R Z4830 u76 76),Z551,Z551⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R (R Z5557 u29 29) u93 93) u107 107),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6672,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3611,(R Z7293 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z779,(R (R Z4972 u29 29) u93 93),Z779,Z779⟩,⟨(R u38 Z1873 38),(R Z5686 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2825,(R Z6801 u68 68),Z2825,Z2825⟩,⟨Z3825,(R Z7524 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4315 u29 29) u93 93),Z88,Z88⟩,⟨(R Z1101 u30 30),(R Z5253 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2186,(R Z5964 u68 68),Z2186,Z2186⟩,⟨(R Z3120 u128 128),(R Z6937 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z396 1),Z4679,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1384,(R Z5477 u107 107),Z1384,Z1384⟩,⟨(R u126 Z2377 126),(R Z6320 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3433,Z7103,Z3433,Z3433⟩⟩,⟨⟨Z632,(R Z4861 u76 76),Z632,Z632⟩,⟨(R u65 Z1698 65),(R (R Z5576 u29 29) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,(R Z6732 u68 68),Z2629,Z2629⟩,⟨Z3661,(R Z7353 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z851 65),(R Z5000 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1933 38),(R Z5759 u107 107),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2863,(R (R (R Z6829 u28 28) u68 68) u88 88),Z2863,Z2863⟩,⟨Z3874,(R Z7582 u88 88),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4399 u29 29) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5283 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2249,(R Z6012 u68 68),Z2249,Z2249⟩,⟨(R u126 Z3206 126),(R Z6985 u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4750 u76 76),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5509 u29 29) u93 93) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u111 (R Z2450 u107 107) 111),Z6428,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3475,Z7153,Z3475,Z3475⟩⟩,⟨⟨Z683,(R Z4884 u76 76),Z683,Z683⟩,⟨(R (R Z1761 u100 100) u102 102),Z5613,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2665,(R Z6751 u68 68),Z2665,Z2665⟩,⟨Z3722,(R Z7419 u80 80),Z3722,Z3722⟩⟩,⟨⟨Z909,Z5034,Z909,Z909⟩,⟨(R u7 Z1993 7),Z5778,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R Z6850 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3974 u76 76),Z7629,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4026 u76 76),(R Z7719 u88 88),(R u65 Z25 65)⟩,⟨(R u20 Z973 20),Z5214,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u57 Z2095 57),(R Z5816 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6888,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4494 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5418 u29 29) u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6128 u88 88),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3326,Z7055,Z3326,Z3326⟩⟩,⟨⟨Z515,(R (R (R (R Z4814 u29 29) u76 76) u93 93) u100 100),Z515,Z515⟩,⟨(R Z1601 u93 93),(R (R Z5543 u29 29) u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u57 Z2518 57),Z6600,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z7223,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),Z4956,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R Z5665 u100 100),Z1823,Z1823⟩,⟨(R u62 Z2777 62),(R (R Z6785 u68 68) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3783,(R Z7502 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4108,(R Z7765 u28 28),(R u1 Z41 1)⟩,⟨(R Z1070 u93 93),(R Z5235 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2162 u58 58),Z5849,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z3055 121),Z6919,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4614 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1368,(R Z5452 u100 100),Z1368,Z1368⟩,⟨Z2346,Z6248,Z2346,Z2346⟩,⟨Z3384,(R Z7077 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z559,(R Z4836 u76 76),Z559,Z559⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5561 u29 29) u93 93),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6715 u68 68),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3616,(R Z7299 u80 80),Z3616,Z3616⟩⟩,⟨⟨Z784,(R (R Z4977 u29 29) u93 93),Z784,Z784⟩,⟨Z1897,(R Z5694 u100 100),Z1897,Z1897⟩,⟨(R Z2848 u56 56),(R (R Z6807 u68 68) u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3840,(R Z7530 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4350,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,(R Z5268 u107 107),Z1110,Z1110⟩,⟨Z2204,(R Z5980 u68 68),Z2204,Z2204⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6942 u80 80),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4716,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,Z5484,Z1388,Z1388⟩,⟨(R u126 Z2390 126),(R Z6348 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,(R Z7121 u88 88),Z3443,Z3443⟩⟩,⟨⟨(R Z650 u93 93),(R Z4866 u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1704 65),(R (R Z5583 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),(R (R Z6737 u68 68) u88 88),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3677,Z7366,Z3677,Z3677⟩⟩,⟨⟨Z859,Z5016,Z859,Z859⟩,⟨(R u38 Z1939 38),Z5763,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2877,(R (R Z6834 u68 68) u88 88),Z2877,Z2877⟩,⟨Z3878,(R Z7590 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z4407 u29 29) u93 93),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1145 7),Z5287,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2253,(R Z6028 u68 68),Z2253,Z2253⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6993 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u26 Z457 26),(R Z4774 u76 76),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5514 u29 29) u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2454,(R Z6452 u88 88),Z2454,Z2454⟩,⟨Z3505,(R Z7178 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z695,(R Z4890 u76 76),Z695,Z695⟩,⟨Z1765,(R Z5619 u107 107),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6757 u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3735,(R (R Z7445 u28 28) u80 80),Z3735,Z3735⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5040,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5788,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u121 Z2949 121),(R Z6857 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z3983 u76 76),(R Z7639 u88 88),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3996 u29 29) u76 76) u93 93),(R (R Z7688 u28 28) u88 88),(R u1 Z6 1)⟩,⟨(R u20 Z926 20),Z5046,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2022 71),(R Z5794 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),(R Z6864 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z294,(R (R Z4419 u29 29) u93 93),Z294,Z294⟩,⟨(R u71 Z1169 71),Z5294,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2258,(R Z6043 u80 80),Z2258,Z2258⟩,⟨(R u111 Z3254 111),Z7016,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4782 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1574 u29 29),(R (R Z5520 u29 29) u93 93),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6512 u88 88),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3517,(R Z7198 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R Z702 u80 80),Z4922,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1787,Z5627,Z1787,Z1787⟩,⟨Z2741,(R Z6766 u68 68),Z2741,Z2741⟩,⟨Z3758,(R Z7463 u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4056,(R Z7737 u28 28),(R u65 Z30 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5222 u29 29) u93 93),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u121 Z2119 121),Z5824,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z6893,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4510 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5425 u29 29) u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2318 u47 47),Z6172,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3351,Z7061,Z3351,Z3351⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4820 u29 29) u76 76) u93 93),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,(R (R Z5549 u29 29) u93 93),Z1606,Z1606⟩,⟨(R u121 Z2544 121),Z6632,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3568,(R Z7250 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z759,Z4962,Z759,Z759⟩,⟨Z1833,(R (R Z5672 u100 100) u107 107),Z1833,Z1833⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6793 u68 68),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3803,(R Z7514 u88 88),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4215,Z7798,(R u65 Z66 65)⟩,⟨Z1076,Z5243,Z1076,Z1076⟩,⟨Z2171,Z5865,Z2171,Z2171⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6925,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4628,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1374,Z5468,Z1374,Z1374⟩,⟨(R u62 Z2358 62),Z6292,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3413,Z7087,Z3413,Z3413⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4843 u76 76) u100 100),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1672 1),(R (R Z5567 u29 29) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2599 116),(R (R Z6720 u68 68) u88 88),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3645,(R Z7310 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z825 1),Z4989,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1921 u102 102),(R Z5703 u100 100),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 Z2854 120),(R Z6813 u68 68),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3861,Z7553,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4383 u29 29) u93 93),Z163,Z163⟩,⟨(R Z1125 u88 88),Z5275,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2242,(R Z5998 u68 68),Z2242,Z2242⟩,⟨(R u62 Z3191 62),Z6955,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4741 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,Z5492,Z1393,Z1393⟩,⟨(R u111 Z2431 111),Z6404,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3454,(R Z7133 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z657,(R (R Z4872 u76 76) u107 107),Z657,Z657⟩,⟨(R u38 Z1725 38),(R Z5593 u100 100),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u116 Z2644 116),(R Z6742 u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3708,(R Z7403 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u20 Z877 20),(R Z5023 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u38 Z1949 38),Z5769,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z2938 57),(R (R Z6841 u28 28) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3883,Z7605,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4011 u76 76),(R (R Z7693 u28 28) u88 88),(R u1 Z16 1)⟩,⟨Z958,Z5052,Z958,Z958⟩,⟨(R Z2055 u56 56),(R Z5801 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2959 121),(R Z6870 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4434 u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1175 71),Z5299,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2262,Z6068,Z2262,Z2262⟩,⟨Z3317,(R Z7038 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z491 u90 90),(R Z4803 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1585,(R (R (R Z5525 u29 29) u93 93) u100 100),Z1585,Z1585⟩,⟨(R u111 Z2482 111),(R Z6543 u28 28),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3525,(R Z7204 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z707 7),Z4931,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1814 u100 100),Z5636,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2764,(R Z6772 u68 68),Z2764,Z2764⟩,⟨Z3763,(R Z7479 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4073 u100 100),(R Z7744 u28 28),(R u65 Z34 65)⟩,⟨Z1046,(R (R Z5227 u29 29) u93 93),Z1046,Z1046⟩,⟨Z2136,Z5834,Z2136,Z2136⟩,⟨(R u57 Z3031 57),Z6897,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4590 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R Z5431 u100 100),Z1341,Z1341⟩,⟨(R u111 Z2322 111),Z6188,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3359,(R Z7068 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z547,(R (R (R Z4825 u29 29) u76 76) u93 93),Z547,Z547⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5553 u29 29) u93 93) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6639,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3606,Z7267,Z3606,Z3606⟩⟩,⟨⟨Z774,(R (R Z4969 u29 29) u93 93),Z774,Z774⟩,⟨(R Z1843 u52 52),(R (R Z5678 u100 100) u107 107),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6798 u68 68),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3821,(R Z7518 u88 88),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4232,Z7814,(R u65 Z70 65)⟩,⟨Z1088,(R Z5250 u100 100),Z1088,Z1088⟩,⟨Z2180,(R Z5959 u68 68),Z2180,Z2180⟩,⟨(R u116 Z3105 116),(R Z6932 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4654,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,(R Z5474 u107 107),Z1378,Z1378⟩,⟨(R u62 (R u38 Z2365 38) 62),(R (R Z6308 u80 80) u88 88),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3424,(R Z7097 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z4848 u76 76) u100 100),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u65 Z1692 65),(R (R Z5572 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z6726 u68 68),Z2613,Z2613⟩,⟨Z3654,(R Z7333 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z845 65),(R Z4995 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1928 38),(R Z5754 u107 107),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 Z2858 120),(R (R Z6819 u28 28) u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3866,(R Z7568 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4390 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5279 u107 107),Z1129,Z1129⟩,⟨Z2246,(R Z6004 u68 68),Z2246,Z2246⟩,⟨(R u126 Z3199 126),(R Z6972 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z436,(R Z4746 u76 76),Z436,Z436⟩,⟨(R (R Z1443 u76 76) u90 90),Z5498,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u111 Z2443 111),(R Z6412 u28 28),(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3471,Z7147,Z3471,Z3471⟩⟩,⟨⟨(R Z676 u30 30),(R Z4877 u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1758,(R Z5608 u107 107),Z1758,Z1758⟩,⟨(R u116 Z2648 116),(R Z6748 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3715,(R (R Z7413 u28 28) u80 80),Z3715,Z3715⟩⟩,⟨⟨(R u26 Z882 26),Z5030,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1984 7),Z5774,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),(R (R Z6847 u28 28) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z3895 u76 76),Z7614,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4017 u76 76),(R Z7708 u88 88),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R Z5210 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2083,(R Z5809 u107 107),Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6885,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4478 u100 100) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u56 56),Z5308,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6116,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3321,Z7048,Z3321,Z3321⟩⟩,⟨⟨Z500,(R Z4808 u76 76),Z500,Z500⟩,⟨Z1597,(R (R (R Z5530 u29 29) u93 93) u100 100),Z1597,Z1597⟩,⟨Z2507,Z6576,Z2507,Z2507⟩,⟨Z3531,(R Z7216 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),Z4936,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z5652,Z1819,Z1819⟩,⟨Z2770,(R (R Z6780 u68 68) u80 80),Z2770,Z2770⟩,⟨Z3778,Z7494,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4088 u107 107),(R Z7754 u28 28),(R u1 Z38 1)⟩,⟨Z1053,(R (R Z5231 u29 29) u93 93),Z1053,Z1053⟩,⟨(R Z2159 u58 58),Z5842,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3045 121),(R Z6906 u88 88),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4602 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R Z5447 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 Z2334 111),(R Z6236 u80 80),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3376,(R Z7073 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z553,(R Z4831 u76 76),Z553,Z553⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z5558 u29 29) u93 93) u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6675,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3613,(R Z7294 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z780,(R (R Z4973 u29 29) u93 93),Z780,Z780⟩,⟨(R u38 Z1876 38),(R Z5687 u100 100),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2836,(R Z6802 u68 68),Z2836,Z2836⟩,⟨Z3830,(R Z7525 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4316 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5254 u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2187,(R Z5968 u68 68),Z2187,Z2187⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6938 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4686,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1385,(R Z5479 u107 107),Z1385,Z1385⟩,⟨(R u126 Z2380 126),(R Z6324 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3437,(R Z7108 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z646 u93 93),(R Z4862 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1700 65),(R (R Z5579 u29 29) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R (R Z6733 u68 68) u80 80),Z2632,Z2632⟩,⟨Z3670,(R Z7355 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z853 65),(R Z5001 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1934 38),(R Z5760 u107 107),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2865,(R (R Z6831 u68 68) u88 88),Z2865,Z2865⟩,⟨Z3875,(R Z7584 u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4400 u29 29) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5284 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2250,(R Z6014 u68 68),Z2250,Z2250⟩,⟨(R u126 Z3207 126),(R Z6986 u88 88),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z453,(R (R (R Z4770 u29 29) u76 76) u93 93),Z453,Z453⟩,⟨(R u126 Z1541 126),(R (R Z5511 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u111 Z2451 111),Z6434,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3500,Z7154,Z3500,Z3500⟩⟩,⟨⟨Z684,(R Z4885 u76 76),Z684,Z684⟩,⟨(R Z1762 u100 100),Z5615,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6753 u68 68) u88 88),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3725,(R (R (R Z7434 u28 28) u80 80) u88 88),Z3725,Z3725⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5036,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z5781,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R Z6851 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3975 u76 76),(R (R Z7633 u28 28) u88 88),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4030 u76 76),(R Z7723 u88 88),(R u65 Z26 65)⟩,⟨(R u20 Z976 20),Z5215,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u57 Z2097 57),Z5817,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6889,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4498 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5419 u29 29) u93 93) u100 100),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6136,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3328,(R Z7057 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z518,(R (R (R Z4816 u29 29) u76 76) u93 93),Z518,Z518⟩,⟨(R Z1602 u93 93),(R (R Z5544 u29 29) u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u121 Z2535 121),Z6602,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,(R Z7227 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4957 u107 107),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1825,(R Z5667 u100 100),Z1825,Z1825⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R Z6786 u68 68) u80 80),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3784,Z7506,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4113,Z7769,(R u1 Z42 1)⟩,⟨Z1072,(R Z5238 u107 107),Z1072,Z1072⟩,⟨Z2163,Z5852,Z2163,Z2163⟩,⟨(R u121 Z3057 121),Z6920,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4616 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,(R Z5453 u100 100),Z1369,Z1369⟩,⟨Z2348,(R Z6252 u88 88),Z2348,Z2348⟩,⟨Z3385,(R Z7078 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z561,(R (R Z4839 u76 76) u100 100),Z561,Z561⟩,⟨Z1659,(R (R Z5562 u29 29) u93 93),Z1659,Z1659⟩,⟨(R u116 Z2589 116),(R (R Z6716 u68 68) u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3618,(R Z7300 u80 80),Z3618,Z3618⟩⟩,⟨⟨Z811,(R (R Z4978 u29 29) u93 93),Z811,Z811⟩,⟨Z1911,(R Z5696 u100 100),Z1911,Z1911⟩,⟨(R Z2850 u56 56),(R (R Z6808 u28 28) u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3854,Z7539,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4371 u29 29) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,Z5269,Z1119,Z1119⟩,⟨Z2209,(R Z5984 u68 68),Z2209,Z2209⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6946,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4734 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,Z5486,Z1389,Z1389⟩,⟨(R u126 Z2393 126),Z6352,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,(R Z7124 u88 88),Z3445,Z3445⟩⟩,⟨⟨(R Z651 u93 93),(R Z4867 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1712,(R (R Z5586 u29 29) u93 93),Z1712,Z1712⟩,⟨(R Z2637 u52 52),(R (R Z6738 u28 28) u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3689,Z7379,Z3689,Z3689⟩⟩,⟨⟨Z864,Z5017,Z864,Z864⟩,⟨(R u38 Z1945 38),Z5764,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R (R Z6835 u68 68) u88 88),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3879,(R Z7591 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4408 u29 29) u93 93),Z268,Z268⟩,⟨(R u7 Z1146 7),Z5288,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,Z6030,Z2254,Z2254⟩,⟨Z3211,(R Z6994 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4775 u76 76) u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1553,(R (R Z5515 u29 29) u93 93),Z1553,Z1553⟩,⟨Z2467,Z6460,Z2467,Z2467⟩,⟨Z3509,Z7181,Z3509,Z3509⟩⟩,⟨⟨Z696,(R Z4893 u76 76),Z696,Z696⟩,⟨Z1768,(R Z5623 u107 107),Z1768,Z1768⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6758 u68 68),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3737,(R (R Z7446 u28 28) u80 80),Z3737,Z3737⟩⟩,⟨⟨(R Z915 u90 90),Z5041,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2016 71),(R Z5789 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),(R Z6858 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z3990 u76 76),(R Z7643 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4002 u76 76) u100 100),(R (R Z7689 u28 28) u88 88),(R u1 Z12 1)⟩,⟨Z943,Z5047,Z943,Z943⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5795 u107 107),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2956 121),(R Z6865 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4420 u29 29) u93 93),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1171 71),Z5296,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2259,Z6048,Z2259,Z2259⟩,⟨(R u111 Z3256 111),Z7018,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4783 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1578,(R (R (R Z5522 u29 29) u93 93) u100 100),Z1578,Z1578⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6518 u88 88),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3519,(R Z7201 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z703,Z4927,Z703,Z703⟩,⟨Z1788,Z5630,Z1788,Z1788⟩,⟨Z2744,(R Z6767 u68 68),Z2744,Z2744⟩,⟨Z3759,(R Z7469 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4064,(R Z7741 u28 28),(R u65 Z31 65)⟩,⟨Z1023,(R (R (R Z5223 u29 29) u93 93) u100 100),Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z5826,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),Z6894,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4560,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5426 u29 29) u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2319 u47 47),(R Z6176 u80 80),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3352,Z7062,Z3352,Z3352⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4821 u29 29) u76 76) u93 93),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1614,(R (R Z5550 u29 29) u93 93),Z1614,Z1614⟩,⟨(R u121 Z2547 121),Z6634,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,(R Z7252 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z768,Z4964,Z768,Z768⟩,⟨Z1836,(R (R Z5673 u100 100) u107 107),Z1836,Z1836⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6794 u68 68),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3805,(R Z7515 u88 88),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4219 u107 107),Z7799,(R u65 Z67 65)⟩,⟨Z1077,Z5245,Z1077,Z1077⟩,⟨Z2173,Z5868,Z2173,Z2173⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6926,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4635,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,Z5469,Z1375,Z1375⟩,⟨(R u62 Z2360 62),(R Z6296 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3415,Z7090,Z3415,Z3415⟩⟩,⟨⟨Z599,(R (R Z4844 u76 76) u100 100),Z599,Z599⟩,⟨(R u1 Z1674 1),(R (R Z5568 u29 29) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2602 116),(R (R Z6721 u28 28) u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3647,Z7313,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z827 1),(R Z4992 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1923,(R Z5704 u100 100),Z1923,Z1923⟩,⟨(R u120 Z2855 120),(R Z6814 u68 68),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3862,Z7557,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4386 u29 29) u93 93) u107 107),Z194,Z194⟩,⟨(R Z1126 u88 88),Z5276,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2243,(R Z6000 u68 68),Z2243,Z2243⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6961 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4742 u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1427,Z5494,Z1427,Z1427⟩,⟨(R u111 Z2435 111),(R Z6408 u88 88),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3458,Z7140,Z3458,Z3458⟩⟩,⟨⟨Z663,(R (R Z4874 u76 76) u107 107),Z663,Z663⟩,⟨Z1726,(R Z5594 u100 100),Z1726,Z1726⟩,⟨(R u116 Z2645 116),(R Z6743 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3710,(R Z7404 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R Z5027 u107 107),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u38 Z1950 38),Z5770,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z2939 57),(R (R Z6842 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3884,Z7607,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4012 u76 76),(R (R Z7696 u28 28) u88 88),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),Z5053,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u120 Z2064 120),(R Z5802 u107 107),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2960 121),(R Z6874 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4440,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1177 u88 88),Z5301,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2263,Z6080,Z2263,Z2263⟩,⟨Z3318,Z7040,Z3318,Z3318⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4804 u76 76) u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1586,(R (R (R Z5526 u29 29) u93 93) u100 100),Z1586,Z1586⟩,⟨(R u111 Z2485 111),(R Z6555 u28 28),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3527,(R Z7205 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z710 7),Z4932,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5639,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2766,(R Z6774 u68 68),Z2766,Z2766⟩,⟨Z3764,(R Z7485 u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z35,(R Z4076 u100 100),(R Z7748 u28 28),Z35⟩,⟨(R Z1047 u29 29),(R (R Z5228 u29 29) u93 93),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2149,Z5838,Z2149,Z2149⟩,⟨(R u57 Z3032 57),Z6900,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4592 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1355,Z5435,Z1355,Z1355⟩,⟨(R u111 Z2323 111),(R Z6192 u88 88),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3372,(R Z7069 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z548,(R Z4828 u76 76),Z548,Z548⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5554 u29 29) u93 93) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2556,Z6652,Z2556,Z2556⟩,⟨Z3609,Z7273,Z3609,Z3609⟩⟩,⟨⟨Z775,(R (R (R Z4970 u29 29) u93 93) u107 107),Z775,Z775⟩,⟨(R Z1844 u52 52),(R (R Z5679 u100 100) u107 107),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6799 u68 68),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3823,(R Z7522 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4239,Z7823,(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),(R Z5251 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2183,(R Z5960 u68 68),Z2183,Z2183⟩,⟨(R u116 Z3106 116),(R Z6933 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4658,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R Z5475 u107 107),Z1379,Z1379⟩,⟨(R u62 Z2367 62),(R (R Z6311 u28 28) u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3425,Z7100,Z3425,Z3425⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4859 u76 76) u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1694 65),(R (R Z5573 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2625,(R Z6727 u68 68),Z2625,Z2625⟩,⟨Z3656,(R Z7346 u88 88),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z847 65),(R Z4996 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1929 38),(R Z5755 u107 107),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u120 Z2859 120),(R Z6821 u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3868,(R (R Z7578 u28 28) u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4391 u29 29) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5280 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2247,(R Z6008 u68 68),Z2247,Z2247⟩,⟨(R u126 Z3204 126),Z6976,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z440,(R Z4747 u76 76),Z440,Z440⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5502,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u111 (R Z2448 u107 107) 111),Z6416,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3472,Z7148,Z3472,Z3472⟩⟩,⟨⟨(R Z677 u30 30),(R Z4879 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5609,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u116 Z2649 116),(R (R Z6749 u68 68) u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3716,(R Z7416 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R u26 Z884 26),Z5031,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1987 7),Z5775,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2943 57),(R Z6848 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z3918 u29 29) u93 93),Z7619,(R (R Z3918 u29 29) u93 93),(R (R Z3918 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4019 u76 76),(R Z7714 u88 88),(R u65 Z22 65)⟩,⟨Z969,Z5212,Z969,Z969⟩,⟨(R u57 Z2086 57),(R Z5810 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2964 121),(R Z6886 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4480 u100 100) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,Z5309,Z1235,Z1235⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6120,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3322,Z7049,Z3322,Z3322⟩⟩,⟨⟨Z503,(R Z4809 u76 76),Z503,Z503⟩,⟨Z1598,(R (R (R Z5531 u29 29) u93 93) u100 100),Z1598,Z1598⟩,⟨(R u57 Z2509 57),Z6584,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3533,(R Z7217 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4952 u29 29) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,(R (R Z5663 u100 100) u107 107),Z1820,Z1820⟩,⟨Z2771,(R (R (R Z6782 u68 68) u80 80) u88 88),Z2771,Z2771⟩,⟨Z3780,Z7495,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4091,(R Z7755 u28 28),(R u1 Z39 1)⟩,⟨Z1056,(R (R Z5233 u29 29) u93 93),Z1056,Z1056⟩,⟨(R Z2160 u58 58),Z5843,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3046 121),(R Z6907 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4604 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R Z5448 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 Z2336 111),Z6240,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3378,(R Z7074 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z555,(R Z4832 u76 76),Z555,Z555⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5559 u29 29) u93 93),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6713 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3614,(R (R Z7297 u28 28) u80 80),Z3614,Z3614⟩⟩,⟨⟨Z782,(R (R Z4974 u29 29) u93 93),Z782,Z782⟩,⟨(R u38 Z1879 38),(R Z5691 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2837,(R Z6805 u68 68),Z2837,Z2837⟩,⟨Z3833,(R Z7526 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,(R Z5256 u100 100),Z1107,Z1107⟩,⟨Z2188,(R (R Z5972 u68 68) u80 80),Z2188,Z2188⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6939 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z401 1),Z4702,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1386,Z5481,Z1386,Z1386⟩,⟨(R u126 Z2384 126),(R Z6328 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3439,Z7111,Z3439,Z3439⟩⟩,⟨⟨Z647,(R Z4863 u76 76),Z647,Z647⟩,⟨(R u65 Z1701 65),(R (R Z5580 u29 29) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,(R Z6734 u68 68),Z2633,Z2633⟩,⟨Z3672,(R Z7357 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z854 65),Z5013,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1936 38),Z5761,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2866,(R (R Z6832 u68 68) u88 88),Z2866,Z2866⟩,⟨Z3876,(R Z7588 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4403 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5285,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2251,(R Z6015 u68 68),Z2251,Z2251⟩,⟨(R u126 Z3208 126),(R Z6988 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u26 Z454 26),(R Z4771 u76 76),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u126 Z1542 126),(R (R (R Z5512 u29 29) u93 93) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u111 (R Z2452 u107 107) 111),Z6435,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3501,Z7163,Z3501,Z3501⟩⟩,⟨⟨Z686,(R Z4887 u76 76),Z686,Z686⟩,⟨(R Z1763 u102 102),(R Z5617 u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2694 116),(R (R Z6754 u28 28) u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3729,(R (R Z7437 u80 80) u88 88),Z3729,Z3729⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5037,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z5782,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),(R Z6852 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3976 u76 76),(R Z7636 u88 88),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4042 u76 76),(R Z7729 u88 88),(R u65 Z27 65)⟩,⟨(R u20 Z982 20),Z5216,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u57 Z2099 57),Z5819,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,(R Z6890 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),(R Z4500 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5422 u29 29) u93 93) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6143,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3333,(R Z7058 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z519,(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107),Z519,Z519⟩,⟨(R Z1603 u93 93),(R (R Z5545 u29 29) u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u121 Z2538 121),Z6603,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3563,(R Z7243 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z748 71),Z4958,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,(R Z5668 u100 100),Z1827,Z1827⟩,⟨(R u62 Z2781 62),(R (R Z6788 u68 68) u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3787,Z7507,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4199 u29 29) u93 93),Z7772,(R u1 Z43 1)⟩,⟨(R Z1073 u93 93),Z5239,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2164,Z5856,Z2164,Z2164⟩,⟨(R u121 Z3059 121),(R Z6922 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4618 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1370,Z5465,Z1370,Z1370⟩,⟨(R u62 Z2351 62),Z6260,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,Z7082,Z3386,Z3386⟩⟩,⟨⟨Z564,(R (R (R Z4840 u76 76) u100 100) u107 107),Z564,Z564⟩,⟨(R u1 Z1663 1),(R (R Z5564 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2590 116),(R Z6717 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3619,(R Z7302 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z814 1),Z4985,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,(R Z5697 u100 100),Z1914,Z1914⟩,⟨Z2851,(R Z6810 u68 68),Z2851,Z2851⟩,⟨Z3858,Z7542,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4374 u29 29) u93 93) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,Z5271,Z1121,Z1121⟩,⟨(R Z2210 u47 47),(R (R Z5988 u68 68) u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6948 u88 88),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4736 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,Z5488,Z1390,Z1390⟩,⟨(R Z2396 u102 102),(R Z6360 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3446,(R Z7129 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z652,(R (R Z4868 u76 76) u107 107),Z652,Z652⟩,⟨(R u38 Z1718 38),(R (R Z5589 u100 100) u107 107),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2638 u52 52),(R Z6739 u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3691,(R Z7398 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5019,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u38 Z1946 38),Z5766,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z6838 u68 68) u88 88),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3880,(R Z7592 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z284,(R (R Z4414 u29 29) u93 93),Z284,Z284⟩,⟨(R u7 Z1148 7),Z5290,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2255,Z6031,Z2255,Z2255⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6995 u28 28),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z462,(R Z4776 u76 76),Z462,Z462⟩,⟨Z1560,(R (R Z5516 u29 29) u93 93),Z1560,Z1560⟩,⟨Z2469,Z6472,Z2469,Z2469⟩,⟨Z3510,Z7184,Z3510,Z3510⟩⟩,⟨⟨(R Z699 u80 80),(R Z4894 u76 76),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1770,(R Z5624 u107 107),Z1770,Z1770⟩,⟨Z2719,(R Z6759 u68 68),Z2719,Z2719⟩,⟨Z3738,(R (R Z7448 u28 28) u80 80),Z3738,Z3738⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5042,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5790 u107 107),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z2952 121),(R Z6859 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R (R Z3993 u29 29) u76 76) u93 93),(R Z7645 u28 28),(R (R (R Z3993 u29 29) u76 76) u93 93),(R (R (R Z3993 u29 29) u76 76) u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33242 ok33242)
