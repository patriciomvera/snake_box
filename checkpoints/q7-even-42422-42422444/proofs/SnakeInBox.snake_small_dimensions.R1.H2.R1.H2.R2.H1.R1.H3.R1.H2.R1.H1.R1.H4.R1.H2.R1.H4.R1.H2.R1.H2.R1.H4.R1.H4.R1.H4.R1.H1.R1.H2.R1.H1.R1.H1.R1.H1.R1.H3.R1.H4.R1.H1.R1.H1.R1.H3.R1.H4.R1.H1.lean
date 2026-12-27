import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s39783 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116994971229945914) (lf 1044939578295173158) (lf 155653)) (node (lf 1351717) (lf 8043618184630142189620) (lf 1351717) (lf 1351717)) (node (lf 6912860231) (lf 1130496974890811412) (lf 6912860231) (lf 6912860231)) (node (lf 60480320978986) (lf 8781532959386884407304) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1155211) (lf 123152416636939) (lf 8191327243009885143088) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 954865382698156090) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854107422429315212) (lf 1130534359360454692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2040053) (lf 7969786150348663422988) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 9150593952646429409308) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491159056) (lf 1080976068271849548) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332287348821) (lf 1130534361105285182) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162407) (lf 7453223278585886048278) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 8486484150990983086120) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 1117019159479009382) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332622901328) (lf 7305586267904576503816) (lf 53332622901328) (lf 53332622901328)) (node (lf 837761898996252712) (lf 7453340374375221149722) (lf 837761898996252712) (lf 837761898996252712)))) (node (node (node (lf 1597575) (lf 112159246434380) (lf 8191264187117543702566) (lf 1597575)) (node (lf 774711505958748292) (lf 8265060178308352278580) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973352517) (lf 1130494776001740822) (lf 5973352517) (lf 5973352517)) (node (lf 132507192058031) (lf 1044953869933281288) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552835717) (lf 131950724382826) (lf 8781541996272953114686) (lf 112711552835717)) (node (lf 26391299309580) (lf 1035930175990972474) (lf 26391299309580) (lf 26391299309580)) (node (lf 62128917192781) (lf 138004279902246) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056413) (lf 1044946173620207628) (lf 2056413) (lf 2056413))) (node (node (lf 12147925139) (lf 8855211866882985787432) (lf 12147925139) (lf 12147925139)) (node (lf 132504104607889) (lf 1080980466318360660) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232909905995) (lf 1103500669249847366) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211577) (lf 7674638250666331865110) (lf 3211577) (lf 3211577))) (node (node (lf 2080595991) (lf 7822230229749414133804) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405487) (lf 1103478674856214536) (lf 106115691405487) (lf 106115691405487)) (node (lf 6913024067) (lf 7231862342004387381256) (lf 6913024067) (lf 6913024067)) (node (lf 954857688062918700) (lf 7969741127546529169444) (lf 954857688062918700) (lf 954857688062918700)))) (node (node (node (lf 2483200005) (lf 1008922874092453972) (lf 7969849217236121141290) (lf 2483200005)) (node (lf 1035923583015338118) (lf 1080962874132316212) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112163810721930) (lf 1130534358420930582) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507192074449) (lf 7969660049559096819724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302673) (lf 9150359765465805717532) (lf 7969930296323065118788) (lf 1302673)) (node (lf 1433647) (lf 8486457142587358347328) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 134705745051690) (lf 5704933395) (lf 5704933395)) (node (lf 3293443) (lf 7010510426915794632724) (lf 3293443) (lf 3293443))) (node (node (lf 1237141) (lf 8486340035802906968104) (lf 1237141) (lf 1237141)) (node (lf 1482805) (lf 9150666041026793046100) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029609626) (lf 1130525566220091472) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162479) (lf 7969876227838769135638) (lf 3162479) (lf 3162479))) (node (node (lf 1302685) (lf 7822338316140471222316) (lf 1302685) (lf 1302685)) (node (lf 5033746499) (lf 134705744773128) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643271) (lf 8191102041038283653128) (lf 128108608643271) (lf 128108608643271)) (node (lf 864790093561856052) (lf 7674728330355460833316) (lf 864790093561856052) (lf 864790093561856052)))) (node (node (node (lf 581639) (lf 9060565078) (lf 7453340386469849055280) (lf 581639)) (node (lf 128104984289447) (lf 9150666023434607001652) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724082829) (lf 1130494776941264932) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 8781343810401557757964) (lf 2023669) (lf 2023669))) (node (node (lf 1187981) (lf 8265096193911231774748) (lf 8191327260602071187536) (lf 1187981)) (node (lf 12819226795) (lf 1008911876761583680) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237843) (lf 138004279984176) (lf 121510599237843) (lf 121510599237843)) (node (lf 3326223) (lf 7969876226739257507860) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 918826690074476584) (lf 50031738740763) (lf 50031738740763)) (node (lf 434217) (lf 1008926170412744794) (lf 434217) (lf 434217)) (node (lf 6510338139) (lf 6124949611188743929864) (lf 6510338139) (lf 6510338139)) (node (lf 918820095219302428) (lf 8781623039076013375510) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 1335331) (lf 1116987273641639980) (lf 1335331) (lf 1335331)) (node (lf 46734412128323) (lf 1130507969470382092) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870068535266164902) (lf 8191147077034557440008) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 864793387331960839) (lf 8191120071929467584550) (lf 864793387331960839) (lf 864793387331960839))))) (node (node (node (node (lf 286739) (lf 105562176667712) (lf 7674728331454972461094) (lf 286739)) (node (lf 3557105701) (lf 7527136372163099492404) (lf 3557105701) (lf 3557105701)) (node (lf 98531217821735768159698950) (lf 1103489670777962516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177901) (lf 8191246156226359771144) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155085) (lf 1117015861950873696) (lf 1071984266475061296) (lf 1155085)) (node (lf 102816082649251) (lf 1008908577555529786) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 1130507971215212582) (lf 6376005711) (lf 6376005711)) (node (lf 16645021926) (lf 7969849200743446724620) (lf 16645021926) (lf 16645021926))) (node (node (lf 14161207443) (lf 1080949679992946716) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783081) (lf 8486511192379956658252) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526963769431) (lf 1103496271069052996) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309863) (lf 7453232285785140805654) (lf 3309863) (lf 3309863))) (node (node (lf 15944663597068) (lf 8486511172588747358248) (lf 15944663597068) (lf 15944663597068)) (node (lf 1126004372998078618) (lf 1130480481410842632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321437) (lf 8191029983444245594120) (lf 15101321437) (lf 15101321437)) (node (lf 1035920282332479528) (lf 7453376403172240179226) (lf 1035920282332479528) (lf 1035920282332479528)))) (node (node (node (lf 1335443) (lf 1008918476045942860) (lf 8191291208715307974694) (lf 1335443)) (node (lf 6912548903) (lf 9150503893848021368884) (lf 6912548903) (lf 6912548903)) (node (lf 48383880888328) (lf 1103489670912180246) (lf 48383880888328) (lf 48383880888328)) (node (lf 16108085422) (lf 1071984263790706696) (lf 16108085422) (lf 16108085422))) (node (node (lf 7527046280383705464964) (lf 1117024657037197323) (lf 7969930293024530235454) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 1116994970223198266) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 1130507971483648042) (lf 123709085556881) (lf 123709085556881)) (node (lf 137455329968348) (lf 1044957168736649228) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 12147990677) (lf 7822230227550390878248) (lf 12147990677) (lf 12147990677)) (node (lf 8855301943827497320592) (lf 981901274113589332) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 51683154083914) (lf 134705745281094) (lf 51683154083914) (lf 51683154083914)) (node (lf 3350935) (lf 8781442895090918227990) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 9150395803058917769260) (lf 6375596055) (lf 6375596055)) (node (lf 105565935583390) (lf 1103489669972656136) (lf 105565935583390) (lf 105565935583390)) (node (lf 802884) (lf 7969732104954111623176) (lf 802884) (lf 802884)) (node (lf 981879286095626284) (lf 7969759141945038684196) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 11074084997) (lf 1117009264881107028) (lf 7674728333653995716650) (lf 11074084997)) (node (lf 22542605918217) (lf 981883681927544884) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 1130500273828397082) (lf 1679437) (lf 1679437)) (node (lf 132507057856689) (lf 5682272791614206427148) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302663) (lf 810733701947621404) (lf 1044953873959813188) (lf 1302663)) (node (lf 7449485359) (lf 981890277923536960) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1103489672657010736) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 1044926382947483668) (lf 3227913) (lf 3227913))) (node (node (lf 1777815) (lf 7527136365566029725736) (lf 1777815) (lf 1777815)) (node (lf 134152566751396) (lf 1080983764853276758) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832853205) (lf 1130534362313244752) (lf 14832853205) (lf 14832853205)) (node (lf 3342703) (lf 7674737329858134196246) (lf 3342703) (lf 3342703))) (node (node (lf 15101075615) (lf 954857684774584364) (lf 15101075615) (lf 15101075615)) (node (lf 13356277955) (lf 1103463281961631756) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 7231889363602151653384) (lf 135805324288199) (lf 135805324288199)) (node (lf 954862082686615563) (lf 8191246171619522560036) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 1630343) (lf 1008926169741606923) (lf 7305793455477668479024) (lf 1630343)) (node (lf 128104447385737) (lf 8265006138411358617658) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 1130507971080994852) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 7231871351402665394188) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 1008892084881113116) (lf 1071984268622544976) (lf 11879456905)) (node (lf 16040583343) (lf 1080969471202246720) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 1130511271360757822) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162391) (lf 7674755343157132083220) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 8265096200508301541416) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 991273) (lf 8855473103149164445786) (lf 991273) (lf 991273)) (node (lf 52232909938767) (lf 7453115184498247565320) (lf 52232909938767) (lf 52232909938767)) (node (lf 85767678558219) (lf 6494001596149522546714) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 3422904355) (lf 9150566939844758159404) (lf 3422904355) (lf 3422904355)) (node (lf 696389) (lf 1130514566540247052) (lf 696389) (lf 696389)) (node (lf 136904835915945) (lf 7305766411889671651336) (lf 136904835915945) (lf 136904835915945)) (node (lf 954865381221548043) (lf 7305703377987562766374) (lf 954865381221548043) (lf 954865381221548043))))) (node (node (node (node (lf 1106053) (lf 1035933476472012864) (lf 7453376409769309945894) (lf 1106053)) (node (lf 99517145063587) (lf 8265006135112823734324) (lf 99517145063587) (lf 99517145063587)) (node (lf 15436669062) (lf 1103496267847827476) (lf 15436669062) (lf 15436669062)) (node (lf 62129856929895) (lf 7969903241739952013320) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000833945388945089052676) (lf 126450951569419) (lf 7969876249829001691198) (lf 81000833945388945089052676)) (node (lf 837764100167843978) (lf 8486484160886587736122) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731147) (lf 1130512369261789222) (lf 7449731147) (lf 7449731147)) (node (lf 1121531563521933528) (lf 7674728317161321299980) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1220629) (lf 6862963506918730334248) (lf 1220629) (lf 1220629)) (node (lf 97318390276241) (lf 8855473095452583051340) (lf 97318390276241) (lf 97318390276241)) (node (lf 8120901717) (lf 1130525565414785092) (lf 8120901717) (lf 8120901717)) (node (lf 3244331) (lf 8781397859094644441110) (lf 3244331) (lf 3244331))) (node (node (lf 14832345243) (lf 1035920280386322472) (lf 14832345243) (lf 14832345243)) (node (lf 1564735) (lf 1130485978969063432) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 6493947543058389352456) (lf 123709890961617) (lf 123709890961617)) (node (lf 1080956278606266408) (lf 1044953871141240858) (lf 1080956278606266408) (lf 1080956278606266408)))) (node (node (node (lf 1089541) (lf 1117004866834595916) (lf 8781623047872106397734) (lf 1089541)) (node (lf 96218610196643) (lf 8486457135990288580660) (lf 96218610196643) (lf 96218610196643)) (node (lf 58829979639883) (lf 1103492969447112726) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856716849) (lf 6124985642184786214924) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253969) (lf 8043537106642709839900) (lf 1044953873557159998) (lf 253969)) (node (lf 130304007577765) (lf 8043699256020504772672) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329734800) (lf 1130512369530224682) (lf 123159329734800) (lf 123159329734800)) (node (lf 770110) (lf 7010438369321756573716) (lf 770110) (lf 770110))) (node (node (lf 14295670933) (lf 8486313014205142695976) (lf 14295670933) (lf 14295670933)) (node (lf 434227) (lf 1008922871877861460) (lf 434227) (lf 434227)) (node (lf 423388398255423514) (lf 1103496271471706186) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3162443) (lf 7674701301061115166742) (lf 3162443) (lf 3162443))) (node (node (lf 1564831) (lf 8486340038001930223660) (lf 1564831) (lf 1564831)) (node (lf 1581121) (lf 1103492968507588616) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 6272640657369000624136) (lf 1892455) (lf 1892455)) (node (lf 1035922481624170540) (lf 8191147092427720228900) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 13221601413) (lf 119852807929867) (lf 7674755355251759988778) (lf 13221601413)) (node (lf 3288670245) (lf 1008905279691817012) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 1103492969715548186) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919587504) (lf 7231799293808627335180) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1187857) (lf 7527136358968959959068) (lf 8191291226307494019142) (lf 1187857)) (node (lf 4228243495) (lf 1080969471202082880) (lf 4228243495) (lf 4228243495)) (node (lf 981901281160872082) (lf 1103492971191943216) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195149) (lf 8781442893991406600212) (lf 3195149) (lf 3195149))) (node (node (lf 14563844233) (lf 8265006128515753967656) (lf 14563844233) (lf 14563844233)) (node (lf 417831) (lf 1080987063388209238) (lf 417831) (lf 417831)) (node (lf 15101305037) (lf 1103512765085892696) (lf 15101305037) (lf 15101305037)) (node (lf 102263909990407) (lf 7674755344256643710998) (lf 102263909990407) (lf 102263909990407))) (node (node (lf 12953297041) (lf 954857686116761644) (lf 12953297041) (lf 12953297041)) (node (lf 13624729795) (lf 1130488178260787212) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 7969759126551875895304) (lf 127008828350631) (lf 127008828350631)) (node (lf 1008905281637974068) (lf 8781559996377811468324) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 11342520453) (lf 119853881704455) (lf 7453376415266868084784) (lf 11342520453)) (node (lf 1044928033423917192) (lf 9150449853951027707962) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510062301325) (lf 1130512369127571492) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023603) (lf 7010528436916257636364) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 1116978477548617756) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 8265096220299510841420) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106587159) (lf 1130514569895690302) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162395) (lf 8191327227616722354196) (lf 3162395) (lf 3162395))) (node (node (lf 120409073885339) (lf 9150539916047970631720) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 9150666044325327929434) (lf 1531963) (lf 1531963)) (node (lf 6376054863) (lf 6124985639985762959368) (lf 6376054863) (lf 6376054863)) (node (lf 85770967531548) (lf 7453232287984164061210) (lf 85770967531548) (lf 85770967531548))) (node (node (lf 12013838499) (lf 9150593961442522431532) (lf 12013838499) (lf 12013838499)) (node (lf 116561924366530) (lf 1130525561656688652) (lf 116561924366530) (lf 116561924366530)) (node (lf 131957033582760) (lf 1044939576281907208) (lf 131957033582760) (lf 131957033582760)) (node (lf 981886982408585274) (lf 8191147093527231856678) (lf 981886982408585274) (lf 981886982408585274))))) (node (node (node (node (lf 1597573) (lf 1116998269764829248) (lf 1044943976341749798) (lf 1597573)) (node (lf 99517145063557) (lf 9150449850652492824628) (lf 99517145063557) (lf 99517145063557)) (node (lf 4765294601) (lf 1103512760522489876) (lf 4765294601) (lf 4765294601)) (node (lf 7449960551) (lf 8191291192222633558024) (lf 7449960551) (lf 7449960551))) (node (node (lf 112709673787525) (lf 1117019160754192486) (lf 7674737351848366751806) (lf 112709673787525)) (node (lf 26941055131661) (lf 8486511182484352008250) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 1130517866820010022) (lf 1712209) (lf 1712209)) (node (lf 136905574121688) (lf 8191246158425383026700) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 46732801187861) (lf 8043555127638289121320) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 981901273039814740) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885013) (lf 1130534361507938372) (lf 16711885013) (lf 16711885013)) (node (lf 3211569) (lf 7969759134248457289750) (lf 3211569) (lf 3211569))) (node (node (lf 14832345229) (lf 1116985074618548264) (lf 14832345229) (lf 14832345229)) (node (lf 4362592287) (lf 1103473177297993736) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764496) (lf 1044919785072312328) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1116985075893731368) (lf 7231871364596804927524) (lf 1116985075893731368) (lf 1116985075893731368)))) (node (node (node (lf 4630585349) (lf 116557561380948) (lf 7969786166841337839658) (lf 4630585349)) (node (lf 783718705347707014) (lf 981883680853770292) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 99740291233317385855918090) (lf 1103500666028621846) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129789599792) (lf 7231790286609372577804) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 647215) (lf 7527046286976412385308) (lf 7674737355146901635140) (lf 647215)) (node (lf 1062946280693907620) (lf 9150503900445091135552) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 1130517867088445482) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 7305649324896429572116) (lf 3219847) (lf 3219847))) (node (node (lf 7822230220957683957892) (lf 7084387486198430908456) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 8855473099850629562452) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066955) (lf 1130534361910591562) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342667) (lf 8781505945485701529622) (lf 3342667) (lf 3342667))) (node (node (lf 14966579355) (lf 8043645201829859950636) (lf 14966579355) (lf 14966579355)) (node (lf 12953567408) (lf 1103500665089097736) (lf 12953567408) (lf 12953567408)) (node (lf 60480052543558) (lf 7305658325498614562824) (lf 60480052543558) (lf 60480052543558)) (node (lf 1116987273641295883) (lf 7674701308757696561188) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 1105927) (lf 123154631229526) (lf 8781559999676346351658) (lf 1105927)) (node (lf 97318121824421) (lf 8855473082258443518004) (lf 97318121824421) (lf 97318121824421)) (node (lf 43985633050636) (lf 1130525562596212762) (lf 43985633050636) (lf 43985633050636)) (node (lf 811091) (lf 7010456379322219577356) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 9150449837458353291292) (lf 1044953874094030918) (lf 3288473609)) (node (lf 11879702695) (lf 981890278997311552) (lf 11879702695) (lf 11879702695)) (node (lf 48384216547396) (lf 1103500667773452336) (lf 48384216547396) (lf 48384216547396)) (node (lf 3162383) (lf 8191210134026410508308) (lf 3162383) (lf 3162383))) (node (node (lf 32437673631771) (lf 9150449844055423057960) (lf 32437673631771) (lf 32437673631771)) (node (lf 319511) (lf 131948912394326) (lf 319511) (lf 319511)) (node (lf 14832738461) (lf 134706148212846) (lf 14832738461) (lf 14832738461)) (node (lf 837755296490422283) (lf 8191291199919214952470) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 1843345) (lf 1008900880974135340) (lf 1843345) (lf 1843345)) (node (lf 15235375299) (lf 1130494775330652172) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 7305703361494888349704) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1116991671687872519) (lf 1044957170347261988) (lf 1116991671687872519) (lf 1116991671687872519)))) (node (node (node (lf 106507) (lf 1117012562409111563) (lf 8781541988576371720240) (lf 106507)) (node (lf 58827831877675) (lf 918836585679126586) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132676) (lf 1103500666968145956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859795) (lf 8191120057635816423436) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 9150566931048665137180) (lf 1812127763) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 981896874993303628) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 1130525565012131902) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293467) (lf 7453178242589612261398) (lf 3293467) (lf 3293467))) (node (node (lf 8043492070650799079562) (lf 92366090977320) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34088820293658) (lf 1080987063388291168) (lf 34088820293658) (lf 34088820293658)) (node (lf 123160269373598) (lf 6124994647185017716744) (lf 123160269373598) (lf 123160269373598)) (node (lf 1116978478823964700) (lf 7453250302382673575962) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 15235080355) (lf 1080958476085968940) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 1130485979774369812) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076801099) (lf 7674728314962298044424) (lf 61030076801099) (lf 61030076801099)) (node (lf 102261695397899) (lf 7453340380972290916390) (lf 102261695397899) (lf 102261695397899)))))) (node (node (node (node (node (lf 286725) (lf 1116994970222805003) (lf 8781505954281794551846) (lf 286725)) (node (lf 3020202019) (lf 8264979113515059462196) (lf 3020202019) (lf 3020202019)) (node (lf 6912925767) (lf 1130500273425743892) (lf 6912925767) (lf 6912925767)) (node (lf 60480320782378) (lf 7453376393276635529224) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1269899) (lf 123154631311456) (lf 1044953872617635888) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 8855392020763685584954) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898083468) (lf 1130496976098770982) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007253) (lf 7231979437793722482700) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 1035913683316555804) (lf 14161191059) (lf 14161191059)) (node (lf 97318524526761) (lf 1117004865827684428) (lf 97318524526761) (lf 97318524526761)) (node (lf 5973401685) (lf 1103490773510832196) (lf 5973401685) (lf 5973401685)) (node (lf 3211559) (lf 1044925283570057238) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 981877084857778216) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 9150666050922397696102) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510329944) (lf 7453160220494521352200) (lf 6510329944) (lf 6510329944)) (node (lf 954855489039663144) (lf 7674701303260138422298) (lf 954855489039663144) (lf 954855489039663144)))) (node (node (node (lf 1204363) (lf 112159514869836) (lf 1044946175365038118) (lf 1204363)) (node (lf 810740302977712260) (lf 8486421107193269551156) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436383241) (lf 1130496975025029142) (lf 5436383241) (lf 5436383241)) (node (lf 16108085478) (lf 8781623031379431981064) (lf 16108085478) (lf 16108085478))) (node (node (lf 112711552966797) (lf 136347495776267) (lf 7674755366246876266558) (lf 112711552966797)) (node (lf 24741830492172) (lf 8855473085556978401338) (lf 24741830492172) (lf 24741830492172)) (node (lf 7584096337) (lf 1103512761730449446) (lf 7584096337) (lf 7584096337)) (node (lf 2007277) (lf 8781559983183671934988) (lf 2007277) (lf 2007277))) (node (node (lf 14295408787) (lf 9150359772062875484200) (lf 14295408787) (lf 14295408787)) (node (lf 7084346957107568115856) (lf 1117009263874195540) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 52232909905947) (lf 1130522267014070342) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227961) (lf 7969786155846221561878) (lf 3227961) (lf 3227961))) (node (node (lf 4228112411) (lf 8264952087519248678956) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405471) (lf 1130500272620437512) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 7305649318299359805448) (lf 15504007363) (lf 15504007363)) (node (lf 954857688331354156) (lf 8191102056431446442020) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 4630683653) (lf 1035944471588290644) (lf 1044939578563608618) (lf 4630683653)) (node (lf 1384489) (lf 1116991671688151092) (lf 1384489) (lf 1384489)) (node (lf 119860459298954) (lf 1130493676758532122) (lf 119860459298954) (lf 119860459298954)) (node (lf 132507192074417) (lf 8191020978444014092300) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433745) (lf 7527082315773431414812) (lf 8191291225207982391364) (lf 1433745)) (node (lf 3288719403) (lf 954868681233039424) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 138004279935018) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 7453232284685629177876) (lf 3318163) (lf 3318163))) (node (node (lf 10134659209) (lf 837761896781660200) (lf 10134659209) (lf 10134659209)) (node (lf 3557072917) (lf 1008926169741606998) (lf 3557072917) (lf 3557072917)) (node (lf 9224362949183415074970) (lf 134705745363024) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211631) (lf 8191237156723686408214) (lf 3211631) (lf 3211631))) (node (node (lf 12953313437) (lf 8486421102795223040044) (lf 12953313437) (lf 12953313437)) (node (lf 5570650179) (lf 138004279656456) (lf 5570650179) (lf 5570650179)) (node (lf 135805726957799) (lf 1044926382142177288) (lf 135805726957799) (lf 135805726957799)) (node (lf 918833285130780683) (lf 7969876235535350530084) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 1122439) (lf 9329000534) (lf 7674701315354766327856) (lf 1122439)) (node (lf 128104447402121) (lf 7822284280641524072506) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871749) (lf 1130496975964553252) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056437) (lf 7969732107153134878732) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 954848890023739420) (lf 1044953874765119568) (lf 11879456909)) (node (lf 16040452267) (lf 8855446067257749012544) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237829) (lf 1103512762401538096) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178773) (lf 8191237155624174780436) (lf 3178773) (lf 3178773))) (node (node (lf 85231410240267290920763402) (lf 9150503887250951602216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 991285) (lf 8855446081551400173658) (lf 991285) (lf 991285)) (node (lf 6510338135) (lf 6493884492663606050824) (lf 6510338135) (lf 6510338135)) (node (lf 954848888546885643) (lf 1071984264730230806) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 2617548835) (lf 8265123224305089069100) (lf 2617548835) (lf 2617548835)) (node (lf 5704818755) (lf 1103489670241091596) (lf 5704818755) (lf 5704818755)) (node (lf 9076870067985174806694) (lf 1044931879700398088) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 864793387331960843) (lf 1044928583178731558) (lf 864793387331960843) (lf 864793387331960843))))) (node (node (node (node (lf 548883) (lf 105558888153099) (lf 7969876236634862157862) (lf 548883)) (node (lf 3557138469) (lf 7822284277342989189172) (lf 3557138469) (lf 3557138469)) (node (lf 13356253318) (lf 1103490770289606676) (lf 13356253318) (lf 13356253318)) (node (lf 15906480301) (lf 1044943974328483848) (lf 15906480301) (lf 15906480301))) (node (node (lf 42333143932933) (lf 1117015862219309152) (lf 7305793463174249873470) (lf 42333143932933)) (node (lf 6862972516324592599178) (lf 1035930175722405946) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 1103489671985922086) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 8191210129628363997196) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 1116978477548781596) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849705) (lf 1008918473831350348) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120901719) (lf 1130517868833275972) (lf 8120901719) (lf 8120901719)) (node (lf 3326247) (lf 7969741119849947774998) (lf 3326247) (lf 3326247))) (node (node (lf 1946320908) (lf 1008898682622050344) (lf 1946320908) (lf 1946320908)) (node (lf 1126004372998013082) (lf 1103463281693196296) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025179345) (lf 1044917586049024008) (lf 123710025179345) (lf 123710025179345)) (node (lf 1035920282600914984) (lf 7674755346455666966554) (lf 1035920282600914984) (lf 1035920282600914984)))) (node (node (node (lf 1597587) (lf 112157300195339) (lf 1044949473899970598) (lf 1597587)) (node (lf 6912532515) (lf 954862082821095476) (lf 6912532515) (lf 6912532515)) (node (lf 1663051) (lf 1130511268676403222) (lf 1663051) (lf 1663051)) (node (lf 131957436235950) (lf 5534689831825006821388) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7527046286980976582794) (lf 1117024658312331376) (lf 1044949475510583358) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 9150666026733141884986) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579089) (lf 1103489672254357546) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449862207) (lf 6124994653782087483412) (lf 7449862207) (lf 7449862207))) (node (node (lf 14295474325) (lf 810740297675210792) (lf 14295474325) (lf 14295474325)) (node (lf 8855301943827497287824) (lf 8855419056655101018196) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 51683154083866) (lf 138004280164422) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162439) (lf 7231979443291280621590) (lf 3162439) (lf 3162439))) (node (node (lf 6375858207) (lf 7084387488397454164012) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299262110) (lf 1130511267736879112) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 802852) (lf 8191093033839028895752) (lf 802852) (lf 802852)) (node (lf 1008900883859898412) (lf 7453277329477995986980) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 13221568645) (lf 1117009263874179083) (lf 7453376411968333201450) (lf 13221568645)) (node (lf 3288670247) (lf 8855419039062914973748) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921925) (lf 1130507970409906202) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057660081) (lf 6124994649384040972300) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433735) (lf 9150395794262824747036) (lf 1071984267817238596) (lf 1433735)) (node (lf 3154468903) (lf 1008911876090413120) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 1130511270421233712) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 6494019607249497178132) (lf 3260681) (lf 3260681))) (node (node (lf 14563860617) (lf 7822284270745919422504) (lf 14563860617) (lf 14563860617)) (node (lf 134152566751380) (lf 1117012562409111638) (lf 134152566751380) (lf 134152566751380)) (node (lf 14832853197) (lf 1103503968992739416) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 7969885235038023893014) (lf 3252619) (lf 3252619))) (node (node (lf 1286289) (lf 8043735273822407524396) (lf 1286289) (lf 1286289)) (node (lf 13624713411) (lf 1130484879725854732) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288167) (lf 7305676339897124077576) (lf 135805324288167) (lf 135805324288167)) (node (lf 98965106901044) (lf 7674755351953225105444) (lf 98965106901044) (lf 98965106901044)))) (node (node (node (lf 1122313) (lf 1008926172627337306) (lf 7453367408067613327408) (lf 1122313)) (node (lf 128104984289417) (lf 8486367067296275890234) (lf 128104984289417) (lf 128104984289417)) (node (lf 121510062301381) (lf 1103489671851704356) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056439) (lf 7453232280287582666764) (lf 2056439) (lf 2056439))) (node (node (lf 14026940553) (lf 1035913683047989276) (lf 1071984269159415896) (lf 14026940553)) (node (lf 1450033) (lf 1116998268758081600) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 1103490773108179006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211543) (lf 7969903248337021779988) (lf 3211543) (lf 3211543))) (node (node (lf 102815008792731) (lf 8486457129393218813992) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362510377) (lf 9150621008329054142554) (lf 4362510377) (lf 4362510377)) (node (lf 6376087639) (lf 7674476113383164837896) (lf 6376087639) (lf 6376087639)) (node (lf 85771235803164) (lf 7010510430214329516058) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 6644129827) (lf 8486511174787770613804) (lf 6644129827) (lf 6644129827)) (node (lf 5704884293) (lf 1103496267310956556) (lf 5704884293) (lf 5704884293)) (node (lf 136905372803241) (lf 7453340364479616499720) (lf 136905372803241) (lf 136905372803241)) (node (lf 954865384912748602) (lf 7453277330577507614758) (lf 954865384912748602) (lf 954865384912748602))))) (node (node (node (node (lf 1138821) (lf 105560230330375) (lf 7674737338654227218470) (lf 1138821)) (node (lf 99517413499043) (lf 8486367063997741006900) (lf 99517413499043) (lf 99517413499043)) (node (lf 126457193447558) (lf 1103500665894404116) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584211051) (lf 8191264170624869285896) (lf 7584211051) (lf 7584211051))) (node (node (lf 81000834017446539126980612) (lf 1080990363466727526) (lf 1044942878440718398) (lf 81000834017446539126980612)) (node (lf 837765199679471754) (lf 981886980462428218) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989319) (lf 1103492970520854566) (lf 6375989319) (lf 6375989319)) (node (lf 136905708437736) (lf 7969876222341210996748) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 46731190509587) (lf 7084324435803647606824) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030833321) (lf 9150621000632472748108) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967257) (lf 134705745264708) (lf 8120967257) (lf 8120967257)) (node (lf 3260715) (lf 6494019608349008805910) (lf 3260715) (lf 3260715))) (node (node (lf 86322065875085) (lf 8855473075661373751336) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592315) (lf 1130488177992351752) (lf 4362592315) (lf 4362592315)) (node (lf 15101305049) (lf 7305604282303086018568) (lf 15101305049) (lf 15101305049)) (node (lf 1080956278874701864) (lf 1044957169676173338) (lf 1080956278874701864) (lf 1080956278874701864)))) (node (node (node (lf 872488965) (lf 1117004867103031372) (lf 1044957170481479718) (lf 872488965)) (node (lf 127004935774371) (lf 954862084163272756) (lf 127004935774371) (lf 127004935774371)) (node (lf 58829979607107) (lf 1130514567211335702) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584202832) (lf 6272559594774731063308) (lf 7584202832) (lf 7584202832))) (node (node (lf 385041) (lf 8264898035527627112476) (lf 8781623061066245931070) (lf 385041)) (node (lf 130304007577741) (lf 8265060184905422045248) (lf 130304007577741) (lf 130304007577741)) (node (lf 131955422757008) (lf 1103492970789290026) (lf 131955422757008) (lf 131955422757008)) (node (lf 3162371) (lf 7453160227091591118868) (lf 3162371) (lf 3162371))) (node (node (lf 99516339626117) (lf 810740299017388072) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959857203) (lf 8855446078252865290324) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350219) (lf 1130517869235929162) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195211) (lf 7969849206241004863510) (lf 3195211) (lf 3195211))) (node (node (lf 1826975) (lf 837764095804915756) (lf 1826975) (lf 1826975)) (node (lf 4362592305) (lf 1130514566271811592) (lf 4362592305) (lf 4362592305)) (node (lf 61029808365607) (lf 6494001586253917896712) (lf 61029808365607) (lf 61029808365607)) (node (lf 94565113888779) (lf 1044931881579446308) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 11074183301) (lf 119856096297046) (lf 7969903260431649685546) (lf 11074183301)) (node (lf 26940786647049) (lf 8855446060660679245876) (lf 26940786647049) (lf 26940786647049)) (node (lf 43985633099844) (lf 1130514567479771162) (lf 43985633099844) (lf 43985633099844)) (node (lf 1085498367919390896) (lf 7305586270103599759372) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1140957193) (lf 8043645193033766928412) (lf 1044949476047454278) (lf 1140957193)) (node (lf 7449468967) (lf 1116998268757917760) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 1130514568956166192) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 7231979442191768993812) (lf 3244301) (lf 3244301))) (node (node (lf 1777801) (lf 8486367057400671240232) (lf 1777801) (lf 1777801)) (node (lf 417815) (lf 1117015860944044118) (lf 417815) (lf 417815)) (node (lf 15101304989) (lf 1130534362850115672) (lf 15101304989) (lf 15101304989)) (node (lf 756690501989793803) (lf 7969903249436533407766) (lf 756690501989793803) (lf 756690501989793803))) (node (node (lf 15100780689) (lf 8855392013067104190508) (lf 15100780689) (lf 15100780689)) (node (lf 14161600707) (lf 1103472078054785036) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 1044928581165465608) (lf 135805726941383) (lf 135805726941383)) (node (lf 1035926879402246196) (lf 7969930278730879074340) (lf 1035926879402246196) (lf 1035926879402246196)))) (node (node (node (lf 11342585993) (lf 119855827992666) (lf 7674737344151785357360) (lf 11342585993)) (node (lf 1044931881915957384) (lf 7822338323837052616762) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306155323533) (lf 1130514568150859812) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056419) (lf 7305676342096147333132) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 8265123215508996046876) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 954875278302806092) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775721031) (lf 1130517868430622782) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195163) (lf 1044953870738587668) (lf 3195163) (lf 3195163))) (node (node (lf 120409073901723) (lf 981877083784003624) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 1035951066711900256) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376054815) (lf 7305577260705321746440) (lf 6376054815) (lf 6376054815)) (node (lf 85771235967004) (lf 8191102050933888303130) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 15235063971) (lf 1035922479409578028) (lf 15235063971) (lf 15235063971)) (node (lf 954875284410613892) (lf 134705744805900) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355080093864) (lf 8781505937789120135176) (lf 136355080093864) (lf 136355080093864)) (node (lf 981886982677020730) (lf 1044931881713664038) (lf 981886982677020730) (lf 981886982677020730))))) (node (node (node (node (lf 1138823) (lf 1116998268757737483) (lf 8781541983078813581350) (lf 1138823)) (node (lf 99517413499013) (lf 7822338320538517733428) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973352519) (lf 1130534358286712852) (lf 5973352519) (lf 5973352519)) (node (lf 7449960527) (lf 1044949471886704648) (lf 7449960527) (lf 7449960527))) (node (node (lf 95118293082253) (lf 131948912394247) (lf 7969885257028256448574) (lf 95118293082253)) (node (lf 24741897609229) (lf 1008908578226700346) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434573) (lf 1103500667102363686) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056411) (lf 7674755338759085572108) (lf 2056411) (lf 2056411))) (node (node (lf 10182836931262867980292) (lf 8264916056523206393896) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106114751733905) (lf 1008922871206690900) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711950553) (lf 1130514570432561222) (lf 16711950553) (lf 16711950553)) (node (lf 3244337) (lf 7010555464011580047382) (lf 3244337) (lf 3244337))) (node (node (lf 121506572181645) (lf 9150666016837537234984) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341791) (lf 1130494775062216712) (lf 4228341791) (lf 4228341791)) (node (lf 843875) (lf 8781343808202534502408) (lf 843875) (lf 843875)) (node (lf 810742500255236140) (lf 7305658340891777351716) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1409392645) (lf 981901273039798283) (lf 7231979454286396899370) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 1008905279020646452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 1130522263792844822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7583957040) (lf 7305577262904345001996) (lf 7583957040) (lf 7583957040))) (node (node (lf 81605370723245044590002182) (lf 7822194192156302082076) (lf 7969885260326791331908) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 954868679890862144) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 1103500667370799146) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 7453223277486374420500) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 837761895439482920) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 9150621005030519259220) (lf 12148170899) (lf 12148170899)) (node (lf 122610245001371) (lf 1103500669920936016) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211601) (lf 7305793441184017317910) (lf 3211601) (lf 3211601))) (node (node (lf 12819095703) (lf 864785693569187884) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 1130522262853320712) (lf 1597507) (lf 1597507)) (node (lf 60480052543526) (lf 7453232278088559411208) (lf 60480052543526) (lf 60480052543526)) (node (lf 1116987274916986924) (lf 7969849213937586257956) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 73735) (lf 126452897726550) (lf 7969930282029413957674) (lf 73735)) (node (lf 92919941079177) (lf 9150620987438333214772) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082885) (lf 138004279803930) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 7453178237092054122508) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 918820093004709916) (lf 8781623065464292442182) (lf 5435957257)) (node (lf 12819243183) (lf 8855419045659984740416) (lf 12819243183) (lf 12819243183)) (node (lf 48384216547348) (lf 1130522265537675312) (lf 48384216547348) (lf 48384216547348)) (node (lf 3211535) (lf 7305793440084505690132) (lf 3211535) (lf 3211535))) (node (node (lf 50029725442067) (lf 7822338313941447966760) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228276263) (lf 136347495776342) (lf 4228276263) (lf 4228276263)) (node (lf 8265136760400524181660) (lf 138004683096174) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 837755301926486044) (lf 1044949472826228758) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 1843393) (lf 1035922479141011500) (lf 1843393) (lf 1843393)) (node (lf 8338874188302428700867) (lf 1130496974353940492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 7453277314084833198088) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1116991672695062580) (lf 1071984265669754916) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 221195) (lf 1117012563684425818) (lf 7674755358550294872112) (lf 221195)) (node (lf 58827831894059) (lf 9150503897146556252218) (lf 58827831894059) (lf 58827831894059)) (node (lf 8117504253868195217548) (lf 1130525563267301412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 8781415867995595816972) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 8486511165991677591580) (lf 3422773267) (lf 3422773267)) (node (lf 91882494649641645491191848) (lf 1008918473160179788) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 423386749323591750) (lf 134705745215550) (lf 423386749323591750) (lf 423386749323591750)) (node (lf 3178789) (lf 8191048005539336503318) (lf 3178789) (lf 3178789))) (node (node (lf 8043618172539944263818) (lf 1080956277062549544) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34088820228122) (lf 1117015860944126048) (lf 34088820228122) (lf 34088820228122)) (node (lf 15034212510) (lf 6493929528659879837704) (lf 15034212510) (lf 15034212510)) (node (lf 774711497837576199) (lf 7674611231267590848538) (lf 774711497837576199) (lf 774711497837576199))) (node (node (lf 12013887651) (lf 1116987273641803820) (lf 12013887651) (lf 12013887651)) (node (lf 116561924366468) (lf 1130488178797658132) (lf 116561924366468) (lf 116561924366468)) (node (lf 61030076604459) (lf 7969876220142187741192) (lf 61030076604459) (lf 61030076604459)) (node (lf 102263910383674) (lf 7674701309857208188966) (lf 102263910383674) (lf 102263910383674)))))) (node (node (node (node (node (lf 286727) (lf 1116994971498381370) (lf 7305793449980110340134) (lf 286727)) (node (lf 3557072931) (lf 837768493851426868) (lf 3557072931) (lf 3557072931)) (node (lf 56630151012419) (lf 1103486372243030036) (lf 56630151012419) (lf 56630151012419)) (node (lf 58830449360938) (lf 7674737322161552801800) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1400971) (lf 1080987064931844192) (lf 8781623053369664536624) (lf 1400971)) (node (lf 102816082665643) (lf 9150539925943575281722) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 1103478676869480486) (lf 5436465227) (lf 5436465227)) (node (lf 2007221) (lf 7453340366678639755276) (lf 2007221) (lf 2007221))) (node (node (lf 10403111059) (lf 8855473069064303984668) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 8265123241897275113548) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882133) (lf 1130512371275055172) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227943) (lf 7010510428015306260502) (lf 3227943) (lf 3227943))) (node (node (lf 1946370068) (lf 8855419032465845207080) (lf 1946370068) (lf 1946370068)) (node (lf 102816351084699) (lf 1117024657037197418) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510329936) (lf 7674521149379438624776) (lf 6510329936) (lf 6510329936)) (node (lf 92368037134376) (lf 8191210137324945391642) (lf 92368037134376) (lf 92368037134376)))) (node (node (node (lf 1335435) (lf 981896874993221643) (lf 8781559997477323096102) (lf 1335435)) (node (lf 810742502000967812) (lf 918833287144243252) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5973254153) (lf 1130500273559961622) (lf 5973254153) (lf 5973254153)) (node (lf 131957436235950) (lf 1044957168468213768) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 6346382602072256233604) (lf 136348770959466) (lf 7969903271426765963326) (lf 6346382602072256233604)) (node (lf 26391299260428) (lf 9150620990736868098106) (lf 26391299260428) (lf 26391299260428)) (node (lf 101553901350691461298487312) (lf 1130534359494672422) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007261) (lf 7969930265536739541004) (lf 2007261) (lf 2007261))) (node (node (lf 99516339626131) (lf 7084360464600666636328) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320616) (lf 8265123246295321624660) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 52232909840411) (lf 1103503967784779846) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277113) (lf 8191147084731138834454) (lf 3277113) (lf 3277113))) (node (node (lf 6375596059) (lf 8486313016404165951532) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299262110) (lf 1103486371437723656) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007331) (lf 7453223270889304653832) (lf 15504007331) (lf 15504007331)) (node (lf 94567328825388) (lf 1044926384021225508) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 9463472261) (lf 116557293109332) (lf 8781505956480817807402) (lf 9463472261)) (node (lf 26940786663461) (lf 8265123228703135580212) (lf 26940786663461) (lf 26940786663461)) (node (lf 981896882577490058) (lf 1130494776270176282) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507191877809) (lf 1044916486805815308) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302667) (lf 7822230220953321111580) (lf 1044949475913236548) (lf 1302667)) (node (lf 3288719399) (lf 8855392024062220468288) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 1130534359763107882) (lf 6107586627) (lf 6107586627)) (node (lf 3178761) (lf 7674593213570546450452) (lf 3178761) (lf 3178761))) (node (node (lf 14563860629) (lf 8855274917277769089064) (lf 14563860629) (lf 14563860629)) (node (lf 29140413874196) (lf 1035947767908483158) (lf 29140413874196) (lf 29140413874196)) (node (lf 9224371956382669815962) (lf 138004280246352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244399) (lf 1044942875756363798) (lf 3244399) (lf 3244399))) (node (node (lf 1581215) (lf 918828889097732140) (lf 1581215) (lf 1581215)) (node (lf 6644392003) (lf 1103512759717183496) (lf 6644392003) (lf 6644392003)) (node (lf 131407277777095) (lf 8781397851398063046664) (lf 131407277777095) (lf 131407277777095)) (node (lf 918833289358835764) (lf 7453376408669798318116) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 1237127) (lf 131950455947350) (lf 7969849220534656024624) (lf 1237127)) (node (lf 97318121808009) (lf 864793388808405050) (lf 97318121808009) (lf 97318121808009)) (node (lf 112713566560397) (lf 1103478676735262756) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 6494001588452941152268) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 9150539909450900865052) (lf 8781623070961850581072) (lf 14026940557)) (node (lf 12819226791) (lf 9150593972437638709312) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 1130534360165761072) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195157) (lf 8781532965983954173972) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 954855485751328808) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532521) (lf 9150593986731289870426) (lf 532521) (lf 532521)) (node (lf 53332690001951) (lf 7231754255613330292744) (lf 53332690001951) (lf 53332690001951)) (node (lf 954848892238331932) (lf 7453223280784909303834) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 2885984291) (lf 8486484153190006341676) (lf 2885984291) (lf 2885984291)) (node (lf 5704884293) (lf 1103490769752735756) (lf 5704884293) (lf 5704884293)) (node (lf 136905372803303) (lf 8781442887394336833544) (lf 136905372803303) (lf 136905372803303)) (node (lf 918836583665713163) (lf 7010555472807673069606) (lf 918836583665713163) (lf 918836583665713163))))) (node (node (node (node (lf 548899) (lf 105562445103168) (lf 8191237165519779430438) (lf 548899)) (node (lf 88253503491431971867082756) (lf 864790090273521716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 126457193447558) (lf 1103492969312894996) (lf 126457193447558) (lf 126457193447558)) (node (lf 131957301805228) (lf 8781541966586139164680) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 42334217805837) (lf 126450951569415) (lf 7453367415764194721854) (lf 42334217805837)) (node (lf 783720904639398026) (lf 1116994970223034426) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 1130511269750145062) (lf 5302214727) (lf 5302214727)) (node (lf 991320) (lf 7305793435686459179020) (lf 991320) (lf 991320))) (node (node (lf 14161240211) (lf 9150666010240467468316) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 9150593979034708475980) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510288981) (lf 1103500669115629636) (lf 6510288981) (lf 6510288981)) (node (lf 3162411) (lf 8191102048734865047574) (lf 3162411) (lf 3162411))) (node (node (lf 10537361557) (lf 8855446054063609479208) (lf 10537361557) (lf 10537361557)) (node (lf 1126002723126591642) (lf 1130484879457419272) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321433) (lf 8781325793804024987656) (lf 15101321433) (lf 15101321433)) (node (lf 92368037298216) (lf 7969903251635556663322) (lf 92368037298216) (lf 92368037298216)))) (node (node (node (lf 1597603) (lf 1080976068271767563) (lf 8191327237512327004198) (lf 1597603)) (node (lf 6912598055) (lf 8043735278220454035508) (lf 6912598055) (lf 6912598055)) (node (lf 50032947060803) (lf 1103490770423824406) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040902830) (lf 5682263784414951669772) (lf 16040902830) (lf 16040902830))) (node (node (lf 7527046286980775231620) (lf 7084306414808068325404) (lf 8781587032269226901566) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 7822338327135587500096) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353681) (lf 1130511270018580522) (lf 132506252353681) (lf 132506252353681)) (node (lf 901214) (lf 6272568606372032331796) (lf 901214) (lf 901214))) (node (node (lf 12147925125) (lf 8043591156435308150824) (lf 12147925125) (lf 12147925125)) (node (lf 8855301943827363070096) (lf 9150566961834990714964) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 51683154018330) (lf 1103512763877933126) (lf 51683154018330) (lf 51683154018330)) (node (lf 3227975) (lf 7305766419586253045782) (lf 3227975) (lf 3227975))) (node (node (lf 1302683) (lf 7527109346167288709164) (lf 1302683) (lf 1302683)) (node (lf 105565935485086) (lf 1103490769484300296) (lf 105565935485086) (lf 105565935485086)) (node (lf 6577225764) (lf 1044925282630533128) (lf 6577225764) (lf 6577225764)) (node (lf 1035922479140667399) (lf 7674638258362913259556) (lf 1035922479140667399) (lf 1035922479140667399)))) (node (node (node (lf 10000375941) (lf 1117009265149542484) (lf 7674737340853250474026) (lf 10000375941)) (node (lf 26940786663433) (lf 9150566944242804670516) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 1130511268944838682) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789224625) (lf 6272568601973985820684) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1433759) (lf 837755299711893532) (lf 8781560015069509140550) (lf 1433759)) (node (lf 4228243499) (lf 1035933474257289280) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1103490772168654896) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 7453250299084138692628) (lf 3293449) (lf 3293449))) (node (node (lf 1220745) (lf 864783493203755048) (lf 1220745) (lf 1220745)) (node (lf 1098977826827436180) (lf 1035951066443415638) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832853149) (lf 1130525566756962392) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 8191246163922941165590) (lf 3187075) (lf 3187075))) (node (node (lf 1581213) (lf 8265096202707324796972) (lf 1581213) (lf 1581213)) (node (lf 14161584323) (lf 1103464381473275916) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 7453250292487068925960) (lf 128108608413863) (lf 128108608413863)) (node (lf 98961818288139) (lf 7969903257133114802212) (lf 98961818288139) (lf 98961818288139)))) (node (node (node (lf 2751602697) (lf 1035947770123173978) (lf 7674728336952530599984) (lf 2751602697)) (node (lf 792726454291169416) (lf 864793390150582330) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130306155323589) (lf 1130511269615927332) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 8191102043237306908684) (lf 2023651) (lf 2023651))) (node (node (lf 1450129) (lf 85769021210652) (lf 1450129) (lf 1450129)) (node (lf 35737416605737) (lf 9150666030031676768320) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 1130512370872401982) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227927) (lf 7969930269934786052116) (lf 3227927) (lf 3227927))) (node (node (lf 120407194837147) (lf 954855487093506088) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120705077) (lf 1080983764853407834) (lf 8120705077) (lf 8120705077)) (node (lf 6376087631) (lf 7969624018563054534664) (lf 6376087631) (lf 6376087631)) (node (lf 1008892087498440732) (lf 7231871359099246788634) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 11208532131) (lf 1008900881645305900) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 1130517865075179532) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355549880550) (lf 7674701293364533772296) (lf 136355549880550) (lf 136355549880550)) (node (lf 102260353220619) (lf 7674638259462424887334) (lf 102260353220619) (lf 102260353220619))))) (node (node (node (node (lf 1204357) (lf 105562176831552) (lf 7969885243834116915238) (lf 1204357)) (node (lf 99517413531813) (lf 864790091615698996) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436399685) (lf 1103503964429336596) (lf 5436399685) (lf 5436399685)) (node (lf 7584211047) (lf 8781559980984648679432) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000834017453136196747268) (lf 1080990363735162982) (lf 8781532989073698357310) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 8855419042361449857082) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1130514568285077542) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437720) (lf 7453376395475658784780) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 29139004465157) (lf 7822194198753371848744) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751766673) (lf 1117004865827848268) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 138004280148036) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309867) (lf 7010528442413815775254) (lf 3309867) (lf 3309867))) (node (node (lf 121506572230797) (lf 9150620980841263448104) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592315) (lf 1103472077786349576) (lf 4362592315) (lf 4362592315)) (node (lf 15101305041) (lf 7453178234893030866952) (lf 15101305041) (lf 15101305041)) (node (lf 1116985075625295912) (lf 6494001601647080685604) (lf 1116985075625295912) (lf 1116985075625295912)))) (node (node (node (lf 1409359877) (lf 116557292945492) (lf 1071984265803972646) (lf 1409359877)) (node (lf 127005338443943) (lf 8855392017465150701620) (lf 127005338443943) (lf 127005338443943)) (node (lf 99739700883462732043010058) (lf 1103496267982045206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584202800) (lf 6493920523659648335884) (lf 7584202800) (lf 7584202800))) (node (node (lf 647185) (lf 8486258964412544385052) (lf 8781650082664010203198) (lf 647185)) (node (lf 130303739076749) (lf 8486421113790339317824) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898653840) (lf 1130514568553513002) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3187075) (lf 7453178241490100633620) (lf 3187075) (lf 3187075))) (node (node (lf 117110136348821) (lf 8855247895680004816936) (lf 117110136348821) (lf 117110136348821)) (node (lf 483379) (lf 9150593983432754987092) (lf 483379) (lf 483379)) (node (lf 121510733439179) (lf 1130525565817438282) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244363) (lf 8191210135125922136086) (lf 3244363) (lf 3244363))) (node (node (lf 10671579287) (lf 7822284272944942678060) (lf 10671579287) (lf 10671579287)) (node (lf 4362584112) (lf 1103496267042521096) (lf 4362584112) (lf 4362584112)) (node (lf 56631493189671) (lf 7010510420318724866056) (lf 56631493189671) (lf 56631493189671)) (node (lf 94567328989228) (lf 7231979450987862016036) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 13221666949) (lf 123154362794070) (lf 8191264189316566958122) (lf 13221666949)) (node (lf 2751766537) (lf 9150593965840568942644) (lf 2751766537) (lf 2751766537)) (node (lf 43985633099788) (lf 1130517866014703642) (lf 43985633099788) (lf 43985633099788)) (node (lf 1085498367650955440) (lf 7453160222693544607756) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3288473613) (lf 8265006121918684200988) (lf 8781587036667273412678) (lf 3288473613)) (node (lf 7449600047) (lf 8265123235300205346880) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 1103496269726875696) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293453) (lf 7453340371076686266388) (lf 3293453) (lf 3293453))) (node (node (lf 118757323341960) (lf 864783494545932328) (lf 118757323341960) (lf 118757323341960)) (node (lf 516135) (lf 126450951569494) (lf 516135) (lf 516135)) (node (lf 14832804045) (lf 138004280361054) (lf 14832804045) (lf 14832804045)) (node (lf 774704907143184412) (lf 1044946174291296278) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 15101075613) (lf 9150539918246993887276) (lf 15101075613) (lf 15101075613)) (node (lf 15235342531) (lf 1130493675819008012) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 7010555456314998652936) (lf 131407143297191) (lf 131407143297191)) (node (lf 98965107064884) (lf 8191327236412815376420) (lf 98965107064884) (lf 98965107064884)))) (node (node (node (lf 756683911430455428) (lf 119856096428122) (lf 7969885249331675054128) (lf 756683911430455428)) (node (lf 1044931881915941000) (lf 8043699252721969889338) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 121509793800333) (lf 1103496268921569316) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056403) (lf 7453250294686092181516) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 8486484144393913319452) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446953) (lf 8855392030659290234956) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232775720983) (lf 1103500668712976446) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244315) (lf 1044957169273520148) (lf 3244315) (lf 3244315))) (node (node (lf 120409073868947) (lf 1008898681950879784) (lf 120409073868947) (lf 120409073868947)) (node (lf 32439015923739) (lf 8855473106447699329120) (lf 32439015923739) (lf 32439015923739)) (node (lf 15034212570) (lf 7453151213295266594824) (lf 15034212570) (lf 15034212570)) (node (lf 1116978478555529244) (lf 1044926383350136858) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 11476983971) (lf 8855473077860397006892) (lf 11476983971) (lf 11476983971)) (node (lf 112163408068740) (lf 138004279689228) (lf 112163408068740) (lf 112163408068740)) (node (lf 1117024664621465768) (lf 7305793433487435923464) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 1008908580441292858) (lf 7231979452087373643814) (lf 1008908580441292858) (lf 1008908580441292858))))) (node (node (node (node (lf 1204359) (lf 954875280248963148) (lf 7674755353052736733222) (lf 1204359)) (node (lf 6641602578041397330052) (lf 918833285802065972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436399625) (lf 1130488178931875862) (lf 5436399625) (lf 5436399625)) (node (lf 7449960495) (lf 8781587002582412951560) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552868493) (lf 131950455947370) (lf 8191246185913173721150) (lf 112711552868493)) (node (lf 26941055082509) (lf 8855446063959214129210) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 1130525563401519142) (lf 6510223437) (lf 6510223437)) (node (lf 2056379) (lf 7969903243938975268876) (lf 2056379) (lf 2056379))) (node (node (lf 10182981046450943836164) (lf 8486276985408123666472) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132504104607913) (lf 1035944469373567060) (lf 132504104607913) (lf 132504104607913)) (node (lf 136354476007636) (lf 1103496271203270726) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260721) (lf 7305703369191469744150) (lf 3260721) (lf 3260721))) (node (node (lf 990878240020267148) (lf 7084360466799689891884) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516155) (lf 1103475376321282056) (lf 516155) (lf 516155)) (node (lf 876643) (lf 6125057697579801018376) (lf 876643) (lf 876643)) (node (lf 837764098019508268) (lf 7453232293481722200100) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 2483134469) (lf 981901276328181844) (lf 7453340383171314171946) (lf 2483134469)) (node (lf 1035920284480454790) (lf 1035926877187522612) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 120410282221763) (lf 1130525562327777302) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192107241) (lf 7453151215494289850380) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187979) (lf 8486276978811053899804) (lf 8191246189211708604484) (lf 1187979)) (node (lf 1062944631225090188) (lf 8043735284817523802176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 1130522265135022122) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 7674584206371291693076) (lf 3252619) (lf 3252619))) (node (node (lf 10256777031044682629126) (lf 8043618178033072422952) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 1080980466318524500) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675210) (lf 1130522267685158992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3342673) (lf 7453367393773962166294) (lf 3342673) (lf 3342673))) (node (node (lf 14966579351) (lf 8855301941074556616748) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 1103503963624030216) (lf 4765294659) (lf 4765294659)) (node (lf 56631426072614) (lf 7674593206973476683784) (lf 56631426072614) (lf 56631426072614)) (node (lf 837768490630152203) (lf 7305793448880598712356) (lf 837768490630152203) (lf 837768490630152203)))) (node (node (node (lf 188423) (lf 126450683002891) (lf 1044953872214982698) (lf 188423)) (node (lf 128104447402149) (lf 1080962874132480052) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510062301387) (lf 1130534358689366042) (lf 121510062301387) (lf 121510062301387)) (node (lf 679987) (lf 7674539165976971395084) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 9150503880653881835548) (lf 1071984267951456326) (lf 5436219409)) (node (lf 16040468655) (lf 9150566950839874437184) (lf 16040468655) (lf 16040468655)) (node (lf 46734747664404) (lf 1130525564072607792) (lf 46734747664404) (lf 46734747664404)) (node (lf 3244303) (lf 7453367392674450538516) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 918826688732299304) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228177943) (lf 1117024657037197398) (lf 4228177943) (lf 4228177943)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 864776894657298443) (lf 8191327228716233981974) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 15101075601) (lf 94565114232876) (lf 15101075601) (lf 15101075601)) (node (lf 1613893) (lf 1130500272888872972) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 7674638242969750470664) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 1116991671687872523) (lf 7010528451209908797478) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 352267) (lf 1035951068658057312) (lf 8781560002974881234992) (lf 352267)) (node (lf 90067113590792198824411146) (lf 8265096210403906191418) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 134705745002532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 7453277316283856453644) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 1008892085552283676) (lf 5570256915) (lf 5570256915)) (node (lf 91882494582086001678942224) (lf 1035940071327055948) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 423386749323591702) (lf 138004280098878) (lf 423386749323591702) (lf 423386749323591702)) (node (lf 3195173) (lf 7231862349700968775702) (lf 3195173) (lf 3195173))) (node (node (lf 8043618171440365453450) (lf 1116985074618384424) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 32438948806682) (lf 9150666047623862812768) (lf 32438948806682) (lf 32438948806682)) (node (lf 14967062686) (lf 7010438362724686807048) (lf 14967062686) (lf 14967062686)) (node (lf 774711497837576203) (lf 7453277323980437848090) (lf 774711497837576203) (lf 774711497837576203))) (node (node (lf 15235113123) (lf 9150666019036560490540) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 1103473178103300116) (lf 1630279) (lf 1630279)) (node (lf 58830516477995) (lf 8191237149027105013768) (lf 58830516477995) (lf 58830516477995)) (node (lf 1080966172666970123) (lf 7969849215037097885734) (lf 1080966172666970123) (lf 1080966172666970123)))))) (node (node (node (node (node (lf 548871) (lf 918839882200645643) (lf 7453367402570055188518) (lf 548871)) (node (lf 3020234789) (lf 9150422829054728552500) (lf 3020234789) (lf 3020234789)) (node (lf 56630687948871) (lf 1130507970007253012) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177933) (lf 7969885227341442498568) (lf 16175177933) (lf 16175177933))) (node (node (lf 1663115) (lf 1080987063388209163) (lf 1044957171152568368) (lf 1663115)) (node (lf 102815948431523) (lf 981886979388653626) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 1130500274633703462) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 7674701295563557027852) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 9150620974244193681436) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 9150566957436944203852) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288983) (lf 1130514570298343492) (lf 6510288983) (lf 6510288983)) (node (lf 3260711) (lf 7305658333195195957270) (lf 3260711) (lf 3260711))) (node (node (lf 1946370060) (lf 9150566937645734903848) (lf 1946370060) (lf 1946370060)) (node (lf 1126004372998078634) (lf 1103458883646619656) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510280784) (lf 7969669054559328321544) (lf 6510280784) (lf 6510280784)) (node (lf 1008898684568207400) (lf 7453367395972985421850) (lf 1008898684568207400) (lf 1008898684568207400)))) (node (node (node (lf 1597579) (lf 1008918473160097803) (lf 7969930279830390702118) (lf 1597579)) (node (lf 810742502202318980) (lf 8855355988668131672116) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5973352457) (lf 1130507970141470742) (lf 5973352457) (lf 5973352457)) (node (lf 131957436235950) (lf 8781650052977196253192) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7526974222789667537028) (lf 1117024658043895920) (lf 1044946176975650878) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 1080966172667363386) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353741) (lf 1130500274902138922) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941725) (lf 1044953870201716748) (lf 1941725) (lf 1941725))) (node (node (lf 117110136283283) (lf 7527082322370501181480) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855234388183685070992) (lf 8486484175180238897236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 50033349713947) (lf 1130525565549002822) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309881) (lf 1044931880639922198) (lf 3309881) (lf 3309881))) (node (node (lf 4228112407) (lf 810742498040643628) (lf 4228112407) (lf 4228112407)) (node (lf 105565935583406) (lf 1130507969201946632) (lf 105565935583406) (lf 105565935583406)) (node (lf 6644342821) (lf 7674584199774221926408) (lf 6644342821) (lf 6644342821)) (node (lf 981879282806915079) (lf 7453250307880231714852) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 10000343173) (lf 116557561544788) (lf 7453367404769078444074) (lf 10000343173)) (node (lf 2751782949) (lf 8486484157588052852788) (lf 2751782949) (lf 2751782949)) (node (lf 119860392116362) (lf 1130496975293464602) (lf 119860392116362) (lf 119860392116362)) (node (lf 132507057856721) (lf 8781316788803793485836) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1433739) (lf 8043591149838238384156) (lf 8191327254005001420868) (lf 1433739)) (node (lf 4228259887) (lf 9150539929242110165056) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1130507971886301232) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 8191102047635353419796) (lf 3211529) (lf 3211529))) (node (node (lf 1237129) (lf 9150422822457658785832) (lf 1237129) (lf 1237129)) (node (lf 99517816152213) (lf 119853881704534) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305051) (lf 1103512764549021776) (lf 15101305051) (lf 15101305051)) (node (lf 3285391) (lf 7453376400973216923670) (lf 3285391) (lf 3285391))) (node (node (lf 1843359) (lf 9150503889449974857772) (lf 1843359) (lf 1843359)) (node (lf 3615931174303144902723) (lf 1130534357481406472) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 131407277777063) (lf 6494019600652427411464) (lf 131407277777063) (lf 131407277777063)) (node (lf 954862086109429812) (lf 7969885242734605287460) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 1368199) (lf 136348502523990) (lf 1044939578966261808) (lf 1368199)) (node (lf 128104984289445) (lf 8043645209526441345082) (lf 128104984289445) (lf 128104984289445)) (node (lf 121509793849485) (lf 1130500274499485732) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 7010510422517748121612) (lf 2007251) (lf 2007251))) (node (node (lf 1187977) (lf 981870486714236956) (lf 8781650092559614853200) (lf 1187977)) (node (lf 16040452263) (lf 9150620994035402981440) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 1103489673596534846) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227925) (lf 7453376399873705295892) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897477251082) (lf 8043735271623384268840) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 991297) (lf 1035947768177016922) (lf 991297) (lf 991297)) (node (lf 6510338079) (lf 7305541231908302716936) (lf 6510338079) (lf 6510338079)) (node (lf 85770967367708) (lf 6272640667264605274138) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 2886000675) (lf 981879283881033772) (lf 2886000675) (lf 2886000675)) (node (lf 630853) (lf 1130512367516958732) (lf 630853) (lf 630853)) (node (lf 132506789404841) (lf 7231979435594699227144) (lf 132506789404841) (lf 132506789404841)) (node (lf 918836587893719098) (lf 7231916401692590342182) (lf 918836587893719098) (lf 918836587893719098))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008911876090232843) (lf 1044942876830105638) (lf 77978150488493595035746308)) (node (lf 95119098552483) (lf 8043645206227906461748) (lf 95119098552483) (lf 95119098552483)) (node (lf 126457193447558) (lf 1130514567077117972) (lf 126457193447558) (lf 126457193447558)) (node (lf 1957999) (lf 7674755336560062316552) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 126452897759334) (lf 7674728344649111994430) (lf 80999653353768227677749252)) (node (lf 837765199746654346) (lf 8265123232001670463546) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989323) (lf 1103490771497566246) (lf 6375989323) (lf 6375989323)) (node (lf 136905775456473) (lf 7453367388276404027404) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7748434236364146507923) (lf 6641602578033813061672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766697) (lf 1035940071595622476) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526963769429) (lf 1103503967650562116) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195179) (lf 1044926383081701398) (lf 3195179) (lf 3195179))) (node (node (lf 10537361549) (lf 9150593959243499175976) (lf 10537361549) (lf 10537361549)) (node (lf 9224227823600260169882) (lf 1103464381204840456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321425) (lf 6125012661583527231496) (lf 15101321425) (lf 15101321425)) (node (lf 92368305733672) (lf 1044946174559731738) (lf 92368305733672) (lf 92368305733672)))) (node (node (node (lf 7158066364012550996100) (lf 1080976070084001868) (lf 1044953871946547238) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 8265096207105371308084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 1130512368188047382) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 6051198665889813790732) (lf 1974385) (lf 1974385))) (node (node (lf 139275) (lf 756690505076899868) (lf 8191327250706466537534) (lf 139275)) (node (lf 97318390243469) (lf 918839882871832640) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429430988) (lf 1103490771766001706) (lf 131956429430988) (lf 131956429430988)) (node (lf 901182) (lf 6493929535256949604372) (lf 901182) (lf 901182))) (node (node (lf 14295408773) (lf 8264952085320225423400) (lf 14295408773) (lf 14295408773)) (node (lf 1466419) (lf 8486511196778003169364) (lf 1466419) (lf 1466419)) (node (lf 50033282596890) (lf 1130534361642156102) (lf 50033282596890) (lf 50033282596890)) (node (lf 3260743) (lf 7453340372176197894166) (lf 3260743) (lf 3260743))) (node (node (lf 1302679) (lf 8043618180232095678508) (lf 1302679) (lf 1302679)) (node (lf 105015844126878) (lf 1130512367248523272) (lf 105015844126878) (lf 105015844126878)) (node (lf 557092) (lf 8781388844198808289288) (lf 557092) (lf 557092)) (node (lf 1035922481355735084) (lf 7969786163542802956324) (lf 1035922481355735084) (lf 1035922481355735084)))) (node (node (node (lf 11074117765) (lf 119855827861590) (lf 8781541985277836836906) (lf 11074117765)) (node (lf 2751782921) (lf 8486511179185817124916) (lf 2751782921) (lf 2751782921)) (node (lf 42336231399437) (lf 1130512368456482842) (lf 42336231399437) (lf 42336231399437)) (node (lf 1085498367919587536) (lf 7010438364923710062604) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 783713206245867654) (lf 8855274910680699322396) (lf 7969930297422576746566) (lf 783713206245867654)) (node (lf 7449468971) (lf 105560230510656) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1130512369932877872) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 7453277320681902964756) (lf 3178765) (lf 3178765))) (node (node (lf 1777813) (lf 8043645199630836695080) (lf 1777813) (lf 1777813)) (node (lf 134152566636692) (lf 123152416637014) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101305045) (lf 134705745428568) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 1044943975268007958) (lf 3219847) (lf 3219847))) (node (node (lf 1843357) (lf 8486457131592242069548) (lf 1843357) (lf 1843357)) (node (lf 15235326147) (lf 1130485979237498892) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 7674611221371986198536) (lf 131407143526599) (lf 131407143526599)) (node (lf 98965375336500) (lf 1044946175230820388) (lf 98965375336500) (lf 98965375336500)))) (node (node (node (lf 9740061023700435124228) (lf 1035947770391609434) (lf 7969876242132420296752) (lf 9740061023700435124228)) (node (lf 1044931881915957412) (lf 8855301948771138011194) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912724033677) (lf 1103490771363348516) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 1044926382410612748) (lf 2023635) (lf 2023635))) (node (node (lf 1712273) (lf 1080949679992782876) (lf 1712273) (lf 1712273)) (node (lf 62125695672361) (lf 954875276960628812) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834291348) (lf 1103492972131467326) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277079) (lf 8781587009179482718228) (lf 3277079) (lf 3277079))) (node (node (lf 120407060603027) (lf 8855392010868080934952) (lf 120407060603027) (lf 120407060603027)) (node (lf 1405189058732654632) (lf 1117012562409242714) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 6376087583) (lf 8781280757807751200776) (lf 6376087583) (lf 6376087583)) (node (lf 1008892084880637963) (lf 7305658335394219212826) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 11476967587) (lf 8855446056262632734764) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 1103500665357533196) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117024664621465768) (lf 7969849198544423469064) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 102263910219834) (lf 7969786164642314584102) (lf 102263910219834) (lf 102263910219834))))) (node (node (node (node (lf 1335429) (lf 1080969471201902603) (lf 8191246172719034187814) (lf 1335429)) (node (lf 95119098552453) (lf 8855301945472603127860) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973270597) (lf 1130525562193559572) (lf 5973270597) (lf 5973270597)) (node (lf 7584211023) (lf 7969930263337716285448) (lf 7584211023) (lf 7584211023))) (node (node (lf 95117487743109) (lf 1117019160485757030) (lf 7453376422963449479230) (lf 95117487743109)) (node (lf 26941055131685) (lf 9150566947541339553850) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1103496269055787046) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521933528) (lf 7969885229540465754124) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 46731190509573) (lf 774711500656181288) (lf 46731190509573) (lf 46731190509573)) (node (lf 132504104607917) (lf 9150666036628746534988) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272277) (lf 1103512763743715396) (lf 15101272277) (lf 15101272277)) (node (lf 3178801) (lf 7453250300183650320406) (lf 3178801) (lf 3178801))) (node (node (lf 10537312397) (lf 1080956277062713384) (lf 10537312397) (lf 10537312397)) (node (lf 532543) (lf 1130493675550572552) (lf 532543) (lf 532543)) (node (lf 15101272273) (lf 7674539163777948139528) (lf 15101272273) (lf 15101272273)) (node (lf 1116985074618007563) (lf 7010510435711887654948) (lf 1116985074618007563) (lf 1116985074618007563)))) (node (node (node (lf 2483101701) (lf 116554004594699) (lf 7453277332776530870314) (lf 2483101701)) (node (lf 127005338427555) (lf 9150539922645040398388) (lf 127005338427555) (lf 127005338427555)) (node (lf 99740291179273090748661770) (lf 1130517865746268182) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129789599792) (lf 7010429357724455305228) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 647199) (lf 9150341751067296202780) (lf 1071984267414585406) (lf 647199)) (node (lf 792728653582860428) (lf 918839884214009920) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131956429430928) (lf 1103496269324222506) (lf 131956429430928) (lf 131956429430928)) (node (lf 3195139) (lf 7231862348601457147924) (lf 3195139) (lf 3195139))) (node (node (lf 117110136283269) (lf 9150395800859894513704) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 1035944469642133588) (lf 12550840499) (lf 12550840499)) (node (lf 121510733373595) (lf 138004280197194) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260747) (lf 1044939577221431318) (lf 3260747) (lf 3260747))) (node (node (lf 12819095707) (lf 864785692227010604) (lf 12819095707) (lf 12819095707)) (node (lf 12953575601) (lf 1130517864806744072) (lf 12953575601) (lf 12953575601)) (node (lf 61029808136231) (lf 7231871349203642138632) (lf 61029808136231) (lf 61029808136231)) (node (lf 1080958477897957420) (lf 7453340379872779288612) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 13221798021) (lf 123151745466379) (lf 1044946175633473578) (lf 13221798021)) (node (lf 3288670217) (lf 1035926877456089140) (lf 3288670217) (lf 3288670217)) (node (lf 42336164282380) (lf 1130522264061280282) (lf 42336164282380) (lf 42336164282380)) (node (lf 1085497268139327664) (lf 6272586616372495335436) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5435957261) (lf 864776897476165660) (lf 8191327255104513048646) (lf 5435957261)) (node (lf 11879702699) (lf 8486484164185122619456) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 1130517867491098672) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326221) (lf 7674701299961603538964) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 8855301938875533361192) (lf 1269787) (lf 1269787)) (node (lf 516119) (lf 1080990361923141718) (lf 516119) (lf 516119)) (node (lf 14832803997) (lf 1130534363252768862) (lf 14832803997) (lf 14832803997)) (node (lf 810733698323546123) (lf 7969930271034297679894) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 1581201) (lf 981879282807259180) (lf 1581201) (lf 1581201)) (node (lf 14161633475) (lf 1103473177566429196) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 7231916385199915925512) (lf 135805189808295) (lf 135805189808295)) (node (lf 98963160465419) (lf 1044953871812329508) (lf 98963160465419) (lf 98963160465419)))) (node (node (node (lf 1138699) (lf 1080983764853276683) (lf 8191246178216592326704) (lf 1138699)) (node (lf 1400875) (lf 8486421110491804434490) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1130517866685792292) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056371) (lf 7969759128750899150860) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 981870487788011548) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446929) (lf 9150539935839179931724) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106488855) (lf 1130522266477199422) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277083) (lf 7010456384819777716246) (lf 3277083) (lf 3277083))) (node (node (lf 6862900449933387776138) (lf 1035920280117755944) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34088820293674) (lf 9150621011627589025888) (lf 34088820293674) (lf 34088820293674)) (node (lf 123160269373598) (lf 7674512142180183867400) (lf 123160269373598) (lf 123160269373598)) (node (lf 1116978477548142603) (lf 7010528444612839030810) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 12013854883) (lf 9150620983040286703660) (lf 12013854883) (lf 12013854883)) (node (lf 116561454579844) (lf 1130534357749841932) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355549880488) (lf 7453367386077380771848) (lf 136355549880488) (lf 136355549880488)) (node (lf 1035930178205564986) (lf 7305766428382346068006) (lf 1035930178205564986) (lf 1035930178205564986))))) (node (node (node (node (lf 1335431) (lf 954875280517398604) (lf 7969903258232626429990) (lf 1335431)) (node (lf 810742502202319010) (lf 8043699249423435006004) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5973270537) (lf 1130493676490096662) (lf 5973270537) (lf 5973270537)) (node (lf 110620845065368920025317422) (lf 8191327221019652587528) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95118293049477) (lf 131948912394251) (lf 1044943977952362558) (lf 95118293049477)) (node (lf 26391299309604) (lf 9150593969139103825978) (lf 26391299309604) (lf 26391299309604)) (node (lf 7583965261) (lf 134705745018918) (lf 7583965261) (lf 7583965261)) (node (lf 2056429) (lf 8191264172823892541452) (lf 2056429) (lf 2056429))) (node (node (lf 10182981059645083369476) (lf 774711501998358568) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 132503030800529) (lf 116555346788436) (lf 132503030800529) (lf 132503030800529)) (node (lf 1794139) (lf 1130517868967493702) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 7453277321781414592534) (lf 3309873) (lf 3309873))) (node (node (lf 1302559) (lf 7527082324569524437036) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 1130496974085505032) (lf 4228341791) (lf 4228341791)) (node (lf 7181492323) (lf 6493992579054663139336) (lf 7181492323) (lf 7181492323)) (node (lf 918828891312324652) (lf 7674593222366639472676) (lf 918828891312324652) (lf 918828891312324652)))) (node (node (node (lf 4630618117) (lf 1008922873824018516) (lf 7674701312056231444522) (lf 4630618117)) (node (lf 1035923583082487942) (lf 98963160743988) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 981896882577490058) (lf 138004279771158) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507192107185) (lf 7674512144379207122956) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1187975) (lf 774704904928591900) (lf 1044943978355015748) (lf 1187975)) (node (lf 1062946280693858444) (lf 8265096213702441074752) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933443) (lf 1130525563669954602) (lf 5704933443) (lf 5704933443)) (node (lf 3285391) (lf 7969732111551181389844) (lf 3285391) (lf 3285391))) (node (node (lf 86871553228934) (lf 8264979106917989695528) (lf 86871553228934) (lf 86871553228934)) (node (lf 12550824083) (lf 1117009263874359380) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 1103503968455868496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 7674728322658879438870) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 9150449846254446313516) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 1130525561388253192) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777123) (lf 7969741112153366380552) (lf 131407277777123) (lf 131407277777123)) (node (lf 837768496066019380) (lf 7453367401470543560740) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 319495) (lf 126453166162006) (lf 7231979457584931782704) (lf 319495)) (node (lf 97318121824393) (lf 1116991671688314932) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323595) (lf 1103473179177041956) (lf 130306155323595) (lf 130306155323595)) (node (lf 6577340466) (lf 8191048000041778364428) (lf 6577340466) (lf 6577340466))) (node (node (lf 9731940489) (lf 954848888681562140) (lf 1044953874362466378) (lf 9731940489)) (node (lf 11745452199) (lf 8486511185782886891584) (lf 11745452199) (lf 11745452199)) (node (lf 48384216432660) (lf 134705745100848) (lf 48384216432660) (lf 48384216432660)) (node (lf 3293455) (lf 7674728321559367811092) (lf 3293455) (lf 3293455))) (node (node (lf 32437673615379) (lf 8043699242826365239336) (lf 32437673615379) (lf 32437673615379)) (node (lf 532533) (lf 8486511200076538052698) (lf 532533) (lf 532533)) (node (lf 53332690034775) (lf 5534653800828964536328) (lf 53332690034775) (lf 53332690034775)) (node (lf 918820090991050763) (lf 1044953870872805398) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 1008911880251736208) (lf 1080958476085805100) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 565315) (lf 1103486371706159116) (lf 565315) (lf 565315)) (node (lf 9076843046387410583718) (lf 7969786148149640167432) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1116991672963498036) (lf 7453250308979743342630) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 614411) (lf 1035951068926492768) (lf 7969930285327948841008) (lf 614411)) (node (lf 90068884478223274941366282) (lf 8486457139288823463994) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132620) (lf 138004279885860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056518695862450) (lf 7674638245168773726220) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 8855446047466539712540) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491191824) (lf 112157300277324) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1777753) (lf 1103512763341062206) (lf 1777753) (lf 1777753)) (node (lf 3227941) (lf 7305649325995941199894) (lf 3227941) (lf 3227941))) (node (node (lf 8043618172539877081226) (lf 8265123222106065813544) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276715) (lf 1080990361923174502) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 7231799291609604079624) (lf 1843297) (lf 1843297)) (node (lf 774711504212951080) (lf 7231979445490303877146) (lf 774711504212951080) (lf 774711504212951080))) (node (node (lf 8338730055520019054755) (lf 837768492509249588) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839052867) (lf 1130494775867523092) (lf 5839052867) (lf 5839052867)) (node (lf 60480320979018) (lf 1044942874816839688) (lf 60480320979018) (lf 60480320979018)) (node (lf 1080966174479351866) (lf 8191210143922015158310) (lf 1080966174479351866) (lf 1080966174479351866)))))))
set_option maxRecDepth 524288 in
private def p39783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec31891f38dbe0bfc361c6c30e3d47c68f88c59035230728f8c1a1034a30f2002c2c90d360be48cc8717000a017403086b5184630bc386914b04fe17ec61951ef80f601f462351ed81ba03645db51eb9892068461251e9988e068461151918102065c8c851e78e6610da374c74d0dd1465603780bb232a1b128f2c7470ded478e07091e1839a02928efc1cd075531b66368b97083231c24a0c69d04f218644a051dd923e186448e51cd85ca472e34e81b1075d47261c886ae8e5716c42044007a392320465282472392001c34f869d0e56067c8e382b9237b0b841d7472b994a1a743958ce505b60ebc0dd91ca8e57472465291bd0102001c14a869f0d3a0bac15c82e1052600a48c98c5d00f61cac8ed80d9239a2f1a395c69d05c246f40408293003e1cac8c780cf037e355a8edc2c500be1a748ec51c9836247228ecd19923af0ec41d351d5848608e28e9c2e5075d1e9e3d38700a39f063c8df51c9a37a001c1578ce523922f1c06c82ab198a0b0c14a869d074e0ebc1d882e5194a095c17c871b0d7a1b241ac91cf1881474601a806ea39f016c0a0806f006a306a8e4d1c9194a47360a391cb86b231028e4d1bd009e018c395825b00e947163a68700a37b001c8dcd1c7228546763a786f2a2871a7c34e82bb057e021417082268e57001c34f869d017a030406183ab062a038415d82bf044f07bc1494007a36e331411391c719ca0a645fb80e1236e33148e38ce5044e0a645fb8081052e320402780a5031e31740c0800723723102003d1bd044e46dc66291c719ca0a645fb8081052e320402780a5015206c4003872b1a7214946ab81b123591cae34d914b08ca11846978d19082a352235fc74d0e55001e672829917ee065c60d80f7058601f434d80071a72452c2308d2f1a92018424386bf1aae06940b280bb0de61cde3a786da8d7f1a6c8d0400799ca0a645fb8197183603dc22482c3010201f48e28d49090a001c8ce8d570d36073c8a1400782ca1bcc37b86b90d7e1b6c39b80bb000e10d28e2c4490d3644342378d571a32463c0d291c4a37b471c8dc91bd1881471e0d891a8a37b46f467251b983621a748dc51c5877e059421a86f70e8e1cda8e1c04500e946fe34e869b233f020c0bd5193836e45ea3d3c74d0d8909ee3a786e4844f06c434e83af044e0b9416d8ca504963392113c69d03620e9c1d891b7198a1a6c34e919f135e279c13d87a7044e01f48df91b505b633948c98d49221a355c8c791bd233147062248434a37f1a7462091b9875e0b941ac8ca4a33f46dc8cf8cc4a36f1a748d2c0852349467e8d883b10362089c34d807d233e355c8da82c105ca0b6c6528ce500be46da8cfc07d23620ec48cf81b1044e1a748dc83aea37b03640a38bc6a373463c34d80c705820b9416d919b194a339462e805f233214948c980d5237234e28ddc461088546e62218d4908c22fda8d6c69b0af9467e0d8869b235a467a8dbd193221a35228dac69d075d46ce0438446a35b310402e81b10d3a463c8d6807f0a4a31748d883b1075e020c34d869d02f6089c16082db19ca466406a818f17ed46c634e83a6a35f1b0c38451ad8ad627748d5c59d0bfd46a634e82db075d469e38480bb0d861b7a8cdc69d0d36466a8d2c2e1051d46860e78578844f1a740cf91a1075d087e10f8017044d468e041919aa343067c34d80c7233a467e2be8d56a33b1a7434d81a9034a310462e919b820a05fa8ccc2f9232f02ec38b91958e9a1b628c9c69b01ba0be438b86b50db202ec24284872319464602680a4a31f1a6c249848f231b34bc8a58d38a3171a7406480cb075d462634d89190ad6245a8c3c69d230b030406183aea307019c172918183da08e28bfc019005a08728bec04b221d45ee34e869b0753020c0bf43a7875203341d341f983ee07e433f51798a32458a8bbc6830d5145d6289868ca2e703bc0ef5171880613ea348c6810d2144e689c802ea2df04a48b6c681066e0d2a8b5c4990c9d45a6341833702620d2a8b3c1bf0af545962a586a8a2c71a0434a51618956194a8afc6810bca1a1c34946918bca1a428aec69d07120e2c19e828c86430c8418680cea2b70b7c14651598a06455e25d84d8a2ab3a4c14e906ea2a707c40f7838ca2a30e241c6914f810a07bc170828ca29b0f4421f514b810e0f4422351498d0a0d228a3c2fd0e0245163a68716871b1a741c65143837a15da8a0c41b1c151bbe3a386eea27f103489ec5c10b9219fa89dc337069144e60f881f30cfd44de034840a89a30b7406741038206134289ac55108fd44ce0d98576a2631a1c34b512f8ac21612896c51f221a444a895c551090544a605f80c903bd449e30586a88d331a0434c51258b1e12da891c32b224303340ef511f8bee17c43438694a23b018c074826500e9446e031826900e944660908213005d445e16e862a887f021c21f51158b2a1aa2889cbb30a4a2efa884c08707964422888c06907921032887c06301d601d2886c1b30b1e15e2885c0630819442622d843ea20f182c33a8667220b15643545103885e14a2880c2e3051d43fe30590fd8aa21aa287dc66f0cce146c34a410d821a05e287cd0f9166614145a850f98a12143c59050f78992132c01750f583ea0b7c12050f38abe130c29450f18a16144c56550ef86ce0da44a6850912a143b624f84a31619) (ReplayFast.packedGroup 6 0x47248f582c90486473434d8617229646b41798745190632fc6238cb5092e341e03f8cbd00be06ec8d68cbf0d3a06948ec81bb235a32fc29281a500fe017c55080bb197b0364607c147173d2a8614a807f00be1a7436d86dd0d721af437987330e0a08bc004800d230e0ebc0b28435018e0604224808d01562f6a3a2c147245d0bce0dd8617235a466c8e491eb0592090c8e682f30ace17ec4d88c450e8a32724d8c07d00be079c90b827f0e0622363a7870e8e8b47248e6824323d6185c0dd82f30ace17ec13b869f0d3619cc335852516ce279c2ed85e9057208545b7874386c629222b3c07d037646b434d914b2336314c64a8d35034a125c8ed80d9028e2eca179c07d235a1a6c8a5919b0592090c14a829705321d0c317863105e20bcc2b38c53192a34d40d2805f242e125c8d3456784861a6c24885fb0e8a159c02f89b110e1159e12184910bf61d1403e869b246a02042b386bd0e0a485c64c8c4518c20394292804f096e223456c456781021a6c36e80bb034a159c2b78c4318aa2d8456c804f01ca22360ea80a48e8b01f45f88c7b193a3504040804f00be03940549217089211bc3818d110d720efc8f34743a35a466c16482430e8612442fd861f0e8a1af4382888d193a226e02f9216911b090c34f869b113619442f3888d15422d9a44dc69b11362db4550d21713631494622474385320a5c14a807d235a1a6c8a5919b05922fa46298c9518e634d402f9217009e125c0d287030e0a1ae435e86f30dba1d1405d861f01ba09e469980810d36452c8cd8c5301ca02948d681811a6a06940b180f72322303a30bc1bb233647248f582c90486473434f86730cd6178c65e8d4d010226c414a82970c2e2a84328865301ca46ec3a185fb1a3631cc027826901522ecc23784191a0d1d0e91c807d2432187c3a187450d721af43998705242e324464a83c1086e2a8e1f385ae8c2f0a5c14a807d24320b24121869b0c6248f4179827916ce2a8c30b80e52376451c05d81610ade443462c5147810201f490c86db0dba1ae435e87330e0a485c6488c9518c20f0421b804f244d2a8e03e92191932347c62a9217092a48dc3824aa18d3a48945bf49b19a9a32f403e91cd243219ac33985e30376466c8e491eb0592090c34f89b1188a079c90b87010e061ad435c87170e1e09fc2fd8c532376194c62a80dd0c6248a24d8c69f197a09dc4d882b90402353403e91cd243219ac33985e3239247ac1648243228e194c5508aa3247618c464c81e7242e1c0c35c870f0c2609fa91dc0810d3648ec0518442954701f434e869b1a6648e464a80dd0c62476c5b481611545451e34f8cbd04ee26c415c82011a9a01f48e692190cd619cc2f191c923d60b2412191bb154232540f392170e061ae4387827f0c26051c4fc4aa18d3a1a6c2fd8aa116ce05742d7890307ce028c58749f9992a2ecc90b80d9228d26c66a68cbd00fa473433586730bc606ec8cd91eb0486472434f869d0d3627944d889f313f217ec30d865323763254629816123b603640a3912c9a9b47ac8e4869b248a35342458497092a347c8868d26a48b036406a92449a9b450c65e91cd0cd619cc2f191eb0486472434f8d4d0ca627e414c8be717da1074922c147171127e64f9861313f1353690c81bb23360b2434d866b0cc6443491a829913ca052434a89f713b615ac2858d4ca46b01f45ec8bd117e248d490b4cbda39a051c9178cb1173e107c0a48cbca4871b643a686cea45f1a7404282e1051e48bc8a1524181aa0a7417e523f81020114052523d8d3a184c550523b8d3a1a6c5b48aa302ba241291cc491092a346a91bc6bd02c248c291ac705034a48ce35e92318dba02ea917c0810d3a0b8414782ab04d948b63a5872ca4571c0490b52298d3a2dfc551827905f9486602f80611921485e0f3822ea3d747348e491eb2432485c0a38c870376488465381e72336312403280d1015e0b4c02f82430d362e8c06d8cd7221a09b466e804f24521ae4381822f0b6216dc2088ccea4530204909870f0e6646ec66985fb0a4a09fc21c8295244f112405451bb81021a6c8dd5217a39a485c643522584f22a8a90fc3c109f2102290cd1cd190e48640dd9216a43347ac04091cd190e472490f9221194e46d4065921703ce484c169805f04861a6c8cd8c49244a08bc2d885b7199e452c90c8cd3017617ec36d86b90e6646b466e852508760eec2065225a336312490982d300be1c1435e86dd244702ec0d291ad19b9488634e91bca43f1a7403d807d1892329c8bd82e1243b00a4149521786b2309290ac2e1052547ae8e49213239a321c169805f0d3a1a6c8a18bdd236e01e465383a7242a485c0d880bb243230948f581a9237e337490dc1d50af1486634d919b189206942be8cdca42f079c03c82d300be090c34d86d90db61b7435a86b90d7a1b143878705045e16dc6708ccf2296334c2fd827f0536319c1348ba3006601ba90acbdd239a321c0698ba306b2051c61252138d36124424a921199a6452c667520f8bf60f04292843aa337020c8cd49f993ea18644fc520d80ba482e01980d32329001603e829901aa0012904d14b1a4d481e627914b18a54816024911aa3eb037424591f4a3e747cc05d5203809201d2900c08f05f247fe36891fd8e9e1c628fdc087019d47e63a586eca3ef1bb43a586dca3eb)) (q (ReplayFast.packedGroup 6 0xa6492d5263a48a477434e8c4b18920ee41d98a6ca4bb129c32951e385061c44387874b0e9e1c1438c9217072e16c4180862f0c45477614a91b723ba311c62482970532310c5e8804f0d3a0e9c34e87fb23c547768ec869d0ff61a6c8ee52578ac61ac2922c39d24ae466c8ef8c2724c649749225263a3be466c930c359184d497e67884911a014956041869d24a949168cd91df184e017404182950cc619ac34e8c8924be31a412d81ed04ba09645d382910d26331c91b8ca901b20a640378be10d8e47f43a78c070dca03d4922835f06c62baa92fd25f035a45ea92fc6770cc608041a491df01060a54335869d005204041488c0719520d0c14b8a15198e0d9c130869314bd49768ef8083052a1a741ac83b9191206b41848259239e0a3c6348be1053632a292dc1ad239e2f8292cc1b7075d495e1ce8c4b23b2472a92ac291051e00a4066917aa4a707841485251852a0d0c48c8bfaa49f0e441dc8259249b0d54622524b835a07340bd5249835a473a1bcc33506f1466e0da919aa48b020c34d869d23fa301c08d818102f605f40608015014947f6041869b0d3a47f291bc0830d361a74019803517c2301c8fec101032605f28efd1d90d361a7404191dd836e477c0bd51d985d20b6c002519185d20eba490c335073a0de248cc0e12321244617486410c511df6372874f0d8d1dee8db82eb0cc61a6c33b86730cd61a7c34e920d23fa47248e682c9246e244448c891f0efa1dec8ee91d90c26186c2ed85e3124624848a586530b3a49149249247228e0d8c1a5890ea49305848cb80d92259491e62385fb18a5491634d89190d3a24448c586a10cc619dc33a80e7240a01d41a480470096243c2768333122a48ee25e865ea46f4734906918b0496094412b8c61173601240738074a46b092c622522fa2262e4a2b7c1610ade3162914c69b0d3e443432b8628a44f0d0c106521b883a32e2906c2eb000a47f617491caa3e3124c24786b8a3db094c63051eb81be48fa8a3c10123251cde05d87370e1d318e3a6870c8e8b318c3a28bda8d7b1a6c65a914b19611ad602f82c901761b7435e87050db21ad438b869d228e485a8edc08505c21a74147829523b547863a58704a3b319cc33591dd123e176c2f286131241318e14e829918c5475e3a586c8a3a31a6c5d9914b175d32f602f824d23a130ee2fd8c9498571a6c24884950d7332548a58c9085e71a6c61d4005a39a472412191eb05e61ae46158005192930ee27c857d1939001634d914b19221254610805d23da0b2434e83a70362472c1d882e1197a320c002807d17b202ec8dd86d919321ad43188717060130ae179869b2396031c8eb914b088e0f2c1ac8c2f1856106420b8b9102a630ea8ebc2f30d720d6461951878c260c025f3c69b010e452c2218be708c2347a5eac1e70d3a09fc38686b50e2e475c17c48718e1e47f417e46b98d72472424882f323d6090c34e83a7230e472c1d880c705c22f546118871000a2f3c8ec8295052e307c02791e0a3b317ec03f82c9048647644d84871a3920bcc8e582e117aa308c2fd81b10d3a0e9c8f5869b10e246fc8e781d522862f3c2bc8299187a15bc4f348718162472417991cb05c22f5461185fb0d72124403f91eb0592090c34f869b183a47c4886865310e230da8f3c4f5168d21c6318887097ab0d6435c4745852e2f5235cd1c9092201fc17991eb0592090c8e6869d18421ae464185fb074e461c0d883b10e8a32f48f38b9b04d232828f3c05d01b202ec8cc920d0db20a545ec86b523221b148e88bfe997b1a6c0d081a9188a327490d91be8e8b320c34f86770cc60ae4630826d06920a5c4d38343029a2ffa35cc2e123950bce8e6874505e5159e64a85b71a350bce17981bb233647248e691ef197a1ae43a18567192a18648f352258e9e1b428cbd19705f9479e8e691eb23da4724650861523cd47b606e80d5193246ec5ec51e7a392473434d914b1922125490c91eb0592090c34f91e705fa1c5c35a922513ce2db48a191bb0ca5479e34d914b19220a5c14c8c6117b209a48dd8b9b083a32622b3d1c9239a06ec8cd82f30d721d0c65e91ef23d6090c34e869b23ce452c2b38295052e0a646398be90102013c1d3918723c1479e8e485b703ce47ac16482430d3a346c8f391ed04fe1c3435a8717074e0ec417d82f90c62035468f91bb17cd47b630c91c8a3cf47242db8d2b23d60b24121869f052e0a646388be704d246ec3298d1f23da122c318861910e3079c02f869d0d362db48f386b50e2e475c18047438d36311462985b72296313a35cc1bb23360bcc2d891cd23921ae462285b7189e019420846b9a39232f40dd82f323d647341c88743233647bc2fd86b1092216c403282c9034a149435c841119211ae634d8871078210ec39986b90db602ec06c81471735489636c870d04fe0a040f2816118c202ec13480d917351d0e1c887430d61479e36c870d0176058414151d983ce17ec16482430d3a09fc38686b50e2e0e9c1d8861505f51d0e17991c90b6632f42fd91eb0d3e1a6c292861516da19442f58b6f23b2279c15c82150e85476614b85aa997b06ec8cd91ef05e647248f582c90486473434e869b1906311c02f85b71962452c8d68cbd196a32fc24881a501761b6435a8717228f0e9c1d88615060135360728617809e0292179c1bb2336) (q (ReplayFast.packedGroup 6 0xf0c0b483c506ea197a395c19f259202ec36e874b0e5a1caa96bc5fb24b548e691c8d2f091a34e296accf9037a309a969c6d901754b468dd8cf0a59f4aac1638ca88dbf06bc36f52078d36123c2499206a59b33842e28ccea5974a0462d52c98d36123c2498cf1258f452c67652c3a5860b4c16a8c88a58732941688d00a583106468c5209a41234d295ec52519a54a561e5841918994a4e3558ca8a3e317ec549843b23970dd495f435b86b6197a8d3c5fb15251b7e0d991f1035a067c06680c500b61a7460e8c21187a01ec95e92930dbe308c149802d03de307c12491a718820b4c8e5870901b2034c94a8c24a39703242d885b7081a30ba8d3d1f1035a30740d98c3d018a1a7406686df18460a4c61081ef183e092494992bd00f6067c02d862d0c5216c4962870905a2472a384d1a7045d1b7e8f881b3187a4a4c61092bd035a307403d819f019a016c16592c1188218b431485b1258608bc384873f0dbe02ec962c0d901b630943228c36a58709346129281187d4b068f881b3187a033435591cba396309a95fc3c3078a197a940c0cd25014af606680c50d3a07840f3829318454ae62fd8ca8a3e30d648f852b78c9a0caa8f9c1b318b147c606691cb19120e5c0d98c9d23e203348e58c89035a311403d819f018a016c34d869d256e3294314862f2572320c149828f005a0a542238c950a4a4aec18b8c8701b20b1c8f952bb8d361a741ce8a66a57306cc64e80cd239632240d68c450d361a741b981c514ce15ac53252b78366327406691cb0d56322295ac05b04924ace01b806ea563475c38d52af8792102a956ccc524f23202955c2cd0586331a954cd351a23452c2238d270796106468852a7819a12342488d271aae4a962ea862ca54717ec69a51fd8b8a32825ffc033006a2f648fe8bfea543106464651f18d3647c294fc2d519894a761ab8cf098db0314035869b18e6452c22383cb18d91cae06680c9018a1a6c678914b088e33b401683bb09f21cac120529b86ae32a294cc3571a014a5e06685c70c59463e24b918ea52b4a0c5e752938d36123c2498c33229630ba948ccc706ba3092947c69d05b64962633c39714d91c5639f87148c4b190c31242278d3a319c6538085044d4a3616e8628a5170b743165289a512317293cc1ef24f14a261b98cc4a50f088c942c1ef05754a0e040869d05520a3a940c6430c51490e92180baa4ff1b6c05d477d8efa046a93ecca706e6331a93dc08523bd49e634e8085054e0a4293bd1d70da549d6261855f0a5549ce0339180a4e301f413e51df8d3a477a937c7470e2549b62c5873d883a315236bc73d0e521b5a935c27f011e49a638a873f0da9499e07182af064549962e68410a497020407182af0c2d48d68e38c48a3bf07d416f8292a3b31c54007873f0d81464e61e86ab188124ce16c823882f705ec1ce919282f747640bd8c1d028224ca8eec6450c5105ee34e87fb0d3647740d6817aa3bb0634499c69d0cc619dc499834b140924ce1b08932a3b30d5c8c9518185b246028c9d1dd1266198c34d86770d3a464c6258083035a47640bf81010695464e121869d238e06c41d782e5232648d462451938362471c3318677228e464c8e7834b005200548a1821ca3bb198c33b834923b324cc331866b06d20d8452f86950a3628fc92b8a509267198c34d86770d3a47643c791dd12aa477c0d6817f02020d7c1a58932a3bf476434e894323ba25541ca83a7189547768ee869d23be492c62581b1075e0d641728c44a4971a6c8ec878f0d3a492a8efc69d23b20e744a151dd8d3a47644a191dd073a49428eed1d923be24cc33b8663069604448ee52638dbe02ea8eec14123b94946625919b184d477e1a0869d23b2250c3c7869b23be30740d691cf02fe05ec014801502022fe41a18c1f043a07344aa83952372309a8efd19b23b21a84331866b0cea05240a0869518ae13a44cc896d0a0a25e28eecc1d228e2fe28ecd1dd136647648ef9250a4b7111c678524f8d3e033c314862d01ca179c32b51dfa3be493c92d919b184e0174663869b0d3a06b40bf817b239e00a4015810103022f84603807901aa00ec04786d10e9e1b6c38c926305260b04171844705fa34046788631092233cc05d910d035233e2931c6630cee1a7c15d89bb06960d7c4d3525b998e1a6c34e83b1035a05fc0bd91cf005204040c08be1180e01e406a803b011e1b443a7871905f20b0416182931951493e1cb924ea4a34764625839723b2312c4d9924f877248328a2c70d228a0be2906c69d241949163188aa6a41b0e7453651df8d3e021404082bb0f6947664d991df241a31224d9d1dd1366477c8ee89b323b21a6c34e83a7075e0c3c0df89e718b215ac4ee49b3a48a312c1ce89b2a48b466c4d9839d184e0d64644826119f926ce33186770d3a26cc1878a6d236249148cd8397184e0d641af8c89140a09641a45245872e312a8eed24f23be493c8ec91dd0d3a491492d925103760eba92dc6630cee1a7412c8c430692082c5025251983a0d64622524fa3ba491492d8c4b0d3a1fec14a86630cee0e5c5368309051e311c9278c4306920a6c502925117a1496e33186770cd61a748cd925b14da0e5c613835f06ce0d645028aa919120d2412e8692a4b71a743fd869b2495477692291dd24c60a5492a869d077229b41cb8cc71952) (ReplayFast.packedGroup 6 0x110c22383cb0906038420e80cf05c632e2543c6730cd602148ef82e30c5218b432085de8dbf107469943c3819a06b41e180d901a6036c36f8c4917a231548dd91dd25d11b7e1e180db01a6036436f80cd0d361a740d881b323de2f9c94a929725c22a1c67c8d351aae0dcc8d34a87a5c24a541e180d301b647bc5f381b10d361a746138a93150e1aac69e4a87a52a1a7434d8c27019a1b7c1e180d901b647bc94b81af1882352454384f50ac6354c2cb8a8e984f4b8406686df0786036406d91ef252e4a540698be7036206bc34d8373184e340467885fb25de479c67b52ef83621b7c1e180d901b64b841b98cf324f649f40608597096e193467e52e1819a1b7c1e180d901b647bc94b81b303624b4693d92eea52f18a49528ccf0c8a347a94ac3c301a6036c8f78be7036606c406c86df019a483c94a92e125d647bc0d980cd0dbe0f0c06c80d301b64a54970927b230206c490783730d3a17ec0e28c66a52b18a495292971a3d47be0d981b1035e0f0c06d80d30dbe49ec34d869d252a47bc97792f106e62a4c54392f30bf64b4495e52f39aae13e462052f18d3633e46138d0119e62f8427c91bb1a7a2d1a8f7d295036606c41e180db01a6036495f92d1257a14948f78cdca5a34b143558bf123763502962cbf72376352295ed2eb1a7147be36f927b0786034c06d81b3255206c495f8373035e4af407c9295016606b48f780cd078214946ab8bf10bf61cac63d82592496070c93352bf99f233cc5f0852525a14af69718bcf237630da954ccbf17b632e429291bb19694a560d981af03620f0c06d80d90dbe49ec066869b0d3a18a4962929525524afc322927d257a337295fc69b0d3a33cc6a08373257b13e454352a98786036406686290366034c95492978c8a2f7466e91bb25794a56653864519711cae02d803703ca476414143c38dbe06b4066869b0e560f0c627914b254a4ba21e1c72b078606b436f927b23de067c066805b252a06bc0d881b325b24a5c05d86db0e9e1bcc387873325ea4a9434d92f522964bbc97992f101f205a41b9837519e24afc21d52f398824bcc68052f5985e32c467692f381f20dcc0b452f1984e30cc219843aa5471aac95152efa5da32a2370c6e101754a5639583c3035a1b7c93d91ef033e033402d869b036206cc90792d923024a5c05d86db0e9e1c3c94a92dd22964b840f492eb8d5634d20f4c3730bf6149c0f48282a5c730f42928c32a5c3355c292918ca5bb34bc3558d26a5b34b6416682cf19da4a9468052d9a4f632a465892a5253d4b561dd840aa54f1d2c35d529b8d7a12446625193a53e464a94cd29b18454a5e066869b252e463c69392a707894a5e31492a50c8a349c2448d1ea31b1a6c8c652958e561b7c0669297254a34aa907c69b19da33e48a5852519e1460635e8525197d1cae39592949a7b17ec678472ba3021cac96c86df24f61a6c0d892991952340469e8c2709f233c42fd8525168d464e65482cf1a01460639592dd25b206b436f927b23de067c02d813b03764b546548d01059e02ec36d874f0e6634f49078cf09a7b1cac062869b088e31b620c83cb19d1307e27c813c8e574b7496c83c3035a1b7c93d91ef033e032402d929f01761b6c3a786f30e1e4a540d781b318da1cac69e816325da002407b80f904fa2fe414a91811232307c14d8bce9a7b1b7c93d81ad25120dcc9714c6da3de31b40b480f9232531b6944837325c11cae0c081ad0dbe49ec8f792dd033e016c96c929f01764a540d981af0e561b6c3a7870f0de60f0c0ae92ed1a7a4bbc97892eb25e60a5463652f381820314350869b0d3e0294055801900a2111c23c52f1a4964bae97586ab17ed4bbe044818325d61aac60d4c6d835a1b7c93d91ef04fa0a040f28c810bf631b269ec72b083e10740a78d3ca5db4b84662518184b2460294ad2d9035a031434d92e9252a111a959c44908851cae36f927b25b21cac9718cc48e574b6439592e9035a1b7c93d91ef25ba067c02d929f01761b6c3a7870f06e64acc13e829525d94ace96c81ad0dbe49ec8f792dd033e016c94f80bb0db21d3436283c3019a03240f092b304714bb696c81ad0dbe49ec8f792dd033e016c94f80bb0db21d3436283fd0786030406680c90ce619ac9598327047e19342ec52b380b6090c12c8261256631fa975cc3d182e2fc407c818302c507a60f581e90cbd4ba636f927b035a4b9e0bd924718b910ee2fd843aa5cb1aac69c52e383664b863558cbea53f0b3494f472b818a1a6c215844308b61caa96fc41919591cae96c872b08321aac68c472b83661caa96ed2d9092a124c0d98d56a5b7111c65a52d987860334314864525531b7c94b841d1a894a660d981b119f10f0e36f83c3253247346634433859a0dcc005800d02d210cc1415299878633841e186df252e33943558cdd037a0d5c612472d8d5633721e1c1ad0dbe49ec8f7819f019a031402d869b078618b494b85b10baa4a6416381af03664aa405d86dd0e961cb46958d55187e487c27c8d3708120eec22352a99a56124c6aa529987861b7c94b81b119f90f0e0d686df24f647bc0cf805b239a4b3c1e181b3035e1b7c8e692990d560d5c61e5299835e4a64620472b818a1a6c95443c5a29634d21e1c1b3189634046548cf9035e4b2461380bb01f21b6c3a786f30e661cac2fd85250876)))) (q (q (ReplayFast.packedGroup 6 0x332c047842d02b6003a222c01b0ada309c2228c7118ee034c06d91cd257d31de613801b0ada11146388d01059e021c8c781a500f6016c34d80bb0db21d343678c77239a331c907841d191a4afa63bc01b184e15b42228c7107861a7416c91e325be4b02638c1a500f631c416c923318e20b648c04c7198e231dc8c0c6ab231e0b3402d80bb0db21d34367869b229634bc672841d010e1a6c9628c8d85324acc6654c778d56493a222c56d0036111463b8c8d01b2034c06d92bf05b6479a646c01b0ada309c2228c771a02021c34d844707960b048a5918f034a01ec8c082db25ca32342db92a0a3034aa49074c77810e1a6c22383cb22964602638c0d301b61aac96244458ada111463880d901a6036c95f91c723cd31c6613801b088a3404167869b0ada452c8c781a500f6016c05d86dd0e964b8497282cf010e0f0c34d8561083a4b6c8848c710886111c01080cf18ee12a430c861516f14b966808ced19222a3c66752e1888a15b41e191e325b64b7e34d914b083a471c67651e3810e1a6c8f152db87861a74960c3af19e5111600d856d184e069403d83730d56111294ac3cb01c6120a222c44501a6036c9624445994a079c166869b2296021c8c7805b01761b6c3a7870f04fa493c6728d1505320f2c5fb84650889493e34d914b1a5e021c1e1841d1a92478e0788c6da52a111a613d1e30ada021c34d8c27249e0b842238c6d241d4aa620c8ce8a49f309c2b680870d361a74149802d088d34068e48d00984f15b4043869b088e0f2c613523381b2036c8f3cbdd2376335a8f1c01b0d3615b48a58087088e0f2c8c0c6ab1a2b4b046974d0b803e033a665c033012515b6292801b231e069403d8d391a1615b465a8d1519e20b9416d8d1119953456292801b25c915b6685801b0a4a15b2688c0d92301342e00d852507861a7497291e6999732546698a8f849a1ad22b6cd3905c21aac678416186aa325200dc69b02c2006c291c0871a21006e0b0801b00f6016c69a8523151e0b0416e82e705d20b8c66e8c9d19f232fc06c81e7049a068c2b6843123c515b602d87090b6215b43114a8f8a460584314856d8c823552291c1611a6a149c00d807b00b6350406d84850a460b0417382e905c6327467c8cbf03ce068c05d86db0e9e1c3c14185fd06b5148e0b08d410c5a058420e8d270b8a35520b0c161151e0b8c17382dd0582031c29281a500f61a6c2b6914b088646ec22d8c2717ba148c3208d2b08323452291c05b0c4616c46468c91199e09342914c8d80b6124c9198c7697bb03640698bdc98ef016c3828419191a332c0f3824d045d309e29292df0d7915b617182e705ba0b0402d8cb519a6325406c824d184e148e0f386230b6215b43844161951e0ba40b0920f083a33ca0b0ca8f05ce0b7416080c70a4614940d2801b00f61a6c0b08c772296111c1e58d0b083a108c6824d0b9a16347a8dac1e71aa709343844c7780b634cc6698c9501b612240f3824d01761c2436d874f0e1e0a0c2cf835a82c32a3c17180cb0a4a0582547c52507862a3c31486411a6e31c634d8c76951f2a3c1e186a10d361a7c6a991b5010e452c2218447005a008400c83cb019e120c04e80e3249e0884638841d1a17106468551b5951e149467883c32369479e1d78cf0a303471c6694d538a4a069403d86291aa634f48f34d5387861a746788d33196a0eac06d8489010a477c1478c95062e334c12691da951f14941e1869b151e18a46a98c77810e111c0108c769aa718a4613c6411a6d2f4634e80850526007c6134a8f87861a8434d869f151e021c221844700422f42547ca8f0a4a4b8c699841d1a364a941ae8c9499ef021c0108446951f149400d83c30d3e1a740328a8f0c5219146138c77196a334c07780cf01022fa415d82990f3931de34d808719ee110a613c69f0d3a02141478293019e07bc6a94a8f80ca0f0c350869b0d3e2a3c0438443088e2f4606783cb01c2120a547c5251a6618b420e8d1b0b8a34da0b0ca8f0d79006e0b08bd10036032c1748c2719f1006e1e1869d00360ebc67c401b8d3a0dcc6138cbf003e006c1494bd182ba058403d805b17a231dc24c918105820b7417482e3257e32a49648cc701a600cc14c9243011d460663b83c30d3618a48c080870886111c25592958042033a8c0cc770c5219042928d3698ef2f44350869b0d3e46040438443088e0f2c241808918ee0ba495f841d241d31de34f9181010e1a6c22186a1088e0f2c2418019004200b469e914b17a214941e180cf013a038c927822123ce31c420e8c7719e6486c66b4c71a41e31c4667921b852e1dea8f3d21b0d7946065e8852523012f46292869b0d3a0dcc5e8801f00360084065829325b5309e03d83c30d3e1a741b98cbf010a477c171828f1a7a0a4c64e8d3503c207bc1688c7b0492309c8f38d40984f016c06d8485184d47be34e9190a3030f0c34e919119e133de25580ce97a314940b0807b07861a7c34e837317a2460404291df05c60a3c14981e103de34f467b91e78c52033c3228d5381ca0afa69ec69d010a0b8c149802d0d36111a67bc05b1a66325463980db09120b441248c278c5a16c43844bd186e614940ae816100f60f0c02d869b07fa124c547849901de2a1c65a92a9010e110c0698033019e112404882c124852a3e29283c30d421a6c34f86df010e) (q (ReplayFast.packedGroup 6 0x349c8f180fd2471349e34d8d411a66483c2bc4c7f8d36121c245848525ea46342bc91e7241e346a36fcc7f0dbe068c8e392bf10dd1b7e07d82d907861a741d786df18fe03ec16c927b00ce0bac00d83c3252e477c8ee91f11a4d477e6798d0101e2478c8ef80cea3e31a6c34e925e9a4f4a4c6624c778d56349a36fc0fb05b20f0c34e83af18fe03ec16c927b003601ec1e1805b18ee464c05d86db0e9e1ccc8f886df0a46056a36fc07b00b603ec93d82d918fe31dc8c980bb00ce006c1e1869b0d3a1b7c92fc3730fe61aac06780f11a9147c66548cf31a02478c69b8cf098ff0f0c34d8c7f238e34ae2be886e98ff03ec16c83c30d3a0ebc07d83c3083a31fc69591dd235a33e28efcd0519e1477693d91cb80360f0c8d4c69b234f15f4693c69b0d3a349c65f8d5722960dcc8d38d3498ff01ec02d80fb05b2107496c80bb0db61d3c399927b00361a6c34e91cb235231fa8e5d1df01f5056e00d807b1aae32fc0ad8d371a6946a607d82d924f6019c00d815707861a6c34e80ed019e1fcc35592889a6f0f0421d4d1f96c2158c5a34c7f995233b4680914b19e217ec97491cb15251b7e35586de90df068c0d28cf881f70f0c8d4801b07861a6c63f80fb19e603c468f80fd24be21bc9634d1f81f60f0c34d8d1f1a4715f467c4d1f98fe03ec67980f1003601ec1e1805b0d361a740d280fd2586340405d86db0e9e1ccc4378ced00d2452c6788d05019e0b5c8f88ca89a0b1a6c04292b910e921be6808c890d3619cc335869d07fa16dc2f1886d10de2d9c54880cf0c260b5c5b48ca9060e09e44f240fd85ba477207dcc7f078603ec8d680fc878b1a6c1e185792472347c884858b1a0a109469140fd8d3603f48c78d57092a12441e292dc81fb1a6c61382dd0c52452c3228d41091e34ca07dc52318fe4c0497281a300f6016c63f9301258602ec00d869b0d3a03ec1fe914b01fa34dc1b992a3152534de03483c30b6b1aac6a08cbf01e24be207ec1a300f6016c05d86db0e9e1ccc38786f300361a6c34e8d490dbe4634078837303ce10cc21a87f302ce09f4224808d03020a540558bf681f7006c1e1869b0ce619ac34e85e325ba03ec2db886d16ce2a441b986ab0c2632fc69b8b6881f71b6c3a786f30346006c03d869b0d3a1b7c1b98169152203f407d85b50cbd4c0616e8c76a5ff16dc1ce8a90a5fb2a4c0b485fd01fa03ec32f52fb8e9e1cca63fc52318fd4be604282d7019d4bde0438442a5ab0dcc3f94c7f803601ec02d869b083a4bd463f8cf919da0694034914b19e24bdc9618d0101761b6c3a7873325aa4ba297bc2dd0c52190c67e52f58d361224242920898ff31fc1aa92e49a6f0b5c9784c7f87861a6c61382dd0c5218b4034914b0c8616c49788c7f1942068c00d807b0786016c34d869d05a202ec36d874f0e6634dc6618435089a0dcc5fa87f301c6033a63fcc7f19414bc634e8085051e4bbe18c80ce98ff00340d1807b00b60b4405d87090db609243a78d3718fe1bcc387843324f2330a974c43b086a32a4226835b17c14b9664e86ab19494b86641835b17b14b7e5f0835b19514b6e0d1801b00f6002c1e0816906e610b2966c69b22194b1624c869f0ca619cc3358c91199e178c1268631255147de05d91f70279111634d8444a58319cc33582c10c5218b42ef864119320b1466b4445a21a33ca00dc69b088a006a95fc69b221a471c67952b38d3646ca8c5d18b019d4aa64c98619132d4a964c8861313254a8616482d3190d29e6350869f0112113423f869d14f2186453b528380ce0b64067524f8d36443466b52338d3644345f6cbed06b632e2910ccc506b62fda613c6730cd6309a6a2c2611a8931c61738c710c51483e043869b088e0f2c01084430d3e0b648f180cf01c644aa8f3c2e7254934ae17392a50c5a171c69551df85b24a9431486431a55460602d85b10e1209349664c778c5219143218d4498e318b42e38656984f0b74314862d0c86177a36fc6d90e9a1b14662808523be329495a92ac8d6b18b42e38cc28bf30b1c1688c868adf1a7c17186290c5a17145e886568adb016c34e8c911962333c04282e3052609340f0822e8a471a6c222c3c30af910b61fe8cb5150e1b7a00dc4450036056e34d85228037006c2228d5700f634d40ad80d101b2034c06d8cdd17e235048e38cf906b632fc2fd8373085a355416c869d04c219344a1832704aa0abc63d442d8d3a036466e80d317e20d6c65f80db1a8202cc6ab8c9d03ce0a0c388874b0e0a10b430a8aa70c9a3552216c0b300b601b490b435b85ae4a0a0adc01b088a355c69a849107861a740ad8cf903d232fc2fd835b23a632721adc01b088a355c0f48cbf00f6055c34e82d519ba001412686b50ade250a16ac3c3235107a61e1922082b7006c2228d57092201ec02d81a305aa02ec36d874f0e1e056c93d81e9197d056e00d84451aae124403d81a300b60b5405d86db0e9e1c3c64e815b197e17ec1b981e70505056e2228c9d0036355c248807b0346016c16a80bb0a4e056c66e824d06b618bc3188d41085a030c25984490ad916ce2fc865e8adb124405d86db0e9e1ccc3098615086e0034384442d87862f421adc08505aa1a748cb82950522078438485b306b5056e04286db0e9e1adc36c874d0d9e111403d805b0d3a0b5c941828f05262fc414a81e10066) (ReplayFast.packedGroup 6 0x11248cb862f096510ce216886f0ada001c396807b00b610b496180bb0db21d3438b8227003609344c284330d72032c2d889e50d361a7430c861515260e5418049e5882234ba4c2c56d085a006c662852318ed1ae604280bb0db21d3438b869d0e1207841cb8291052a0be2219c085044e1a74219456d800e1cb403d805b085a4b0c05d86dd0e961c1436d874f0e1e1bcc11380fb00360ff42b686b9130a0dcc6448d01049a16dc90b49858cd619cc2f1801b00f61a6c34e8a930fe605a40b38a91001203dc0c0861904fa306c68a8295053201545fb891181ca029235cc66b085a19cc1fe85e32586001c3968227003601ec02d869b0d3a1ae46448ca91a02093404285b716ce1c240f0861305220a548cb46b9885a1ae4437cca50a464a4a35cc01b01f6001c216856d0cd619cc1fe85e30e5a01ec02d92c301761b643a68717044e0f0c126886f17a2030c907866b0ce60ff42f1801b0d361ae42db91f118fd1ae600d80fb000e15b41fe807b00b602ec36d874f0e661a6c68a91091a720f0435c486f8d361a7497f8cc4886710cc147456d8cd619cc1fe85e30d361a7c64c86531a9216dc8f88b68885b001c39680fb00f610b42b692ab10de244464481e72302188c3208cfc922301ec02d80bb0db61d3c38786f3044e03ec00d869b0d3a0dcc3f9816902ce00240c0827d052a0a6414b89850bfb016c05d86d90e9a1c5c12685fc90df001c396807b00b603ec2b692ab01761b643a68717085a089c64c8cf3049a079c2fed181241e188a2b6c0070e5a10b407d83c30ada33b42b78ca88adb17f4003872d085a089c07d807b00b60b1c05d86d90dba1d343a587170e0a15b435e8c83049a483c03d805b01761b6c3a7873301f6006c314862301864604259800d23811cb60d1844510dd10b6216872d01f64aac113801b00f6016c34d869d01761b6c3a786f30e1e244464483730fe605a40b38009030209f414a8299052e26165ec8d4d18c1244636e874b0e0a1b643a6871700b6093490b85b10c4618bc3208301072e33f2396c0fb000e006c34d869d19e60dcc1dc839714cd10b61fe800701f6006c03d805b0d3617f454392c11952068c05d86db08321d3c6618cad0de61ccc320910925b618a421680c30d7310d422484b28bfb089c003869d193232e467982d1010a0b8c14781a308670a549444227800e03ec00d83c30d36335c2fe86b919ca47340028c87044e10cc36f8ca70bf6093c4c146df85c22f42113d1cd190e0014672869b0ce619ac34f869d07fa16dc2f18b6715222604124822704ee17ec13c8cd313ca46ec15d4227994e0b8411346b98bfa001c07d8cd7122233822fec0fb0d7203ec0038cd70bfa0b9c314864119c117f607d8cc70346006c03d83c300b61a6c34e85f901761b6c3a786f30bfa333c219856f194e49f497e45fd81f6331c0d1800719ae006c03d83fd150e49f40b4841f01ee03e436f4007800e121c29192f488671a6c9084007893203ec00d869b0d3e17f43298433239a001c0028985083a03ec2fe8433239a001c00292c51806126434f865300f60f0c02d922307861a7436d874f0e661cb48de8ca68e5b1a6c8a58cd3003601ec2fd8439093e2db2219c49901f61a7c2fe8653083a006c1e1869b0e5a2a5493d91cb08661aac8d344338bfa2a5493d919300f6016c00d841d093203ec34f86530e5a472c0d180bb0db61d3c399870f0de6055c34d869d08652a561e1869b1a5617f4961872d093203ec34f8653083a006c03d805b0d3a2a546808c89239618c48ef824d010a16c48cb8709052a494a54ac5fd258601ec02d80bb0db21d3438b872d093203ec34f865300361a6c34e8d190c621aac54a8395060209342918c9c9a3317f400d841d093203ec34f86530e5a497c0348423255e34628e5c69b1a0233b465486312296472a949c6ab19394a2603d805b231b09341cb919888674634662928908662a5424f8434a4bf19cc3358d2f0bc6477a396c0fb0bfa1ae66638ce50a461cb22fec3c30d3a464424c80fb18e20f0c34d8d2b083a17f407d801b00f60f0c02d869b0d7233b4644914b0ade09341628cf1195202ec0f386db23021d3c31686230de61ccc06380c30c5e465c14a8299052e2f84634804f015202942248181087209e40b346b9893210742fe860f01f6006c03d805b0d361a7c34e82c701761b6c3a786f30d72195c92f8373152605a400492931522167c2dc52938b8a4604648525f81f6126434f86b90cae01ec02d841d0bfa0b1c05d86dd0e961c142b68cb100d21714211840d079232b22b6c3c305c615bc31685b10ad91ae603d805b083a17f416380bb0db61d3c39986f301f6006c34d869d0c46497c1b98169152a002c004849f230210d435c525f883a188c2d8862905c601ec02d80bb0dba1d2c38280fb0ada1714661520f8c5e0e5c18045fd8c1e03ec00d807b07861a6c34e8cc7199e068c8a5856f19a6479c653927d190e17e40f38a93230217f42dc8a90a3e3184c5b351df8c6231fa8eeccc70e5a3392638c69f18e1472e67885fb16d9336e3098a9498ff1a6c5b6861916d1261631882571309300e96192a1000d1b7e6128cdb028a300a07dc01b07861a6c17580fb00ce49ec16c86df18fe477494b918f239634042488d2701e2033c30d8874a397463c8e551dd98fe0b641fe848d0926))) (q (ReplayFast.packedGroup 6 0xac2fc81e90d7210342b681e700fa4604247835d187915be1e1869f0c5a18a406780ef0cae171435e44398bf2001c1e1869b18a631142be80070786313c2b78c4703ce01fc62480d9001a316490385fc8173006c1e1869b0d3a02e4041817f003a10e463882e710db03bc06744398172466c3f8801b0e2e10e417186df0b691fc600383c30e671a6c2be800c8e2f0f0c8e78bdc8dbf0f04246807f0bf21a6c34e8083078605fc079919b00b602ec36c86db0dba1d343a7874b0d8a1adc37684430dbe0bce61082f302791b7e34d869d01060f0c0bf810101e6466c02d81e7001e00d41ae8bf888871a6c34e8083078605fc0808ca7180232f464144398d361a7404183c302fe0074014919b07fa19cc335862d0c52033c14985b10bbe0344320857d0bf2001c00685b500b601fc246841d197232648da8cd68173001c62980b901f70b9c31685c718b502e600d800718920f0c34d80b90af2107c9368c568173001c622824d01720b8c62381e7091a01fc16380d900b6003405d87090db216c43a686230e2e483a05cc3fd000e19cc335862d0c52177c320873c80db4aac9678ca68037001c0bd83c30d361a7403680b918963404041817f00564b5c05c801b05ae32a205cc06d07861a8434d869f01f649ec16c80b90dbe1c1424c80870886111c94a928281fb466c003817b0bf610e207dc69b078615f4036800707861a6c07e8087088e00ac8bd80fa81fb01b4003817b078603f405c82d725da4a8c396d19b087502e634d869d01711c1600392e68dbf001c0bd83c318aa31748f19246844f1aac11346bd99221ae61ae8c2e8b6b32542b6c35d186510ee620835d194910e664181e986ba308a0b3c1a7188230cc0adc5fb184503f600380fb98ba1aac62c406d81fa0b7400383c30d361a740368c550173020c0bf801d017101b600383c3083a03ec8f3806d189d03ee16e86290c86001c07d808318b503ee613806905ba0f0c05cc0ed019d01b604180ed2505006e00383c30d361a746258ca9010648740bf400d834e06ac61e919b18b1001e1e1869b0036001c06880d901b6003405c8bdd19ae02048dd8d1101f6472400286df194e17ec036898281f70ba48c540b985aa003600380db01b200340f4815b0786006c00380d901a6036c00680fb01a21a6c0b38be11a0202048dd8cf10bf621cc06780b913060c241da8ad882cf1a6c1e1800701a21a7400d815b06e61fcc3f880cf0172059c49e443386aa32920adc00701b2036c006815b03d3493c8ee415b800e034c06d800d24664b7c968800701a64b8406d9233001a48841e1801b02b64b7403485b482cf0c241e2415b8d3619cc33583fd0b6e178c43685b481f71a6c339866b0d3a335c6798d4917da0dcc3558a930bf618646998a912296349c2f1400d801a03f400380d9003610b4663400d800e036c06980d900361a6c34e8cd719e62fb41b9800d0172351449e40b980da001a006ccf306aa3262003c01b078603ec00680b90866056c8e491cd000a059c003849518561b7c94d824d03d1056e0ad8433801a0f0c34d84332592348a219c01b01f610b61dc83c5872e4aea113c69b241105a634d910d1aad001e006918f000e1a6c6a48d41092a12441e2914b1a65059e9098ce4801b03ec00d8227001a059c8e491cd000a300c0b4825703d3016c035869b0ce619ac34e893d1306186413c85fb0c2626044fc914b0bc505a607d800d02ce473460180052392089c003801b00f6055c1e1805b0d3619cc33581690dbe320c12689830c32184c4c085e307fa1af468391e901762a848cb416983d232e20b3c00d02b70f0c8f7400d844e001c07d801b00f60f0c02d869b0e5a10b493d92cf01761b6c3a786f30e1e1ccc219856d02b6059c6798d0119da452c6788d050bf610ec21c800b001a11240b2827f03020a5414c8be101ca02aa0b3d2cf0e5a01ec34d869d06e61fcc0b481670d72002407b818104fa0a5414c82970e0a1aac8d4415b8ada10cc003872d00f6016c11380fb085a49ec96780bb0db61d3c39986d90e9a1b3c00d869b02b633cc6808d3719e2021c8dd8c8d17c1056e2b68433000e1cb403d805b044e03ec216927b259e02ec36d874f0e661c3c379801b07861a6c34e83730fe605a40b3800901ee060413e829505320a5c35c87050d5615f40ad470598362fdc640805312211ae634e869b15261a7c3298cdb1a9115b621980070e5a01ec02d822701f610b493d92cf01761b643a68717003615b466246b580ce49922b6cca9259e1a6c1dc83b304ae461c56c4433800e1cb403d805b044e03ec216927b259e02ec36d874f0e1e1bcc17384330ada18b42e38cfc8adb0b9c03380fb003601ec1e1869b0d3a0dcc3f98169001209f414c8c710c5a033c2e380e517e910ce173927b0d6910b6003872d044e006c03d805b0d3610b496180bb0db21b6c36e874d0e9e1d2c36286f30e1e1ccc382856d08661ae46768c891a02452c1268cf1242e10ec2d883bf222233a235cc01b000e4b0c396807b0d361a741b98a9302d2002413e829917ce1ae461d8ca48d73001c396807b00360dcc0b4800100b6093403744338ada001c396807b00b610b4961822701f6006c1e1869b086633cc6768c89195201a48a58bd1049a33c40618411010a02ec36d874f0e661a742d8870903c200341488435052a) (q (ReplayFast.packedGroup 6 0xaec23f81e906e6111421c8cd71a820a6429289ae888b2fc4221c525085910e634d869d089a26b453a82990a4a33720f4c69b0d3a2f6c65f8cb90a4a111207ec5f9034601ec0038b9b176e2e7c5d1805f01ba12141b981e701761b6c3a786f30e1e09f414a8299052e2e245cb8081009e24640708b8d014a03dc0c081628037006c07e8c4b2596317435591f281fb07a407e801a844f005c03a41e9887232542b681e9087234e4113801a85ab17ec63341e980364a040f482d506ba30fa07ec1af01f910ee1ac8c888873006c0d981e900360d6e05c81c50789089e0de92ea83d306bc00dc01b188a312c221843880371a7400d808505ae0a4c0038227174e07a467e422780f6159c34e801b010a0b5c149801f051e0a541ad92790346148c1fe91ad0bfa10ec0a381e9088e089c69c4447888e0d7465041e981d2007c00b81e88877001c5d98007178e12445cd805f0875148e2b3869d0036021416b8293003e110c2fe85b506b6021416b869d051e0a54149866b0ce6178c90c81e104ee148c16a835d186e2f3c1ce8a788a4701ec6208d4924424ab469780f90a4517f607880ce88871a7400d808505ae110c149456f8d562efa2b3c01b0d3a021416b8293003e4bc43144523878200f422680d70126003c95386d2888f1a7c350847f0d361a749718c37179e1116226839d14e9110e014801f027d10ee0038b9b176e2e5c5c482d1007a113406b840fa486024a00dc01b05e603f21e1c24300e90bce1aa82d586ae30820f4c26b00e905a60038b9b06ba2e4207ed261191102e629292e306ba327200dc01b01724b9c0a380fc82cf19342f840fd800e1a6c34e8ba717662f1c1b985fb152646b491740b98036019400382dd01da033c8d681471726001c34d869d245e4b545d3401b800e303a006d24d1895001e34e83c3001a474c1e1869b0d3a02e404380fd001a001c1e1869d003646f4623401b8036001c6248c45049a1a6c05c914b189e10ac006817b0ce619ac0f491c9000a178c3a18941123a450c8dd873c817300341e1869b0d3a059c041817f0052485434d869d02ce020c1e1817f002a00a400d800d000e05ec0f491c9000a0bcc8e791430ef61d1410e8341017217ec14c8be881731a6c34e8083078605fc07991bf030200348a3801b017202c46008443006a1df20b3c00d07861a748de800d07861a740b340b9817200341e1869d23a600340b482d5251e1c5a16ac0d9001a001c91a4169801a0f0c34e816905820eba0b4c169001a001c0bd861b239107a634e83c3232200320b4c00d03d20b840b4807d00fe32d20b4c00702f6006c006816903d20b8417482f32392016c05d86d90e9a1b1422185fb151e32520f4c69d07860ebc00641698036001c6248c53188a05a4247848518b24b3462a4169849a001c629807f001a0f0c34e91db02cf4644382401b85aa003600383c30d361a740068c4b010605fc015925b000e00349288c4b0d361a7404183c302fe0074014801b0e2e48dc0bd807f02ce322493d8ca900da17ec68082e703d205a40d48cf9221a31c20b4c05b02d202ea0f4c48d23ce33b20b4c05b0db21d3436291d500dd059e03f8007001a4944625869b0d3a020c1e1817f0202301c8df818100361c5c91b8cc7197a1b1c3a786d102ce06a467c8445239e2f84226809082cf006c0068cc7000e312c34d869d01060f0c0bf8101180e1c5c65e86c50e9a1b64162807f00b602ec2478d22801b02e400640fd82fe00ac22340b98d36452c00383c3256600ac1e5917b189a1064627400d8172003493d87050d361a7404183c302fe00ac0b380fd1a36019c20540fd8172003493d87050d361a7404183c302fe00ac0b3800702f649ec03380fd0bf6102c65840fd80ce34bc6ad85cd081d00360b380b90036001c1e1869b258607a48df80fd2342003207ec01b0172059c96181e9233616d405c92c30036059c0f480fd0876123c248848502d2352221dd255052a01fc1e191bf03021c5c8cd805b01761b643a686cf0d8a10ec2918bff011e2f6403782ab23d9148e03f805b052a463221dcc2506ba321a07ed19b01fa10ea0f4c007078631743828c4918a6313c622807f09221ccc06c800700b602ec36c874d0d8a07a421cc35d183907a612680d9000e07a407f8cbd17f507a60348085000e016c95a806f188600c401c81ef005e0f2462641678172006c003817b03d249ec382919b0e2e059c94f85230e0a1a6c34e8083078605fc079919b07fa48e4003817b00b610e403f80bb0dba1d2c376815b0ace17ec979813c8acf016c60f8cbe82b7056c620443980b632d46198d3500fa13e48fb42f399a6329c2fd8ce483d31fc434d83c30afa02e4961801b03d2020c8cd87170d361a741e1817f01e60ff491c805b0ace02ec36e874b0dda0bcc05c801b258607a48cd85670e2e0ff491c84392522495414a856e8acf19ac1fe86730bc601fc69c8c331a6a159c27c885c8adf09341fe866b0ce6178c02d872d2332465c2db8393247910e60f4871707fa48e402d86df25da1cb4669807d03ce159c6a941e9800e493205cc01b000e0f0c05c81e900ce31c417391e7189e1036041886c83d31fc41e1869b0afa006c05c843901060f0c34d869d02fe007401581e9192247f420641e9803602e421c808323360f0c38b869b0d3a05fc00e856f05c6) (ReplayFast.packedGroup 6 0x37c03183c3085a3dc402280df1fd63f7c03a82970db102ee23986a880eb06c402280df034201747f582c300fa01d41d886170302073c36d827f0502000c1b886c9074a1d2c17486dd0e36409405d82fd091618bc25b901c8db71c443a586c900821b667ce911b2045185e0d8804501be0204649923f014e43fc0ef407582a6407c0d8804501be018c04080f9034201747f582c300fa198c17c861703ca1c6c0c08f9d0e96033c03a923f04d21bb417482b5027a409427a91f52042407432891248da30ba406746c981f21b9c35ec35f0235185e0d880f90342017417c91990e361c7c3a5873f019e1bb437c82e9027a059481285690a3e47d4810910d203910b621c842d0c2e3fe2331d14504fd185e81e81e71f0201ec83082c502823b5430b8e8501aa0a6401d818324d5185e7c081411daa03dc81e81e700f64184162805f010203840a38deb01b2093401a8cbd0d8a1b1c3a6874f0d661c0438686e5001e485c13f85a106a20a5414b8fb7009e02942fcc1810b6b047424dc4bf0cbd10b621c85b50c2e17e43318f791cea050476681831fbe373412680d900be068c03d8035058e32f436286c70d921d343a7874b0db21b4438d80bb0122126c216830089371124317849b08764142331c141058e01f43318eb51ee2365472d81e7053209fc35cc7110e961b24312466382820b1c0d1837306aa198a34acd75030635a2331c07d1cd63b0c14c80f703060a0422281628c2f17e430b83551fbd185e1aa86168c4b036465e461b88e6445230bc0e100fa0b1c2da84391b763dc402d80d903460dcc0a08ec304ae00d407b806f0d8a1d34378870d02c606042b345f986aa3faa2dac147087115b630582b8888f01f40d18373088e058a21cc3c50871104e02f856d08261b142d8874d245515be01682248adb01bc01c92af2119159e03e808105060a040f282950c2e3e72293c597096d148e0348412888f0a0c222d26f0ded10ee07784b28817092c20544399ff210c61ac8f2e885b0ecc81b440b849e376a1e2c35506ae3c221cfd1c700190d262b189d682ff1ca439c40fd8d9e01b63a686f0801b00348cd856d001a055c0bd8083000e1a6c34e81ad02fe00740368ba701ce03f493d8ca90bf634040adc2e7019d03f6006834900db00348cd840b077206b48e791bf031a055c0bd83c5086210bc07e927b00da0d5c34f927b057601fc34e8c2517f22f3c61183b30076035414c815b13560e7c207415ba4f601844098c2f23ce056a205c00d02ae102c21c82431366097c21644398816019c00680830d361a740d6817f005224ca216c40b24f6001c5d98b9f085a17ec5e34433805600541fb440b801a03f41a4c15708764942179c0e904fb018c03a4169820200ba07ec00d23360bca07dc04922390036006927b01fa03ec97340fd801a03f420580fd001a05a4663927b195233c434f827d1a0217ec1a48c6905720a5c128891e8693001c5d380e700ce480a13eccc724f632a4033869f05ce08e411f81ed0b8e31a415c9229052e09448c48cf882d3001c5d3843904be019c073869f24f6111c8e182bc81fb003493d86630cd61a7c222852306e605a407e826304b61a4c1dc82b908660d24293814704fa159a293c2e7245110ce34e8cd30ade31ca1a4c6770cc60d241b9852708661a7463d856f87660a5c4d5452799ba10ce292843282d3148c222800d01fa05a40a385270ace09f42b6d29d1865159e1ab8c408a4f0b9c03383c5047e171c91492e3253a14946aa4169888a0ee207ec52306e61114006927b000e1a6c34e8ba301fa0ee40b483b314cd05a6003912d18e103f60038ba317661a6c34f8bc701fa44343298168888b0034033844524f6149c12f84390d3e111c15e804501da01d2223c25f01da0b6422383228a4f001c5e380fd036646b2291c00d24f6001c5cf81472531111e12f80ed00ce071449980252505111600682270859110e0d780ce8873097c93944338d361a745338a9706da2802216c00717860b642e386248817001c5d3826319f90d6e0f68220844f03a412f8067044e24ca16ac0071785058639b828280370214880400d801a006c0b0428f95b60d9c5b841619912001c5d3814724c102e6171862c803702e400d869f0d3605848868653077210cc14783b305aa1a741ce8a6e85ab184c906428f86aa321a13ec69d06e60b520f4c5270cbd05a6003869d173e2edc1b985fb2489058605c8161257903f6003856e8173006c34f869d01720214171828f0526007c0f782bf01c2033c34f801b01720214171869d051e0a4c0f782bf01c200b400f86730cd618b4314816901fa07a20b4c1af02d107a620585de817302e40f48c95035e15b20f4c0b9035e06cc1ad40fd808a03f20b0c01b06aa10e207ec5e700e902e60b0801b01fa07a4216869b221a051c05c41e98d36443400d8007245e10b207ec01b0bf2068c03d86630d3619ac34e80fd03d232646418c87090a03741b984390af21634221827d052a0ee434a83b30fc246641b48a708887321c6418c990d421a7c34e82bb08fe2f642268299135910e62218c9c83d3006c07e91ad03d109f607381cf247d07a602f85f9034607a421c837303ce110c6a0848501ce01ec66e80dd01761b6c3a786f30e1e09f414a923f1232060460b80f702c510e62218cbe83d31a8434d869f0d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x51c5008a9703322a8415a847388e602a2550c35915412a5e0a38a01008a029c54ac47106b22a5a500c3591ea1101e0a383591e0226bc75943bd80ea0ef40f3805f058601f45008d6905321d2c13f85b10e221c548fc86d5152a05046c181a101f204f493184071c06148c1dd83c9001e00fc6fb4a959ad21a544fc8d74940305340a38a790532280253cc3591ca928060f382c304fe1c5436a83591d66395401d8183011d27e601d808e877b01d41de8955829a21c60a083591b05198e161887104fd0ef603a842d01c20ef437b8bb11aea03dc1ac89af1b0636940278663052a0294054819912aa05243548e111aea27e43038df709de135c59e49559aea26bc6d2804f01c203dc1ac8d830cc60a5405480a5033201940d8808105e225540a48e111402383c2378df709de135c5614a018c621b4470a4955809e03840e680a48cc726bc6d28bb10dee03840f382c300fa09fc331871107621b9c1af89550302066408d8043140237da4aac04f17621bdc07081b103be0294053855113c91cf617483ac877b038403a82c3008a29e414a829723d602a40c08199152a03dc0a38153039a0d647808f5312aa0ef47aa82690e790ef60f3805f00fa11bc79e804309ae047437191c50d66226c1dd83bd0b62442c7a34aa1986230cc354495585e225547aa473d8e7a11e4303899692ab09a44aa4a97986630c405d8f50952b051c548c3591d652a3e17483a494f30384216807503ce0b0c03e827f0cc61c443738a7906b20d7c54380f7135e046c0218a8f028e3c0439e8f3c951f051c7aa4a87828e3aca53cc1e7058601f433183b117aa011407081b1030247ac0ef80a7028e1544305835918621aa253ac0df04f90f0e161807d05f2198c38d80030785299e072846f015124461e483f68d7b079401b86ea89e300f40f2808f24d209fa0f5c07d052e0794331407580ea39ac14c80d503d6299c0a68ec3030603dc01d808f0da60d4e3738361023507ae73580d505320b0c0f58ec3030600ec4888e6b1d8600ec06a8183011e1b4c37380f70d7907ae73580d505320b0c0a68dbb006605040a7806f1e12407c36281a101f21ba46318353027a09fc27881eb0cbd299e12b8dba8c37029c30d81de940327e435443cf879e0f3433f49f9809e0ad423b80a893cb0ad435449b181c20ec40e682f9052a02922b4c58f0af501d603a8dbb04ae01d46dd80d901c210b44eb8f9d009e15a47618197014e27940a7806f203e00e4213900708de40722b4cf9d009e03640708c95192603dc01a806f0d8a1b1c631827b13ca06040cc81cd023a15a47848149203e135c80389b1052a02a423b86a893630b0c4d8828093cb1b34361804f01c206c464a8c93058602940538295056a0be41d890fd03bd15a601a80d900de1b1c13d80f7023a1b1403686e900b60b0c03e81a1027a1cfc0b284bb0ad214a24ebc0d9058600dc14b81e50dd709fc38883c3a3ae01ba03acc95029a3b0c03a8251028e408c7ce8f090e3e0f0c06e901c80eb10b464a814d1d8603dc03a81810332051c78481a10786037480e8153203e0734375813d09ea13dc8109011221a44dc26685428dd71bac8ce89b382c626c61b883a6935f0b0c14b80410dfd01d664a8c93029a3b0c02280e123d6029c14a81470c163c2403a80dd203a26b623886a88dff07941a1827f041a1bfc38849ab830624f24c2c0ef0961260614a821c928312dc30d84b2927b03dc2234933883a40a2331c2c30cc515be00c856e922301e4900440f80f2103a384c05f0e1121ce034913e8e5701f4395486f825a4462223c2cd088d217603f8d36891f123c90f48138d3a45423a7c0ed224517f603485fc8e9b01e4665474b859626c23a4c007245d1d1e21391408e83001c889406f80b601ba0b1c07b02c5024e03c8092812b01e404a427f80fa09fa0b2c07b02c9023e03c808e886f01fc21b440980c21022117c05f045d04f602e813c886b01fc21a409180f20242141c07d05050a0603e82808d771d2c35d47238e961c8a37fc74b0dfd1b9e3a586e68e7f1d3496946b38e9a1aca398c74d0e811ca63a687308e4f1ca43a447258e7e1c9a37ec7470e491ade3a786b68d831d3c37e400f8d82003a35dc6bb001d1ade35b800e8d671acc00747f180ce24ca3f0c08522b51d162c691328e871a04898473d80ae446a39cc0ef224902b604080ac81530204054434d8d0a0d3211cc0670471110604384408483019c120423d80ce08f211dc067047508fe033823e85270214149428b810a0a2a146c08505190a46042829087131a741c444e98d0613a229fc69b0a7d150634d85408a871a6c2a1453d8d3614f209fc065027d029e04080a6814b020405240ab810202aa277c68309dd13ae34184ea89cf1a0c27344ed8d0613b21a5c68506950d3e342834e8d271a0434946978d021a5a1c7c69d071d0e2e34e838a870f1a741c3410d810604320bcc08302f105de041817682fb020c0be45458d361512208c06908210e7e215839e8e6f001c8e846918d0e1a42399c68522751cb61e891368e3f03ac902471780ce43d2387c007178d1c360038bbe8e0b001c5dd4701800e2eda37bc00717651bce0038bae8de3001c5d546ed800e2e8a372c007173d1b7e0038b9a8dbb001c5cb46db800e2e4236cc00717191b260038b888c2f001c5d343c3808a) (q (ReplayFast.packedGroup 6 0x1b8c0f081e502363e741a08b9e97470d4c03a82811b7606045d14ba7850236ec1a980751747492c12a8f9c930306fc1d2472b80ca06ec06741638aaa1aa2000c0090d8a01bc0008003088d00261b982cd00da318c0b1800905050d4e03a82811fbe3dc44c083530e551b361db82db01c6492c02782af0d990d4e6dd8353032e3b0c07b8035088e058c0f081e50dea3e74373804f055e046c1a0821d04ce408a5cfc04f055e08720b1c3730346058a4c0c07505023f7c7b8818106a61cae7fc872785b60edc2b3c1b107590d4e6dd924b1f3a00dc0718c9519260b341b985670e22475c03780db203a0d4c7618919009a066c216c2b30d510d4e01b80f70dfe1cac14a83df014a0144803428180ea10b43938f711cd6090c7ef814d1d8603dc01d818305023fe416d83b70362051c78481a106a61bd437cc3bd02c50d4e07b83528503060c01d80f7059a0dcc0d189ab02c607840f286f50df23e7437387150092046c14083411301250630482bc8e4f10b4121807501d2011413e470b8746033a30fc143078910b603a8fdf1ee210b41db861f1cd6051c0a68f091d861c9c059870b091300ec2444727830603e416d80e90e4e0b3c81289411f3a099419586432045250601d829b173d1c9e278870b81f63e7230fc2db01d2187a366c0a90652066430386a88c3f018c0d8849b8102033a216cff9016b051c1e2407580ea3df47f5842d0936376c20580b481ff03fc09f40b5a06e0d6478f82cb0d9a034405a80db01a641ec73e8081136241f44a090710b6e226c38587270c76187a4a0c081136241f481b82cb19a2334c20885b111361c2c393861f0c5e2502366c1e700f60b2c02f86cd1cfa00cc03786c50d8e318c912827b04fe0a6c0a08fab1d9e03dc0c186b3023a02441dd84d308920f8483586d180ae0fca366c1bb00ca020407086cd0b621b44208907d0b6e41c2366c2cb0e96226c14a91af12321b3476789d7806a01ba4d8c1bb00ca1b42398c5b1082115a6024827c893701d47f58359028e3c7a244c29b0dfd0bde0208343023502de1e783f680eb01d417b80b701b208ae1a88dcc816f01d417b824b1ef2275c6e683591e2e02dc73a803300de1b1c13d81490282414c76680f70306047426b90471b9a26bc20f904a816f0bdc03a8f790496275c6e683591e2e019421681b1010203840188489016e069482a86d120b2050476680350c4a1b14363873104550f8e015813e84573de407b807b058a08ac30f86310ad24142115c05f0b6208ac2db86b720960eec291403180f6017c018804d009e01440378ecd1f4e411c36380f703c60d0c13d86b707c6047a244c0e101020b1412583591e2e01940d8807b00be050476680f70c4a1b14366806d0e7e1b0c24489b1019e41441749059092e41542c7849b22652e7e1a18b9b811e046c37386d2972f0d6478b49d780ea0bdc1a8c359028e3c5a17bc07503ce0b144eb829904fe1c448eb808905ee092c1ac8ef902820d440a38d9493af01d417b8b9705ee396c03a824b172636544eb8f65009e03840f382c51d6a18943628c6304fe0d6414a8ef9014a02a45cd8f8b0292109c7c64b9b8332314462980ba972f05041ac8ef897270d640a38ef897231b14631828306e20eba278c29b09e12e361998376971311440484b678aaa13a203acf7100ea3f7a4a0c0e112812a5e32386a88937126c0ef44898912121c034904a833703940cd8471014d26ce2fc86c4935f0f2489b49ad87920fca438c02d07e91bae34086a88913122437581bf20a91bae24580cf05d2416235cc2e90c55186e0df86d085ef01d412582f68bf3079c6318283077b0dc41d2435181b2189403780331c790bde1de82f701b201d40f382c306a2050453c829900661baa1a8c3bd05ee036403a81e700be0b0c03e83590bf20a6471e80f7006a189436286c723ae471463186b304f6226c14185a106a21ae42d883bb080a186a35cd2310b6b05642da45f983ce0b0c3a5827f0b621c448eb85f88c37148c74a449b8a3e06040b24445837604fa1e1c163088a0a0a1dec2f700ea10b407081b101b2001c1de804f093624640cb8141029e0a541e183b106b230c47a9861b084e280224dc3bd009e03840f382c309361c0c8d7888d0d9a09fc3128871052a02a41ac846f1d663ba40a486b889370ef402780e103ce017c161807d113616c41ac83510bf21b143638c6304f609fc14a80a5015206040cc89ad01ee00d4359849b023926b60038c0d1d660524775842701763ba22fcc6250bf2052475945f98c4a21c4775841f22223b9a1dec9d703ce017c161807d06b23c040a481411f9a0ef475d829501ee189401a86c50d8e1acc8e2827b11360d442d085f900a210947df45f981c217e4052487181b2189403780391db9126e2d0849a8d73109c77543bd81b2079c16186bd04fe1ae475d42f780ea0ef406a82f71ad21c4e0a38a78880f050471e42f7877a03740688075080e1bdc5d88e0f10e2013c17b8295014a02a40cc80ba85ef10b403a840710e2013c06e8e0f17621bdc0d880b101a2079c161827f0e2622348f2871906b2360c0a08d7501ee0bdc17d83b10c3606044d942f781ba383c068862f05ee26b40e781cd096a028c4dd49ad809e2ec437b80a5014e0ad44d64871935e21c46ba49af935e3692203c14d008a03740688075080e) (ReplayFast.packedGroup 6 0x1c9c0188009049e000401880db000e02bc05980d1001201d41de83c301ee00d41aa8cef00be047c0278fb70dfe0a5405d806d0c960734196411f99de02cc068811f00da492c052815f1f6d017e01a81e700be0f1c02780511f6e423437f8295017606041ef82f6817733bc00380ab08e202ea1e3c03503ce017c1e382671f6e1bfc14a80a50152060423782f7211a0f7e37183df0d650f1e08f8cef000e01ac138806d24950f0e1aa8ed4877b0d548514031801200c45c940958362033a018c001001201d401889550129066e0cd82838d52047e1598472812b0b6c0f380b10166047c04a8d750d2a03dc1e1837104f70edc0d883aa812b051c1db82db03ce02bc05980d100be09ec1218323052a09fc38887150dce1b5454880f714f2035c0c1803b077a047435d80951ea20f848be8f3c84f702cc53c8a87077a3acc24480fb1e01047e05980d104f635d45d886f705b60edc0d886cd1b4a17e41ac86e31b06047c05a427b81a202cc13d8181077a0edc0d882db0bf21b8c0a391c7078e02d4759427b83620edc022814703be47ac053855105662a820acc26b04f900c600480311756187c22140318012079c03a8001016600c424b8deb127a35d2018c03103022e9c0ac827b028e35a213dd24b028e091c6d2415982b2492c218835d13550566742835d1ca900c60c08bab174e00c4925871280632eac0c08ba70062051c367815914f201048f5815f852a1bfa0accdeb06ba360a018c4471ae9000600080750012057c0ac80311d9a05045cb4031849e3de4175803500de1b1c912827b006202d41418e75053e023a141cf79049e00d403786c704f600c405a8fa7196a32cc3664031849e00d403786c70d8206040c18e7501c600c492580a51f4e0a540f1922684570d5481e415f800208ac0044159800240f41aa8008816b03dc17b4001801201d405a800102b2057c72d824f05050dd607892b6850700cc1c882cb03ce01bc3628c6306f20a0a0afc15901c6020416d83590e563be20acc24f02be05640d082db000e020407183750e560f1e3678c310d990dd60cf82db0596079c5c892b482b3093c0ac815f85b60b2c1db81b10bf21b140378033006a101c53c415985b60b2c1db81b1136606c41db80e301020b6c00392b502b201bc01a80cf00ca1b3c366924b032e30320acc0e30596079c03e805f0486499c191832b1f9e0a54326864304fe3f2c2788fd0800300040b08008812349dc0484001816a002412780b500120b2c0f3807d00be01d435e800103460dd4742803300de1b143638c63244a09ec141827f02b2057c14d814101221acc7db8ed508920eec08e84d307c21b44846437583460b2c0f3807d00be126c48c8ed501ee00d403786c50d8e471463186b304f6226c14185a106ea16d2036c1990d51000603a8009016a1af416581e700fa017c000840105060dcc742803300de1b1436391c50e7e489413d889b00da050476a406d80da0f1a200c2cb00fa017c388888d23ae478493f806f113600e401984010b623a3c8888e94800301d400480b50d7a0b2c000849b00ca0b2c0f3807d00be246476a80f7006a01bc36291c50e7e1acc44d83bb080a104c84b40018596079c03e805f06e6000414181810e22223492591d723c249fc95a806f113600e420085b11f7e44447e243c781ee060c3598165012204742d08405098a0f841e346bd8596079c1ac8f2f06e6000414181810e22475c95a806f1e0200cc9258e5489370a5415786bd1f6d02d60048075016a126c5c9cb931b2927e616d83ac893703b424d44f1911a122c93f449b89360b6c1db83591b0606ec1d6411f876e06ec16d82cb030205040a48d750d2a384407b924b1b4a091c02083430bf21bfc3718295023e029426b80511bed126e278849a8d9f0d6478044f1828e06c41db82db059617e43678a8709e20ef47808265029a0c8c759829513f12a1e0c1814d152126ae1238f008937051c24d43bd83620edc16d82cb03ce068407c83bd0785126e0d882db14f2018c24d40b580ea03b400480b502c30d547c040b5801202d40f381611bd626ac1ae8b9e82c32a1c0f389ab02c12e9e0448183088e37ac34a835d0282360a223c161029a3b520b0c35d028e053475940b5816a00240f381611bd6111c1ae80f7173f360c0a08d74892f125c543c1470861125e0f3844706ba03dc5434443828610c205ac0b5001205846f58d6901020d746c183c580ca110a0b0c009028e0f1421840b58302002403a82dd019a0b2c0f3807d00be2ebc0ef80b50b1e2e7c6f58e151c260dcc0d1849702c12e7e03a814717660f1474240b580ea0b7403e80b5174e2ecc6f58b9f1c292ece8f58045060609f205ad0a3016a383a5d7c305175e0d547424bafa3d62eae1aa8dea974f01f47428ea3173f0dcc0d1848b02c11be61e483538b8a148a166c0f10c9a12ca004c0750e4e0022140c64b0d51046e03686f880130a046dd8fdf1ff20b341a98e6b01a62e9c2788f9d00663dc4004800104861b3c048808f052a046c5cf8ec28237002437180f71356046c08e81e106820f9410e8057200d2e9e1a98f711cd6060c7618b9f1ff12e8e2c781de973f05041e2442d8c9a12da1a9cba306a6090c03a80e3050236ec64a8fdf1ee2324c5d3819703323b0c01a8b9f1ff20b6c1db842d06452e7e07b8009088e))) (q (ReplayFast.packedGroup 6 0x210441e855f18f70574435cefb06b23dca3d5c7610d261e7c8b184ff018a15dc3d588478ac615ac435481f894618ca3dbc641096d1eae06380c50f560d641ab83af1ffd1eae25d84fc8f3f031c01282390bd209023b0c087010631443e2869322c613fc3b085410a86157425c867d18c2207c3d5879f0f6e12842c0481f8d26458c63080bd0102009c00984b107e6211c3b28841103e023424e83e71d21211e6308c91108d318605e80870102009c00983f708f6120432384b6908f13fc4238c6122e221fa630c0bd010e020401380130bca12dc1fb847a908f31ec41447618f8a458c27f8c510a961d84420879b10511ede0638027002600943d1879f0f6e17ac2f283f904721dfc3d8852307d608a420190048ec3152c3e2916309fe31443b087a30f3e1e6e25d8c7a8ec3152c3e2916309fe31446178081010a1d84630867d19221d943cd88468ec3152c628881f0ec22e7a630c083010e15142ae916309fe12742c047c5818a021c041866f0af615123b0c54b0ec2046463087c4992312ec2808b9f09b204441a58c9102320f943b04c9187ca1f12646c51b22c531562a88c549107082c1a247558eaa321c8ba81db110532261ce86ae975f0e745d74c87866a0e740fe4c838b5e16a41008659069e044426e4c8187d616a263fc2010b5d31ee1f584d898ef156423f4c71863a195a3d4c50f0d191e6e19a827903fa0df41ab8e4d1e32060c0a78eac8eab1d543d183630f36076c3d5850f18e21e7c3d48c7387d21362638cc6302220d3c10083eb18d31b3c2d64c6387d6137a630c087010604441a585830cfa15742a247a9810e020c25c84bd06a21ea23aacc610102020c631875518cf04ac0ce4c6398a2316c3d44c6198a21ea42ab875518b705744904c558c0e315262cc081010a0c5c6204c578222067262ac0870102129c23f4c51810e020c2a48c48989b09e4217903d1e2e0d747ef4c4b885e1812624c4c70a85310e019806e8b7f16fc33f4c418c120aea61fc207172d30f62ce85aa9877085415e4c378ac2440a3bec0d30efa01ba619c02300261a143418138986315842954c2f8046031409f4c2b87ba16ba613c2df03ea08ea612c2d903da096411d495b87ce256a27dc65909f507f613c837683f707ec0fe867e984707b412e823a984316342bd4c1f81f22f6260ec12d069d306e0db838302ed305e0768094981f154423186a8981b03b4603c1b3019d0a2e16b82a703de0a2a601cc031bc6093c7f94c038496095c6e14c0187d216ba5ffc59d0b592fee02b80b697f311342258e3897ef3b3c76885fb1d952fd607780e11c7d2fc621384231e812fb62ea824097cf17ec21b408fa4ee023a5f0c08505c2033a5eec0f501f238b25ecc05d23ed2f5602b802e97a3079414d9270979f030c3144bc7862a182c5e1c09d05752efe16181e5052e09fa5ddc63106012ede0da8105027d2ece1c88277070d0cb630986ac864b0cb40618324975f09e430990449757146c34c4ba78ac645c25d1c3571e152e7e25d850109b52e5e2cd85aa972704a41a54b918aae126a550c671152b04c41a54a918ce20d2a543c54f0d5129e62a784e6940304040bb49b38c261aba4d5c2e10759255626384e6927b145436a489189ce19bc8b1486d80f201f4395c20b05450fee02a83f487e30fc400c83fa8e4f1184257471585e21c4e251863a8e230394054446588ca0f2c1f946ff87ca115a371c5610b051b562a484c709d11b4619b838c8d9f196426c45318ad614c2366c4c709d90dee1ca837a8d7b1a6c35446bb866e0d2a359c31d0ca11a5634286a88cc713fc2cc46038c26180a325c54d0bf1187e1ee84e68bf305c429f45d38ac214b22e7c2e1075516d6263853c8b430c1c97744f18cce1aa2262c1350699126e09584e885430bc4150449782320622244c337070d11ce18b8652888f0ccc1be444383de0a32218c4131121100603f80790801104e03f807d07bd101e09a834e880b0c3c1dc4401894211521f0c07b00f2061a1efc59d0c090f5625e852e878f0b841c19258878701fc248873e877b020407080ce86eb005410e43518a96150a17bc051014d0a0e97b91b3079644aa0d1c1a303420a0a0d1c1a31dee06a47c241a3834e068c0d58efa856703bc5d14283834a068c79a422b81b6034c06c8e7e833706cc43641618d0a088a0afc15f20ea1094834415f8832107c8374159808a029a08fc1b5020a05da08dc60b090102ee085833702ed02d6074804b02b102ce08081ad031a05da058c21f04420ce41a540af852e079433140758b9e174c33f405f8aaa45da018c5570d5100262ac80a8800f0f541e9867e800301d4004800101a202c40038cb3196a00c46e680db01a6414473a80b31ef232d465980af00be3e9a057cecd196a32cc11582db076e06c482b864d06520acc05791150302077a057c0f7016a046c371403180120d44003c001001201d401880db01a6001c7c580af1cb502ce026819a815f02040b082db036217f47c48419083e3e3c7c38f8d0c9a11bc2cb84ae80bf492c02781990505001e000803101a6036c068800900ea001c74d83551d0a0b6c1db805f04860dd4750405f86aa3a1453c83b705b6052474e8ea1084a107c3268e8f1d2a0ca488882950b621d2a003c0010062036c0688009000e01340cb8141014e2a54500400780ea) (q (ReplayFast.packedGroup 6 0x2fc033824f04ae40a42168ff098f703242bd4c678d3602fc258916518c302fc25b860709611e0e6338c61019201a403380630af631ec2f587832052370480b864d1fe2095c43a478398c2319c064857b18f617ac2d884ff19321edc32685190f05326603480631c324344127887498f716c406580bf00d2019c25b862b205243442db90e698cf318406485190af602fc03380650042004442384b70bca210c1fb83e9201a0d647a1484780ce01944234c61819215ec62884ff0d261a1c63084030b0221f2630c58110a93146034806700ca3d341ac9016975f0a9c1914b898a9a1aa2450c31704412256034806710ff100c80c487588061e12435c40310c70fa4802485f80ce217c12b82551f29217e03380631b6609446ce48599b6e095c7f34783804200441fb80630f06210c3c483e90496093c6eb478380c61e0c2db84030f0a092c1278de48f0721643c28783097645c242cc06900c6092c1278dd890a701a40338063004200448098dbd08320fdc8044847a0520d647ac47b7817e1eda0b0c161057921061628708907319e433e81fe81fb035c0d281830a4a2e2407e81649047078c169822e8fff155c27347fb818618b20b2c0f7030605920fcc1f904711fde052910501511fd602e81a924c51fce05f80bd0796015401747ef821204fa3f5c685224d1f9e1ec84408f8b1a7435447bf87d21ec62ce85a88f3f0f9c2d4479d83622f823c9c7550cb217fa26ac65909aa16b23c0c59b0b511d6e04684588eab158429446278c16028c15d437d86fa003c61780c7018a1e043ad878b0eaa0ebc3168627073a18541ac8f388eab1d54349800f18b217c23adc75b018e009411c837d185e031442f81db075e15ec43f839d0ac61eaa3adc229001e1d543ad8627801e3164063862706fa1d543c08025047230bc06280270a460ebc3c9868f073a3c148018ff71ffa184427b88628f2702140418fe31eea0dcc800475b98b21d6a3c0cc59112a22842cf8793045218642dd475b8be21a4a3aac00f18b217bc0078c590eaa031c0128239001e3164617875b06d21e2c063878f0c4e18447b1835920691d6e063802504720df40628085010622643cc82291fc63dd41b983af20011d5645583690f250df60078081010a0df43df8755056e0c3c1b087808eab080461e87fa86fb0df408881310fd6076c3fa8b9f0fdd1d460408085061e085415b437d801e0d2c1a78671040208543c0837d22f20da4402437d98021faa007c37d001e20141b187bf07f21fac2bbc5110d190fe60988a95069e19f4100868d0b5e13fc1ee84ea822f163c2584113829a0d3a007c0c7018a0ebc1be81db0f3e003c089869307f21fdc08b879d002600942f582210f02081c11483571f2d045e1be81db0f3e003c089869307f21fdc06387ff0c56185408b43f98fea1e7406380bd002600942f485e50f021ffc19384b704420bbc10384a31f59045e1be81db001e1fd43f780c50ac615ec1ab90b4822730bc06380c50f8a15d43f783af108e0d5c3d5400f8f3e0df461780c7018a003c8b186870fee0ebc3fd862d0c320fe2007c37d0fde073428c837d03b61d6c3cf868b0f3a30bc01387eb226e053c040808502a6003c7558e2b1d5a0d5414c8eb1076e3aba007c7f50ea20ec40628087010201dc0428083022e046408987bf069619f4007808d03061f9c1a887f30aee157c435400f9c9a392c6af8e531caa079c12783c1001e1c941b743f99e720d54788437d86fa0fe43cf87550a36458c3da8c2f018e031434387b10c5a0ebc30c839d0ee73ce43b0c35920051d563cf81d5185e031c06280850ec21dcc13c83af073a1d523b0c79f185e031c06280830ec2147c0ae83af0afa21ac41182790ad6218a411c08501063d9c1aa8f768ec30e743b08279010e020c43a854721f6150a3b0c79f185e031c0628085075e1d567ee83591e290fe61be81d50eaa031c06280850f761de41fc8c5511560ebc3148baf11490fe661780c7018a02040418833011a0fe441c887a87f320cc06380c50102009c0098c51109a0fe41d783eb073a3a0a1bec7550ec20cd4411837d18a221ec3dd8081010621043bc855718cd21064198c2f018e03140408083011a20e60ae8e4906ae0ebc72c437d914a1eec13c855518a221ec040808303fa0df41c8815d0ef206741dc813505d61f7c14fc20b053d208e3aa87611046222c426850d18e6021c04184b9097a0d4443d48238eaa1d843dd8c2f1066213444580c7017a02040138013010a00941f984b1093a0f9441190491d2208e414c829b20da09647e04823893a0f9480483591e7d1e9677e83591f311dae10385ae8ec3073442087610f3e30bc3d28c5110461daa3d2c7610ed621043b0879f185e1e94411c0c50106214c2bb8c7a8f4b1e7c6178081004e004c3e287a510721a4c6308823011a0f941f9885898c3152c63048599ca20d6473448418ec202f40438081004e004c041855d108231442a0883d0f4a21643b588390a960fcc2588823011a0f9424e8e9090831d844208852992b0fac2d74c93893e18ca648c59b0cbd21062b08858907b021c041854d0a811d860e687608f3f031c01282410f3e1d9634386928ec330bc06380c5004a1d842bb87650d0e09041d78847073a1eae79a83591ffd1d968b185190d261e7c06287610aee30bc04187ab0eca) (ReplayFast.packedGroup 6 0x21c2158d3900c601a46788d3d0eda1dc408c8c0b08322e2a447c0670cca198403485e307be1db444e888f0232185460c47d582ae09dc2158f010faa2f7a784c6150d5d3a6e66284a7035a05dc014801d05264be417186528fab021c7808cc5183609dc21587d51d360ee2780c54b087a09dc043842b02ea0a1c3ea80599a7200bc254809d00b13bf625583190906015c15f4efb96f63be61b68ae09dd70d8c5bd4ee787ee120a76ac36d167d3b4617a863a9d970fa45ff48cd888e23323b8c11909bd1db61ef8770807f021c01f8e511d961db2767c3df1d9b141c58f4ecb998a306c25b8ec3119d339e1ca83e919cd3b0e18b83b89d6707d416f82929d3706b497c4e51802e005414980cd02ed331606180c1052600a40bb4101820204e25feca1706ce29823b6c76d0a96120c21e83f697bf0f7c5e6ce511429233e0d681de807f1db42a5843d0d3609dc043829502ea0e0c14386a9007e34e401780ef00b10b461f485ac80b3120c02b80ed057d00fe340842b0892004409c8cc508b61f54467806900ce018c02c8681179a00fc08c83630ee900fe60a8c0518122ff46058b8b035600fc168849301a6103a5e6c06700ca2f7c5e6835d17ad1f561ef87d4998b331424148cf86c621223b6c54b087a0224154846101420274467808702ae1db475991211d353ace60d83b89a730a140b980ce8edb1f443b68497107d233e15480891a723acc13b842b1d6a021c0ab827708563b0c7658187119d3b2e32982e30526007c74d4ec3830e238a60dc2e1183606dc00e80ce9d77111c5404eb587be28ca759c277010e10ac0ba8287005e34f61ef88449a730aa4044815704ee10ac69c8d3d02ea3aca467c4470c06233a759c497088e0f7c4664eaf86da242a756c2e30c5134f660d83b91a7a3aae0d681769a7b05cc0ef4d3985521a6c13b842b1a7a00a40ba829305c61aa432986811a7139461bd8a049aa71f041b387da9a73354c3468d389aa7143c69c4d3d98360aa40d683b903bd34e6530860314bd33be3468a188fef1a743fb41bd837a04fa0b0c6a302c132a66798ca8977703745dd4cd38932334a08ec0f70239337601e8cee99b7336c66e47938c261e4a60bc2db182d30860d98c208a63130c298485d891a2172247c061091d32c62a48e5098bb015c6a94c53837234e2627c55919612fb61738bec988f0e5c3584c45837e1cf2159c1b305651d36069874c886301ec34d807f18a6452c627807d188e49ec6228d3d18ba19cc33584309d431a6c34e817d0056467c8d981b7001933ce064806300d21bcc34d8cf30afa1c3253ac04514e93a7682690490832373a74dc1ad019d3a3e97b8441098e0f2c27645f9a5ee110401683d70bf20a4273fc6590a5d39f63538e4982e21f5e29f867d07191ece03d807d088d1cae72487d700f201f4209872b0f65227e17180ce886316dc2f184308f67227c30487b29cd30e443584e498fae392403f807908aa127c7244e538a2e1662728c1711a91392e03f807d0c0539264368e490c16104c3d948918d4e2242724c41310551f5e20987d69c2b0f9c22b4e138b361e7a701c5e90ec9378e2ce879e9bb70b6411f4dcd805200541114da583da08f26cac3370711360e12c92729aeb06fc2bc4d5b87d62ffa6abc7df0ef220cc08c83eb181135562a784e899a710746824cb581d20caa3a3ccb51c361d1c7104cb599a632d2047c033011d056606f8158917322e41f588ba9aa7099c1538d4d83de08826a4c4c70a7d35162d2802e9a830e341d747e183ea1f82047c0d3011e01ba69cc53b0af1331e2a98cc69a6f00d406c806e9a6b07b41204d3380a20292697cd2f107e142441a4d2f8a1e141442a4d2b8662197a004c0bf002200240524cfd80ca33f420c841d1e7d349e2aa84ec9a47105470c4d1b831e029a68cc4bd09b109160f1824488c70084008846307e93456341851c8b2316443544d118352341e27c813c9a0b42fc21190d28deb0084008854b09c60fca373c54b08fd047601d8183023903f637386f48087010c07e4d0180d2018c7058dff082a386a67ec06500c635fc67cc4151b0933ce2ae80c900ca018c010801d0d361b6c959917b09f21d244274cf1803a004428b813899df0a740494ced8c2a16e2672c61519c30e5c3574cdda17e109486c4cdb8832107c8644cd79a3a108c6814cd3883e1074871470983ce1c2244dc2cb113533463608718999f382c20b8dfe9997105c6ec4cc78c121aa2420d1e1045d09161228840998b0084008868307ed330e90d86e4997f0e7c37b4cbd9c1e113c6b5481d87d20f9c40e4cb9883a3d6265ad0d3084e4362659c6852209178632485f68bbb178433685dc9963182c0518482983f068460f4ca9819200748828178994b082c2d74c7b8c0e1102216cc7b0a3210b46528ca9085a01a40338cad883a108c64e9004995301a4032802100220d641fb841d08463cea652cca50192018c01080110af60fdc6fe4ca78a961a52652c42d019201a403184150af63822650c8650bd617944234c9d804200441fb4c7b993a10b4034806318f6387c20e90d6993b10b463d841b18a13266286850310a9211e3c2822910b51e0e43e82290f0d10b6033806500c631ec2168d8906b23702216c78322c61e0c63d80bf0d0e1a642168c990bd612dc4234c998f0a1e242018c50885b)))) (q (q (ReplayFast.packedGroup 6 0x3c2e2b586b082d3021c27384e9079605a277ccf7d02f1394600c91b28c3f13fc30f4d538a32139a594c367142905b66a9835f06c6206201fc03f04ee10ac0b68ef9039e39441ef842b16622ca48798b1e9ca33c2c69e8e509efb00ac8d94e519f0e07340e7842b1efa39427a6c0cd1e993e1e7ac81cd04ee3e245548f8715d53e2605185590dd63e240ab817a9f1b0b847c5c1b707553e260ce814d23721c3438786ab0c2d3e1e1ca8b8c9f0309dc2158eb49efb0db40b78ae09ef300641114ef982da00fc69e8f0b1ef207346628f0b1ef207342158f7d02de073c77c4f7d9ef23c2c0e68e509ef31a742ac8f791efa1bac59f4f7d885605bc0e784bd085614a42b58b4e9ef315643758b6e89ab137c26c834309a93dde2808b5a9ee30d9c5094f0b84ee10ac1ef842b039e3c2a7b3ca371ecb0d9c5054f6386ce2842797c1c1019d28161428a04952715846234a818ad628ea502c69d0ab2021c8d980210796313c25580cf0d5205ac33481b10711111e2a886ea82db34f40b68a0508562a4c22388e3097a14a42b588ec888f09dc2238f2f15012a4e01f816d140a09dc54988f7165204641998345171a08241c883951306101456c444782ba111a7acc2e31e9928160b6803f140939fe73f8604940b09dc2158eb507be281452488c902ba0f527a6c293005a46ca728c36d15b1218607784b682db05b401f842b04ee3d342a8869d0d5219a47ac8e5104ee218459f836d03b63012430cf6310c21a3428288ec90c3154408c8f65097a136c1ea84ff0a0a055c2cc8861071212a43ce4f658d1a14145a34f6396de12f4294856b16b53d661ef8a5f14663d563468f518a0a28fa7a6c3df1e8e2cc459f868d0a122c7a7a3cf4716f61a342828b4e9e8f1ea47a1c16f16dd3cf60ab83889e5f0fa408c8f19897a137278bc4a30b0d3c5619783889e172944519816f14913b9630a86ac9da3053c8b149099e162cf23a7c0f1065505b601f91b307b205b47568681050e0a1434e914b0d521544233845d0e9e242460c86990482054c13982a704e1306634385d8921346cc015801902720f2c7568277085617a41ef8ed118320bac4848b73166223f45bc83e90c2a046477249098e26242260cc42b04ee17a41ef82bf040246cc015801902723ab47688c191df730045984c199d5a09dc2158c191d9e3b9c2c14c1998322db62868a9b8ac6160a484cb3d16da242454d474f9df646cc00c828704461d3c15f4f0b8c2a2cda484c90902322cf2780c35f1dfb0d844ab4efba366008477d8315038a4be277dd1b300420ee41d181d717c13bbe309861916713b9e2b0856316313b8e309861914b13b4652e8a571492294430a85610946439a75dc39724ad3a6e2b58b4c99df495c5a54aa780ae0fda0b6c03f038605b4154828319de46cc015801902720f2c69e8aa699df10ac6778e5184ee0f7a677c42b04ee3ad45248a5102df12f43aa416d850e00fc8d9801902da33bc15582231ca246cc1e580210d3a120c255816e954f0d7c5534e5188ba194c32b85e7017133c6134865699df00fc8d9816d00420afc04e84670d3a05be354879d02dd0dae1b5836d133105b601f91b3005605b2662c36d158530161ef8ac2979b17ac375845d0cad2a9e46b8ae115862b6408c8a9b8ac20fa47714283894e0a0a536cae10ba62b620e1c2850d3a021c18b91b3004200ac1eb83d9079605b40e18a6d0d4a117432986571d860dfc33f85c3017129b634e86a9090619a4255870b0711070e34e8087013a119c06786a9074605be334838882db06b40bc403f810e10f42a5803f01462a6c67881c31d36055c0b7816d179a2a9c69e808719de028c53682d725f20a4c2548e5094db028c13b82bf03de301410b8057088e313c24c8a6c954f021c21e854b014633c474d816f15363aec66282be94db2a9c5368ed112853aee043843d0a96028c6788e9b02da33bc07692f8979b021c21e854b014633c45e68e9b833a14fc2678e9b057e07bc0298c049d3733bc07681c125f12f360e18cf102ae09dc69e8bcc9ca3005c7734d3d84ee339e21583de998b07bc1498c050186339a0e1ccf119de028c0438cc503a2070c69cd2f90771331667782e103863312677c01f01960a4a673c057096e313a662c293019e07bc18a82be9537028c21e8277010e10ac6788cc502de05b454d8d390526301417082d7057e085c1dc83df14662b0c1b5896c998b152c6624a9b810e10f467880a30a961a6c13b842b02ae05bc0b68d390526301417082d7057e015c62784a707721aa41ef868115361a046778ce714092a6e2238a9b0f522aa2677ca110a1a33ba69cc01f03de168415f4cf18a9605c4662d1070a7d306e20185b897bf0fa48ac403f807e2f7a60cc8ed16b22d3c5aa81190c2a128c7774c15a26e178a602c293019600ba5efc54b119b14fc33386bc913b046426d47d586be2baa3b6cefb00b2495c1b68ace80b3495c5ad403f80b200fa080ced5158501663ea80591ca2040434d854b085609dc0ab8e9b010e331460d8ead0eda1aa2447c90d02322d023b6c3df119a1db408c8eba8edb305460286ab183101663ea854b087a1a6c13b808708561aa43b68ead111e0a1c0ba854b00b1223e0088d3d0202223a3b6c69b0a961aa414381750faa10f404384a70b321db405f809d1dfa00ba3b6c4ff04ee) (q (ReplayFast.packedGroup 6 0x11547ef8c951f8a10ac4ea89cf23561a1c2f2860f0fce176222ac9a1143628dc04691ab0c1e186451884550bca45aa1b5c36306d522e657f8cef0202339c46188bf02022bfc6778ce71186325445c87b09187230c4644e498ce21a4a69ec3eb07be115c14d8d5a99df15347244ce782021efc67381190856277446b8faa93bb27141f584dd09762772673c42b15c133162f58692992b082c61e4b0b8d021f1257fc69d16162bfc7c08d3d11c615343758b3f039a331257fcb0b020209dc64a8d3d15fd3256215827716163ad257fc9d115fe2bca585c10104ee10ac5858cef07be236e46488bf917e236c1058c949617040413b8f5519ce34f408c869d1cc21bac2a38fab07d62c2c26f4fab938a3dde1058f6586620d12673c42b19ce2b827aac27708560d8c1ef8ae09cc327ec58a8aff841602341514ae1934e289446bc3eb0edb023422b4537809e029a080c69d0eda33bc46b81010dd614dc1c5838d067a2b847bb8e6107592b8606084410032029c7d5481583162b8451b418b86c63d92080c18b0eda33bc46b8e6102021db4677818b11ae39841b5881515c30d7c563481586da1ea66f18aac86d7378c50d418b8eda062c3d4836b0eda33bc46b8e61010e10ac40a8ab715c2151c3eb817307d6168457f436b885623441b68b1507d62bfc189836a91a33d5452f47a98eda33bc46b8e6108561ea47d68fcb11a13eb6461836d20191ea63b688d7010e1ea42a387d702ae05cc803849701120aec7d685a0a00f10ac2bb90168f531db467788d71cc21ea20c5c76d19de235c730818a9eef030c1838441057600640534e61862e0ae415d8441009e00b405380c301ca11cc32b8e610c592ace30c8a128f53235c3b6842b03161ea45bd8ae106da29423d4c7a9200e2c323d4c7a9200e2aca3d4c36d200e28820c5c76d19de062c3d48a5f162a242c08c83eb1eee137a0c5c8d70eda33bc21587a90316403680388dc8317062c8038ab88317405c08c81850316055c044838b05760e4480650179452401e1f58457200e2ffa808c0e5014d403617583b4a00f0804801c08905793fe65118fdf8c3246aa080c10114653f761b48924980b09d40ac82be91af09dc3b6842b11ae30148af83df1ea32bcc7098b36980b235c7a88d3d12c30d8c59f48d791ae3d4418b82770eda10ac7ee915f07be30142f5896107d62bfa4b0c36112c13f767a8827719de10ac1ef8fdd06c6242a7eec76d11ae0c5c7a8842b04ee0f7c7ef83eb02320cc47ee83449fbf0d8c58a4fdd88ae080404482be9d9f18643578eaf87220ee2602c0b90ca12bfe22b808918fe0afa46bcf5104ee1a7421588d7180a0f7c58f8aff0a162cfc37585471d9e2cc257fc36d167e1bac2a38a9b166123b62f28c1891af3d4413b876d19de1a7421588d70dd6151c7ee83df15fe0fac58588fd0a0223b2585c1191d5e14345a74aff95fe14045854fdd84ee0f7c7ee88ed0f36236a7eec3df0232318c57f8a9b1615235e7a882770eda33bc21583df11ae14444858b1516b604641f58eaf8976137246bc3df1d5e2b3c44e88d69d5f0f7c757811906da318c58a489d897622727e7c4bb09b53d4613b869d08563ad47a886eb0a8e0f7c5288b6d147d3d46215876d04ee3ad47a88cf69187230c7e5c3eb0f613d461ef8a3f144a3d443cd4fc587a211027dfd0a9213610548484e518cfa0e2267bc3df14bd33be2a688d382e214fc33387c48edb152c01f8e49014107c61b28936814300fc0508bc703e2119c15d82bd060e0c4c3b683ad036e46cc8a98f788edb0e1c19e8e51044507c601f80a119ee021c3b684a70f8a33bc33481f1070d231e3468ac68edb1a74375803f01422f1c215876d118e04044698b2516363ede2ce8ef986622f0e261865e91a7234c1cb8fc491a72af47df856107220e2c0ab852c918f28b45058a93145d1db601f8ef9014246cc1e58bc30906022400c802d0d3a1bac5e3842b118e1db44698fcb072206dc1c6832f1f6e3f3c7e8c4bd0b3a197a7e7c36d16c933be0d681b107152f0e00c802d08c22f0c15d831302c1234e34e86eb090602244698fcb072205bc1b38cee9f970e2c0ab8fca91a7234c0ab838b072205bc92b8ac89f9b14144744fcb91a6125c1ea836711f129b630791aa8edb00fc050869d0dd62f1c53683910ed929b65e3842b0716055c1af8a6c918f028477c803f036246cc1e5842b070e0e2c33481571786120c04483d5030e231a77cc03f1df20e3433487c49df3028477c4fc59f7e0db47d38b2c9f7f3e9c55e4fb795aa3c2c56548d39f6e0c4c11182bd0112125c1ea88d29f6f0ae41008c3c9f4f15843584bc78d3a0c5c15c82bb08ce27948d9866900560e341c381b702f12f0e34e8fa68143021c01f854b0fae05cc5e38bc3225202827d6c011003e3eae15d82bd0626088a7d3c46105020aea050c087007e152c3eb817302ea10f40504bc3894e1f14334838703e2032c1d641f18b423e9c5e140a18b422f0c05082b9057607c423083871f4f0ba432940a18b4200bc05082ba978f152c34e80870d520c5c5e386670cd20ae415d853f070e11840508173074211cc32b80cf0c5a007c730c5e704452f0e2d08bc3019d397e72c8e610d56397a7cec55508b6139c26484c723653e6634385e29f2f194c18985f29f1f1a0c3e24f8984020d127c3c56b0a51) (ReplayFast.packedGroup 6 0xcfc0174ae1810602040ce452fa4ea14bc557842f159d29b616b828c94670f2c2204a05885e1e4a08ac5570229279e2b18ac893bb0d8c46349d1a26e177a4e7c0cd037e457222bc5610ba61d540ab86590c0a1ac413b8456938715ac35649a7872e26ca4cfc4c31f0d045628c811492c30d14151808918ad246e2f4874291ef100c67648db8cde45e2464c6150f4100fe01f88da83ab430c86884191c31045609584ee807f00fc08a81d48507181c37541d5807e1524263853f02ae32c4045868308560a0c3e2860911ee232451281d5134d23de2a484c70a7e1a0c3e2860902ae32c42158363162a242c0ea89fa91db18243e2408b807e022c0e192f68f53082c0b7408b807e022c08ac7a90a3204523d4c03f0a921ea2471c20b0412246a045c08b11b70a0c97b48d7875a4572463c35f15c923162b5856116a51f9e1af8adc8faf0e341c482e105191f1e32e816e8f5b09dc30247a98c0e3e3a30fc15708af0e441c54283807e070e34186070aaa1f120b7c345038616b208ac549098e187a045c03f196205bc26385490a7e115c3d4808b118a10ac2a484c70a7e0a0c224815706e2045464a89f0822b46ac1ef82cf030e0614088811509d213b427f83dd0b0e2ffc06b820b17a249a4049408b807e32c40b784c70a9214fc22b87a901162374460820b07ce2ffa045c03f098e1524658853f02de115c3d484c70a9214fc0ab808a8f53055c21589a9119633dc0c2818702220a6c27683dd17fd198e04681868c3f139c36a83fb87960fea0eac08d03a9115e01f84c70a921674346861f0b510a0e2538e5283ab115c0c481c387ba0444276416f8c1200fc2a48f8e8117061408884ed07ba0d0c5ff403f8506181c0b7803f14661a740e1808b0f5a0d844b641c382de00fc4b08a3281430d8c519408b86be2b0a01fc08b014200fc0b7915f038502861418607007e1a0405087c4811700fc045914b085646cc1ec81d514da23b20eac16f146210ac7ef41c388563f7c64a89ce807f00fc0b7808b050607540e1836311c5070e303866303862f1a331c3170c0e1f9a0eac2830c0e00fc0b7808b146e198c0ea9175145d198e30383170fad11ce3048472807f235c04587c702de00fc3d485510b3213fc463403f8116235c3e3866311b64bdc0b7803f11c732544ea48db86da198a01fc607007d235e0b786630116235c1b18ac691af10ac1b68b2d166a43cc59146639ece05be045816f0c0e4bda223c5d90bc6179c11c416f811605bc46b869d088d05be04587bf11ae1a04331842b02de234497b416f91fa05bc47b48d78cc61efc46b8577039e242a46bc7bf011610ac7a348b98d5a22e42c048d38a1a31ca468c69d220902862ac80a083bb12f461b41d583aa0772462cc95118122f61e58aa6807f00fc0508c4f01460f2c55382bc908b186435647e7940a189a3ebc0a1007e189a3e3c4a725ed198e0c087bf01161f1c34e87d70cc646cc016802b0032089409c91b3079604648a5842b088e1f9c1058eb91d6e0d1432e841709b51f9e4f3816f13d9111e22392f68cc70464215857713f62dbc46b84bd1e862c545bd84db0aa2198a3ebc42b14922b840b78a51088e23423e3c08b0302028497b47ad863a2f3230ec0e101490a0e04592f683bb46cc00c828303ba02922fcc6610cca1762102c55119cd04061d6838a8117022c08086070c121a9c2fc82050c3a2bcc47189d1011a082c15182770fae055c0c3461d8c3a0814080808b192a182421589d522be403230ec363040b040430486070bf2022c4d08a1b118a023430387e71435022e08086070c1210ac2fc808b11b6181c3048ae102323ddc08c89dc81171f1c64a8fcb0202182430385f90f8e022c1b1915f138d022e3958609085621140458fdf1179022e1f5860906e210ac08c845701160fac8d583df0c3a18643d68d5b09ba08145e884bf09824762422c6070c123f7c4e147c7820210ac3e38d3d08562114303857722be28a2422cd3d0c0e3fe23e3c1010b3a18243038c81133d1e862b186ac8bf31a9c2fc8e7c8b3f08a47d2436b8b3e186460d410191a60dac2a581010d3a3ad437584a7010e3b543e387a1041630f44228e1515851e8625387a11c2a26d23e3c4a70f8e38545054ed59daa0d9c51b4eb586d6152c34e86eb1d6940367ef89ce9f5b12642c34eb58202234c75a8fad201a407480fcc95167d407664a90178a162c7a806cc950d1a2cfa803c31d07713eb64ea90070d193ad6215810106d6234c2a58fad010e1f1c5198a0b0f8a3ad43338669235609dc29f83870c1e05cc1d0832122c2033a7d6ced51f59401e4ea851313993b5676a8c9506da27527d6ca2f22ea28da7aad28b0cad39861ab84fc91a73d54730836b0a96040434e8fad11a61bac4854fad8a96234c2a58fad192a1a7437588c09f5b1a7437588ca9cc30dac0808e610f7e04642a585771eee1a7437589fa9c2b1f140ee86691c293eae18e86529c2b072419080cf0ca60e8470a4f8184163b2a7aac36b06c63982331c4a70cc539862a5869d0f7e15dc3758a5e9c2b0b8c1c34ce7894e166257fc67d071d230e253864e917f0c7c18580ce917713fc34648b98932183c327436b95fe33bc08088b906d6231445d8c9511c50dae08088b906d62744579808d0fcf10ac70a436b917204041b54455809e02b21b5c42b06d6))) (q (ReplayFast.packedGroup 6 0x7c66a281f09aff0f9428690c083e339f40f84d4586c63e1a385c3a10e1534f62858a3e9a17144480b4ce78a162aea22fc45f0d51325679f8d7f083a3cea639c361130d31b60b8854298371a7402c8bc78aa61aa25b0c0c301820eb258fc9f70416296a56cc20b0412248a524c5f70bb127b63389162939f279c8a447a98c1a1aa22d2c9fd041629820b7c16f0fb514be0e7805889370d7c51541e9897631ca0e9ceb500b205c43eb81d31a1505be1af8818822b184429740a18952033a02cc11503d20cdc02c80a11dd62942050c0a106c605ba050c0a100b207a419b903d15b105be08a805903d20cdc52a867d0142155c4f8832f0aed02862d2859d00b207a419b832f145e40f491d8a4480b307a433e80590aae028427f849a81431a3405080590aae05bc0f4832f0cfa04544fd903d16de158435887a906ae196427e8b5a814305bc0f48337207a29242c1405982de07a419b8059139e143c05049cf8d1a01623e3c31d1d5d05be0b7836302de07a419b811519ce1a322bbc59d0f5105be0e6811502de287c0b780590aae16740f4832f0cfa1ea20b7c1e9066e19f408a816f139e29320f4c1e90aee1f1c5a789ed16c215ac58f4577978e0d8c2bb4bc78aee07a408a87c713da2d947db8b52968f168c6a24b1f89863c2c57dc3911e7a14aa3e3c5770b4b0d8c02c42338b4a08cc2ef457783d215dc3e38c9514a11f1e2bb89ed03d21f1c56cca451476130c2b5832d14a6070c8818a208f8f32542bbcb9303d228bc2bb87c6956f142c51d4ab187da13b23e3c1e9022a1f1c52a4aaf805a08823e3cc9500b107a60f485130d1a07a2229c5090a1e27221a4c619205107a61a4851f00b2155c08a8b9303d215842298157178e14ac10584b90cb21f1a0f4ca5f148616740f490f2943f0d7c4df416f80b21a0c08a8a5f13522864521855f0986440c514816f0e2a29821a4c059022a2e4c4f689e916de2934105859d0aae0d224f6c4c7139d279e1088219005d26ee1b3894e8fab0d9c4a54457875a0ba417285dc80b3045402c89f1204229541058b7b1d9626ea02cc1cd00b1114e734838880b30454229805913f627a42ce845703d2278202cc453022a26ec8108059065e1f547e887e680b304544dd845313ce2dbc618815707120e4402c49e7822a26ec810845313ce055c6188f811499279e08a845313cd235e46b8ab893cf0e241c892571f4e2d2a4f1c607090526f6309852e937704544ea9021203e28da463c8c714a926e61b38363141d26de4df835f13511f563ea8a5e91af0d7c51447e78fce2932297cc3d0c6a0a5c814416f8c0e234208ac11502de27b48b78a5104162e5c5b983611c06262a0b7d03d0b3a0454297916f11ae26dc4ec8a3b15f6082c198842f0cbe34f425c8b1b0aae05ba4dbc59d098615ac8818d2b1441235e2ce8a4513c62d0c1058331136e155c46b865e8a5f045481e85590d3a0a0c8b789b90b3a14bc51d8b510662184c196865f0a4246aa297c4c30ad6197c198852e9373167452289e31686082c4dbc3310cbe0d2446bc4bb1649187e0438c6c8a5f0cb4529445382e2273c33e8eb507120e3417081c111ad0d261988d2b097205ba152c55d0d6104560e68114854715641414115854a45bc08a8a93054507a692b9275069207a2151c453054626dc4dd842f21e50a8e60d8a15159e082c879861f04ee0a8c226912e88a7158455b8aaf0b3a130c358852f0cbe0d261c881571e2904568b782a5207a114c1a489b9188e158c62b8b470416356c5ff8b1907ba04524dcc35f143d114e5078ab115b226e41058d5b08a5187e93a861f24ad258628385808c6f12842c342a592c2055c34e8559050640f44de82a5208e18dc93a8c310a562c8425c90488c6f45bc1af8a4a854b0a941a4c349188d0a962ac82a50ac249d4618852b097241243568613163d0a968b78559188e0bc42b18c57168e082c30982a517fe46ac31b808907ba10ac81a49bd937a2b4493a8ada937b279c4de92750a5630c425c90491575411e2b08563169126f61968ad892c340f482585590d3a0a0c823839107120e2c1978277072e279c4b089bd065a26ea823d03d208d0d262b08348a08f412c1af9046a09745bc62b869d0ab20a0c8258397142a0cb450b504ba2de315c358496184162582824c12b0a3213a2823c6b113cf15844f3503d82e2273c33e87d703960e241c6801f0f39273e0b8864b139e15ea81bc4a30b0140d624c847aa05316743004c49845216ea229c49d07ce114c5ff842b041626d44dc855702e23122812c49f08a525461af8950a0470b9c0fc5021866e2e4a31bc2f10c6d407617786349173158c45c500d86c2259a7fcc3891fbb06c44d5c38d13560e227c7c1ef14d930c625e8c309f0f0d9c7ee4f67867a0e1a7a3c36112e13d0e2898abe9dab3b5452a850d146d3b562898511145d39f61af836112b1273e06289ce9ca739f428685131ca507fe00f81ff0512033a73eced50a2239f276acb1b0a162cd275cd1370bb93ad604180250fad39f62818b529ca7141c5914e1580c6019c1394cf78aae04ac28c88db09d1339e289850714852926524855f147d32c62ef85d9046a18a264ac1350695315e2b18561147107c60f88a18986f10bc4cf4c1b885e115a5e8c3890716021458a4bcd810602141c54bc793d249d44f04b15867a) (q (ReplayFast.packedGroup 6 0x153437548d59a0223ec45988d511fa23fc6c4c6151b113946098834e9a0322cc70189010d1a380c68089009b1318d468286ae9aa71a4c34c8d498ce21eda47ec31d1d9e23f22dcc59b0b7134be1008b969a0b0e447884d018a1623a2676c6150b3616a467684150c6509be173826e99731c5c1374ca78b3a43d42d54c998d36329a628c0571f5104160328bd1020a00ba499cae706be296a444c28500b110360d6840c8eff021404082b70efd21f62e69110903b07b411c47cb810a0b7c0674767862608921b6c5491a91058e303816282df05bc45d836c82df05bc0a7836c82df207443387cb06da05bc28c883506be20240e686930ece046443e83610f0921f641a8783017e008400885eb10ca12dc1fb84a307d23b7a431c4b909b520761b684ff0f061f0444485828f8320743c1436d80ca018c1b6815488c705c4728436d819215ec3c187c106da158c216904910c50db600e80110f8204e43c1816f0f9621f41b6846290fb10b4433836d86da073440447c1819215ec3e0887d0f06141c431c06700ca218a43ec42d10ce0d8c3e547c18f0605bc2b187cb22f20d8c4334463a2c622220b7c4630f8221f4216816e90fb118c3e0889510fa0d7c3e548958f062064216856310111f06231836706c61f0243ec5630f05118e43e836308c521f63c187cb08c61424346481d8ac610b23e8c3571fed118e3c184630fa22224064857b10ce41240338065103a218e8168f5d06ba1ac240ec4630a3a1f4621687d10d1e213c3308069103a21f46308c9d1a02341466984192189207633080690dea152c6338d01103a334c862484f8f06158c2b0884e8fa30194031801d00221f4242ac06900ce019479c8f050b6e3cb2231c66f0f0603242bd88550d4e318443188890ac61584427853d08c6354a444c56310cd218e064857b0f06019c031842d10ce2224431835912663702431c06500c632e46c44855819215ec3c1886310ce158c42a86b09113158c628487d99e61aa2435c5490d51218e3c1842d19e6158c2b0884f0a921baa42ac06700ca20fe1ab83551e191e0e3c188548fa305540e681388f6f053c1a547878a161a323c1c78709fe1e0c34688888f0f1e0c444806500c6055408887871a5e20fa3c3c06500c605543c1888902620d8c3e847838f061e1c42a47838f0601a403380651e0e1edc78747878f0610b4034806709f213d480a8519107e01a4033802100220fdc431478386b222543c1878710fa019c03182730196032405f806506aa21ac25b831d075a3cda435c87d00d2018c01080110e8e21ac67e489590fa01a40328f4e90fb1e0c3c380bf00d201940318021002217ac3db84b71e92360421184271e763d2c435c51907ed1ede3c187870bd221f420188548f070da4444824300d2019c1b087d110aa1edc3388687152a21f43c1883f0806225464c868f20291ede1b4888910aa1edc121806900ce0084008869322f2179441f83f710fa1e0c4354d2f9a5e3f3a87ad029040209dc15c48858c120c5c32847b7a2561edc3b290f48f6f221489585c300d2019c0328063004200441b48889085a45e43db83f710aa20fc1f48c9506b213e4802512b910a032c3154f1185d60ee2442c8851e2243d61b488889e2301a40338f111f321a1c33d916310aa0d843e88519069620fc088901b89760fa426e4f11885a01a4033806510fa18548958f1121ea406a895c42d00d20194031824f1b1a383487ac4f910a9412669788490a0222225ddc2c9177533762f390f48237028c08d4c6d8a9a31b24aac55720911c1e06a8cdc88fb15244aa447b88fa1a9c23d40038e0e1b2c0378003045d44a60249138862b0c5418280cea24b08548a451238262446288ec05507e5446e09f833b0695446628b8d54a2270bc41da510b842a1cca606c2dd18193d567aa864ea20f14442898b30a203033431450ff8102021c24050fb99b6388287ac30b0c42195282cc66f0ce2043a06fc0df01513d8e82c8ac693bb27747b150e78362173a868c55702562b8285ac62105253b9e4628ee716c9428e05f84b0a12f0af415f8307052541f624e907b8ac616027eecfdd1b2941662818ad299cf1444673477b8a2624ba364c6ed0ef61b2281cc083010a0e327d4c08720b139de0df83889cc7398c81c8e8105363eba731ce63052e0a7473b4e639cc60a647d44cc38dda003466186dc864702f40638322a0e71cb42ee50718af61502837c0c1096141ae16d83228ef746dc3bd82990dc941860f7829086eb00a41ba5059879600ba53ec5130a2229f282bc317057d4156170829299874694661427f8bf609fa829d2b30019414633e834aa09b0ba43164c1f89f2307a7c3c0e31f0d412e6ee906d083241ca5c4c69b171140f64b8850d131d3cfe1cb8f3ea06b3edc5c9501f953e158c5465017a0ca3eec14b90409fa3030c06083aa824b04940174fb786720cec0174f878ff6194a533c05114cd3e064f8850d13a924e61cb839d12713d0e82e90b106e63e4279fc39d14e13b9e2b18b4a96373b9c58d4ab39566285279ecaa90c322a92797c50d0a0e28aa78ac19d03820ea263bc0a318ed3bae094834e9d973b541af8b25964a2b1c2868ae4964b14447a14b1b963615ac5924eb5873a298a757c1b30af5072e0e58f2e9cfb25c4281897c8237156408d4d7f8a9a14f26a2c49d1afd) (ReplayFast.packedGroup 6 0xa412040d1805219e4172823920b238d40ab867905ca03440848e2b034201ec91a8e3b00ba0b3c9238e47021e48cc24a825d1aba1cfc71786c521e9416601492690fe119e691c8e36821f41646d885d90cf2043a914c109245148d60848e2b248a48d40158522a473042492a487385b6494a084c109020e00ac5df8d5d10e648e471d487397962f244398e448baf147c2be45d1a36611042a5853e81a30074011813d01a2033a169c5d10bae19fa167c2c105a6391c01482cf248e0902169c2c91c6a0b3c160802924d208e2167c2c1003a008c014813d1c620b4c16282cb1c8e38d4719828d0b4218a213fc2cf04fd49869228e2aa457036c936413d827a48ac715413d827a38c40dd9252a45704f49224d078c8a12da5eec1fb052504f609e8e37035e49522e1c0d924d904f691586e9033e06ec0db8d071c562f7471d85c3027a391c9308beca4db2efc6ae4d07833e06ec0db81bf1c562f746838e42a4571b149368d5d246648aa936d22b1c8a098412e8e351c5e49ae06c90f4a4d3098472252678b9a08ea915c1b11c6e06cc721922b019a491c11f45c3836238dc0d985c2a4cb0a9c1935261a48e00b42918e3b09f213dc7218c211c81497e20e8e3aa4b739141308e348e3b1bf438e525586ae38aa915c6ab1c8d2efe7228bbf01ce48ac71882632486006413e525386aa38da5dfcbbf1c7549461748353004e033a915c35924550926718835d1c6d08be0f282cb049208ba927d2210481493620e8e3ea46f13e491b52478b8e3912922c3591c61490e2e68522a47f018c07480cea47b107420f8e3f0b16390291dc4231c7148e60a4841f1c812f561e78bd4a46f04fc71552358b9a3912919c2631c892efe0a38e2b06b238c413181531c82039c90c84171c710e6620e841b1aba054c72042ff8bf60b0c03e8bbf052e223438c927f07320bfa384c07d0e1128ce22d8a32a45f181c328522b828e38aa914c3591c55170e3558e428b7f170c2df4dfba45237ec20e90c0a453105420c8e16a3df182418991ee94d70e5c5354bd398ea31ac2288bd29e43036406d8f20a44f2b1c46c811914313ba62ac847897f32fe476f444fa44e3ba42278e3ea44f11442258e3c8c9f17cc32752238b2e3452910c02d0a4547468e88d3aa43f4ad43d38822a43b013409c446580a21a0c232521b80aa04e290cc04b04f9485e18983172395485609c8b8aa31f01448c74fa59f4a09546e1483f907e1eaa909c38d036e0e1a908c5951309483e1ce86b0a41b15e488280cea413042c0bb5207883a10546ff52038a3615d2900c017005a0fda410c821093a0f9c86251fd863a09d28fcc1350aae2b824a0c12915c11d9e4a08767188147de2a58c55220930ee040808518752506040808512811d9e00980250ece088a882c0c5010e020c8384dc58c1644123a8c6d10ea2003a6d8c6710cf61762620c081010a3102080c0c7018a0214041810095231a640a8872f95221a4a377c1510695123e6d885fb1b8903e60d080f909f2123c39786ef02791b4604280830da147d610a8eea9e7718243754351805613341a88f3b0a792f46017817517a147ce15e91f181c6029a8f7c215057147b633286610d0217dc2f682610bc547765e091dd1a851d3693b874ca33f1a048f68685233e290a8f6d1a10d1947a633486a3010a020481c82bb001d47962f185eca3c7316400751df894629028dfc41d084646fc69451dd883a34a28cfd19f23b70d7c5694d158d0234528cfc1cd233d47661b38a0ca3ab106468651d38c8617da8e8c41d1a413d1e34086830d0a47447a38a36a3a30d8c341868506d224a28e7c0db01b233528e6c51312d1472e340868503e1268e49782071345471e3428049044607bc10f86a314ea03ec15d51c38c9a17da8e0c46101ca12ca8dfcd1300ae463a8decc6f083a31d28dcc6810d0646de0ed8e52a36b10942138d0899c70b4c1628ce2a35f078c162822ea35b107c68151a9813a0afa8d3c46f05ed467e3408685233d46868cd81db0d021a0c34291a11ec60d7c52151a18a221a0c342818aa33f290c340868316460464478519d9202046459a519b8d021a0c72951938d0a1a043418ed504163e028c7c68312213036606864ea31b0c4415f518b85d6329a018c6830061462629c85e2a30f08e40fb91488a730b940fc43d787ae14e48d94871802e21c28c0c339229145f612a85ae9cef06e473b4cc38d3e0ae46614cd181b20b0c0f28037052e094c17c8cd1041944ae87a8253225521ae341869b10d545de2a3855302f145c635382ba81bf011406f5053a0a60f2c006516b80aa139a1bbc39d066a0dda300c6130c0145962ab84ec94d70e74535516185ca08e28adc2e305253fce13b815706e60e2c5424fb39f66091c1288ff29f673ecc1258fa4a2a317ac34c514781de16628a2c5150d2d450649b820b124543d601b90f4a27f0ba43144a878d062a1a89dc02707e944c628f8178a25b0a6416182f8a2574ac417c50f584a601ba140c6a908da0a04824c0f109653fde06084b29e2300547884f3b837205da79cc07d00f6395a0f5ce351c5e07ac7194f1180560fd2786c5b103c608ba3e8c3590fa128461b28361142107d60fa82df04713c1630482b89d9f0b9c11f4d398e1634e42444a0986ce0d8c5044d0185ce34d247fcfb7005e04841a548fd8d36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ec20f841b082e37e216fc2df1bea10942108e049beb42e42138df485bf0b7c85d4e378a9e14542cc4d1185ca08fa603c6090061295e468805894a3100c2cd82290b79234630588d0947f158c9074a15942a294452b8563147d295e51f8a57142a160c5284a5f83de456a52ec609062e301c82b4a57942a141c5284a258c0e21aa50aca151a22323452f4a159a22297c512855d142a29743438ee514ad38d628a84e89c67153c28a8b298fde03fc2744a25944a285452e86330c2a295c5948a5f0a362ff2594c1db1651289650a8a5d144a12642cc84ff0a361a3452f4e318c161f12512c551093e289269ec59b1891285650a8a5f1a2334f43464a158a36285451286990bca384c52b4a15942a344452f4a15942a146c1024d11942a22ec1024bfd8d0e458a50ac55d03b6311c50a42df85be433a374d1470966166235fcd5d0e2e0e1a249c119030910261f883f700a244d2116cbfd06be0d8c57641a983522e0c30c8b848353184c30a8b8080b701e402d920a8017034c019806f0d8a1ba435f807900b606a42498d1109f24654005822d081138be30a8632981b303432b4e2d8aaa139a715c597130936b61368d5d85ca090263bc1b7075927b64f6914898bb08047754c238a1a141c4e444d58a1a0fa426a4c1f87d2137a603c21f04461824942463f8c7e1aa25fac3130ca12f9e2af85808923171c767417782ee05f40dc853c81e712440794bd99bf211346fb4bd5800e44da4adc3e912b502ae07080aa8477097c11d4bcb81ce1e725e4c0bd018a077a5dfd0e32192108c7104baf8a9e04c4274867d0992132c4f3834c817302e4826838696c718244354b45809a40424eec0e1118f0134053487d93ba231a439d1df147521767d2824f048e36b23e5c02d05211e3e2388a968f1700a400a82208e13128431946e18aaa0a0a308c60721f9170e2ce89828a5b182418b865689a30fbc69343c780a601240aa43c38c160afa1dfc9fd13e212844e3415b810e019c0ad43b388c24bda1cdc087180d0e665a2856316bd0bfe8238b6285bf37ec2118e06859f10bc296428185961c22124c6110c6508be1ee8c7e83d719c45c9416781ca029209ec60b18ed0256174809482130b74322832881e70efc5f340af88c202aa00ec01d17ea2efc6ae84231c720e644d78e3a803b007409e813f24c22efc6ae80af1c7e497c0578e3f177e3574722887d247502be72280af0d6a38ea057c167015e28cc71e40af815e0b9471b82df1c660b9c72380f30b860bac2fd8109048609741d981ea821302bc16f8e3305ce391c084849505ca38dc07985c3177e357402d8da51c5e0bfc31784d082cf2efc3708d5c821302bc17382df05ca38dc16080c700ce03cc5df8d5d0b9608d411b81091c7a28cc37041099c8e1254719807d05d62efc6ae85fb0212106471c81671c5e0adc14b891e82cf170c5df8d5d00b600745e58bc900ae2f541118221066e0a544a183b307364662084cbbf04ae3572057c06701e62efc6ae813d23f638f40848e3b04ae02ba084c067027a033c01392431c8902be0b38e3f00ce03cc09e822f1c861f2c0678e330212391c2fd80af177e357491e84b6815f391471985c30c5e02bc717825d0f1d08be0b38e3f01e62efc6ae841f1c8a04247208e4705020b241e0848d00fe170c5df8d5d00b6007409e9231245a08bc91b8408845f0b242e18bbf1aba016c1e186c50b62308c87a8e2e82cf39140b382ce82ff0b0c12441678b9a493a079ce351c8a0f1c0798e3105b217340bf40f3977e35741278e35078e01a409e80f31c7a021c43980ce81e708bc71780f31c6638d40b3885d078e01a4722813d06aa38dc16d80cf0f16171472385fb0f1d03ce0798e3f1c6a39145df8d5d18ba48ea117c0f31c7e38d41e3806902ce2efc6ae813d045d21760798e3f1c6a0f1c03481671c8a2efc6ae813d04ce09847178e31045f217436291c5045e4be4719485d977e357491592b481e738d47228bbf1aba2f2c5e4864d01a212dc2cb8e41084a03ca1e3ce451c760f1c32684d08e7f12cc06891268dc3106471c467988b612ca268cbbf1aba107c25b85971c8110fe16b9264878f0b3c71f42fd85ae2eba0b3cbbf1aba059c71887311c7616dc723810924990a060d481491c55059e2d88e4504c20a040b38e3e850316c414082cf873238ea140c2d902fd092614b82fc834309f40cdc019226d05fe72282612442499a084ce45021219040bf8e3106b238ac00e813d027d05fe061819a821304240bf419b8b8e18aa0bfce41177e3574212841f1c721be471d41098c82149a079c2811c7103462598551096d028607884d0803b04f4011801d0056042471592351c76034471680f3092a124c24684871c8e390c71e8e3f0a7610fc62980a105ce0ba412440f3821238ac922819b05be38cc03e82cf05b238d42e181091c5601741728e37034e1b840bf82e71c8e068472180d11c5a48d471d80f309ee39042c68c53226638f428f885c81e7066c16c8e350b86042471582e51c6e069c16f8e3300fa03ca0cdc19b1aba00a49198238833748d471d841d0342390c00e8023033638fa0d0c029245238c433c82e5047206842e1925a834303447168679078e38cc03e81091c5606a491a8e3b09f203ce16780f317b1043e2498c1e81a30424715924501a20b9433c40d181a2) (ReplayFast.packedGroup 6 0x3f634184d3152a0d3c62b837d043244e433e86770ce20cec10084ff0a2e14640d289e7067a44dc05f80c9039a1e0c05280bb0d1a219c2c385830b5e105421185650abe364c6b980fd1acd06961fc8a950cfa2ac489c81cd18ae145c28c828b11e2278458181a516a50a2e7058c570a320d3c54a867d1562145c1008aa3147e2c320d2c3e7209d05f61f3875a82bb0a2c54a867d02620d3c0ae81a309d905760ae828b18ae13fc0988a950cfa4464338917906762a041a791690d06155c2a4817d044244a400c804f226e408c6d285750d1a3b9c7c98ea91c4a40cc77a8183049e22da0aec28b152a19f4098834f0346057427641a380ae02c20aed1690262057454a827b0cfa446433891790d4e15540eb81c5075e0ba425886530bed057662b8131152a19f488c8e0b06762a041a7916907721fc407d81a518a213b48b2854902fa05241ce85490aea15243d58373034615ac2b0815d11d106965408a950ce245e41dc87f10cf606942fb85f30c86178a0d2cc5702622a5433e91191c160cec540834f22d244dc0d281cd0a920ee40be85750fe203ec0a48439073a0dcc3d5852503450dce7b583591ded0a2e1be8a95067619f45408131069e45a410d802f15620a2c0d2855706e60d3c13d81d70a6e410c8b8437386fa0ee40e2831485172a5433e813106760df41a7913918ae13fc705867122f219ec33b91690d0647ec8118da5216a22148d3828b01f607348ff8eab076e374c1b98d99049e3dd21b9c3730d1a3f8e0d490b69ba73f8c1278dd2a3ff04c41a78683152a19f433b86710cf645e462b837d227247ec85a888506762a0410d802f1562408c27f868d23fd469e54a837d02620d3c19d8a81043645a40eb81cd077219f40178ab10a6e080482191711856469a8ffc1a9240d42d68ff9169216a3b0c31452079336324c4b151ff860a0ba41dc50238cf619c433b867d0bbe408c6d851fb8bee17cc76181d7012a46221beca950ce245e433d86770cfa45a43418027018e1d44007913703f20df462c85f70bbd315e0988a950cfa315c27551df84ba479285ac1c5075d410e1708e409c172a5433e8131208613ac27f8d270ce245e41a7820122d21a345518a7a99a742d466992071c1542d670d90c50832434a853d0b50be5413e24e875aa08704c462bc22f069d2a0619c8a9493b3039c0a9921909dd141685b90a70bf6410a229c45313b214144e649a3a45e12c2471c8e31345291662b8a811489096e02481ed04b644ca72dd0c921b2105487140938126129236bc2c30592413a1d5c07900fe396a079d2fb01e5031606286d107550bd61b3899a85db0bb417a89fc81271b5c04951a7a1ee13b283bc4f709ea41da087c07b021d427684e84f909ea426a84ed09d09ee42ba78fcf1f15a60da44a64f1f86ce0d944be4f139e263ca42fd8f1e915b1a6c33f84cf899e133401740f781ee0d941b488d881ef22dc1b388ac807700ec07b51a38d3e49ec15d51998a0a143c4ba50cd890e122c24290cca32b266c49182f112b1457607683b7065106ce0d98598a28f11d417b502587ce4092256c4ad0ca544ee87c8b7d16ba14045a05139842a0d3a44fc085113d0e060db8381241144d601f85b4a26709f406182389e6f0d6479b512d8d760e9a894c0490161449e1ac902ea1fb0e9c58a89aa973700ec06a829901ef03dc0c18b9aa1eb03c425b4c2398462732739c07d00f239ca85cc551094e195c23f80e320ad425e27984f51e594166338867b0bb5415e23f8d3308f1404638391ff24813fee07385689f73004c89d4f7f8c2618ca79cc02b003204e277ec15d06f1085e02b8910841f083c10b802e9887034c6214ed7893a3b4e28685869c8f3bf450b4e4596ee21145bd4e43894e195a504c2611d660ada46bca0911ad390633886690cee19f45ee4107820e111271fc67b0ce219dc33e81fb1d66456c2ed4e3d82ee150a085c10b02f938ee251875a82c71a0c0b14e39824604bc0174e35979a4572702c0ef01292fd62f58bf486a310f41a84dfb81aa44b2661c69d198537e62a78e349a0f03c46834bcb80c62f2a64cc60b193108ee16c823a821303c40844ab18aaa2ac2364d1430d9137ae18b8f0484f70b6c13d4d578c12415a2dac5490b6927760cb89dc982b01e479c41b5836a468a582c66b0ce6188c2ef869b229644fc0064af981ca469a19ec063225107fe19e81fe93731a146ab47e78c12425a270c68718290dd66fc8f30834b0f241e984ec8347185c2aa855709c6068c6f381a51bd210546f68df120de03bc25781df0c9a0ee20d2d14d1bd638ac6f6844b06e9068e271855503463b4c2118e2b1dad068e2aa855709c626e426987e70346138c2aa81a508461074741908b229a4234226837595f2158c58241a589a615542ab84e309c21a0c70281a51bf6423c7bf8fb520de03bc2578179119e3b0c80383749bf710646fd81ad02f200ac0858e2b1e62426429182d31bf30d647fd41a38aba1aec1a5833b1d56068c6fc84231bf603f4702ce2b1d0d37ee7158f829bf33dfc07e8e828fcf08041a787e69373038429b834f13721f9c769842309623b5a4dccfb5084612c47dc47e78686315c52241a5834a03f20b2c21f044607bc8b8411d93721f9a07ec16501fa047268dc0e11a35069e029913880bb01740d392629beb14ec8d942df85be)) (q (ReplayFast.packedGroup 6 0x3fec0aa452d910a14b441a8ec291ff12ac06744638d3a118a461c5470d5122fe0168019044122de060857a908f228401746cd8d46195a0b4c8a102d104de30390b8824f04dc09343ef8aaa0fbc27484e707da211a1f7c55509921b3442383ef09dd22b62bd81b90a8502662a586e70a7a026426748538572214c15d48a78c0e230a450d16b09d120c64188204913f1a9c3284897837e033a093c127005d225637a9148874b182c1d247098c261c22449c39d1f4d21d618e86b30caa181c4c248018a2e2002437c6071c85219e3048313057121963038cb290bf0e74358855d06f2055c1b6485b86ce2c921d2c613074921661b38ce690ab15443f54853809e088a0fdc1fb0521057602b86cc81fb04c407e815c909f1a9c15f431186060c44067445181864482225c2dd064d00460088cbd089611446b440098012227a424c0091159133e00484ce82bb00240ae41a78012069a107c009041d211e0048e389087002487e483580123812418c0091819208600488be900300245d7439b80120e6a3edc009168d1f4e00492508fa3002462840a18012028204ac00901291f060048bd08f5f0024906431580120c52206c00908191e9600490348f3b002469c4795801223fa0e5c00903951e260048fa88e170024385478580123eda3c1c00913cd1dd60048b1482d300240b4477380121e723b0c00917c11cfe0048c168b4300242d043bd80120ef230dc0090c350c8600483208deb002443740cf8012033a017c009005d1b3600490f68c97095c6db45658c161baa0b7c59d02dd118e3428610885b053c89c43f98c16028c15e43a5a31618d20b7c3350cbd04962318c6c8193048405fc009139d01a60048cef0c960a1c267406787da38b2032c00902660492031c0ed05ae0caa008cbd91ac900261d2800902de0044010c9ed003f053c1a74011874a05bc00483a5085a15743c1868107f214642b2802100ca02fc00886930cde213c63380690a961bd44104011906a0024064806700c6004400f8c9d0bd608843c283e9062e216205fc62f001203246508847063a3852032c783017e219425b84a310a60d6464e80648bc31064804402180120fe42b28519106a0e943c1868119e602fc03380210022007c701876504420fdc2f2873f00ca0fa44328359094640222b2c3a50f8200221fcc009074a10b43c1856300122ff4697885a834b0fa43d240098192076c00481a519e6318402f90a2834b1e0c00484990aca45d43c1406999e6008429e8c7b0d2900261d2800880cb01a4032806319fa32541fc8f4880130024366806300ca22ec0aa40098d9a178400480c9034a1e52366c5e1026205ba2f0c06900c617840a7806300ca0e9428e81548bc3327416f400980d2018c1b483a50f06178400487610d9a12744188555193a147416f476186d217841d287830932428c2aa85659da62122004c2430ec200243268564801317841d2878306d201a40338773093a20c42aa8009049e32b2004c3a50f060da42f08773093a20c42aa88490a1a15643ba86a70a961a9465480c90ec20c5c004806700c61e246df8d8f1ac2060c0a78d708f130e943c183690bc21dcc24e88310aaa21242868063048e1e2428e8da88f1303243b083170486004400f82208ee703243b083170486019c0318011003e1dcc6de82470442369a3b9c24300ce004400f8255049e08847cf4761874a1e0c1b48243017e019c25b88a709461d8412785f720551d861b488a7074a1e0c2518243017e12dc03185f71c351b36366806700c63fb41278ddc8bc3090c03380630bc2300c3b087730bed17861218cf300ce018c008801f0f5e1a542f0878910b91ebe1b483610fb5131609a84c50cfa13a23b9ccf30022007c3b987ab04411e467b48fe71cca3fb47f580431fe11e3612a824f1f451e2615882208ee7004400f82228ec32254127885e8d9b019c0318257116d1596064806700c6004400f8c0311422172293c27920510fe62118d80874b076c06443758ab61aa219ec5490d990bc684e8f3482db028c1e140cb826a41448b240c9867a0d9c19e82f10aca13fc0b680cb01920d943ca8761074a20041c98773150210741fc83750806219a1bac06700ca225c2f3852706e91d8635d91690222307c424456582da0194031815502620cf41b3811105e2219c80d884882db05b4178c33d019603242b283ad05e217942f583970ee60d9443a878885e3032c06483ad067a0e5c3b9856505e20d9454085e9083a1e443b0860f0c651dce034806700ca2a523b0c06700ca1e34309877285e3032c06483ad067a0e5c2b2806900ce18ac178889310aa1f44201886485e317c419e839715020d7c033806500c61d843e9884304da08543d782f11e360d647f248438be2032c05f80690042004413383292272394408883f710860fa4845841f09bd1d8603386150ec22152551cf2920f213dc8424a958fa23cb2540c06700ca018c6da83591af9159606580c9075a15941fc48b7849636f244ac06310be091c40cc24b1b3d20462fb880997fa17c2293c0bf0a4d1eae30486948acb019c03284d386ae0d5478744398a9e16621fcc06700ca0df679b9000867b0cf43c38808867b032c064806900ce019440c8809067a1a1c1d6881108060dce3e88f2d06aa3c1a19ec819191a2252145d09d1e65069607e81db02dd) (q (ReplayFast.packedGroup 6 0xe00183591e41102e7f68d371d89010e6c9848f1c16010c125840b1bca17ec6e340439a5e128c1f4896880231a1c8b1814f069619dc6b783b903ae19f433d81db096e0ec41a091710aca010c2e280951b9e021c6b280110e4a20a4251882e80871a141a091890e5a150c3a2804319b6095c127879117ed010e6c9848f1c16256c6b0824b08162fdc6c880431bc135be1f887eb08ea45c26b5d1830162003c00c809509c1359e29985f0821f35bc6c68d9b1c3a383471380d7021d17862f08423083a40122f0c5e12025007601a8033003935966b28d6b082a359a6e7ccdb04ae093c8258dcb88463f9a6ddcdd11c4617ec7084d799bae10546ec4d639af2363c6dc810f1b8135866b0824b1ac5123e2478dba9b9309cc6ae83b89b5b076c430453383b614ca6c9cdc91c0217ec6fb4d77884610647a44d739b5a0ee266dccdb0d961bf41b747f580aa015c1a747259bba365c6e78b9b1aed14ce6be824307620d041b787230dfa1c9438d86cb1aa6380c702853310c21e1620882de845736641158c4300de187e01c8e928a6710b46c9861f0c1a35cc64e81d7085a0294701824307621a141a083b9038a053c0a486c90d5245b41a58cdb0ab6003c8d281b70cfa19ec19c87851aba385460a8bd10e5a14cc70780cf01ae0b043fa4d9383ae12da30fcc9d03ae10b4052824308f6021c39680bf087a15d430f8d7384ce007a30fc08707620d041dc81c5029e05243b9870b0176187c66d8c1505820b947078e1501ae1fd63fa8dd91b26372c5cd8d728feb10542438c950fea37f270acd5f06b23582707ce9d209637ec6b54e0b9c3a383c2fd8dce9a9335243494e0584d2374e0a989ec9b3f36646218ea5083a3a5a6ccce171bbe2eec7114d7d87ba1ec266dc22b199f310c4eb801c8e03336c66744078e021bc420a86f287db0fb42034d71a1d6420c31890e285ff411c17f4d698cf60f6a6aac6131dde18642818b569a7309e44ea4d35893a2c5a17fcb510ad60bfa697c7bf12dd33f607784b499e73c2459b4cef92da08a459b4ce78a062d6a5a7c0fd03b62cc6598850d0a062d3a598cecd166132f62cd83e90b512de65bc925716b1315e2518efa97a310441ed46cf87d21b3c2d443e587ca45623f3cbd1014e1f9a3f7c4eb02aa06bc3f744dd873a3c2215ec5a90cb21372099c08501020af205dc0bb02652bbe1d3800c8f0f0d9c3c347838f06315a268d1f902622a1c2688b928a132bc42848aee995b29d405a82be852f0b0c14b88e09943153c4ec8ca098af1a1430491392216085418991250c2204b415f8bd1014d1e1e3c38ce70d191e1e3c38cb918ad1e1e1b187871419328628b8d5502aa132c0e3813e98af43c4346440789a20d2a117c22f080d0fe63c2914880c705b403183f8989f12745134c33a30607d4244413d989e1e2409e4bf5880e04d40d180ca97a3182406183191c820ae21a4c27906912ebe59e8ce5166d092625182489267148c1e984e6907b1a0449944d18cfa1342064c337019101a641e8068968f19a471f44c58aae1312579c2db22b92ba63048bf486a3152c1a843ab80f60eaa558c37f20852a1e2648ab093730e447f9479d8da21e720ffc02503fd24ce61989b88f832f343e048e181b244aa46fcc57126504165e6810488a7114c7c0450f91c2143c28488de94fb18245434859a272442c10a830f0ada3acc0a6826c851f08d4181826c82df05bc14785e717a10a3e0b7910b042a394442c81db19420a3a42cc16f042a394442c4a738c1602748c64a6f87ce2bca504c3f902da0c0c14949ef8bce28242e6826307b6470416f4801a2b617723c1c677224905be0b787830ea2401c5a385e7175d1e0e3c1916910b11e0e0b78783100227ba418c4a70c0e315441849ef8d1a144465648018262200428b854f0026009c62a83f509dd1e0e3c1868c8a4f0fa41f38a7282df05bc0ed816f01fa149c147422f845e032a0b7c52702de32e442cc8590d1905be0b7828fa1f21a320b7c68b22d204c434684ff0daa0d9c1478ae914de2b44261816e901b27bc5bc8c871539031606380c48a4f2034293868d03b632f2293c80d01fa1a340ed8526901b1a34285880d0f05043608689aa8a4f14442898a7d220e184c29389cc99431a3453e8ca1220d32f634591691ca532e609890512231203642c8367101a20023c1c36721e1049e0938783069d134619c812709a21e12656c36714c502fe3c280be9953184c3d04ca1873a26ca05fc795005202fa541cb3d13a6321c54140c981921aea64ec2191839319e19b8c6698f705cc63b85410cfa39da63bc1730a85273e30489cf1bd5319e2d082a72425318601f8540912b0cdc44a86ba87330e642b08e9a98af0d8c7b84381863a09d41398d3505ca0ee20dbc381036e04ce500834a80cb04cc10c821100c904ce8a4834f02661e12032c78500ca0d2a531ca631369314619b873318a231dc4094a6394c6321c5614c51866e1ccc2218386982f19f429e4c0da3de08541898cb897c300ac3ca4bd9939e0ae24c1c60b00bd115e2448813036e115a4a1c98b1286224c4c14baf975e401a5e8c685042a442c8f78e3f22912ebe1d381db038a0ebc3108874968f075c3854321877207141904b25818612d258ad19923992a3e364800c91c33f344704a81836e2a3a4f3d06f22e5273e29b82ba910b) (ReplayFast.packedGroup 6 0x2e001810f22c60c9c338834b00a61bf411083c71a9a00b4005440d881a092c1278dde881b36fc12b8fee8017458c338834b0bca148c39283b91232071433781db0d1618bc1d8834105be19040b7800b10260e84206400b828202cc8b383af0ba2002c1608dbb04960364233416f82de36fa392c64d05bd1c7638e835906aa3cca38ecba31ff91bf638286851d86075c2e0400b9bbe3c8c83a90811d02093c00546cb9b7e405420e90268b83182462c83170ee6025415d8bd90f1e11ca087c0030bca076c345862f07620d04008878b064e053c8b6834b0162418433e81a30032013c291810f077207140a48eab22ce0ebc2e882c105d217022f0cec71fe23dcc7368b9b1fc1093606c824d00df0c04958806e8b8309ec2e0824b06de1c8c38d830101b2035470a45c186b23c4a13dc48f04f6036412b846786021c741b7427b9fce10647f4410f8006053c05fd16d0177478c13d83208023000c18b8c590426086c3048ec303ae053c3ca834b0cfa19dc33d8ab11e76273c6b782bb08ce2f42001c0030226004400180bb021e02fc20545bf9ff6044a087c003021e08ae1348112821f000c0898ffb000502ee3c88e051521000e0ed801100062cc43468b5b167e2db45bd40038006354a021c5e10085000e0ed8003069e00440a789ed166208ac5ad81e9167d000e1158011081602ec001824307620d04008822b06de1bf436587230e36099c0ed8b31042a08641008dad17fa075c1dc8623014a0e446cc8c4316f2315c75240bb8006090c1d8834104560dbc391871b04ce076c10a825d043214746d68e0303ae0ee405281c5029e05248a7916d19b606dc70a872501ae188c1d7916708220b046b1810f17760d646bd40b7a2360552001c003068202dc05d9149069e0ce42fb83cc8897342c6738b3e8177000c05b85f7017502de4048698803f242c5548efd16dd000e00f80030fea02dc1e3caaf07ed05ee26f8b3e816f02dc00183f102f6147416a885482f7352405bc0030fea004434289110be217dc1f883f70b4600b411085bf193202dc33b83271f32456c1e38d6e816f0fdc1e5851b0d0e02dc0bd92030e82347c386400391760044001840b96b62f7c59f40039a9208ac00185f70b7e17dc2f883270a361e2c34281d7029e3aac1a5867d0cee19ec6b588610772112c20540038bee000c2dfc14f22d9000e00186770f6d10fe24192f6800717dc2f883270022146c2d8829506820ec410084ff087e1cb42e085c50b7e0d2c33e833b10c221241dc8445156206dc8b381c5000215141d782c1000626e462b8b5903d22cf24dcce191b2e25162928d1e90930d2c19d867d0a361a14755840a8b7f1a141a38532887f1a1c0a7834b0cf6178c89f83b9078f0c1431443279b06460c1dc42b18bf643aa0b7d00b08324052008c01102de0c9c08980bf8d16012412d81db1ca614748178ffb0ea202fc01583c7205e11141ac8f5e84e309a47fd416f80220ac48a48339064e10fc0b7827504e20c24120443f8682004434582b1069e452419c8327079b0ec40ed814f0282394c7af8e211fae0f348418cd106b241740fa902e879b0edc3f890b106ba40ba1e3c35521610c9e115801085f31a14368833710910ac6008868b045607140ed8e530a3a02ec0b7821904221d4405f802b027e3d7c1ac8357205e357485840bb83b614747298e21038a0ac405d878b027e0f1c16ccf5f06b6449a05dd08301b2095c0ed81c507620a5410980bb205e0b1417c871b23ae275c779835902823d7a05dd18303ea30cc11c80bb05ce3d0c4308d7112890ac60ed851d1ca6075c1db90b105620c9c16c89b88563147416a868504360ac41e686a907ee0fc423583c90e8d08ae34585ed02de17da008c43f069e053421f8011069e08ac0e281d703b6053c72985bf04ea09c43a892828b7f3f5c71082550b7d26e61aa902e887f076c1d88341087e090c1b786fd0d961c8c38d8011042a08641158e530a3a075c05289b9029a03ec35d906113dd26e628e8e53048626e24f7cea720ba37ec84149b99c42310c753443f845600440e281d71ff6076c729851d1c4210fc84182570b7d10fe1db843f091242c482e80bb1f221efc4dc482f854e3e3a2dfc7bf12e10f36729851d2192388421190f521c508ae417822b0ea2327405f834f229219ec33e8733002217b41e681db1ca614740a6826d1d6616fc5fb88599232398a2dfc85907e227ba1e6c82f0ea20c2418d81c5019d08ae008882f0bda0854134821904ce090c1d886850682076c1b78e530a3a1c8c37e87050e361b2c6d681c503ae0294115891107ee00ac1e6813f02aa0d1c2df8d9e845708ac2e282de97ef1efc4ea482f802217da299c5c917a9004629987910022354a414d019083a40aa3c8cffb1ba51d1612b8255049e3e522adcda31b4e10546d04043808636f2008c0211ace1a1c8b1868503b600440e2814f22da0d2c05d867d0cee19ec6c18861251a102e92586870bc61cb410b8c2108f615142ad86a905621832021cdb7082a36e2008cd670d0e458c29983b9029e0d2c558868722c6053c1a586770d0a0ee40eb916d0cf635ac6b7821b052a460c0db81db096e05240e285b107620d040088081014e0ef44f280950582119c02180038006095c1278dcb1fd9000e1b787230dfa1c6c36580030816108c06d82f91fcd)))) (q (q (ReplayFast.packedGroup 6 0x84679f851106ce3ad2093c2010d1a042e44a85ae803f0004085801f024e08448a88cc50c0e13fc33586710d0e1bac1a591490a960444100878f0431084664e810b0002007c09382d1123609241008211172e1c045358c010df909261a781110492114e1f482bc85a3007c000810b1c0613fc36782499506298c4d38bae83f7168c8a58cb0824f007c0858127040207ec48d85ab172e16745b98f511dae2c3a10ccb9710c60b4437e41fb89fe049c100810b0b5616742d786cf14dd049e00f810b07e200041d38685069e4524096867d0cee0cbc33880ad03f6331410c891b072612bc22981270b82308c7a88a8303fa092453f45c188a61434093c80d0b82049c7418781211e1ec42268b0e88a73eec74490410ba2424210cc01f229219c466284af00020d3c08583f1074e054410c8393036e19ec33e872d17a2148a10cce03003d049e81285c10f022c2200fc4530432084410080010f6e3cfc093801f0e031c041a880230f29049e3db80011e7e042c1d383f1024e22ea00fcc3d003d1ede000810b0f6d114e093914906720cbc1a7812d02420444000810b074e216c79f829108aa21d4380801f183e114c2868c87153d21d61f880ad07d23ed4741909110ea40ea45dc8951ca6424244ac3e707d22bda43ac29b08a5216e00087b790b61a3222ac7b713a9049e28e810b80020e9c0988e510696084433e8671067621d48bc8f3f1792049c543889508aa042c77385751f0a3b64745818311e23c2c47c4895950e15247478e3c90eb00043c348638cb2166c26d86fc9093105484947f5a14a41042fd90b28f6f2cfc0fe8a848f3b1e1c79f45278d36230a1c9ca6b0b3616a470983e90a4e0e4c5564791a15237bc20e909a8ba30a6c2e8478f972e29aa3c5c0cd01820ca23a8c17913551d1e6f787418832426a1bac60d06e91c965bd856316b51c8e89d8b4118c62c5a38dcc3d17091c061a8854b220a00ba37ecb2f1f4e2c9a36bc9fd170a321c555469f97ba0ada30fcb7d065a2dea2f0d1110e8d17461f383e9138117061f383e915e110fe350869b0d3e0034829843e8a732c5481e453584ea1734136453387e2334a296c6d111290ac686f82b120b90f1e02b83c6898b1d1c4d683cc891f1c0487d41b7891e06dc20c84232131123e8478de7083a422a227c423083a41a21f6c44f17f23b721e6cbbf079a10942108e1a879b37fc21390c4861b191c2c84301a3f204d41f6415d84f60fc47dc8871026a13140ae84e885b3377c83f841d20e909ee2ab855907e109c641a83b880030734000424d82c60fd20dbcde9082a37b2000c0fd0001069e4858aa918b62dba0d1c35902bf32546bb8cf91b01044e3968a8f0a65043e6dc84171b6d041e1ac8f56820743b458b8b411a8a2df205fce25049e40ca05dc2471b8102de76886ba804337f46918e08800701541fb400180060004010811301f63fec0a681db07721aec0e28751016e464432a40b7906a21d2010c001000602dc8fe914906720084338869306820f3205bc0030002008405b9007063a09cc17281c503ae1d440674021869619c43498020816f000c000814f0d32076c0a080530162394c16c40b198b214b2019c02d226d004622e84b08017370c1ac8d8a8003000413881128003000c00081db063a179c2f5851d038a02dc0059149067235ca005c0030002075c80381c500161e740db400b800600040a08347193a075c10a80a5200e453c12e85eb03b6147472981c5063a004400582e91a81002e7d5860707e2002c05f835917e23d5a008c70507621a1454b803308d60fc2000c0030d0a00040089149069e19f433b8671022204b405881db0772394c28e81d70a722ac42068deb014a398c48b8fcf122902c600887330176000a008c00103b614740e280b700a6000c000801103b6147472987050772460c05883c7123205041a383b1006503e67a08359201500ce382862f0d0a00cc2998410806705bc01980bf86b2361a019c15f058a0934019861e8163075c2e083b880230004008802183b614740e280b68023000c18b8121061a110c00883b709123aaa008c003062e0d1c40980ba801736fc8058423204d000601080030bca00440ed800b169e02fc1dc8391020602c400c8523009e0c9c1a58107034619dc33e916d036e478c8a781d7021e010c8b385d10a8a025407c8000821f0ee40db868506821904180800122ce151408780f99286093c1258d7b1bb237946f08d910b6e03e2087c10f0002459c2a289450bc1043e7b78f6d0832363a081c053029e0d6c206897924ae262a008c00b169e000c2f280110df902fe00180bf00060c5c0058b4f0bca014c11083c7005a148c18b8053044200b4012878b0bca3094326864905be010c3478cef021e4acc3428695034e14d4081410f862e014c110802d004a04443c58685197e218c0d3400b80061794345800b09fe458c193866b0ce20d2c029810f02821c9411083c71a9a2464016852304f50c062478a9684f713fc31783b10d0a0d0416f8641152e123c13d86d7058a092c1b787230e360c041ac80d901aa357a36bc4ff02be332c6c9448f88ba110213dc4ff091e09ec20f86d702bd1c961dc84ff22c6075c33585c18d0a1702233c4671b7a106c6dc4467883e109c809410f89fe458c338834b00a6179418b864d04420f1c016852305bd) (q (ReplayFast.packedGroup 6 0x19f4338867b06763c546bf855d196209a430f84a3207e418c7438ded0532023a0bdc01f172604a433e867b15c20f6c03241078192007c083817b054619ac662417b803e021c032802d22b6032408391ef00021e1c1e580cb074e1a1479f8b931dd619dc197845502f60fa48494107803e000404380650f0e10f401586290c460b9c0f281070bd21a1c0fd410780020e9c79f8107196507962ac846902523c52083c677160a185c13491488193007c0648107034707ac662415d8a9a22b46bf412780ca031c31641078192041c00f8c9d172619f433d895507e20f6c3d280c70c51032600083a7003e3bac09387871e7e07940ae80c903450796000801f020e049c3c38f3f074e00043c38eeb001a1a140bd81a31f7209ec31f815304e60b9c0e541a38196114a0bdc63d019209ec3544127803e3bac09380ad895e0574056412789fe007c775800123ea0e9c083800d0d0a049c13d87a8824f032c093411385ba0ca2083c01f020e04a43978107003e2e4c3388cc50bd2188a083c01f1dd6021c03283cb020e26140564107803e021c03283cb01961472064c64104d206da056c2df04d20a3a03ac39d072e299200fc001193a007c3688337221603240158075015a041c1e483d30226154462880c3019a02943a8847b056614f2083c0ad00ea112400f86d1019200ac19b80010226154423181a30ea204fc266853d046a076414980010da2032428f857f0e660eec8b4817b0d32246c134825d04ce0acc0f281071aaa24242818b550c2a2d62083c6cb05b2041c866863101ba129439d92fb086a0d647a941e583ca0b4420d84271c190b4670e841f21a9079687290db083a388a0bdc0010f0e1b4406483370d3a1a140bd86890bda06a41e790dd21d6105c865417b8aba1b4406484cd0d760444399820122d2168c1ed83dd0d5a05ec0f2844a82f707940bd4293988a00241c3423580ea044c2a880ad003e1b44064800100560cdc0d18751099a14f42ae84630d760444399820122d2442c64e84ff0a36162c3c38c510186029423d83dd02f61ab40f2c6130e35068e000801f2216068a089c0ad00ea007c36880c92216000408981a3819a3142089c02b066e1d442a584cd0af614f2056c075003e1b44064802b22160cdc000843d18a203343a84075803e442c36880c90d760cdc34e80010d0a02b41e98007034601d434c81130d120b4c628830b029a09ca089c01f22d202b40d180750d320cdc34e86850da2032400383d30d76327434482d3029a1314824827280eb01d405681a3003e0cdc34e86850da2032400383d30d76442c000815102260b4c13982d100561e2c3a8860d0a4d068e00f83370d3a1a1436880c9000e172420841138a361a22056c01f0d76053400f86d1019200b419b910b015a044c0d186bf00020c0a0d1c00103ca177411a8c50822701d4056801f22d20fc439986bb0d3a1a14134825d02260b7c34e8595152d044e0a2830d034502b600f916907e201d435d80ad22161a14089848f00e612cc147ce5b051e431420d90be82271a740a8829319a502b600f916907e201d43998269015a146c21d82de815b007c399825d04d245a41f880752216327405686bb066e1a142f683390876044a19cc69d028a068c149c60d0b2101d600f86d1019200b435d910b066e000403a8293198a45442f5868702a21afc181c27305a30c2c6284293803e01d436880c9066e1a74342829306060b4400f916907e21aec19c815106ea394c72d437580e612c219cc2d1003e45a41f8851d091d0b4600f86d101920cdc03a829322d20004399869d0d0a09a416883038d12001a168c3f10a3a279c16f4293a216000462880c3096233720f2c62118a101d600f86d1019200b435d9169066e01d435f81e5082212bc2998151028612bc1f88e5b051e403c1ac8f44851f108420b90d283cb1ccc1348411095e45a41f882df22d21aec0a284af03470fc4021c1a3008501d600f91690d761b4406483370d3a1a1403a85e90d0e246c1f884af000e05446694075803e1b4406480012216327405686bb02221ccc8b483370d3a1a141f884af0a3a394c0f284cd02262efc07d825b051e01d46b887870e450a3e19b85dd1d5a115a089c26904ce044c16f41e5803e45a4885869d0d0a0dd200fc01f042a07944f6842d003d08463c08a6a841b092465e8a6a83cb007c16891250cee2154168801f0f06007c89c8111042a394400083a707e208443c3889503ca17b40d486232195079689283390ce219dc33e9139042a327434283410b6208340f28fb4841b08343c7869e841b053414741e5852a090c18191f105263a0c81d803d03ca083437d86c1238a1b1c44d8c431fea089c6f3478f82b22d1429a81b68e0347cc15c42d1803e44941688001193a0ce438082151ca244e408883a704221e1c20546fd8bda3f8a205c51d1ca615d477390ae842309241088c1e85a3007c10a8e51224a0ce489c8001074e32743c387e71e7e0fc42578895211e053c081401f803e0b4420585c18a364542229c89521250b4600f8cb908a60b4428d89ed040217022e8ccf31679170661e85af0b560fa42cd8b3685a300041684453803e1704205c001003e32e43c38f3f08a6080461e840a88a70d3c8a48111065e114c22a45c18a36246a168c78703523cfc3574249872e3ad210cc14d05bd) (ReplayFast.packedGroup 6 0x1a26283861e8ab7083412882570ab5193e344825504a2378205dc64f0f1a02ea384c8ff13c518d63c4847e8a13184c384863510660bac30585088e47092c843471b8bee3ae2199cb3b0232241a14fc9d50232230213cc279066607f4682829e8dfb1a046e242bd87d60af237dc209187910a628684288daf495c68287128d97185469e442987d2128c8be84288d8328ec5ef8a2e8d3f0fa44a5468d87d231a2344cfb104ae36aa327c78d1b5518fe31f87451032367231fc251048e09546d9463d87d2286a15ec5af06860af22eec3e90bb9187e251907a8c1b082c5cb4167809e059a2ffc50d22ad17762d4865911a5174639689af0901172628684bb174d116630388ff019e1fec22c45bba1da34d45be45918a32246a299c7b10b5e1e0450a820b13e5144e289878113ed144e652878114b514462518e2e8a173b8c50a4509810a020415d450594ea09f40258482899f09541e944c986720552262c2871ecd12d61f483e7155912960f7826c87533df41d4447ba3aa3482186c02d1ef1035e23d801b01ae32e4186868c88f71a3406b850b08a911de2538f97114d11a625c8b6688b33eac32744578bce02c222ac36323b10fce3c380d781ae076c00083f30d19035e1b1868d03b6006c06b44538a221422227c59b11ed112e00d8c3280cf13240334099817a0262221c6d118cd10b60a689d888171e043b589a4800b0c3c00243f386c60da43bd412f8a9e03a490c827d0a2e04bc27743db86c6035e2898ab68127035c04943d38e9a310a1c9c075080629aa1bac155035e04fa19cc0e724310c36288830386d21f52180c0c109690a4e149919485db123c32082de85b32c943a7429385da2bb4176829285a70484096802e85a3006c5fa429385de26fa148c60901860c1c1708bd9057611c43294273803608f46d29180846b16746244215842a2c32117c367122508ae07884b0842b140458142119202239428088f0841b412c2278d7883f710bc73f41eb893e11620f2c013004e0fdc87f41dd9f16260429f41a38d16394a0bdc25b02a905762cd85ba824f03341469212820f183c2ff41039d662002065c44301930e1c90983ac815b14648a8408f835e2ca2032c08f00ca1d1a047d08b1bce107c8484065884a105c6f4401f9f7e007c847841b2115007e20b84212131006e00f81cf003e408400f8001011e0194009801b12821a9c3c38c3b0ab215348688087004a0fcc05680cb0346380c1c980c88197007c0478065000243444a0854d0ab2004c3c380ad017a12c41f985e90726148c0ae40ad914a21ec419888b03ba2132047c103011e02b489291ef168e3032056c001003e023c0d1801b02061e1c79f83a7015a0f741e4812703f642da056c02d052200043c383a70196068c79f8e530a3a424405690408207023c00d8001074e007c34285eb0bce040c8fa878703ca15640bd83dd07960f240068a97020e07ac0fdcf3d0f0227dc6438b8082f7023c0f28607003e156401691f50002006c1488787020617ac2f383a70d0a032c0fd820d07d233a454b8ee907a2422c0db817b0b6e098c7fa420d967e186459d41fba12a4114056c3e90159079600f808f000217ac2f381e5045e0fc20f5d0a1215a10746f941e58f0e032c44a878102f71ec45c04103800217ac3ce408f803e05ec00d801f011e040c0f28001074e1e1c37e8e491725023e00f808f02f70f7462e85ae815b2cfc69c8a84811f07ec00f808f003602b4016817b0206032c0f587cb00020e9c10890952076423410685fb16621b3a108c1eb003e040c06583e91dd6080461e85d0841b3bbc48441fb83d621840aec001074e05720f5c103000207941ee821083cb000400f8103019608320bdc2151411040e00d8103003e00043c383a71c063cfc09383c90196394c28e90b0824f36c45c94103815a007c000801b0f0e0e9c2f48f3f0206023c1e4811b0196394c28e87cb0fea42441f48b3e8207000400f801b015a1e1c2f48f3f074e1a140818301079600346598dc508da1f2c36b8e530a3a1fd485484a316f5040e2f485a30032009c01680cb02060f6c267840a820717a421e840a81930e9c1489093216e14141f48908815b032420880ac819302b41e4801f019600041d384af0f0e380c729851d1e7e040c85440ad803e00041d380ad001a03243428126819302b400f80c9172504d6337866d07b5049e13d83f1026a44e43d440c98cfa35a2056c01b07b202b4064801f0796032c000817b095e049a0bdc0ad095e006c1ec80c9003e0f2c0658001074e0e4c0aec22b036d02b600f83cb07b2006c00087871e7e0e9c25780ad0352428485684152129049e1d38393213e2124855410784d23baa064c5e9183102b606580c9015a1762064c0cb015a477c77540ad8ce2452428e80ac803700041d3801f0036023c00681070ab2250403283c901962194000878707a60e9c3118e030191041e00f801b011e00041d3810700ca00940428c2f17da2504353854d18761e1c0938e03114a21ec41987bb189a2012083c01b020e380c2084107803e006c1e480cb07a6023c00083a70f0e032679f815d0815023e04383d100c9006e00083a7003e0324083800d10ca006c7018622803700041d38107001a007c06485590302090c3f58cb30f0e006c3118bcf1e7e044c0bd847708da1b5c5c981291dd6))) (q (ReplayFast.packedGroup 6 0x7fc4a9821f11da3c24723422f86be00a400b804f0ace0b6c20680cd03e20e9c5b0839123960dd48b1866d0d0e07fc498818d08a204e42a7821f1e1223b449a418d805a009400b818d1085013e02782e50acd013e027822f13da08bc02787910f0607d411c90170532458c34c8687092242cc37b8f05255108e63c1893906b608e23a0ce6305310d6e0fa8f668533243c1af89128473013c5fe823c845f1de4027c78303ea07c43ad8489127208e440e81ed04b6031c1738def009e086c3ca8787133200ac3fa87d107a21d04848404f8f0607d40f8875b091224e411c8d8320ca410411782991d12013c1ad423983e23bac3c181f50eb6122449c8805202e1dfc11c80c3045e0adc2b688c7069d08be11789228eff1dfc00b88008f071e0c0f887fb101b360c402d1810fe1200601683f88ff707d43c181f10eb612243fd880104a220140fa878303e21d6c244825b0f3a37ba402c79d1f7520060fa81f10eb612243ce90648ff707d43c181f10eb6122412b906506d23cfa3c1c7910f06095c12a87791f5d1e465fe8dda8f071e0c5fe823d047e005c061827c8f07377c1288da90ef32ff46d2475b874e460c399474b849a2a9a364c74b0ef21b223a5c75b157d1b264b4874b0f062afc70186c9139a1f9c39b478392d2006c1af8a2e8d931e0c517879106c21834364474b966a0d8c1b4874a8703380c1c0479186c62cd23c1c75b00022afa3bcc00106c228ba3adc35f06ca1d2e517801b12d11cde5978b330e961cdc4e6474b987e25a400d860d145d1cde59787370d9625a239bc61523921012387d0891c52094c7ed470d94aa0d844c746f78c2a184c4c846ed915a15d2372c29d07a51b7e3408a568dbb23fc37346c992d2380c597467986be24a2339d28d02db05b452f86268beb140c22a44ad911e2982002c69d000a0e9a1d1c69d1e9a45ea199c33311be0e8c00d899487470ccc1b28ae68667226419985f5154a19e418b86090ce61b241d18b77095a1c2a1d1c6790bea2a9433983a111320e8c19986c908e623fc58983911f4e3b5c5b58b6316751b2682686738ce60cca33fc285057519e619986790ce700043398a5a8cf32e0c1c889b3170119ce20286788beb17d459d87bf170117d633985f503b62dda2fac333073a2d8c7d38b6a8667076c5bb83330bea19fc58981c3154a224c42f8b6a8cff076c5bb849d07ce27dc0e6875b120d17d633f89f686670ccc2fa467f970626f45c04333839a0ccc1988341163e0d1233cc361132919ce1ce81a90d5d17d60008a5a8bc30fa478c45bf8ac6168e28385828a27116c8848679095e21c41f88f110fe624f21e6c5e1079902ae00d85be803f007c00d8439040a16fc05544078f220fb6203878286a70cdc0644179866e05e200fc3f30b321a9c21c8205003e0d4c055c3f101550d4e07d8cf11ff502ae1e6845f05d9007e055801f05e3076c0f8401f803e1a62145c2f10515007e2cc845f0c86081421c83f10a8e154c35382df01ce056413e82bf03b6005c00a91630ce2049c1d3801f00ea2f7c12440ab86a6190c34c85990aa608141a983130156190c21c83f10a8e0a3c8a683ed038e20821a9c20508720fc42cc85530d4e195c2f5889506a619cc7e185a305be05640a682bf22aa0a7c77043538cae17ac2f3889507e217d417683530032076405382bf0a2517d68368fc102b2053415f8e910bea3b7a339c205087216642a986a70cae17ac44a83f10836168c83482df1f7a05640a682bf1d1a3b6c2fac29d068626a22d1c5990d4e117c32b43ed8026008c3bc88330fbe213409c811907d9147e1b083691485134e4be83631255115622a91db14850df6269837c880f109c20f90988767147c2ba429f853e26a21cfc21f18fa081e8a0820715b226a216ac019005a1a742d1839f05aa003465f83a720aa00041868cc285ab1a6c00c802b005a452c3c4840707660b5432686410d921c3c30b86ab221a1c321cfc0190b461a6c34e802b005a0e7c8b087f10c2e00341dc86ed22961e2449c8251080e1b748e091a306b50e7e00c85a30d3619cc335802b005a1b7c33f86e5197e0e7c8a587890e6e178c3788407082e03c425b82d50e0a146c2fa46e58032168c36f867f0e1e1a7401686ed04961fec00686f7074e415400086e5198617ec8bf8997052a18c4717874a8ff71c3c36f869b0ce619ac215914b0e6e178c2db92a48cff44fc1aa86168b471a7453a827d01d6461421f444b89fa0d5c92b42f98a3632343fd8698821b168c10d82130d0e1a1434e916f066e112c17c867f000e3e64880810c8ff71a1c2f84381a2a217ac0a983808fcf17ac058450f86c228a2108c50f0421085610a8af68fab0d7c49547bb92b20e544a347b78e3e03ec329453781c214da3d4c3f31dcd123e291848e8f4b07bc112801b1a991e3e334838c88bf1714208445d88ba117a3c6d0771e4a13cc78e478b819a1e2a178d09705e11e2e060832a8f0737a420d8dec8ef7006c0fa80c905ca12221c9c69d074e0034215861707261cda0bcc0c905b61222093c12702f21f5a3b5c0c309611d4613482be8bfb17f42f1474f9cfa1d3a2ffcac715ca17fc569474f92c625c43cd897c83ab0ef415f402183aa008420e842321791d3634d854b0ac9083e10782b68e8f3b0c1c892568e8b158c422473b81d24862397c41121ad) (q (ReplayFast.packedGroup 6 0xd2c114836109922914283902c8d2b458c33786d51bf20ac417a86151192270c4bf468d9a221a5212ac3750052373411e8fa104aa36fa09dc1db22c619c4088834b02761a3426486bd0d8324ac69e861914291af68a8851114811a3609d81190d1a45440e688e90a2223ba346c119027607341b088ae827704ec08c83b10b92073434644fd86c20bd209dd1630ce204441a584c90ac6140425d811117fa1a6427e813b02aa1ac41c8835d1746098c34acddb07711a361b088d485631a648b1866f16ce13ac78885eb0562051c1ba43db9b0e387c27c8e0681af035c1ed468b80363c7a1edc3db00361a2c07e90ee8d171a2c00d83690a7119fe5628bdf15a119b61f4864b8c96375c1278fe68c97092c3254023827e00a4011801517c118761f983328b43141c83d457d8052008c1f78432888300b453643a38932157471b42f585ea26344bd8a9b05ea2634283897a86cf0d9c780893486cf0d9c088813112de0bd44c6850d183d0d9e1b3899b05ea26341a7834b040219c48bc896f0a1a1a321b3c3670002255a11cc2390881039634d83a2815f0394057411781de045a2b6c3f314c10a46174829085eb076c4ab82f50ada24d428d89ed22c608043438b97132515b60ed8f008acf37c412790008a5b14b4264c2db14a6132452786c11c2645e4510866b0dc114b61f98a548a1f26cc50a44e195d2183c67042db89c2293c1f98a5514760b6c28c87811dca0f7423e8a4489e31384527859b07e629542d485ab07d2238c05686c889c30fcc52a84c98d0e45e436044818c26285222cc6cf0d9110365088951125d0c1e183867e86b72bb4116801b06ca266a19fc5690e650c7e08c86c885fb0cfc17e840d153d0bf617e868106b60c7c343869908b2447a19fc01b067d116654c85eb153a113c544440d86c6280a17ec2fd1406103419fc33f127d0bf617e840d8036280c2068363153d10362f5831f0d310d6e18f9162867f00041b28a68863f2a2428c82da85fb0d8449f42db97be1b22158d1790a32132433784ea85132f04137cd290832344a11cc0992365088623e857c83ff1a1c2f4914483a707d48c182b882cf0d8452641638a1e258a09bc69d0d2902660ff80990c0e017c2a5869b02e204da02fc0990d36152c303869503fe15bc0b1805f1bea04de35486691025017e0ff80990d36152c30386950ade017c3038137154e11e20b1c69b0a96181c34a803f051104de3038aa702ce120204cc54b0c0e058c04c869b0d2a00fc21e8df5044102660b191f70a96026409b84ab019a05cc19f88970a8104de04c88ff02c604dc34d854b0c0e1a5414181d3074207c204cc6070a9611fc0ff81630562415c07186530cae0b6c2e382390a7a20e404c42398c0e152c0b1869b0aba39a40e9c6a90cd20e1a09bc23903fe181c0b182b103a604dc2a5910504de0c7c185905711fe05cc19f91670a8109be0ff860702c60ac42a5823903a604dc88286510cae0bf419f826f11fd0cfe0b98aff18ed0bf6255854b0c360ba42a0817311fd074e30381630472152c2f385eb03a6070c3e28c7b03ca19a41c383a108b1074e3c381d285b7181c23f8f8720ad0ac60b8878f1835074e2f3823903fe181c2a581d308fe11e40288f8720ae1fdc3338c6c83a708e40e9429980ce211a0e9c4a70bd61a6c2a586070bce28940e9855d051313c429e41d38666391442281d28473058c34d854b0c0e1a5401f853b04431e3c35441d3967e14342c141638d36058c2a58607044207fc11c86a90cd21f5c14488cd1cee074c21e86691cee19a43eb80170512021447f83f70c3a278a11cc69b0a761aa4342803e8443181c2a5869b0d52181c2a5866718ee14f411082390dcd0886333854b0a7a31dc1108239894e15ea110c66718da07fc2a5860701c2415a0ffc6070a961a6c0ff8c7b19321aa43b3921704420afc15c809d050a002447f8652844307fc303854b0d361aa464c876718f6088411c828505561b7211cc6690aba39a41c341ff8442181c2a5869b0a7608e43548669242e39dc1c4838d0ec2027425581fe8473088421e853b010e152c3038029002a0cfc3e08e77071a1d842d08285013a0afc38480150d361d2a110c2210a9614f433386070d79088664c803e83ff181c15d82bf13c60a1c3e841f38fe245841dc410d82ae124a07cc28507420e2a022c045009e050438e4045809e2d841d380450e66063407c8569081903e602283a70d7605041d380450e6603e419b829901920ba402791cb03e614b43c381ff0472043488f899920e60ac20f9c045074e0cdc14c86bb01921ccc07c82e900a6013c11088bf03e607fc11c84e10e3503e61d38045066e2e4c14c80c922d21a7402791cb08a218444ad83f101f10a665b0877284731bdc95441ffa0620d647b0418d85fa05e209cc93106be254a022c13916c22f2c0d883ad05b609f40228049056e398c14c836506c2267209cc04f0ace0b8416d840d027206340ff822f802a0dd210ec09f057507fe09c856705b60b8406681f1074e07fc11182b70ada458c68d8671135507fe1d3856705c20b6c027840d02722d8410e82991cc614bc052418d831a07fc10e8859053107fe11182b70ada27720c6c053009a0adc3a041398052005c027856705b6103406681f1074e2d841c891cb045e0dd40c6916308a204e433686870a9e) (ReplayFast.packedGroup 6 0x20ea034c0690136028c04f8869059e15ac42b409f80fe100441287931055026e03d807f110e174c43b406981ca028c2b28193102e20b424e839701461534180809b013e01ec03e8f7b1f060b8423e8069037e1eba0c9c0a3032519261ca87e486031c9c18090708c071004403419380fe01f420081928acb01fc03e88870c062202298c07b00fa0dec17e42cf80f6209c44082cf10d106560b8819508fb01ec03e8401102e0dec3fe419580fe01f441681938c0620aa072c193032a1a0407286a913ca0d3c39543a99e9a0ea2072c07f00f201f434d843108fa2f6c0728be888fb4924218441388fa104c262c51b017503967be80e4892f15442b244138826228a23ec47d092e131443c84dd80f601fc2e944c5898a02ec28c883b16da2142262c0bb0a3201ec03f83d521e620da24bc47d10d2215c03d807f0a6111f603d807908fa1a0405d8001098a132428c86c90e562e2424b876e898b19240008681098a13745858b890a961a343af83e50ed11a362a685490ec5131605d84ff0e562c2c435854b0d1a131454d88368d1b1f243e183e50f99192600080bb0d02192434685190fd11a363de807b00f2125c3958b890eb119263d9852d147e1f32323c3df0ff11376000872a88fb00043ee84dd1146000423e87770a9a01640b880f903a2392c45488ed18c219a42bece770f5d13763d9880288fb11f400087dc88fb11f443687b888fb131423e884a898b01ec03c849688fb01fc03e8b631152180c4514475866e1dea1f6c01b0ad90f0e303925c86d71a7457742db898a016215ac3f313c1082638286db09ee1bca036c2b500d904ee1f883f700a20f0a082c2bf0092059205dc0bb0d3204ec0008105041217ac36042358c3208d2104c001020a02ec0ed84c90e8a285209dc001020a04ec05d91630ce208243e782db13fe3c241c88387038a0ee416b81d7019d0b6e09d84dd0175082609d80bb020a23240ed82da827700040828a15027602ec3a281db0a5904ee08280011481041610483ed020a02ec09d836b16420fa42cd8f191eee2d2464089df0e9a2c021b5c20902760dac05d8bfd0d7a076c39b436b997a02ea09dc20908ea0fb48b1866f14f211f42ba82ff1c5a04ec257836b1c3e438421190c686d70dac21284211c310dae86184271bf908261b08699020a02ec2f581db041215f44ba836b131515f62f58f770afa0c5c3a389790c32329a2bec9170e8a247a104c4750d3217ac0828bfd0c0e224430486470c921a341a0821f0412256c2994209841218fc0a68eb71d7e108475e44758176166c1ee85a887db362405d42b186aa0fb20b7c57d1e21043e0b7810f084a107c802413b829a13aa05dcbfd020a04ec0ed80bb056245447bb84750d2a2d5c4fa85631cd2101234acbfd0276076c05d82b1020a3ddc23a84a30c66184c2d08b5488eb2d344f5840507223c2c5af8bdf08fa1b22158c13b020a3ddc1588bfd03b6262448e89770e8e0bd42b1832d13210ac61b0813a817702ec1ee813b17fa32943d889f28177076c5fe80bb22a210141c882b116ea26cc5b942b1a2c619ac0ed80bb22a21a545fe840507220ac408286dd09463bb428384748dbb495c5ab4695895e11ac2b242b181760c3c1ee813b0682458c3358bfd029a0ac44c1887118fe35ca23acb5513662d5a158c6dd000502ee0ed813b0682458c3358bfd0d021a3419c82b10d2a1b7488e85650e9a37143058475028215d41cc921b1b9a0afc05d83b7131225ac4bb85010e391b760e68f388d2b0ac419c843306e90ac634c833917fa17c48b1866b13063cec12acf1109ca0dd209dc1db0002132409d8507000204ec54d84c8827704ec5fe8a3d01fa2c7209dcbfd0276000451e413b800204140ed8b9f0991041609d91630ce204441a58bfd020a0ac45188bdf04a90c7e2b185010b010ac6082813b17fa073415881db063e23ea158c105039a095409d8bfd0d320ac434a8119120a1e8430989028d2b1a645fe813b04aa04140e682b10d122ce2158c5eb056204641b088b485630d844b5410582220ac408891630cde04ec5fe8df90daa0e645b38255020a2c445b484c322062dfa082c13b17fa04448b1866f1bf21b541cc84eb16ce1a643588391073a0ee417580b50c760dd40aa8029002a00ac0828a7709420bf212ac13b22c604443378bfd04aa2c746fc8b670daa2d3457e839905622d5c250858484ab458c338811106962ff409d8a3d02320734475413ba2c619c4088834b0d3204ec12a86950bd61b744b2836114551b7634a811105611a5612a813b22c619c4088834b0d3219bc5fe86951bf22d9c36a84eb0be23c4436e826b07720e447848b511f4e2d2236ec11106e91a565158b210be23c241c884050c1a272212ac13b022209548a8869522c619c41a5866f17fa100c36e8df90daa13ac2648575148a444428390d68dbb113c51a469584aa454409d811122c619bc0ed869516ce1b2435ec8c90e8a2cf234ac1db04aa454409d86bd0d2a1b2235ec11104aa2ff48b1866f0d3213ac8888f1106ea051c131826908060d0c7cd83591dfd1a564648e1315e9095609d869504aa076c364874512d909568b1867102220d2c09d869517fa08a41b081db0d921af47978c3f1342095453a8147110a355a35ec8c914691a56088869517fa458c33781110d1a37e436a85750ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x416434b81a880fb00ec1ac824f049601f479380fb1b1501f603e8147180501f61db803b06aa0df40a3856680770d840c6806b1f4a300c0bc837d02823b2403e8295055e39bc069803b176e3dd203ec18d00d6090c7d2821f000201f20bcc07d031a01ac1db8c0280fb06340358c0300ca090c3c589f9031a01ac7d28c030486019419282a706d20d941b0856700fa28640bc8f3e80fb0634035837d0486300c032878b064a064c7d2836506c22eac03e8a0d0af614b42b19032831b0d941b082431b8606340e981f1175628342968563206615d48b3837d0286052c81786d50a02282a0e9cdc3028e06346e1824306fa0e9c5b0833e831b075c1218dc30ad20c020b3c369066601941b086cb0ad901f6109821b07c61e52032c07d0002019203ac6c911262a12032c06500fa090c03a813119420da41b28ae522d23cfc12192571e3d01d61b4836500ca01f43428ac71ec601d434d81670c222bac7e58ab882cf2b1c1f485fe80eb0fa468c816680cb01f40e9867100ca1a64377915f00ca01f403a8273180501d603e82431bb6217403a810f874e2d840c640758486376c03e82ff0ace01d45288a6a80cb457c208807d00ca02ac0e9868f0cd60b3c8af807d0d0a0d941398611096a0fc416f864d0c9501960e9868f00fa090c338834b008a0b3c8af836504e64524032856902862d8445b8411107e0dcc2798abb0a1a2b2a032c07d03a619c48a4915f04e61a3c121834b008a2e4c33582cf0452104408780650f560f1a114c3a716c21dcc2288352821f01941f8846b04510196087835500c908a6158846683a701f41678c8d22be0d940e98adf159a2db456041d386ca294411a8ace80fb0d841b4836500fa28648af8a1314a2283203ec36103a601f420583610452074c12185f302de01f41f48a31187e268205fc3e70c7901f6114824303a617cc05f8ec3062e1d340e281d70ec201f20e9c361017e0da4121915f03a60c3410f8b63062e0c9c51b8aa71ff619b20e9d15f047a090c76183170c12355c0e98a750c7d08f61b08a1506d2090c1038c3c84530d841b482430452457c0f880b1040e30f450a422986c20d9412182291a223b3c11f823d1b4a376c06380c3002e0c8413e8ab30e1d0c0642e8fb3076e051c1be422986c20da41b28243045202c410f8301040e167c1994301848602c410f885d02a602ea114ca1304522834208887e85ff1ccc4178488859f2a848bc41c187d2320a0b7c519017502fe12180bf01760d841b4807f02de28dc0ed81c082df076c0b380bf01760d84121807f0a5a157c283816f028215d47ae83570d6105be16780bf0fde05bc1ba42cf848610b42aa824306d202fc05d816306c214b424e912f02cd0ab67ea83431de102fe05f851b0a3213fc0b38361055a0b3c51583e91a310b3e8af83610a5a130c1b088d314a228c2156c0bf0a360d84296851909fe059c151855f055a40dc51a42ad817e14641b0851b0a5a0a8c0b384c311a50a8e52084291455065683d8ca50b56105427d40bf86c2076c05f84ff02ce090c296807f0a3a157c1f985f7032a127451481c31126281a0cac5810a5902fe12183f3055a02fc1b081950a2e0a8c51b419584860fcc38680b1040e087c0b3807f0abe15d47ec40bf8a361d949018195017d0ab60b382ad0a361d9490180bf05fe1b2c1cc40bf848602fc6d28ddb02a6193a156c24307e613fc04d836103b61c342518be714850a8e5ef807e832b0d8452240bfa066091c05f8fd882cf0da41b081950002059c05d85190a3628e451681c196da14b20cac19506d20d9456e8c8d22f22af40dacad516da2b220cac36906ca2b74343819506ca294456440bf817e40cc07d8722832b0d9456b410594ea04120c9c0bd018e0caa0c8c95f07d6259a0b5c2ad0f49027e5038361128d026e27e856c80ff147c269407d8c1223f45ec407b87d2205203cc01b0bce17ac18e88de80ef2434309890a80d328a4465808d135101661f983e1082601643ae806900b2104c1af875c80d31d5c00d83650ea501662098059103601a43ee801b06ca1e5a034c41300b20d7c40d40598826073c034805900ee01fc03e864680ef01dc03d807d06f501de03d89210fc501a60348191075601e403f807d1cea05ac03b8f8d1d0901de03f819100f201a403b809f1d4501de034807900fe06440b583ab15023a1403b81b51caa064c74f809b09f23a54208807900fe17541ae8e6a813f064c04f4191832605ac03b8069032a064460a807900fa2f6c5408e7103820a8c33941c180fa01e460a81b51c9a39e48a68e7309f2026a0c8c16b074e01a40c98190832b05ac03b8f590382173c1d4819300d201ec03c8e5e832701dc2ba416b8dbe05ac03b92f6832301e403e8e7b1cf21aac738416b80d201e403f83ab00fa39d41c18e8502d61a7403b819303223cea0c9c07900fe01f473a8ead0af23a8c04fc6ab1d3d01de034807700f601e403e809f02e2395c072c2850395027e34d86fd0d36153479d806900f601e403e809f0a62039472b90e71cb2064c324807b00f2128467e8e5c81cb1a6c2a68f3b013e03942984193872a1ff2072c69b0a9a3cec0ca409f902e180c407409b90160e543f6406981ca10c4051807b00fe01a43048c0711fa026c41385d31049026e03d807f013621a41ea86c8813701fc03c84dd0dfe) (q (ReplayFast.packedGroup 6 0x7240428d1282670ff404486810d0604cc0ee80850493344c20b82159a9e165c28e41dd81e20b5c0e4c64d065247b40d3c1db1a0d04ce16b86a50d061a8c05e826b176a10545d4812787e211fc1e583f7002e0a3205ec6a50d061a8c6a18bc1082a344c1f884332402012c31a408585ae1a0c900828c80f3028408481c91a0d017e35286a301121a0c05e83f10ba2021402f873b00f21074093829b18fa08f463a4127998208f465b4079973a0a6c5ca405f8d4a1a8c0448683017a0fc42e880850d021a1402f8e5303b601d62fa881480bf0fcc35286a30d060fc42e882950cd201d4093805f00f22bcc1c340798d0610cc1f886a50cce0d4471e83f71466012c8ee928d23d9017e35286810d0a199c18e830b00be01e2093c6a50d021a14333852f024e0c7418580799e7e11540ee8cfb080601e2093c2eb039a073c10a40758d0610cc1ee8295026600b4093852f039e01d2093c2950cd2049a099c6810d0610cc1ee82950cd2000c1fb801700960dd428e81cf024f049c34081330f7e069a099c6810d061a146528a36817b022435286a3026608942e880bd01090896340868302c102f60998417083202f414d8c7902a62e5205eccbb02a62e72042cc6f053632ba007c6830d0a00940428013004e02041fb800f044a02f4124813317c5092634186a30d4a0794340816187e62252099cc6b053632aa05ec00f0d061ed43df87a2801f009c89b800f0d061a8c35281e5017a485c09984b304ce09948ee400f80260214012808102c219a481c800f0645091e1038c78848b3cfc67f423f8d021ea211ec681238501d634086830d9e01d4596423787e6081c63a42358d4a1a8c28242298d021a144db42158d021a14116871310f9084e35286830d4603c410981e50965084e3328661014217f20fbc6810d0a0e7a0fac3f3040d074e2118d12836f2e645d685b71789064e1b582d5256506360c9852c831715440f2416788a6085209dcaa70275057e18c91a8825b29d46ab40ff81fe04b4566801b06be28f2096c167147a057c0c689db031623ac7bb81190259062e0b38a3d02be062c57e8cf7057a2c720c5c167147a06344ed818b02be1a0452b8b5504f22a2a0c6c18b02be001c4bb87e716ae2d340af80bb09fe18dc2c18afd0e9a0e620c5c4c502bf057c51e8167803603fa0afc363066504b60b78b1c81ff001c4bb40c581fe001c4a5801b102a2b140628ac1123613fc28d8abb0c3e1b22062c0ff158a001c4a5801b102a282c30a8b971e12324c1058249155a03144da869d092d03fe09686c901fe2b0455d8745158504b60968ac7000e17044a5412d8316006c18140ff81fe006c003894a81ff457c40a40c79fa210fa062c81f0d91017633291e480b3016402e409f80b20912032c0590d6d00ee02c9196800f027c000836906ca03140038243007607d404f875b00ca122479f8aed13662baa062c09f0076090c036c81d230d001e01d809f04e608dc06680c3018e1a1c121875b0d0a019464684b700da0d2c8a4812105a6096c16a83cf000e04fc07f406d813e0cec33b8065007609cc3438c8d018612dc1678237019a090c3ad86930b9a04fc03686a7025a027c01d824302961fac89983f101fd01b604f803b04e61a1c33b8c8d048607d40628685025a0ae415d806d08a104b6066803b013e09cc3438c8d0af60cec09f916309fe1a4c2e6867d00ca0b3c06184b7046e090c0fa875b091203140af834f1dd604440968a0102a2156c32783dd0f12137c2a28b1a82bf00ec121825b078e03fe0db835702bd031604f803b0486203204fc16704860da41b080c501fe14b40c6809f147e147a0c6c03b04861fc40fb8361018a03fc29681f5070e0e440c6416782ce0da41b080c50fbe090c0f8803b03e60ee411b81c503ae1c2c1d7416782ce03161b080ff0a5a031401d8365048605bc28c804f0a0e283207fc0c506c200ec03283650486145c0e980bb1756323450b8a0d0922328433785cb038e03fc0a68a791bb6369450991110c2a2a8c12882571b5d074e12182f0818b0d8403280c5146a034e3df8a14818b03140ed8065018a0d8429686d7054503161b0836906ca2864062836100ca0d940e940c58d0e3234109403b80ca090c01d80c501a605bc2fb40d3818a076c069418da4ae01fa069c36101a614b40c6839100ca495c15141938946313a069c001018b0634032913f032608a40c680c5074e1ccc35d805302421f6c19b869d0d0a034c3438bd51f3108a6032803b048617c41b0836506d228643438c8d22f2084a0e9ca170d96284a0c6c03b00ca090c2fb8065048600ec0c685191011063603281d306ca19fc0e9806504860be41b2818d0d922aec6548ac2831b074c032824305f206341b2842904521c742818aca845313fc22c421380ca0d941b08a17141610a429641d381a60d8400081c500ca02ec28d852d02de063415185630af620fa0c9c03b00ca090c2f8418d81a6090c01d80650be21a1c0a4916282f3052c1fc82130f29052e10d8c1c81a700ec03282430bed01f68548355204d00ee01d8359048e01f442e81471e0501f601d835506ca0d84121807d01a607c45d58a0d0287495c29640d380fa00ec1ac824b0486034c087912d1806050c79340d380fa00ec1aa824b00ca0da4121837d0ace419c0a18cb50696052c16e8671216e) (ReplayFast.packedGroup 6 0xafc5c380a10e0e12a436981c723c2033c8d782e51731024e340805d244602142fb800f0bda14d4121800f0d06024c0528cd901523482042cbc118fa353c04280a4817b06fc1d64079801e09b201ed22300f201740078683012600f45dc8cd91a42094c054c4191a1a0fc423784490dca2fba01ec00f0d0602945d08ba5175a0b1c030841717520fc422d846f08922ec45c3848d007a035414e840f03561ce45de40a5801e1a0c212841f1a0633341f8846f04a611243728be481272e54637841f18f101e6007807900ba024c34085350bed028634181a32325024e5e08d4f010b26bc06f407990c201ac5e085971a9e107c06f91111a5101ae34085ec80bf214c10f405d840216bc34086830d0a36b403d40438d0206a201bc6810d061a1403d403384e2003e0198681001e00dc13091d2806f003c01b82271781003e021868100ba003c208805f1a5201ac18782b508061872035c6810d0a084c22a405f80661a0432185ec801f01740198037001e017c1358b9900d60c6c1ac8355171e26c45d2406b806e1a043418685102a0fa45d48433006e0d641aa8b8f088a2e9202fc05d00660b7401b800f0cca198434086830d0a177c4e88bc1079248fc689805f00d60c3c03d406b806e2f040748033038a044a02fc043242e0c743c3822880bb00dc332866100ba01ac4e88bc100320bca02ec033006e1a0420885f31a522f0453a80bd0c8a445a019c0370d0200cc02e85f317823564074827d002e006411d8523193e017c694405d806e0174130807880bb00cc208805d04d600cc3408d291ab2327c02fc5b70c3901761f98033006e1a041998411036d00ce01b80430d4a198434086a30b620214049824304ce098413585e700ba2f145ca8b990e5a078c4118bb10e06223413f8b9d07e6017c2e882a90065024e042806b806e1a04342823d0bee485c10f81f70d0a087c34080e90e7629d411a806a810b00dc33286610bb617e404280931781017e01b86810d06017a049c0e90341021601b807984be2f0202fc3f1112a2ea201bc0370d4a1a8c02f85d1231e1cb4042811b0d0a01e4187800f062219a41549213226e00ac3338e3d0d021e1c79f84551e160472042c0370d461cb4352805f0ba2463c23c8089014a01e202fc079048600dc34183f100be099c130845f059a08943988d0918d6322c68b80db243d017e34183f100be4124042405f8d060fc406f807900861a0490b831d00be1e1c4ea879b13c101e601b8079047a1a0434189af01c501e601b872d0d4a1a8c03c82370ba101e603c868307e202160e98d4280f300dc35286810d061a8c34285f7242e087c0cd85d107e201ae02f81f517a5017e021868313821efc4e2403780861a04341868500d6017c03c8d1d19ae109c1f88d291a4211242fb851d0c5e485c321857f043e34b463781dd091600dc049407980be01ac02186810d061a1420e84191a8634242fb83f1242e112410f81dd099e31d202fc06b047a001c02f406b801e090c02f806b0c9a47b405081c71a0d01ae121805f00d60984647868319ae10cc1aa8ceb088a0d64616406b8486017c13086810d06107420f841900d6342464b8d3b086614740e3813f06b230d2035c41d0486017c021800f05d61a04342864d23da183c0508ff708920f4c03c830f0c7208b202fc06b00861a0c13783f10892477423783d317e5010e33286610d061a1414a80430ade087c07d8aa704ce09644e885230511010e14a805f010a090c02180a900f244dc39689af082200642d880a5170e2e545d48bb10e2211245e0826108be2e645e2844110462e740798702814b01e44d786810d060294071c21501bf109468940a5a26e006407886a50d46193416690f50ba2073c05240798152003c06f864d00f247b206fcbf314ce0a22054c26b01521a043418bf31a52299c12440a984be09ac33286610822176c0d381088087021406f804304d6350a021c0df00be0214099829501522ed468e841f1a8634ec130804281bf017c0428133052a037c05491dd010a0a5402f813301be02a4130819700871a0c340851d010a0a5402f81330152038c0e78d330292010a0cbc0e30d060b7c2198d33032e0dd206fc6a50d4647ac06f81c90e5a08de8c78478839309ac694826b0d021a0c20d81c91a9d084e20188de82671a9434186a317d604cc5f183f10ba211fc5f283cb083a0fdc0258b868267108c5f9826b170d021602f80850266084c05a8a7517c62fac210815317dd084e14a805f010a0774340868503ef07d45ca41dd8d4a1a0c351819b17d610742118be517c617441f8419b8d021a1411b86810d0a107405481f518dd02a607186a50d461cb48c78479033602a2099cd4317e629d48ee8bc1024f463c0e94085852a08f4042405f80be1a043418127052a017c34086830d0a0fcc1038c79236e07c2093c51d0d021a14178408587e607da02fc05f052a02140448127006634a416b86a50d021a8c130864d0bda084c7fb85d11d5a47b2093c08501121a9434186a3024e350c69485d107e2344c21184211782054c6a74127810a022435286810d061a8c130826b024e120c0998161175107260e7851c8267335c019c03314d9049e044800f0d4a1a0c35183f10ba2323c1aa873f19d5021616b80890d4a1a0c35183fd0266106420e8085024e3422042c2d701e2))) (q (ReplayFast.packedGroup 6 0x40c25586210af901be5c3800f1742000c31786a3172a0afc02fd011058a0b0c5cc87e11739015e0158003001e1a8c68a858b00ad00ce019803980be00e4001802b094e1a94333872d0dd9017e001800f0d46015e366845f0ca500e608b802a806700ac01980350846106408b8d1c806b1a0c1f8802b022e01e2019c0350066003c20c8ccd000609bc2118d1d0c8234b4164862f000e003c20c8ccd0072017c1d88036806700cc341802b0d0201e401ec58b0a3900d601a8d210d061a0428e858d005500d6015841d006a1634341841d006a1a0428e40358056000c35286671a76129c22d86ec806711ec21291ac8057015c015803d000618bc0078007185e01bc1d881db028200cc0a4807b006a466c6a88cd90592017a03dc6810d06394c609406f8d021a143418815000600ac02b806f00f60fc40a480859a1a140c8d0407b800600f400786810d061a142538ecb00f6147466c407b8d061a04342803d0006129c76584ab0056015c037800701b211240a481af0282343460981df08de00d469b818101222fba037c037007230bc003862f0762075c0a4806f00be0b041e2406f801e109466c405f81b201ba02bc02b007a000c02b805f1a9601ec69286810d06147420c84a707e2343a03dc6810d0626bc28e8d0f094e076c3c3889480bf015c015841f1a4a26bc2128d0e80af00ac03d805700be107c616405f935e1094614405780f600f4001805700be30e203dc03d0006003c351805709ea13e402f8d2106b2326c8f386b50ca1017e34086830a3a1a043418685094e076c46b83e51029015e02b800f0d4a1a0434186850cce11548f481d7077208fc28e853f02aa1c2c059405783b61a04342845480571a043418685177a00ac5c78057177213d40428e5280af488c01e402b977a00ac0a08b8a805705245dc811123420dd4279802b226e2eb201ec057007a000c00786a30ca61b3422f805f171e05245dc405fa3a2052461a841d1859015e007800300ae1b34351865308be017c03c803d0d021a0c342807b177a2ee40508bac80f7003c36686a30ca6117c2f386810d061a1403d841d1a7634fc050c51d09f202160ed845480f71a0434186a31a4214741ac81c703b2323c173824102b600b420440799a06342420e8ba880bf003c00186cd0d46194c22f86810d061a141ee82ed0a3a076c03d405d8b8a17ca02bc0070d021a0c1f989710f7e2662021c00f239e03745d0403d8d4a13fc2cc919a80070174021800f04da1a0c02f8079175210cc1f88003007a2ed406e80431732017412186a50d021a8c3428aa700ae00b41e483cb0ade2eb423f813d0556121c20d921d173a2ee45e08b8b0bda16c48cf8281033e147409f858d171e13e45de4079807a017c5da80030d021a0c20a8bad178217b42e28bc50c620fa4035c3f31681017e021803d00d6325c02f91b51a760d640a48c3480bf00f4021806b192e003c8e7805d04861a9434086830d461a141f884331a8617b42d8805f154e015c01683cb0ade11fc09e82ab243632dc608889b0f4e275a035c00300ba090c0218683084610740358c9f1916323c1f8918f042e1be42248bd718be328c1648631202101ae20e84270846000c02e8243007a1a04341868500be46fc2f685b100d6335c68685c51a2e18c411681cd07e6053c2568c0880d71a9434186a30d0a0fc42198aa700ae085c01683cb0ade11fc09e82ab1e7232bc605889b0f4e189202fc05d008601e2001c05d0486010c01e800f0d021a0c66a8ba1190a473c00186c5238a108c20e8cc9199a337c10b86f90bda31946718f0c8007003c2118cc90d06107466683c9231e000c667405d8d0200f402e805f00d617dc6a1406b8d0217dc8df405f8d02017a02ec68100ba017e2fb8bc080bb1a0401e80a50bee350c093805c8087003c34086a30d0a021402185ef184e017c63e82b903e9017e00786a30d0a07b402f4043801e010c042806b04e9010e0f6825d010a003c33486811a02357435f8dc90f0e010c1224085807a003c34086830d461a1404280a101aa036c5e08bb50b9a171c12e8bad178a0afc5ca84150c622ea42b6822d086601441a181cd2429036e06a82950142021401e800f0d021a0c351868501b617342e3825d057e46f406f8d471a3a0b2424a8419083e2384684926b07620fc409d84650d8a205422483bb1a621ca468c843481bf1a04342841d1a5a0b2431888e1076208b206dc03d014202146a180db1ab217548ee40db84861994330860f01be176206ac0a10486021401e80db01aa17342ea8d431ab2037e06f91bf18f9037e31882c90d06108c68983f1231e11248088bf281ab00f406d80a1010a47742e3825d237a0354696841d1a8d035634180d51a3a125420c8d0924d60fc436286c708921ca4912870717d6119469887e1078210dc2fd8cb681ab1a0434280d481b70284042803d0d021a145e08bb50b8e09745e28b9501ab18c4054c3f30b49029601e86810bee4772050c0a5010a00f42e685d51a8602846ac40a5807a02942e391dc814b19943308681149102863188093800e0bd2042c03d001e337c66a8ba10b9a1074666405d98fa003c34086a30d0a0afc0fa403d807a01740078681244602142f685f70b62090c0498bb901422ea420b8535175902865ca8bb9001e2e8435286830d460fc4237844903ca) (q (ReplayFast.packedGroup 6 0x4fe1f989fc827b0fcc4f8413387e626fa093c3f316f904761f98a7a82370fcc555411787e62a12089c3f311b104261f9894682070fcc4b140fb87e625f2079c3f3135103c61f9892281d30fcc46540e387e624da06fc3f312b103761f9899881b70fcc47840d987e625c206bcafb0d6103561f980d503b62dea06ac3f301ae035450a40d787e615fc3928b5b06c226643588391200e1a245c240d58036001c4cc40c787e627f430989fa816712042b640a5898e0022024ca7501f6012494340a18d3a031a04fc33d001101662aa8058813b14f4004409186da0022046c3ed06cd02160d8873f03a9020629485b30d5901ee28d854f1c6e06cc110407980f22b4403d8ced01fd01ee003894d1c0601d203cc075000e253405680c50f7e2b3a03ac68b08a9000e001845c80e7000c5fd4071800644f2037c0030a4d01860018cc680bf000c52b4059800638c202bc00311a101460018bd48087000c308403d80062f1a01dc00311d900e600181f8806f000c607403580062a5a019c003222900c600186a88057152c004400f800e24e2004c02b001200c456d8009005600cc007802b001202b401b8ac8806300ac0048ac900622b5c01a800f005600242c8803797be031201ac009005600ca018c02b0012113c564402b839a00aa004c00900360d7c0188a4b072e143a004c02b039e001c01a80090382259a01ac00f06be311c1678a4480130d7c0044031800600e4003802b006a00dc6e28609006206442e185a88073003c2708034806f00d400783b100561a741b5803715d20c4c0b692f6806f0ec400786a1006a064c79d4035801e00ac01a800719ee25cc01b8b6d12cd00de01581cf12fd00d6007835f0036170405684f1008628b2007c3f30056003c0e6811c805700e401a802b023a323428d8687006e454401d8adb19da2b5a01dc0350056047401c80370a3645445d5835f149617a46728a46807300e401d802b007a014451680ad00110146015803d0a5a010e5b68a38807b0d7c01c8035007600ac507803d015a0d844a7403d806a031401a81b4807700d4015803b15aa0d7c296403b807600de01b835f006a00ca01dc035005600ec507839724ae28e201dc03906be00d456d80351592232456b859109aa031201cc0350056047201ac03907e600d401d8b6f0c26324c1d28b06807700e401a83f3007600ac52689e9041600f42aa8ca51eca0f7408884ef03b62d2c27f8b651dce065201ec8f9160e0f9c04681ea80770fcc01a8b2d0bba076c5b24039806a00e41f98b70807300e41b18039006a00ec63983170c1200d45b78457194e1864199403b806a27a41058c3d16dd00e6015803507e6293201bc02b001100d605d851b005605bc01a8a2d17be28e201ac03502de00dc58c80390d122caa01cd15f164e18344e587e7201900de01a83e9000e00dc47388b10b92380c47a4037817613fc3b8403582de00ac26488f30d922d0c08c901a8067001c4a7400f8036003a015c02b0036003c00d8033006a140c0038972806b0b3c01a4033859e006c3678032806b006c019c00712cd00ae000801b000e26ea007c007130d0026003892c8007000c34086830d0a01d48dc80038012051c00140098056353c004802b1872000c34080350bed0026004802b001e30e400186a30ca2194c3db80eb006600d61318359193500ce0018a7504fa486400b86a3001e0afc340868507e607c47a3820703e60692015c153000500261f980090d021a1434181db102a00ac00181f100e601c4019891102a6051c22a85031a4230e427c83571a96186c67a403380121a04342868303b6205401b800302a60212015c6830d46062c0e78fb91079002634186810a3a1a043418e5307e6000c00480730d061a04342802b010200cc43e85dd102900ce0078095077100ae0078003001201cc3518bef006600ac15f4033801e336400186810d0a00cc63c829d13520d0c0a68c128067000c015d2051a9d00260038003001e1a0434186a30d0a29d48e383f3057e40f41234003807200cc004802b083e10942138003006a129c68e4033a3360022015c009000600ac01984a7233500ce00486810d060fc45d480d7112900ae0048003001e1a8c3668653176a106c2108bad0df22ea2004c02b0d021a0c0198bb900ae2eb40048ba9082a00f45da4009806600ac3418433001206f45c740098d060fc40198bb900ae2eb4030800f1742000c351806f00f201ec02f846f00a211943298bb507ee010c0488009058a0b0c5cc8717173900265ca8bb1090a090c0078ba1000618bc004803b173a05fc82686c300b22e9201dc02b0cd21f2c1718e770779002612180030c5e003c351829514e60ae401d819f00110246341805107ee000c00786a307e211bc32980790d4a079401586850ade097404e8b990c360d745d2405f80f600cc037807904861a0c1f88bb9001e000c340805f0786147202fcb870d060fc4224800f1742000c31786a50d46190423f83cb154e04ec02f8b9480f700cc5e040798d0217cc5e0406f806601e4003806e80f316c434183f1001e2e8400186a30d0a11bc02884650d9a194c5da83f71762179c31085c7008612141868b99172a027c0cf83bc80df1a0c35186a507e211240198bb900ae00ac001800f0cd21a140378aa70ade0c3401683cb0576179c23f865110de) (ReplayFast.packedGroup 6 0x65c61b81bc8493094406a405782ae015c02f8249032d015e02b824b007a03542ce805f01aa0cc41278251940a184c4e181a0849f2f0c0e0424b80ae03542b08c47065a00040d5405782ae001402b8249033e0e5c78581a08493035421785d3133e06f2122c7ad071503e60d280f903a208ec1cd8008848302f41c541a386be067a0cac171034a0902045c08b01e5060e72781831ded061e0b1809c82ff311c03c40e997fe0352046cb61096d0226052816309d101a6044803d01e602340d180e900d2061c0ab8c4707ce1db42158525024a0902046c089011a15b41cb8ce1076a183c17583c2820f02cc670408d807a03cc1cb911281130ec4074852d020e062c0ca8249030a044400381870112092c04682450ac21b8c618852b09fe11a40bf42458c0e14b4015803f013a11fc1228fac849700f412580f2849303a401e80f30cc6068a0cac157020e062c074803d01e609240ca8091005605fc1208009097219f4122803f09b615b40c1911305420e4413b838e84971c5429642498a5a055c0d18249093a44ba124c091048f14b40db8ed5153509160528ed4801314fc00442418a82002211dc543001108e62a2800882e705cc0044229887a00220e9c53b001105d60ba800882e305c400441a7899a00220d2c54d0011058e2a48008824b151c004410f8d360022022c01b0089026600d810e8093026402440b1800e074a04cc7e7000901be2aa8298807b02642b6803d013215b40c586090162002403780990ada00140c88107872a14b492b81b6816302642b6800503220e5478581b6813318bc05980d5235610ac2ce80b1065a32242ae818b0132059c2a58c16816303540048613235610bc1d281a28133068c31780b31925022e06a8c87031500f606a869d0b3a00f404582770132002462581a3008601642968ed50dc50266002803d01aa0644304809900de058c03a8fcb02fd022e00280e90b3a0644304800d07160e1c0ab832f072e311c32f855d0116041c00485b5013202c41009003030d041e34e8fa7097a14b453e817e807b00340838125001200140c8869d0c1200f40caca930a59041e006869d0c1200f416d80d50b3a10ac11c803f07b20f446298fdf07120e2c30e86711112041c2234189868220520b3c601176626ca06ec609001a0d040f8831302ce055c1c4838b065e09dc1a280d5040240a4602861901b9059e0c4808906623e2415f4163832a059c2a381970a92069c04281a302320d7c0cf80d502c608a411d8f77034908a606a819b0c261abc1c8840507720c240868e3482cf059c04281a282cf06541a088d70452076c0b342298662131c11481a5047f15dc06a422983b6065c00281a10336088e65480d4843b145c1f7408580360212106c60b0c3a11dc30785b883cf001c06f41d7800e04220e5c0ff122e183449541b1872e01e20afd06b1345057611480f282770d7c0da412d86be044a082c1a304160692058c8d71ab6205204ac59d0f3e235a042c0070205007e003815a801b00140d889f9000a0e9c00680050c12310400f8451010a01761008c3d01a9007e00f860900ba0ba417083070caa3c1410e9021031e08048a982230bce2e5c30e405d9882072a00fc00d0362001407781df075a0b84313876a801b00148d883a70c1200ec01985890b26007c329400583b60734002804900420c5c304800d07e2025428e805c812b0034010860907e2001402481610de24844018400d8c1200140828049062e02c402e80950c12118423880310d363a8400680091aea1d22082c02100020c5c304813b005a0064186885314ba057c57c91470ca6195c01d90a6809300043048049025902c6010851c812b0aec25587731d850176329865700ba0b7a002c3170c1210140e681d70162115c0d8861d000a194c30782e90fa603541d78371007605748148243062e0ec4304862f052a09dc0f382cb1bd60aec9388269228e2234106871905f5001620281b103ae073462c8609106a00140188291019d00860ed8b6300120c5c3048ec3012a0904329865705d235d42f985c5004200ec018925905aa450c959823e804335d400081050aaa1ea401084e304a909060778317012a2d8c0e68ec30482070c2584241801246146ba84b113063a848a191bb047f29d43a440959d86182404a8473000a00c44c19210812b075c7618c59012908f600380d8847708ec26a81a684772d8c00485610df61ac43e3810282cf06840d38167113908de02c80d51bc6065a03ac3b110fa0ec40b685a300e905b62ae91350f5103762f3861c81ab03540b6800706be037400d8a14846b0fcc8ce422987e6287a034c3f300d1089e1f9901e82c70fcc0b1407787e601da112c3f306b508861f9870c842f0fcc14f421587e61eea109c3f30e9d081e1f9850882170fcc08541f987e6223a0fbc3f30b7507ce1f9829283530fcc0d441ed87e60efa0f5c3f3244d07961f988c483c70fcc3ec41dd87e6222a0eac3f31155074e1f9836e83930fcc59141c187e62d720dfc3f3151906f61f98b52836f0fcc52141b587e629c20d5c3f315d9069e1f98af6834b0fcc4e341a387e628a20d0c3f31605067e1f98ab883370fcc58b419787e62c320cac3f311b9064e1f9890083230fcc50c418b87e6281a0bfc3f3146d05b61f98aea82b70fcc4c7414987e61e620a3c3f313a9)))) (q (q (ReplayFast.packedGroup 6 0x17a042c0410042075c25186331eee02ca02fc0051a4e027c25c805e80cb0014296813d041632947bb85ab07ba044432c8d27013e017e33e81e501ad00be0108171005e07dc032802102e2168402f81c0805f07b409e802f0b09017e010809700be021204bc13d00cb029c0c9405f80be025c2d080da80bf168415a402180ca017c01085e70c0e1acc31080050386478c12281c511fd008606a8005004201040fa8c3c813706840cb8a3f023901fe03f81b6810b06842d0819680cb03540208005004208ac0328c3c80bf001430e80d503b6017c0108085056a1d1409e40858082076c02f861d01aa001430c86ad069205b4113405f83b6188c0d4808503b606a406a805f0c3a010404d830f0c16329a04dcc3d0152045407c8632810b12bc0fb85ed21d101fe2968a3f031501ae0b180dc80cb0f9c0824063814a061a02fc05f03b6010430e809b00fe2324110405f8c3a0104002802103ea2e5a020c0fd000900be09e8563056900160518041005e001431780f300c6038c177805f0c76076c120406380be006c0ed802f048d010602f802f000200f2017c065005e018c17e85dd022d00be0208063005e01ac36481dd06620d14100803f097a3c642d38d2a805f03540208063000a00bc1248ca9040e184c0e486ad023215841a28201007d01060428063008204f2042c20b00c6001404286c904460722042c0d9010a036c25d80630422064c2b1844a810b04647b2406b81b2017c0ed823480cb00141ce8084808303641a08147042e2e7c15a400580be076c00281c91ca62a6c364400580c6394c035805f07d200140e680a30762137c10b8c6909b201041058203097e13040f180650e4202c2035c06b014615b2035c06b01b2018c09381f9173e070206cc1cd00bd028e000805e80c7076c02fc0e5044a028c0e8805f00c607ac80d807880bf03540e8861301ca006c06f80d900be407409940d98c2632240da40a3847a2052031c1710f3a039403180850355018e1af806302e2068c0c5406381e2006c03181e6810b1abc30980d480c703c403180850036001c77580d904020fac074406386e203c43ce80e50036018c0f983b480c7039400d819501460de40ab8063033a0d1c5c940f18322041c072c0e5102a03c407280f722b206da07bc35f01ca064407b81b501e21e740f88b8d04ee03a4100820b10ce04ca07bc0e5032200340b8825081e30fa440a80e58036001c109801b000e037c07280f1072e03dc08484631e3e14e454d815a81ef0cd40fe80d481cb006c00380d901be0e5c0a4800d0c1205e408480e5020603dc358837918b615740ab802b034e0022081c559014604a40ce815706f1039600d814b02060fac1bb827701d20804775870081bb05dc11d40a7832e07dc0be409787ce38ea03bc13b0315015e34e8007236224e430b402f80ae00340028077005d00fe01f81c5001900fe006803f060a0e841dc403f807e076c006403f801a00fc05383150eea03744278097019d0376006803f062a0372053c00d062a006401f8057014e037606780dd01c20ada06ec67d070a22dc00440a78056213c07080a6807f0034002803f024e003400285bf038100fe06a859d02cd00be0c987a101b5007e305802b08fd003602f80e5021a01d401f801b003e00346ca817302ea055c2448285050e0cdc5e6860902260614088834d04020aac10d802f01ba042a089c05702263aec06d40dd805623fc114847e807f03542ce803d007e12e4695403f80be0394086807510fa015c01e812d007a03742c1855d102a00fc249815704710376286881480eb017c072810d00ae02940b18131007a016403a823711ae044c03c80dd022213a427f907c826304c4072833702c60294276834d07ba0804074410d824a00ea072c0e502ae035402f800d021a122413b817f03f6067c006848904ee1a740fd8a93032e29f40b087b082ff017c34e804301ca055c06a800d021a122413b859d0c0a05fc0f2852a82ff130c290817e821b035401e810d0b3a34ac25e8814821b00f406a859d00be1a7453e8ef900ea01e2072c0d500be00346ca838b007a09dc086805901c9043602f8057001a365401e824b0bc2205202fc0d5044a184c086859d23561ab4215855d02ce092433e805f030d043611280d50b3a015c309860104ee094c01e812d03121abc1c8810d0715094e19b8166847b006c11e425186620d041af813303d6220a127c65b0b59092e1af81ea8493196c1978166848b181c63842418a5a128c2b6422b8f6203520d6c1ad226104fe7aa876b045618b444f4069832204fc152806883af02a47b2856c83a3269c06a4195832a05c40dec79d0d6106562a981a50ac2065400d801e832b154c0ca81a48347006c0eb41958ac221f20b8c0570a5d021e043823a827f0e5c0c841019cee175a07cc13d094604fa072c59d07be10bc77c81a080bf197c26181c1134e01e202bc1cf00be015c07c839101ca0a940ca40e581f203940e880870e1503e6072805702e20e2433e80f881cb015c0b88101034603941c541a380ae05c40d1837f1ff1068e06a81a502e20e3433e86710cf608ec004842b1f8a09046228fdf05ca178c30e405780be015c06a81bd000a00346ca803d048a10bc0d142458b3a09120dec0d500be06f4093819b085e1674127865d0ea906f602f80d50492) (q (ReplayFast.packedGroup 6 0x4a40bd8eea801f25d480d86c880070014008801b0016001c1678003003a1aec1a5867d007e259449d80411e66224c358855d001e00ac4ae8e2b093a3cc2020c00b1d62006c27f84d702aa0ce4795403f8016495c008401d8022000c0058007000200bc0a780451d5e3cd400282cf0036158c286896480230014001801b000e0b3c000802f12ea1b24008814f0a060112008c02f00161aec1a58eb1069e19f419d8eaf05fa006c79a8011001e069401588b31d5614dc0c1400f8012055c4904003800a00740078007059e002c017871d06b2054c6da814f00060d3c1a58c210cfa0cec41f8eab002208e445e872d1fea106454a401d800a006c0178007059e3abc41f84f512ca14344ba400f803604a4775800f09fe2212007c02f0016001c094803f01ea2e4c33e818106821c741ac81531b6a00740c78199001e0ecc0088ffe803b00743be8e66807f0d64760403d803601b200fc001003d00be00580050156000464686870a36000c1d380070cd60b3c00d82f900860fc44ad90911bce107c208908a804f36041ac8db8803f000c1d34011803615ac2b08974801f3abc004400b8006000400d800e80070014000801b066e00440139021005e452435d800314ea15a4167812102a20304075828f135644c490087f3003e0f1a001c003000a1aec0088699028a002a001c005005e009c008869d007a1a4c001813517560cdc8a486bb00a60044368800100361e5437a81ef0196122406182e902be023201ec02f08da11ac09b402f800a00f400886bb005e002c0a886988017009c008800108ea002c41483591e9e10747ad400b8022000423a800a807b00140088bab000a0cdc8a486bb00a6004434e8001095e1dac8af80c902d604fc3754027800a0cdc01386870821009e34e8050803300142f284108023001419b869d0002006c0039149003200bc01382cf22de00f44ad88110086114400880ca807b02dc002402f82821aea013c0190d760cdc8a4869d0002006c0908027005e02ac7ee81c722ee204401d8035117e44dc16f402f800a009c35d80010032011419b914900a611d400d802f221e48140608b6122c6001400086870af6104441f837309e6106c0d8908e805f001435d86d1066e4524000801922de114406481ef05a6009c090869d1fba233c0d680ef034e0b7c038841080230cdc3688179005e009c00c869d003620443d58609002100be19b91490002026417f4011800a1a1c017865301de0042017c0050d0e02e2013c005059e006419b91490d3a006c03983c707e21a1c30587eb102211ac22180b90ca500660a786ba8027001434c80050aaa1a9c1678027005e17ac8b1866f002600641fa84e51e220c346568374805f2044002802722c619bc00c84e50aae15543538f1106ea056405a8750804f001401380bb005e1a440038005059e058c0e584c30ad63c2c29583911272055c1c4832f192204e2017c0051012009e00285e9082200148b1866f0a9e17ac2aa84af0bd20b3c29983dd043213aa00cca7909ce1ffc7168019004e001434c891b0f0a0564134826b109d009e0029151095d00662738a791c5a13ac3ff8013004e0062008c411002204d2013c005168a1a9c05d8699004e0afc1678164804f193416c401989d600148b18687029a1e1200ad1630009004e450854f002e004c00a806f003200bc2758047226e009a017c8a1009613941174027800a006402a8053009a0b7c42784af0c9a1a4424740218e860012006c083010d00160108005008207c2002c01b0042001404a80d4800b0034002805d0e6500160108005005e16fc22a400d800a0034020807e801b0d040108077000b008402f800d074e00f4010805f001a001489b8069004e01d400d80590bee427a013c065007d0016002802d004e0872034c05f000a00840348313025e015c0214069894e00142aa85170366076402f8c5500ea0f0c06786210419017e020805f007a01a4105800501020354002802108aa145c2aa80a50ad60cb41168607094e08140ec83d720ad017e010815c807b073c0b8800500be00f4168807e807b0014268803c80ef115443e879d24ad01d603a817100ee02140e7807e810b008400381710036073c78f8109147e056a03bc07500bf00840b8879d0682073c02f4075800a010401083fd00ca00fc03a815d00d201dc0528163047e0104034865b0cba34aa040c517223229e408883dd049e0d12034c02100d101de010804108aa15ac261833101020352032c021008211541b8879d1e1600841b883a70f3a0014020845500ca145c03b855d0122047c1454077804206f2032c02100bf115492b887c808300140108007003645a478f821500820294891925702b50166010879c80833c2c07d403f804201da017c87d0043076c010803f03ca483a010c03f03ca00bc010811b05fa06fc2518960807f00bc0108041007e073406a808b066235f400280d5014a027c0888345024601ac21591ab0416031a01fc02f007e026c1f3822a807f043c4c18004805f00bc01f8059000900fe010800501aa017c01f81c1033630dc052403f81aa0104017803d0042017c0e08331007e30dc0cd403f83aa010401e800502c600fc1008345022230ac276405f800a184c356855d03ca018c21591aa805f00bc02080650b7e01040db82b5041616bc04283dd0222) (ReplayFast.packedGroup 6 0x9607780e705be006c070807b018600a4012801700da01cc3ed9201011600e43148078803700b489b809301da03840148025012a083c00d80e701de0b7c1ee8532812b024c07380ed0e2e1292049c06d00ae08ca005c00b027101ee00580a0800b01ec002408d80161032027c00b009d022e46d8004810f32340024085801624e2041ce3700090206719800480ff4544002407d9236001203ccf99000901de00588ce80eb002c15940738d220012038c51b000901be34c800480db1a1c002406b80162b7a034c00b00f1019e00580c480cb002c4a4405f80162ad202ec00b074d016600583ac80af17a4002405580160c92029c00b122501360058ae280931464002403180160e5c492401f800200c4024835f009a0e5c029801f0a59014e92b8a2a809b0014018835f009a00042c8839700a603fc01181cf0285014e018835f0002014c29681cf0045014e0028031072e00041af804d015a164428c805324ae42a452086b90c2a4392029c5071c5e2902026c03100020124020804d06be008a028c0070fa901360028519002604ac4aa84cb085a0dd2024c00b000a00c4003800106be01341cb892b0a06495c206851b191a1a1c498841100910136026804b8d9e140c025404d9c060012025ccbd01fd012620190ce8083001c33c4031801601040188078808300145fe800500920104026902700961a62026c01306aa0d648548f5703762ca2020c00b00820312025c04b00921c5c131825d04c2416c70b8fd3052e41fa020c00b0092010403c8411219e100c02690e50c561ae4173807c809b002c03c84bb009a495c3588adf0aba15ac0928598809b1aac730404b80160124020800712a60bd40278615204e43941ac83551eae42a40dd873c80930014005800100921a1c48d8c8d081a141c03c40498092002c00280790a0603140098507083e100c27b8adf191a06cc3378b2909d205346c24049800a002c03c8503018a004c0158041009238dc0d98b291e92002c1ac83572026426417280bc8093002c2838ae315be18542dc4047800a002c00082f9081901060058005000e00048af8079006245444a9859b080601042838503081a0314650802b02823d241ac85bc8083002c03c89530806433c888802b0d3e4302018c005001613fc28c81e9018900be34980048057004c888893280470014015802f0a2a00c441885eb0046001428a8555094e06cc71988310bd610b403386910a4608241414031808200c40494045800a14542ae856b08723e740314041800a002c01781ff008201e45208ce501fd0106002800b005e07fc0208a17089e284a020c005005e07fc2858ce0807b001428a84390a26018a018c02f090200c450a4035880617c486c4031800a3dfc1d186ac805f14b401785bf000a02b45208873000a164401e402f8a5a16fc011402b805600bc0188035143a384c07f40358a5a00d424e8007124d00d62d0852c806300bc01882f9000900c6002854f0a2a00c403d8a790cde19d401a869680630014015854f0a2a0f747888031011202941fd806b007614ca018c005005e153c28a8041036600ac2eb8030808300bc015858f0063002c002854f0a2a10b41c98439175600d42f8402f800a00c42a7851500561704646866f09ce44641ee83fb005e126471b855d007e384c7728a26807f288c24f8a58805f002c015802f0f02284c1cb86b11e1615740314031800a00ac28c9151031a14b42d0802f807a2902015c0050b2200148af80050d0e3234296818d0b42008a00fc011003e001c0008928803f001400d85c10a36246c00ec00b018a0d7c51a8ce514610046005835f0189003e00580c50002126a005c0050016007c05d84ff003a1b2478b800b0056007c018801d0d92003c0088b211672495c3068391080a274a00ec031005e00741f487b116b100be01784a3001e00f4251831e807b38bc07f402f800a00ac00f824300161b2401780bb09fe307a018c005070200ae002800f098a001c01e897501fe00ac28882f480570014003803d0022002c4b281cd115e046400780ff017613fc00081cb07d2384c304804909b225740a786d9006212f4015403d800a001c005800f002202ec27f803d003a25ac30f82f50e8e183448a403d800a001c00584c5017613fc0178fcf0d91007600280bb09fe07a2007c0051c06457c049801d000a001c0178e0300161314007402f83b60734008800b07621b2408c88d48023001400084c50a5a00f40208011003a2902008c0050002004400580bb09fe00bc01f9157143501061c08004807f001426280010a5a12740028001098a14b405d84ff20f500f60038005005e002c05d84ff000224ac8ab8928805f0044000800b017d008e003892a803f131400240118002034c00280110c0e000400f84c50a59007e002800b000228ac05d84ff22be28c43a389a1187e24a42f588b88023001400084c50a5a004400ec005094602ec27f858680230014000800b017613fc52081e91469002e0b78004800736041ab8de88003007c00081af004600060028001000e002c017801b059e000c008804f0156015c0a7834f103a36946c180c305ce11448af84b705ea00f400e803f078e0fc413d87ea807f417c84a8631211d00f66f98dd50c6237b200ec419084642ac2e690988023000c000802f09fe00f406180cd03be))) (q (ReplayFast.packedGroup 5 0x4014800b0806003403780870cde0064003864d00a9001e0e78007001e00a40048503002e004c27484e7038e2ca448c878d003a3a6414e821f1f9100762b5804507f60272004c007009e405483a82c521ae15c42b585730b2a027400480af176e3a5c02d829d004e1c7c7e340198b1e0012006c0290016100c208808d0a0e158c027800d21360d5480a4005803600540018001000e00a4007800b0806001404685070ac6087c00684111f8e426c1058030800b000400180290016100c0038015001e007c0378087039e19ac00c84270a06005c015800500460ce410f820b1b4500660e7800b0806003c2f8821f0b36010c00c8c81002e00ac011820b1f8d0066003801c802b000c000801b000e00a4005802100de006400a84030ce2009401980170a060fa401690bb0aba08141f840338042005433580010006006c03780190ce20094030866f0052001c0098ca109ce00ec0a0833900ba02141458075080d00b686b802d00ba021484d402d82020432012c00b0052100c003808d0a0e158c86b800d0af6426c0dc83890109008600080030036002c0148021082200d2005c0070015008600180010052141c023401d80ca001c1af8926802f0104033400f80a60d7c487400da2ce1cba001c07d00fe0004001800f002600ac01c8017039e071c04381d90cde19ac273801d007a003403a80cf003e00cc009800d09ce00f41ee8037223205340e7841d090e00841ff802503a6384401682f7007e35b4226835f00bd00b616082430892087421a81e104621cd44208dbe803b004c2eb8083005a1ba200bc06f00fa003c015800300fe00044308eaf003e007486b80170ad601a41af8872802f004c052809100c62e440b4801700ed007601c802b083a10540108037003a0f6c0a68269011215ac15640398026023a019cf4b06ae0d6484d901505ca0162010c415080600da00ec52d09462962007c07d000201fc00e86cf000701f403f8001000606bc010801f10c20204019803707d2003a010c04d0a0600e4040801c800701f403f80010042007c213841b009a140c208801d002600e40e3808703b2020c33785d7223200340a680cf1b02000c1ac82e51b7100e62838038809b108401b40398a5a00e41af8ced00d500e61af804c806f1e0407f402180fa01fc0008499006e03fc7178020806f01fc43080870cd619bc03e80ef01a210ec0008503003a00b427340338a060072016c46d0065009611d803707f50086034835f1481006e010805700e6204200bc02d226e039c0778017004a0f3200bc0ef01ce0b7c900802501de039c16f801b01c201ec0168017049a17c2014c05100d1) (q (ReplayFast.packedGroup 1 0xc36480670002004475d8a2a80070124001400780da001c02b802e800f000c024800309fe000400b81e9005100160388003800a006c20880150006) (ReplayFast.packedGroup 0 0x3804b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39783 : (runProg 6 (evenMask 217) (s39783,get4 s39783 0) p39783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h50 h52 h54 h63 h64 h76 h80 h91 h94 h100 h103 h107 h114 h117 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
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
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39783 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4414,(R Z7603 u52 52),(R u1 Z5 1)⟩,⟨Z864,Z5332,Z864,Z864⟩,⟨(R u36 Z1771 36),Z6124,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6862,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4659 u117 117),Z7727,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,(R Z5547 u117 117),Z1047,Z1047⟩,⟨Z1975,Z6400,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6988,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z5040,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1207,(R Z5722 u107 107),Z1207,Z1207⟩,⟨Z2243,Z6600,Z2243,Z2243⟩,⟨Z3498,Z7209,Z3498,Z3498⟩⟩,⟨⟨Z652,Z5167,Z652,Z652⟩,⟨Z1485,(R Z5864 u117 117),Z1485,Z1485⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6757,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z4136,Z7364,Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4518 u107 107),Z7620,(R u65 Z27 65)⟩,⟨(R Z913 u114 114),Z5366,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1829 36),Z6184,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2858,(R Z6879 u52 52),Z2858,Z2858⟩⟩,⟨⟨Z292,(R Z4712 u117 117),Z7781,Z292⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5577 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2044,(R Z6444 u52 52),Z2044,Z2044⟩,⟨(R u126 Z3198 126),(R Z7025 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z469 76),Z5070,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1228,(R Z5758 u107 107),Z1228,Z1228⟩,⟨Z2306,Z6638,Z2306,Z2306⟩,⟨Z3582,Z7243,Z3582,Z3582⟩⟩,⟨⟨(R u7 Z716 7),Z5198,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1581,Z5986,Z1581,Z1581⟩,⟨(R u57 Z2521 57),Z6798,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z4214,Z7497,Z4214,Z4214⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4564,Z7656,(R u1 Z43 1)⟩,⟨(R Z969 u91 91),(R Z5387 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1920 u103 103) u117 117),Z6232,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2910,Z6897,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z320 71),Z4935,Z7808,(R u71 Z320 71)⟩,⟨Z1129,Z5612,Z1129,Z1129⟩,⟨(R u57 Z2093 57),(R Z6486 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3325,Z7098,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5110,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1288,Z5786,Z1288,Z1288⟩,⟨Z2345,Z6680,Z2345,Z2345⟩,⟨Z3818,Z7268,Z3818,Z3818⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z5258,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u1 Z1672 1),(R Z6022 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2642,Z6815,Z2642,Z2642⟩,⟨Z4262,Z7541,Z4262,Z4262⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4606 u107 107) u117 117),Z7699,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1003,Z5415,Z1003,Z1003⟩,⟨Z1954,Z6352,Z1954,Z1954⟩,⟨(R u121 Z2949 121),Z6931,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5014,Z7843,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1169 71),(R Z5634 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2163,(R Z6528 u52 52),Z2163,Z2163⟩,⟨Z3390,Z7148,Z3390,Z3390⟩⟩,⟨⟨Z615,(R Z5144 u117 117),Z615,Z615⟩,⟨(R u28 (R u27 Z1396 27) 28),(R Z5819 u117 117),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R u63 Z2404 63),Z6718,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z4080,Z7289,Z4080,Z4080⟩⟩,⟨⟨Z811,(R Z5283 u107 107),Z811,Z811⟩,⟨Z1717,Z6068,Z1717,Z1717⟩,⟨Z2664,Z6836,Z2664,Z2664⟩,⟨Z4369,Z7575,Z4369,Z4369⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4434 u107 107),Z7607,(R u1 Z15 1)⟩,⟨(R u50 Z879 50),Z5341,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1791,Z6138,Z1791,Z1791⟩,⟨(R u126 Z2813 126),Z6866,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z247,Z4666,(R Z7732 u52 52),Z247⟩,⟨Z1060,(R Z5552 u107 107),Z1060,Z1060⟩,⟨(R u7 Z1986 7),Z6416,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7005,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5051 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1213,Z5733,Z1213,Z1213⟩,⟨Z2248,Z6610,Z2248,Z2248⟩,⟨Z3505,Z7221,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5173,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1496 u94 94),Z5956,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u80 Z2484 80),Z6761,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z4170,Z7377,Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4528,Z7624,(R u65 Z31 65)⟩,⟨(R u27 Z926 27),Z5371,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R (R (R u36 Z1844 36) u52 52) u164 164),Z6202,(R (R (R u36 Z1844 36) u52 52) u164 164),(R (R (R u36 Z1844 36) u52 52) u164 164)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6883 u52 52),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z296,Z4723,Z7787,Z296⟩,⟨Z1105,(R Z5582 u117 117),Z1105,Z1105⟩,⟨Z2071,Z6460,Z2071,Z2071⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7034 u52 52),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u76 Z478 76),Z5078,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1232,(R Z5764 u117 117),Z1232,Z1232⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6646 u52 52),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3613,Z7247,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z723 7),Z5206,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5998,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),Z6802,(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4224,Z7508,Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4582,Z7662,(R u65 Z64 65)⟩,⟨Z973,(R Z5393 u117 117),Z973,Z973⟩,⟨Z1924,Z6252,Z1924,Z1924⟩,⟨Z2917,Z6901,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z327 71),(R Z4948 u117 117),(R Z7813 u52 52),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z5617 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6502,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,(R Z7105 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5116,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5793 u107 107),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2380 126),Z6688,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3825,Z7273,Z3825,Z3825⟩⟩,⟨⟨(R u80 Z794 80),(R Z5268 u107 107),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1689 65),Z6030,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,Z6821,Z2647,Z2647⟩,⟨Z4275,Z7549,Z4275,Z4275⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4623,Z7705,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1012,Z5514,Z1012,Z1012⟩,⟨Z1960,Z6368,Z1960,Z1960⟩,⟨(R u121 Z2953 121),Z6963,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5022 u107 107),(R Z7848 u52 52),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z5647 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,Z6572,Z2185,Z2185⟩,⟨Z3422,Z7158,Z3422,Z3422⟩⟩,⟨⟨Z625,Z5150,Z625,Z625⟩,⟨(R u28 (R u27 Z1403 27) 28),Z5829,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨Z2412,Z6725,Z2412,Z2412⟩,⟨(R Z4087 u107 107),Z7321,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨(R u1 Z828 1),Z5290,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u50 (R u36 Z1726 36) 50),Z6080,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨Z2701,Z6849,Z2701,Z2701⟩,⟨Z4383,Z7581,Z4383,Z4383⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4450,Z7612,(R u65 Z19 65)⟩,⟨Z892,Z5345,Z892,Z892⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6150,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨Z2826,Z6870,Z2826,Z2826⟩⟩,⟨⟨Z269,(R Z4695 u117 117),Z7772,Z269⟩,⟨(R Z1074 u117 117),Z5561,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1993 7),Z6424,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3118 u128 128),Z7011,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z440,Z5059,Z440,Z440⟩,⟨Z1220,Z5744,Z1220,Z1220⟩,⟨(R u36 Z2256 36),Z6620,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3521,Z7226,Z3521,Z3521⟩⟩,⟨⟨(R u80 Z682 80),(R Z5183 u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1553,Z5964,Z1553,Z1553⟩,⟨Z2491,Z6768,Z2491,Z2491⟩,⟨Z4178,(R Z7393 u52 52),Z4178,Z4178⟩⟩⟩,⟨⟨⟨Z35,Z4546,Z7629,Z35⟩,⟨Z944,Z5377,Z944,Z944⟩,⟨Z1885,Z6210,Z1885,Z1885⟩,⟨Z2888,Z6888,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z304 7),Z4913,(R Z7792 u52 52),(R u7 Z304 7)⟩,⟨Z1115,Z5600,Z1115,Z1115⟩,⟨(R (R Z2078 u100 100) u103 103),Z6468,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z7044,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z482 76),Z5083,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5770 u117 117),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z2321 u61 61) u173 173),Z6654,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3661,Z7260,Z3661,Z3661⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5230,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1606,Z6006,Z1606,Z1606⟩,⟨Z2613,Z6806,Z2613,Z2613⟩,⟨Z4236,Z7519,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4591 u107 107),Z7673,(R u65 Z68 65)⟩,⟨(R u28 Z981 28),(R Z5399 u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1937,Z6270,Z1937,Z1937⟩,⟨(R Z2926 u128 128),Z6909,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z334,Z4980,Z7824,Z334⟩,⟨(R u7 Z1146 7),(R Z5622 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u107 107),Z6510,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3373,Z7127,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z587 76),Z5120,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 (R u27 Z1343 27) 28),(R Z5799 u107 107),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R u126 Z2388 126),Z6698,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3918,Z7278,Z3918,Z3918⟩⟩,⟨⟨(R u80 Z798 80),(R Z5273 u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1698 65),Z6040,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z6825,Z2655,Z2655⟩,⟨Z4286,Z7556,Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4633 u117 117),Z7712,(R u76 Z181 76)⟩,⟨(R Z1020 u92 92),Z5519,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1965,Z6376,Z1965,Z1965⟩,⟨(R u121 Z2957 121),Z6973,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5027 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1197,Z5710,Z1197,Z1197⟩,⟨Z2193,Z6580,Z2193,Z2193⟩,⟨Z3441,Z7167,Z3441,Z3441⟩⟩,⟨⟨Z635,Z5155,Z635,Z635⟩,⟨Z1447,Z5835,Z1447,Z1447⟩,⟨(R u63 Z2418 63),Z6735,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨(R Z4106 u117 117),Z7326,(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩,⟨⟨(R u65 Z845 65),Z5296,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6092,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z6854 u52 52),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4390,Z7585,Z4390,Z4390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4462,(R Z7616 u52 52),(R u65 Z23 65)⟩,⟨Z904,Z5350,Z904,Z904⟩,⟨(R u36 Z1822 36),Z6166,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2836 63),Z6875,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z286,Z4704,Z7777,Z286⟩,⟨Z1079,Z5567,Z1079,Z1079⟩,⟨Z2030,Z6432,Z2030,Z2030⟩,⟨(R (R Z3123 u92 92) u128 128),Z7019,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z459,Z5065,Z459,Z459⟩,⟨Z1224,(R Z5753 u107 107),Z1224,Z1224⟩,⟨(R u76 Z2284 76),Z6628,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3546,Z7234,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z693 80),(R Z5188 u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u63 Z1563 63),Z5978,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2501 u128 128),(R Z6777 u52 52),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z4184,Z7493,Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4556 u107 107),Z7639,(R u1 Z39 1)⟩,⟨(R Z964 u91 91),(R Z5382 u107 107),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1895,Z6218,Z1895,Z1895⟩,⟨(R (R (R Z2903 u52 52) u64 64) u184 184),Z6893,(R (R (R Z2903 u52 52) u64 64) u184 184),(R (R (R Z2903 u52 52) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z316 7),Z4926,Z7798,(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),Z5606,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z6476,Z2083,Z2083⟩,⟨Z3320,Z7088,Z3320,Z3320⟩⟩,⟨⟨Z491,Z5102,Z491,Z491⟩,⟨(R u121 Z1270 121),Z5780,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2332,Z6672,Z2332,Z2332⟩,⟨Z3670,Z7264,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z746 71),Z5239,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6014,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),Z6811,(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩,⟨Z4247,Z7534,Z4247,Z4247⟩⟩⟩,⟨⟨⟨Z88,(R Z4596 u107 107),Z7677,Z88⟩,⟨Z997,Z5409,Z997,Z997⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6284,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),Z6923,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4989,(R Z7828 u52 52),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z5628 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6518,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3382,Z7142,Z3382,Z3382⟩⟩,⟨⟨Z602,Z5125,Z602,Z602⟩,⟨(R u28 (R u27 Z1349 27) 28),(R (R Z5811 u107 107) u117 117),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u126 Z2394 126),(R Z6710 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z4067,Z7284,Z4067,Z4067⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5278 u107 107),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u65 Z1704 65),Z6052,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,Z6832,Z2660,Z2660⟩,⟨Z4305,(R Z7564 u52 52),Z4305,Z4305⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4643,Z7717,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R Z5538 u117 117),Z1032,Z1032⟩,⟨Z1971,Z6386,Z1971,Z1971⟩,⟨(R u121 Z2961 121),Z6979,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z5034,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1203,(R Z5717 u107 107),Z1203,Z1203⟩,⟨Z2207,Z6592,Z2207,Z2207⟩,⟨Z3447,Z7182,Z3447,Z3447⟩⟩,⟨⟨Z647,(R (R Z5161 u107 107) u117 117),Z647,Z647⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5847 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6751,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z4116,Z7337,Z4116,Z4116⟩⟩,⟨⟨(R u65 Z853 65),(R Z5307 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1763 u114 114),Z6104,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2731,Z6858,Z2731,Z2731⟩,⟨(R Z4407 u117 117),Z7599,(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4415,Z7604,(R u1 Z6 1)⟩,⟨(R u50 Z871 50),Z5333,(R u50 Z871 50),(R u50 Z871 50)⟩,⟨(R u36 Z1773 36),Z6128,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6863,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4660 u117 117),(R Z7728 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,Z5548,Z1049,Z1049⟩,⟨Z1976,Z6404,Z1976,Z1976⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7001,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5047 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1209,(R Z5723 u107 107),Z1209,Z1209⟩,⟨(R u36 Z2244 36),Z6602,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3500,(R Z7213 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z657,(R Z5168 u117 117),Z657,Z657⟩,⟨Z1487,Z5866,Z1487,Z1487⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z6758,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z4150,Z7365,Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4520 u107 107),(R Z7621 u52 52),(R u65 Z28 65)⟩,⟨(R Z914 u114 114),Z5368,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1831 36),Z6188,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6880,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z293,(R Z4715 u117 117),Z7782,Z293⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5578,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2047 36),Z6446,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 Z3204 126),Z7026,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z470 76),Z5071,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1229,(R Z5759 u107 107),Z1229,Z1229⟩,⟨Z2308,Z6640,Z2308,Z2308⟩,⟨Z3583,Z7244,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z719 7),Z5201,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1582,Z5988,Z1582,Z1582⟩,⟨(R u121 Z2547 121),Z6799,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4216,Z7498,Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4570,(R Z7658 u52 52),(R u1 Z44 1)⟩,⟨Z970,(R Z5388 u107 107),Z970,Z970⟩,⟨(R (R Z1921 u103 103) u117 117),Z6240,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z2911,Z6898,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z321 71),Z4941,Z7809,(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5613 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),(R Z6488 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,Z7101,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z574 76),(R Z5111 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1302 28),(R Z5789 u107 107),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2346,(R Z6682 u52 52),Z2346,Z2346⟩,⟨Z3820,Z7269,Z3820,Z3820⟩⟩,⟨⟨(R u80 Z787 80),Z5263,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u1 Z1677 1),(R Z6024 u52 52),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2644,(R Z6816 u52 52),Z2644,Z2644⟩,⟨Z4271,Z7542,Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4608 u107 107) u117 117),Z7700,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1006,Z5511,Z1006,Z1006⟩,⟨Z1956,Z6356,Z1956,Z1956⟩,⟨(R u121 Z2950 121),Z6955,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5017 u117 117),(R Z7844 u52 52),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5635,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2173,Z6530,Z2173,Z2173⟩,⟨Z3412,Z7149,Z3412,Z3412⟩⟩,⟨⟨Z620,Z5146,Z620,Z620⟩,⟨(R u28 (R u27 Z1398 27) 28),Z5820,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u63 Z2407 63),Z6720,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z4083,(R Z7292 u52 52),Z4083,Z4083⟩⟩,⟨⟨(R u1 Z814 1),Z5285,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u50 Z1720 50),Z6070,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2665,(R Z6837 u52 52),Z2665,Z2665⟩,⟨Z4371,(R Z7576 u52 52),Z4371,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4435 u107 107),Z7608,(R u1 Z16 1)⟩,⟨(R u50 Z882 50),Z5342,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6142,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u126 Z2818 126),(R Z6867 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z265,Z4668,Z7769,Z265⟩,⟨Z1070,(R Z5554 u107 107),Z1070,Z1070⟩,⟨(R u7 Z1987 7),Z6418,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,Z7006,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z430 65),(R Z5052 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1215,(R Z5734 u117 117),Z1215,Z1215⟩,⟨(R u36 Z2250 36),Z6612,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3506,Z7223,Z3506,Z3506⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5174 u117 117),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1497 u94 94),Z5958,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2485,(R Z6762 u52 52),Z2485,Z2485⟩,⟨Z4172,Z7383,Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4539 u117 117),(R Z7625 u52 52),(R u65 Z32 65)⟩,⟨(R u27 Z932 27),(R Z5373 u107 107),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1871,Z6204,Z1871,Z1871⟩,⟨(R (R Z2876 u103 103) u127 127),Z6884,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z297,Z4724,(R Z7789 u52 52),Z297⟩,⟨Z1108,Z5584,Z1108,Z1108⟩,⟨Z2072,Z6462,Z2072,Z2072⟩,⟨(R u63 Z3231 63),Z7040,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z479 76),(R Z5079 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1233,Z5765,Z1233,Z1233⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6648 u52 52),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3642,Z7257,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z725 7),Z5222,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1603 u127 127),Z6000,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),Z6803,(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4228,Z7516,Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4583,Z7667,(R u65 Z65 65)⟩,⟨(R u28 Z975 28),Z5394,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1925,Z6260,Z1925,Z1925⟩,⟨Z2920,Z6904,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z328 71),Z4950,(R Z7817 u52 52),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z5618 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6504,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,Z7107,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z581 76),Z5117,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5794 u107 107),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2382 126),Z6690,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3854,Z7274,Z3854,Z3854⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z5269,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u65 Z1692 65),Z6032,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2648,Z6822,Z2648,Z2648⟩,⟨(R Z4278 u107 107),Z7552,(R Z4278 u107 107),(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨Z141,Z4624,Z7706,Z141⟩,⟨Z1015,Z5516,Z1015,Z1015⟩,⟨Z1961,Z6370,Z1961,Z1961⟩,⟨(R u121 Z2954 121),Z6965,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5024 u107 107),(R Z7851 u52 52),(R u71 Z367 71)⟩,⟨Z1182,(R Z5648 u117 117),Z1182,Z1182⟩,⟨Z2186,Z6574,Z2186,Z2186⟩,⟨Z3424,Z7159,Z3424,Z3424⟩⟩,⟨⟨Z628,Z5152,Z628,Z628⟩,⟨(R u28 Z1405 28),Z5830,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u63 Z2413 63),Z6726,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R Z4088 u107 107),Z7323,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨(R u1 Z830 1),Z5293,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u50 Z1729 50),Z6082,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2710,Z6850,Z2710,Z2710⟩,⟨Z4384,Z7582,Z4384,Z4384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4453 u117 117),Z7613,(R u65 Z20 65)⟩,⟨Z895,Z5347,Z895,Z895⟩,⟨(R (R Z1817 u103 103) u107 107),Z6154,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u63 Z2827 63),Z6871,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z270,Z4698,(R Z7774 u52 52),Z270⟩,⟨(R Z1075 u117 117),(R Z5562 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1995 7),Z6426,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7012,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z447,Z5060,Z447,Z447⟩,⟨Z1221,Z5745,Z1221,Z1221⟩,⟨(R u36 Z2259 36),(R Z6622 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3522,Z7227,Z3522,Z3522⟩⟩,⟨⟨Z683,Z5184,Z683,Z683⟩,⟨(R u27 Z1554 27),Z5968,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u80 Z2493 80),Z6772,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z4180,(R Z7395 u52 52),Z4180,Z4180⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4548,(R Z7630 u52 52),(R u1 Z36 1)⟩,⟨Z947,(R Z5378 u117 117),Z947,Z947⟩,⟨Z1888,Z6212,Z1888,Z1888⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z6889,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z305 7),Z4914,Z7793,(R u7 Z305 7)⟩,⟨Z1118,Z5601,Z1118,Z1118⟩,⟨(R (R Z2079 u100 100) u103 103),Z6470,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3317,Z7047,Z3317,Z3317⟩⟩,⟨⟨Z483,(R Z5084 u117 117),Z483,Z483⟩,⟨(R u57 Z1242 57),Z5771,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2323,Z6656,Z2323,Z2323⟩,⟨Z3663,Z7261,Z3663,Z3663⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5231 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u28 Z1611 28),Z6008,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2626,Z6807,Z2626,Z2626⟩,⟨(R Z4239 u117 117),(R Z7520 u52 52),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4592 u107 107),Z7674,(R u65 Z69 65)⟩,⟨Z982,Z5400,Z982,Z982⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6272,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R Z2928 u128 128),Z6910,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4983,(R Z7825 u52 52),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5623 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z6512,Z2136,Z2136⟩,⟨Z3375,Z7137,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5122,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u28 (R u27 Z1344 27) 28),(R Z5800 u107 107),(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R u126 Z2390 126),Z6700,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z4051,Z7279,Z4051,Z4051⟩⟩,⟨⟨(R u80 Z799 80),Z5274,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1700 65),Z6046,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,(R Z6827 u52 52),Z2656,Z2656⟩,⟨Z4294,Z7557,Z4294,Z4294⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4634 u117 117),Z7713,(R u76 Z184 76)⟩,⟨(R Z1021 u92 92),Z5532,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1966,Z6380,Z1966,Z1966⟩,⟨(R u121 Z2958 121),Z6975,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,Z5029,Z387,Z387⟩,⟨Z1198,(R Z5713 u117 117),Z1198,Z1198⟩,⟨Z2194,Z6584,Z2194,Z2194⟩,⟨Z3443,(R Z7168 u52 52),Z3443,Z3443⟩⟩,⟨⟨Z641,(R Z5157 u107 107),Z641,Z641⟩,⟨Z1461,(R Z5843 u117 117),Z1461,Z1461⟩,⟨(R u63 Z2420 63),Z6741,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨(R Z4108 u117 117),Z7329,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5303 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1760 u100 100),(R Z6094 u52 52),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6855,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z4392,(R Z7586 u52 52),Z4392,Z4392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4463,Z7617,(R u65 Z24 65)⟩,⟨Z907,Z5363,Z907,Z907⟩,⟨(R u36 Z1823 36),Z6168,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u63 Z2839 63),(R Z6876 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z287,(R Z4709 u117 117),Z7778,Z287⟩,⟨Z1082,(R Z5568 u117 117),Z1082,Z1082⟩,⟨Z2033,Z6434,Z2033,Z2033⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7022,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),Z5066,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1225,(R Z5754 u107 107),Z1225,Z1225⟩,⟨(R u76 Z2287 76),Z6632,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3547,Z7239,Z3547,Z3547⟩⟩,⟨⟨Z696,Z5190,Z696,Z696⟩,⟨(R u27 Z1565 27),Z5980,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z6778,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z4192,Z7494,Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4559,Z7652,(R u1 Z40 1)⟩,⟨Z966,(R Z5383 u107 107),Z966,Z966⟩,⟨Z1897,Z6220,Z1897,Z1897⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z6894,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z317 7),Z4927,Z7799,(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),(R Z5608 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),Z6478,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,Z7089,Z3321,Z3321⟩⟩,⟨⟨Z493,(R Z5106 u107 107),Z493,Z493⟩,⟨(R u121 Z1271 121),Z5781,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2336,Z6674,Z2336,Z2336⟩,⟨Z3690,Z7265,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z748 71),(R Z5243 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z6016,Z1659,Z1659⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),Z6812,(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩,⟨Z4248,Z7535,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4602 u107 107),Z7678,(R u7 (R u1 Z89 1) 7)⟩,⟨Z999,Z5410,Z999,Z999⟩,⟨Z1951,(R Z6288 u52 52),Z1951,Z1951⟩,⟨(R u57 Z2946 57),Z6926,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5008 u117 117),Z7829,(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z5629,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6520,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3384,Z7145,Z3384,Z3384⟩⟩,⟨⟨Z606,Z5138,Z606,Z606⟩,⟨(R u27 Z1352 27),(R (R Z5812 u107 107) u117 117),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2396,(R Z6712 u52 52),Z2396,Z2396⟩,⟨Z4068,(R Z7285 u52 52),Z4068,Z4068⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5280 u107 107),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1706,Z6056,Z1706,Z1706⟩,⟨Z2661,Z6833,Z2661,Z2661⟩,⟨Z4306,(R Z7566 u52 52),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4644,Z7718,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,Z5540,Z1038,Z1038⟩,⟨Z1972,Z6392,Z1972,Z1972⟩,⟨(R u121 Z2962 121),Z6981,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z404 1),Z5037,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1204,(R Z5718 u107 107),Z1204,Z1204⟩,⟨(R (R Z2210 u59 59) u171 171),(R Z6594 u52 52),(R (R Z2210 u59 59) u171 171),(R (R Z2210 u59 59) u171 171)⟩,⟨Z3488,Z7185,Z3488,Z3488⟩⟩,⟨⟨Z649,(R Z5162 u107 107),Z649,Z649⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5848 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6753,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z4121,Z7338,Z4121,Z4121⟩⟩,⟨⟨(R u65 Z854 65),(R Z5308 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6108,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2735,Z6859,Z2735,Z2735⟩,⟨(R Z4408 u117 117),Z7600,(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4416,Z7605,(R u1 Z10 1)⟩,⟨(R u50 Z873 50),(R Z5336 u117 117),(R u50 Z873 50),(R u50 Z873 50)⟩,⟨Z1777,Z6134,Z1777,Z1777⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6864,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4662,Z7729,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,Z5549,Z1051,Z1051⟩,⟨(R u7 Z1981 7),Z6406,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7003,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z5048,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,Z5725,Z1210,Z1210⟩,⟨Z2245,Z6604,Z2245,Z2245⟩,⟨Z3501,Z7218,Z3501,Z3501⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5169,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1490,(R Z5869 u117 117),Z1490,Z1490⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6759,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,⟨(R Z4154 u107 107),Z7367,(R Z4154 u107 107),(R Z4154 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4523,Z7622,(R u65 Z29 65)⟩,⟨(R Z915 u114 114),(R Z5369 u117 117),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1833 36),Z6192,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6881 u52 52),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z294,(R Z4716 u117 117),Z7783,Z294⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5579,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2054,Z6448,Z2054,Z2054⟩,⟨(R u126 Z3205 126),Z7027,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z472,Z5075,Z472,Z472⟩,⟨Z1230,Z5761,Z1230,Z1230⟩,⟨Z2310,Z6642,Z2310,Z2310⟩,⟨Z3585,Z7245,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z720 7),Z5203,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1600 u91 91),Z5994,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2548 121),Z6800,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4220 u107 107),(R Z7499 u52 52),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4574 u117 117),Z7659,(R u65 Z62 65)⟩,⟨Z971,Z5390,Z971,Z971⟩,⟨(R Z1922 u117 117),Z6244,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2914,(R Z6899 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z324 71),Z4942,(R Z7810 u52 52),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z5614,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),Z6492,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3351,Z7102,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z576 76),Z5112,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z5791 u107 107),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨Z2347,(R Z6684 u52 52),Z2347,Z2347⟩,⟨Z3821,(R Z7270 u52 52),Z3821,Z3821⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5264 u117 117),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u1 Z1678 1),Z6026,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2645,Z6817,Z2645,Z2645⟩,⟨Z4272,Z7546,Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4610 u107 107),Z7701,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1008,(R Z5512 u107 107),Z1008,Z1008⟩,⟨Z1957,Z6358,Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z6960,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),Z5019,Z7845,(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5636,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,Z6532,Z2180,Z2180⟩,⟨Z3413,Z7151,Z3413,Z3413⟩⟩,⟨⟨Z621,(R Z5148 u107 107),Z621,Z621⟩,⟨(R u28 (R u27 Z1399 27) 28),Z5821,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2408,Z6723,Z2408,Z2408⟩,⟨Z4084,Z7314,Z4084,Z4084⟩⟩,⟨⟨(R u1 Z817 1),Z5287,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1723 36),Z6074,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2697,Z6838,Z2697,Z2697⟩,⟨Z4379,Z7579,Z4379,Z4379⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4436 u107 107),Z7609,(R u1 Z17 1)⟩,⟨Z885,(R Z5343 u107 107),Z885,Z885⟩,⟨(R (R Z1814 u100 100) u103 103),Z6146,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6868,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩⟩,⟨⟨Z267,(R Z4693 u117 117),Z7770,Z267⟩,⟨(R Z1072 u117 117),(R Z5557 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),Z6420,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64) u188 188),Z7009,(R (R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z431 65),Z5054,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1217,Z5736,Z1217,Z1217⟩,⟨(R u36 Z2253 36),Z6614,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3517,Z7224,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z679 80),Z5175,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1498 u94 94),Z5960,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u80 Z2487 80),Z6763,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨(R Z4174 u117 117),Z7384,(R Z4174 u117 117),(R Z4174 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4543,Z7627,(R u65 Z33 65)⟩,⟨(R u27 Z935 27),Z5374,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1876,Z6206,Z1876,Z1876⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6885,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z298,Z4908,Z7790,Z298⟩,⟨Z1109,Z5598,Z1109,Z1109⟩,⟨Z2076,Z6464,Z2076,Z2076⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z7041,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z480 76),Z5080,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1234,Z5766,Z1234,Z1234⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6650,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3645,Z7258,Z3645,Z3645⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5224,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6002,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),(R Z6804 u52 52),(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178)⟩,⟨Z4233,Z7517,Z4233,Z4233⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4584,Z7668,(R u65 Z66 65)⟩,⟨Z976,Z5395,Z976,Z976⟩,⟨Z1928,Z6264,Z1928,Z1928⟩,⟨Z2923,Z6905,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z330 71),(R Z4975 u117 117),Z7822,(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R Z5620 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z6506,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,Z7112,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5118 u107 107),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1339 u94 94),(R Z5797 u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2384 126),Z6692,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3866,Z7275,Z3866,Z3866⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5270,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u65 Z1694 65),Z6034,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,Z6823,Z2649,Z2649⟩,⟨(R Z4279 u107 107),Z7553,(R Z4279 u107 107),(R Z4279 u107 107)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4630,Z7707,(R u36 Z160 36)⟩,⟨(R Z1017 u92 92),(R Z5517 u117 117),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1962,Z6372,Z1962,Z1962⟩,⟨(R u121 Z2955 121),Z6968,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5025 u107 107) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1193,Z5650,Z1193,Z1193⟩,⟨Z2187,Z6576,Z2187,Z2187⟩,⟨Z3425,Z7163,Z3425,Z3425⟩⟩,⟨⟨Z629,(R Z5153 u117 117),Z629,Z629⟩,⟨(R u28 Z1407 28),(R Z5832 u117 117),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u63 Z2415 63),Z6727,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z4094,Z7324,Z4094,Z4094⟩⟩,⟨⟨(R u65 Z840 65),(R Z5294 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,Z6084,Z1743,Z1743⟩,⟨(R (R Z2713 u100 100) u114 114),Z6851,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨(R Z4387 u107 107),Z7583,(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4454 u117 117),Z7614,(R u65 Z21 65)⟩,⟨Z901,(R Z5348 u117 117),Z901,Z901⟩,⟨(R u36 Z1819 36),Z6158,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z2830 63),Z6873,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z272,Z4700,Z7775,Z272⟩,⟨Z1076,Z5563,Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6428,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7016,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z457,Z5063,Z457,Z457⟩,⟨Z1222,(R Z5748 u117 117),Z1222,Z1222⟩,⟨Z2280,(R Z6624 u52 52),Z2280,Z2280⟩,⟨Z3524,Z7229,Z3524,Z3524⟩⟩,⟨⟨Z687,Z5185,Z687,Z687⟩,⟨(R u63 Z1557 63),Z5974,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u80 Z2495 80),Z6773,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z4182,Z7490,Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4554 u107 107),(R Z7632 u52 52),(R u1 Z37 1)⟩,⟨Z950,Z5379,Z950,Z950⟩,⟨Z1893,Z6214,Z1893,Z1893⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z6890,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z306 7),Z4916,Z7795,(R u7 Z306 7)⟩,⟨Z1121,Z5603,Z1121,Z1121⟩,⟨(R Z2080 u103 103),Z6472,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3318,Z7062,Z3318,Z3318⟩⟩,⟨⟨Z485,Z5085,Z485,Z485⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5772,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2326,Z6664,Z2326,Z2326⟩,⟨Z3665,Z7262,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z742 71),Z5237,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z6010,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2629,Z6809,Z2629,Z2629⟩,⟨(R Z4240 u117 117),Z7531,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4594 u107 107),Z7675,(R u65 Z70 65)⟩,⟨(R u28 Z984 28),Z5401,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6276,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R Z2929 u128 128),Z6911,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4984,Z7826,(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z5625,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,Z6514,Z2145,Z2145⟩,⟨Z3378,Z7139,Z3378,Z3378⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5123 u117 117),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R (R Z5807 u107 107) u117 117),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u126 Z2391 126),(R Z6704 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z4056,(R Z7281 u52 52),Z4056,Z4056⟩⟩,⟨⟨(R u80 Z800 80),Z5275,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1701 65),Z6048,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z6830,Z2658,Z2658⟩,⟨(R Z4298 u117 117),Z7561,(R Z4298 u117 117),(R Z4298 u117 117)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4636 u117 117),Z7714,(R Z190 u100 100)⟩,⟨(R Z1022 u92 92),Z5534,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1968,Z6382,Z1968,Z1968⟩,⟨(R u121 Z2959 121),Z6976,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z389 1),Z5031,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1200,Z5714,Z1200,Z1200⟩,⟨Z2196,Z6586,Z2196,Z2196⟩,⟨Z3445,(R Z7170 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z644,(R Z5158 u107 107),Z644,Z644⟩,⟨Z1464,Z5844,Z1464,Z1464⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6742,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z4114,(R Z7330 u52 52),Z4114,Z4114⟩⟩,⟨⟨(R u65 Z849 65),Z5304,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6096 u52 52),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2717 u100 100),Z6856,(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z4396,Z7597,Z4396,Z4396⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4514,Z7618,(R u65 Z25 65)⟩,⟨Z911,(R Z5364 u107 107),Z911,Z911⟩,⟨(R u36 Z1825 36),Z6172,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2840 63),Z6877,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z289,(R Z4710 u117 117),Z7779,Z289⟩,⟨Z1088,Z5569,Z1088,Z1088⟩,⟨(R u36 Z2041 36),Z6440,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7023,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z5068,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1226,(R Z5756 u107 107),Z1226,Z1226⟩,⟨(R (R Z2289 u100 100) u107 107),Z6634,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3548,Z7241,Z3548,Z3548⟩⟩,⟨⟨(R Z703 u94 94),Z5195,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5982,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z6793,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,⟨Z4200,Z7495,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4560,Z7654,(R u1 Z41 1)⟩,⟨(R Z967 u91 91),(R Z5385 u107 107),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1902,Z6224,Z1902,Z1902⟩,⟨Z2905,Z6895,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z318 71),Z4932,Z7800,(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),Z5609,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),Z6480,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,Z7090,Z3322,Z3322⟩⟩,⟨⟨(R Z515 u12 12),Z5107,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5783 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2342,Z6676,Z2342,Z2342⟩,⟨Z3696,Z7266,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z749 71),Z5244,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z6018,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2637 u52 52) u59 59) u179 179),Z6813,(R (R (R Z2637 u52 52) u59 59) u179 179),(R (R (R Z2637 u52 52) u59 59) u179 179)⟩,⟨Z4259,Z7539,Z4259,Z4259⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4603 u107 107),(R Z7683 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1000,(R Z5412 u117 117),Z1000,Z1000⟩,⟨Z1952,Z6292,Z1952,Z1952⟩,⟨(R u57 Z2947 57),Z6927,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),Z5010,(R Z7832 u52 52),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5630,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6524,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3385,Z7146,Z3385,Z3385⟩⟩,⟨⟨Z609,(R Z5139 u107 107),Z609,Z609⟩,⟨(R u27 Z1358 27),(R Z5814 u107 107),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z4071,Z7287,Z4071,Z4071⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5281 u107 107) u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1712,Z6060,Z1712,Z1712⟩,⟨Z2662,Z6834,Z2662,Z2662⟩,⟨Z4307,Z7569,Z4307,Z4307⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4654,Z7722,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z5544,Z1044,Z1044⟩,⟨Z1973,(R Z6394 u52 52),Z1973,Z1973⟩,⟨(R u121 Z2963 121),Z6986,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5038 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1205,(R Z5720 u107 107),Z1205,Z1205⟩,⟨(R (R Z2212 u59 59) u171 171),(R Z6596 u52 52),(R (R Z2212 u59 59) u171 171),(R (R Z2212 u59 59) u171 171)⟩,⟨Z3489,Z7207,Z3489,Z3489⟩⟩,⟨⟨Z650,(R Z5163 u107 107),Z650,Z650⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5850,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6755,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z4123,Z7347,Z4123,Z4123⟩⟩,⟨⟨(R u65 Z856 65),Z5310,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z6118,Z1765,Z1765⟩,⟨Z2738,Z6860,Z2738,Z2738⟩,⟨Z4411,Z7601,Z4411,Z4411⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4427,Z7606,(R u1 Z11 1)⟩,⟨(R u50 Z877 50),Z5338,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1782,Z6136,Z1782,Z1782⟩,⟨(R u126 Z2812 126),Z6865,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4663,(R Z7730 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z5551 u107 107),Z1054,Z1054⟩,⟨(R u7 Z1984 7),Z6408,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),Z7004,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z427 65),Z5049,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,Z5730,Z1212,Z1212⟩,⟨(R u36 Z2247 36),Z6608,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3503,Z7220,Z3503,Z3503⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5170,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1495 u94 94),Z5954,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z6760,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z4162,Z7371,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4527,Z7623,(R u65 Z30 65)⟩,⟨(R Z916 u114 114),Z5370,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1836 36),Z6200,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2874 u103 103) u117 117),Z6882,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨Z295,Z4722,(R Z7785 u52 52),Z295⟩,⟨Z1103,(R Z5581 u117 117),Z1103,Z1103⟩,⟨Z2070,Z6452,Z2070,Z2070⟩,⟨(R u126 Z3207 126),(R Z7032 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z476,Z5077,Z476,Z476⟩,⟨Z1231,Z5763,Z1231,Z1231⟩,⟨Z2313,Z6644,Z2313,Z2313⟩,⟨Z3586,(R Z7246 u52 52),Z3586,Z3586⟩⟩,⟨⟨(R u7 Z722 7),(R Z5204 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5996,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u50 Z2570 50),Z6801,(R u50 Z2570 50),(R u50 Z2570 50)⟩,⟨Z4221,Z7506,Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4576 u117 117),Z7661,(R u65 Z63 65)⟩,⟨(R u28 Z972 28),Z5392,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6248,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2916,Z6900,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z325 71),Z4944,Z7812,(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z5615,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6500,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,Z7104,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5113,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1322,(R (R Z5792 u107 107) u117 117),Z1322,Z1322⟩,⟨(R u126 Z2377 126),Z6686,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3823,Z7272,Z3823,Z3823⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5266,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R Z1680 u161 161),Z6028,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2646,Z6818,Z2646,Z2646⟩,⟨Z4274,Z7548,Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4614 u107 107),(R Z7703 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1009,Z5513,Z1009,Z1009⟩,⟨Z1959,Z6360,Z1959,Z1959⟩,⟨(R u121 Z2952 121),Z6962,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5021 u107 107),Z7847,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1174 71),Z5645,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,Z6570,Z2183,Z2183⟩,⟨Z3415,Z7152,Z3415,Z3415⟩⟩,⟨⟨Z623,Z5149,Z623,Z623⟩,⟨(R u28 (R u27 Z1401 27) 28),(R Z5828 u117 117),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R u63 Z2411 63),Z6724,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨(R Z4086 u107 107),Z7320,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5288 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u50 (R u36 Z1724 36) 50),Z6076,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨Z2699,Z6848,Z2699,Z2699⟩,⟨Z4380,Z7580,Z4380,Z4380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4443,(R Z7610 u52 52),(R u1 Z18 1)⟩,⟨Z891,Z5344,Z891,Z891⟩,⟨(R (R Z1815 u100 100) u107 107),Z6148,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2825,Z6869,Z2825,Z2825⟩⟩,⟨⟨Z268,(R Z4694 u117 117),Z7771,Z268⟩,⟨(R Z1073 u117 117),Z5559,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1992 7),Z6422,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3105,Z7010,Z3105,Z3105⟩⟩,⟨⟨Z436,Z5057,Z436,Z436⟩,⟨Z1219,(R Z5743 u117 117),Z1219,Z1219⟩,⟨Z2254,Z6618,Z2254,Z2254⟩,⟨Z3519,(R Z7225 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u80 Z680 80),Z5176,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1499,Z5962,Z1499,Z1499⟩,⟨(R u80 Z2489 80),Z6766,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨(R Z4176 u117 117),(R Z7386 u52 52),(R Z4176 u117 117),(R Z4176 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4544,(R Z7628 u52 52),(R u65 Z34 65)⟩,⟨Z940,Z5375,Z940,Z940⟩,⟨Z1879,Z6208,Z1879,Z1879⟩,⟨Z2878,Z6887,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z302 7),(R Z4912 u107 107),Z7791,(R u7 Z302 7)⟩,⟨Z1114,(R Z5599 u107 107),Z1114,Z1114⟩,⟨(R (R Z2077 u100 100) u103 103),Z6466,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z7042,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z481 76),Z5081,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1235,Z5769,Z1235,Z1235⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6652,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3647,Z7259,Z3647,Z3647⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5227,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6004,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),Z6805,(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4234,Z7518,Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4590 u107 107),Z7672,(R u65 Z67 65)⟩,⟨(R u28 Z978 28),Z5398,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1931,Z6268,Z1931,Z1931⟩,⟨(R Z2925 u128 128),Z6908,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4976,Z7823,(R (R u71 Z333 71) u103 103)⟩,⟨(R u7 Z1145 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6508,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,Z7122,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5119,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5798 u107 107) u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2386 126),(R Z6694 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3868,(R Z7276 u52 52),Z3868,Z3868⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5272,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u65 Z1695 65),Z6036,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,Z6824,Z2651,Z2651⟩,⟨(R Z4280 u107 107),(R Z7555 u52 52),(R Z4280 u107 107),(R Z4280 u107 107)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4632,Z7708,(R Z162 u12 12)⟩,⟨(R Z1018 u92 92),Z5518,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1963,Z6374,Z1963,Z1963⟩,⟨(R u121 Z2956 121),(R Z6969 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5026 u107 107),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1195,(R Z5708 u107 107),Z1195,Z1195⟩,⟨Z2188,Z6578,Z2188,Z2188⟩,⟨Z3427,Z7166,Z3427,Z3427⟩⟩,⟨⟨Z632,Z5154,Z632,Z632⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5833 u117 117),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u63 Z2417 63),Z6730,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z4095,Z7325,Z4095,Z4095⟩⟩,⟨⟨(R u65 Z843 65),Z5295,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z6086,Z1756,Z1756⟩,⟨(R Z2714 u114 114),Z6852,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨(R Z4388 u107 107),Z7584,(R Z4388 u107 107),(R Z4388 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4459,Z7615,(R u65 Z22 65)⟩,⟨Z902,Z5349,Z902,Z902⟩,⟨(R u36 Z1820 36),Z6160,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 Z2833 63),Z6874,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z285,Z4702,Z7776,Z285⟩,⟨Z1077,Z5564,Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6430,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3121 u92 92),Z7018,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z458,(R Z5064 u107 107),Z458,Z458⟩,⟨Z1223,Z5750,Z1223,Z1223⟩,⟨(R u76 Z2281 76),Z6626,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3545,Z7232,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z689 80),(R Z5187 u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z5976,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R u80 Z2498 80),Z6774,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z4183,Z7492,Z4183,Z4183⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4555 u107 107),Z7637,(R u1 Z38 1)⟩,⟨Z956,Z5380,Z956,Z956⟩,⟨Z1894,Z6216,Z1894,Z1894⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6892,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z315 7),Z4919,(R Z7796 u52 52),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),(R Z5604 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6474,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3319,Z7087,Z3319,Z3319⟩⟩,⟨⟨Z486,Z5086,Z486,Z486⟩,⟨(R u121 Z1268 121),(R Z5779 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2330,(R Z6668 u52 52),Z2330,Z2330⟩,⟨Z3666,(R Z7263 u52 52),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z745 71),(R Z5238 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1640 80),Z6012,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2632,Z6810,Z2632,Z2632⟩,⟨Z4244,Z7533,Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4595 u107 107),(R Z7676 u52 52),(R u65 Z71 65)⟩,⟨(R u28 Z987 28),(R Z5408 u117 117),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6280,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z2930 u128 128),Z6920,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4987 u117 117),Z7827,(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z5627,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z6516,Z2151,Z2151⟩,⟨Z3380,Z7140,Z3380,Z3380⟩⟩,⟨⟨Z599,Z5124,Z599,Z599⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5808 u107 107),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u126 Z2393 126),Z6708,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z4059,Z7283,Z4059,Z4059⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5277 u107 107),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u65 Z1703 65),Z6050,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6831,Z2659,Z2659⟩,⟨(R Z4299 u117 117),(R Z7562 u52 52),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨Z194,Z4639,Z7715,Z194⟩,⟨Z1023,Z5537,Z1023,Z1023⟩,⟨Z1969,Z6384,Z1969,Z1969⟩,⟨(R u121 Z2960 121),Z6978,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5032 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1202,Z5715,Z1202,Z1202⟩,⟨Z2198,Z6588,Z2198,Z2198⟩,⟨Z3446,Z7179,Z3446,Z3446⟩⟩,⟨⟨Z646,(R Z5160 u107 107),Z646,Z646⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5845,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6743,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z4115,Z7334,Z4115,Z4115⟩⟩,⟨⟨(R u65 Z851 65),Z5305,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6100,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6857,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z4404,Z7598,Z4404,Z4404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4516,Z7619,(R u65 Z26 65)⟩,⟨(R Z912 u114 114),Z5365,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1827 36),Z6180,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2848,Z6878,Z2848,Z2848⟩⟩,⟨⟨Z290,(R Z4711 u117 117),(R Z7780 u52 52),Z290⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5570,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2042 36),(R Z6442 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 Z3197 126),Z7024,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z5069 u117 117),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1227,(R (R Z5757 u107 107) u117 117),Z1227,Z1227⟩,⟨Z2295,Z6636,Z2295,Z2295⟩,⟨Z3550,Z7242,Z3550,Z3550⟩⟩,⟨⟨Z705,Z5197,Z705,Z705⟩,⟨(R u63 Z1569 63),Z5984,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2518 57),Z6795,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4212,Z7496,Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4562,Z7655,(R u1 Z42 1)⟩,⟨(R Z968 u91 91),(R (R Z5386 u107 107) u117 117),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1919 u103 103),(R Z6228 u52 52),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2908,Z6896,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z319 71),(R Z4933 u117 117),(R Z7801 u52 52),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),Z5610,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2091 57),Z6484,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3324,Z7091,Z3324,Z3324⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z5108,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u121 Z1280 121),(R Z5784 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2344,Z6678,Z2344,Z2344⟩,⟨Z3756,Z7267,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z751 71),Z5245,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),Z6020,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2640,Z6814,Z2640,Z2640⟩,⟨Z4260,Z7540,Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4604 u107 107),Z7697,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,(R Z5413 u117 117),Z1002,Z1002⟩,⟨Z1953,Z6350,Z1953,Z1953⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z6929,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5012 u107 107),(R Z7838 u52 52),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5633,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6526 u52 52),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3388,Z7147,Z3388,Z3388⟩⟩,⟨⟨Z611,Z5140,Z611,Z611⟩,⟨(R u28 (R u27 Z1395 27) 28),Z5818,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2402,Z6714,Z2402,Z2402⟩,⟨Z4079,(R Z7288 u52 52),Z4079,Z4079⟩⟩,⟨⟨(R u80 Z808 80),(R Z5282 u107 107),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u50 (R u36 Z1715 36) 50),Z6066,(R u50 (R u36 Z1715 36) 50),(R u50 (R u36 Z1715 36) 50)⟩,⟨Z2663,Z6835,Z2663,Z2663⟩,⟨Z4308,Z7572,Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4656,Z7723,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5546,Z1046,Z1046⟩,⟨Z1974,(R Z6396 u52 52),Z1974,Z1974⟩,⟨(R u121 Z2964 121),Z6987,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z415 65),Z5039,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1206,(R (R Z5721 u107 107) u117 117),Z1206,Z1206⟩,⟨Z2242,Z6598,Z2242,Z2242⟩,⟨Z3491,Z7208,Z3491,Z3491⟩⟩,⟨⟨Z651,Z5165,Z651,Z651⟩,⟨Z1484,(R Z5863 u117 117),Z1484,Z1484⟩,⟨Z2454,Z6756,Z2454,Z2454⟩,⟨Z4124,Z7362,Z4124,Z4124⟩⟩,⟨⟨Z859,(R Z5331 u107 107),Z859,Z859⟩,⟨(R u36 Z1767 36),Z6120,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6861 u52 52),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4412,Z7602,Z4412,Z4412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39783 ok39783)
