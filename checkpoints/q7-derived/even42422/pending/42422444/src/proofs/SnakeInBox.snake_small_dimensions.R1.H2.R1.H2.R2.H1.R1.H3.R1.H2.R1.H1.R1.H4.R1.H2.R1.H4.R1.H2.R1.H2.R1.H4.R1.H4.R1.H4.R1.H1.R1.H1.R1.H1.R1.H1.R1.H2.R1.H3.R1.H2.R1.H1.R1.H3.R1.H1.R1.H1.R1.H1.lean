import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s40371 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771235426332) (lf 1044926384021225508) (lf 90117)) (node (lf 1026915284114751620) (lf 105557411659816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906181) (lf 918839883140268096) (lf 128107668906181) (lf 128107668906181)) (node (lf 892977) (lf 138004279984176) (lf 892977) (lf 892977))) (node (node (lf 79791760605864921497911300) (lf 837769595577647158) (lf 1044953872617635888) (lf 79791760605864921497911300)) (node (lf 7449600047) (lf 7527091331768779194412) (lf 7449600047) (lf 7449600047)) (node (lf 794697) (lf 126457528238156) (lf 794697) (lf 794697)) (node (lf 2105533) (lf 101164196904968) (lf 2105533) (lf 2105533))) (node (node (lf 1812127763) (lf 737291) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 12214255668) (lf 16711622839) (lf 16711622839)) (node (lf 1576312652513886286) (lf 1130507969201946632) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3162407) (lf 7305703363693911605260) (lf 3162407) (lf 3162407))) (node (node (lf 837756402512576650) (lf 8264961085922410414108) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624713411) (lf 900819988146356278) (lf 13624713411) (lf 13624713411)) (node (lf 135805726957799) (lf 1130522264061280282) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342673) (lf 1044931880639922198) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335429) (lf 102263909990440) (lf 127554489237542) (lf 1335429)) (node (lf 126455045701766) (lf 102260353220648) (lf 126455045701766) (lf 126455045701766)) (node (lf 58829979607107) (lf 123158187999296) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 1130522266477199422) (lf 2056403) (lf 2056403))) (node (node (lf 80999653353768227677749252) (lf 12214919222) (lf 127556906319946) (lf 80999653353768227677749252)) (node (lf 11879678096) (lf 864785693569187884) (lf 11879678096) (lf 11879678096)) (node (lf 14094467220) (lf 16643981398) (lf 14094467220) (lf 14094467220)) (node (lf 3326211) (lf 7969849198544423469064) (lf 3326211) (lf 3326211))) (node (node (lf 10537312403) (lf 126453166194790) (lf 10537312403) (lf 10537312403)) (node (lf 12953559227) (lf 918844280247222324) (lf 12953559227) (lf 12953559227)) (node (lf 6510288929) (lf 1130500272888872972) (lf 6510288929) (lf 6510288929)) (node (lf 3522861) (lf 693635709294297108) (lf 3522861) (lf 3522861))) (node (node (lf 103364630364300) (lf 864776897476165660) (lf 103364630364300) (lf 103364630364300)) (node (lf 112713432342723) (lf 8412724203990356328502) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870067985174806694) (lf 137999715483684) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 855768595756744730) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 94567328546860) (lf 7969849215037097885734) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1117004865827602472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241755149) (lf 1008916274136924232) (lf 6241755149) (lf 6241755149)) (node (lf 16712130791) (lf 138004280361054) (lf 16712130791) (lf 16712130791))) (node (node (lf 385035) (lf 12886007872) (lf 1044957172494745668) (lf 385035)) (node (lf 11363716796102272647188) (lf 112161729380396) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1549304248486510664) (lf 125359358771296) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326221) (lf 828743704692031500) (lf 3326221) (lf 3326221))) (node (node (lf 10134659209) (lf 819740897712603164) (lf 10134659209) (lf 10134659209)) (node (lf 106115691372703) (lf 125351037157428) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789635) (lf 1130507970007253012) (lf 15369789635) (lf 15369789635)) (node (lf 3244351) (lf 882806691967041556) (lf 3244351) (lf 3244351))) (node (node (lf 1297089473536073744) (lf 85769021210652) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 1630279) (lf 109963645616186) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609034) (lf 138001058676774) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375473) (lf 8781650062872800903194) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221666949) (lf 100064886702132) (lf 1071975465952673834) (lf 13221666949)) (node (lf 103915728511117) (lf 1117018059967332392) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 1008918473160179788) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315186360) (lf 6125012661583527231496) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3288473613) (lf 123151745466379) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 1026915280154820652) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 16845283370) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 6493947545257412608012) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 8264916049926136627228) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 136347495776308) (lf 141300197744817) (lf 141300197744817)) (node (lf 1062977070778040516) (lf 1130514567211335702) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162439) (lf 891795194289324054) (lf 3162439) (lf 3162439))) (node (node (lf 55528894275619) (lf 125354795368476) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 123157785346106) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 138003608223786) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 999903577189629984) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 155655) (lf 819740903416971292) (lf 7231916400593078714404) (lf 155655)) (node (lf 30239321546787) (lf 123151745187880) (lf 30239321546787) (lf 30239321546787)) (node (lf 1044953874296258756) (lf 9150503900445091135552) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 974899) (lf 138001998348358) (lf 974899) (lf 974899))) (node (node (lf 13490069641) (lf 918834384642424839) (lf 972881985465417790) (lf 13490069641)) (node (lf 35737416605737) (lf 819749697295401004) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839151171) (lf 123151745499222) (lf 5839151171) (lf 5839151171)) (node (lf 17249018049) (lf 7305703361494888349704) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013707411) (lf 1117015861950873696) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 1035930175722176564) (lf 34638576115755) (lf 34638576115755)) (node (lf 123160269275294) (lf 1130525561388253192) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309863) (lf 891813890684928012) (lf 3309863) (lf 3309863))) (node (node (lf 51129505521691) (lf 7379535384781250838556) (lf 51129505521691) (lf 51129505521691)) (node (lf 14161600707) (lf 8265060179407863906358) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288167) (lf 137999715434528) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227993) (lf 127555698081814) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335431) (lf 9328869416) (lf 7305703377987562766374) (lf 1335431)) (node (lf 26940786663461) (lf 918839882200645672) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 1035933474525855808) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 1130512371275055172) (lf 1728691) (lf 1728691))) (node (node (lf 112710479126669) (lf 102263910252602) (lf 127558248497246) (lf 112710479126669)) (node (lf 3691421747) (lf 900814489246040108) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 1117015860944044122) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 7969885227341442498568) (lf 3547567) (lf 3547567))) (node (node (lf 1286293) (lf 15436177510) (lf 1286293) (lf 1286293)) (node (lf 12953559197) (lf 1117002666804314164) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668568) (lf 1130514566540247052) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309873) (lf 891794094777696276) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 8265042150715703230492) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 9150611981338590085174) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899593) (lf 138001058660388) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457381) (lf 7969732114849716273178) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 918828891312324652) (lf 8191246172719034187814) (lf 4630618117)) (node (lf 26941055131685) (lf 125351037157416) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713499443340) (lf 109958277054536) (lf 112713499443340) (lf 112713499443340)) (node (lf 2039929) (lf 5534689829625983565832) (lf 2039929) (lf 2039929))) (node (node (lf 1187975) (lf 1008916276754251848) (lf 1044953874094030918) (lf 1187975)) (node (lf 34638307680279) (lf 94565114232876) (lf 34638307680279) (lf 34638307680279)) (node (lf 1843417) (lf 136354475212896) (lf 1843417) (lf 1843417)) (node (lf 3260687) (lf 7453151215494289850380) (lf 3260687) (lf 3260687))) (node (node (lf 14563860617) (lf 85767678656540) (lf 14563860617) (lf 14563860617)) (node (lf 105565935550622) (lf 125351037190196) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876069) (lf 1130525562193559572) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 7305793440084505690132) (lf 3375425) (lf 3375425))) (node (node (lf 2885984291) (lf 1035913683048022044) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 8412634134196832010298) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742821) (lf 1130514568285077542) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 999889283538255904) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73735) (lf 9060401204) (lf 909828291610361904) (lf 73735)) (node (lf 1062952877965025420) (lf 819749693805723692) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972619) (lf 1008918473160212556) (lf 14966972619) (lf 14966972619)) (node (lf 2056315) (lf 972852292208558088) (lf 2056315) (lf 2056315))) (node (node (lf 139273) (lf 704519) (lf 139273) (lf 139273)) (node (lf 135802102669479) (lf 126455380754476) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 138004682154094) (lf 6510321755) (lf 6510321755)) (node (lf 3244315) (lf 855760899175350284) (lf 3244315) (lf 3244315))) (node (node (lf 50031738707987) (lf 837755296490618908) (lf 50031738707987) (lf 50031738707987)) (node (lf 9445602264933595545776) (lf 7527109351664846848054) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1062977070777794724) (lf 1130534358420930582) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3293511) (lf 6494001593950499291158) (lf 3293511) (lf 3293511))) (node (node (lf 29139809902597) (lf 136349911810076) (lf 29139809902597) (lf 29139809902597)) (node (lf 5973286983) (lf 1035930175990972474) (lf 5973286983) (lf 5973286983)) (node (lf 7449927759) (lf 138001058758704) (lf 7449927759) (lf 7449927759)) (node (lf 3375485) (lf 972886377069330464) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548875) (lf 1008892087766876188) (lf 8191147092427720228900) (lf 548875)) (node (lf 56628540203047) (lf 918834384642424872) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044953874296258696) (lf 12885606464) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 811059) (lf 138003206307928) (lf 811059) (lf 811059))) (node (node (lf 352267) (lf 100064886997046) (lf 972885284000301124) (lf 352267)) (node (lf 35737416572945) (lf 7527109346167288709164) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728707) (lf 1026943867054456918) (lf 1728707) (lf 1728707)) (node (lf 3187075) (lf 855785093397463048) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 1035953267681312868) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 918839882200645684) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14966964382) (lf 666609718919331852) (lf 14966964382) (lf 14966964382)) (node (lf 3162411) (lf 7969885229540465754124) (lf 3162411) (lf 3162411))) (node (node (lf 51129505521685) (lf 837755299711893532) (lf 51129505521685) (lf 51129505521685)) (node (lf 8338874188302428700867) (lf 100061598629942) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 16845832224) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 8781532967083465801750) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 126453166161960) (lf 882806693175001126) (lf 1597579)) (node (lf 1333091880732508196) (lf 1026926274868150312) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 112163810721930) (lf 136352327729216) (lf 112163810721930) (lf 112163810721930)) (node (lf 958517) (lf 1130525565549002822) (lf 958517) (lf 958517))) (node (node (lf 112711552835717) (lf 102261695397895) (lf 1044943977952362558) (lf 112711552835717)) (node (lf 12550856883) (lf 900814490588217388) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 15301640282) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 1044957168468213768) (lf 3227913) (lf 3227913))) (node (node (lf 1252030384766599174) (lf 868363) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 35738356244527) (lf 1008918473160097844) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913040483) (lf 1130485979774369812) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 828753600833699860) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 918820091930968092) (lf 14966841503) (lf 14966841503)) (node (lf 15369576645) (lf 136351656640566) (lf 15369576645) (lf 15369576645)) (node (lf 136355080093896) (lf 1130514568150859812) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457383) (lf 1044926383350136858) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9463472261) (lf 1026915279751708679) (lf 101166881308714) (lf 9463472261)) (node (lf 59926672416805) (lf 7114276904) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 9150593976835685220424) (lf 1695823) (lf 1695823)) (node (lf 206716307144792) (lf 7305577260705321746440) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1695883) (lf 1117002667811340360) (lf 1044957173836922968) (lf 1695883)) (node (lf 65425170161687) (lf 94565114265644) (lf 65425170161687) (lf 65425170161687)) (node (lf 136904298930377) (lf 15301689444) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195157) (lf 8781316788803793485836) (lf 3195157) (lf 3195157))) (node (node (lf 14564139157) (lf 85769020833820) (lf 14564139157) (lf 14564139157)) (node (lf 175926223028272) (lf 123152416636980) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604257418382426148) (lf 1130493676490096662) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522881) (lf 1044943975133790228) (lf 3522881) (lf 3522881))) (node (node (lf 6644129827) (lf 8412724189696705167388) (lf 6644129827) (lf 6644129827)) (node (lf 113812943986883) (lf 102260621885498) (lf 113812943986883) (lf 113812943986883)) (node (lf 893005) (lf 1130534359494672422) (lf 893005) (lf 893005)) (node (lf 3424627) (lf 882802288551657504) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122439) (lf 125351036878859) (lf 1071957878195994672) (lf 1122439)) (node (lf 3288719399) (lf 94563771777068) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 13690945612) (lf 16040845519) (lf 16040845519)) (node (lf 2056379) (lf 7305649318299359805448) (lf 2056379) (lf 2056379))) (node (node (lf 9731940489) (lf 123154631229530) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 837769590141796404) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 1130488177992351752) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 6493992581253686394892) (lf 3391773) (lf 3391773))) (node (node (lf 10404369013426299748362) (lf 85767678754844) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1153027620096901296) (lf 8486340043499488362550) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 65428391780423) (lf 84670247419930) (lf 65428391780423) (lf 65428391780423)) (node (lf 3244363) (lf 7969741119849947774998) (lf 3244363) (lf 3244363))) (node (node (lf 55528894341157) (lf 864785690750451752) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899512329) (lf 7527172407557188288576) (lf 4899512329) (lf 4899512329)) (node (lf 16040902862) (lf 891809491497566256) (lf 16040902862) (lf 16040902862)) (node (lf 3473789) (lf 127557845057568) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469212171) (lf 127555698196516) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 1035927976698888232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50032947060803) (lf 1116998268757950528) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 138004682702958) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 1035927979182309430) (lf 999907981276201030) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 864785692227010604) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564237461) (lf 125351439925334) (lf 14564237461) (lf 14564237461)) (node (lf 3252619) (lf 972878683709308936) (lf 3252619) (lf 3252619))) (node (node (lf 29139004465171) (lf 1117018060974129252) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150620029082) (lf 1026926274868150324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690018337) (lf 137998104789004) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 5682272796012252938260) (lf 3309867) (lf 3309867))) (node (node (lf 10478164982626875768844) (lf 864776896133988380) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11953832472922519257092) (lf 1008906378532306998) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394278) (lf 138003205521440) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178845) (lf 8191327228716233981974) (lf 3178845) (lf 3178845)))) (node (node (node (lf 7158066364012550996100) (lf 1105960) (lf 999900283486847014) (lf 7158066364012550996100)) (node (lf 58827026571307) (lf 13422362664) (lf 58827026571307) (lf 58827026571307)) (node (lf 6241755211) (lf 8412634141893413404744) (lf 6241755211) (lf 6241755211)) (node (lf 8121147447) (lf 1130525565817438282) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 900825487650652224) (lf 8781541999571487998020) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 8265060173910305767468) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 868442) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 6051198665889813790732) (lf 3178765) (lf 3178765))) (node (node (lf 12282159251) (lf 16643981323) (lf 12282159251) (lf 12282159251)) (node (lf 1432179870104240174) (lf 1117004865827602484) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 7181492323) (lf 1130494775867523092) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 7305703368091958116372) (lf 3359035) (lf 3359035))) (node (node (lf 1297071879269613584) (lf 918820093004709916) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 13758931077) (lf 105565599039546) (lf 13758931077) (lf 13758931077)) (node (lf 59930564976683) (lf 792724802137096230) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457387) (lf 1044931880908357658) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000375941) (lf 11543830572) (lf 127555160375338) (lf 10000375941)) (node (lf 11068532859376786243596) (lf 1117015860944044072) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 909391) (lf 126457259802696) (lf 909391) (lf 909391)) (node (lf 141303956185273) (lf 6124994647185017716744) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 927828394321723526) (lf 112159515033676) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 11437512780695877238806) (lf 1008900881645305900) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52233044189211) (lf 16643981418) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162391) (lf 8781325796003048243212) (lf 3162391) (lf 3162391))) (node (node (lf 118759605059732) (lf 7379472334386467536924) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115691421881) (lf 125351439925300) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108474425509) (lf 138001058545686) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227973) (lf 693636808134836246) (lf 3227973) (lf 3227973))) (node (node (lf 15235080355) (lf 123155772080156) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 102261695660090) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315497005) (lf 138001863180330) (lf 7315497005) (lf 7315497005)) (node (lf 3408249) (lf 118759604551712) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122313) (lf 136348502523956) (lf 7305793455477668479024) (lf 1122313)) (node (lf 4228243499) (lf 94565113954348) (lf 4228243499) (lf 4228243499)) (node (lf 6510190665) (lf 123158993305676) (lf 6510190665) (lf 6510190665)) (node (lf 2105595) (lf 828753600028393480) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 136348502523994) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 100061329932340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 137997836435464) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 792710503452721164) (lf 3244321) (lf 3244321))) (node (node (lf 6862900449933387776138) (lf 1116978477548339228) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5570601027) (lf 105565330604086) (lf 5570601027) (lf 5570601027)) (node (lf 13208400242012121219110) (lf 1130507970409906202) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178833) (lf 7231916392896497319958) (lf 3178833) (lf 3178833))) (node (node (lf 125905692565667) (lf 1116987273641295912) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 8486403099391829803072) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040902862) (lf 1130522265537675312) (lf 16040902862) (lf 16040902862)) (node (lf 105562176487435) (lf 828753601907441700) (lf 105562176487435) (lf 105562176487435)))))) (node (node (node (node (node (lf 155653) (lf 774704907143184412) (lf 855774093314965540) (lf 155653)) (node (lf 125355399856260) (lf 112155286732840) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502109321) (lf 8265060184905422045248) (lf 119310502109321) (lf 119310502109321)) (node (lf 202317522370608) (lf 1071953476190060592) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 9740205152082650513412) (lf 864791193073483830) (lf 8781623053369664536624) (lf 9740205152082650513412)) (node (lf 1450033) (lf 819749695953223724) (lf 1450033) (lf 1450033)) (node (lf 12396644405983100600336) (lf 1117004865827848268) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1941693) (lf 828759097586614280) (lf 1941693) (lf 1941693))) (node (node (lf 3422740499) (lf 1138778) (lf 3422740499) (lf 3422740499)) (node (lf 16711688377) (lf 864793387331960884) (lf 16711688377) (lf 16711688377)) (node (lf 1576312652513853518) (lf 1130511267736879112) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3211559) (lf 1044931879968833548) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 8412535038512355262492) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 109963377180726) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 1130525562596212762) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277139) (lf 8781442895090918227990) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1597573) (lf 109960223064104) (lf 1071947978161602598) (lf 1597573)) (node (lf 1035927981061849222) (lf 102260621656104) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 1026926275271098432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 1130525565012131902) (lf 2056371) (lf 2056371))) (node (node (lf 81000833945388945089052676) (lf 12214951990) (lf 999917876880851032) (lf 81000833945388945089052676)) (node (lf 105564995944592) (lf 9150449846254446313516) (lf 105564995944592) (lf 105564995944592)) (node (lf 14497120404) (lf 1026943867054456922) (lf 14497120404) (lf 14497120404)) (node (lf 3350935) (lf 7305793433487435923464) (lf 3350935) (lf 3350935))) (node (node (lf 1220755) (lf 1117019160754192486) (lf 1220755) (lf 1220755)) (node (lf 12685107373) (lf 109956934729780) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738600517664) (lf 138001058463756) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178801) (lf 7010456383720266088468) (lf 3178801) (lf 3178801))) (node (node (lf 846763051944411276) (lf 105563585773596) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13490495683) (lf 1008906379203444790) (lf 13490495683) (lf 13490495683)) (node (lf 136904835916005) (lf 792723702222815268) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375461) (lf 6125057707475405668378) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 819749693805658123) (lf 1044939578295173158) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 13690830888) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 100344827939107644646129676) (lf 1026930672914841672) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712130743) (lf 1130534363252768862) (lf 16712130743) (lf 16712130743))) (node (node (lf 647215) (lf 12885426187) (lf 8781650085962545086532) (lf 647215)) (node (lf 1387172460461588500) (lf 94564040491052) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1549304248956297288) (lf 126458870415456) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3162383) (lf 7010429357724455305228) (lf 3162383) (lf 3162383))) (node (node (lf 12416376981) (lf 837755296490520604) (lf 12416376981) (lf 12416376981)) (node (lf 864796144299327646) (lf 136347495612468) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789603) (lf 1130512368053829652) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 891813891221798932) (lf 3277119) (lf 3277119))) (node (node (lf 10625756967207516209168) (lf 10469687324) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 47834058006599) (lf 918836584336949306) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288167125515646877738) (lf 1130507971215212582) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408241) (lf 792723697592205344) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221798021) (lf 102263909990452) (lf 1071978764487606314) (lf 13221798021)) (node (lf 846773498580074636) (lf 15301640232) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731143) (lf 1026932871938097228) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315055288) (lf 6493947543058389352456) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 139277) (lf 125353386082390) (lf 139277) (lf 139277)) (node (lf 105015777091735) (lf 9150611975841031946284) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961290) (lf 138000521404464) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326231) (lf 7010456379322219577356) (lf 3326231) (lf 3326231))) (node (node (lf 32437539397651) (lf 8412490002516081475612) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115557171377) (lf 868404) (lf 106115557171377) (lf 106115557171377)) (node (lf 1062977070778040484) (lf 1130522263792844822) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211591) (lf 6125057705276382412822) (lf 3211591) (lf 3211591))) (node (node (lf 29140078370853) (lf 1035913683316555804) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528773) (lf 1026922976736215098) (lf 4899528773) (lf 4899528773)) (node (lf 7449960551) (lf 16846225450) (lf 7449960551) (lf 7449960551)) (node (lf 3539321) (lf 972885277557686304) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548871) (lf 837755301926486044) (lf 7305703376888051138596) (lf 548871)) (node (lf 30239724216359) (lf 125351036878888) (lf 30239724216359) (lf 30239724216359)) (node (lf 972888033719779464) (lf 112163071557696) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007715) (lf 138002266783818) (lf 1007715) (lf 1007715))) (node (node (lf 900799099506311300) (lf 918834384642424843) (lf 999903583229689918) (lf 900799099506311300)) (node (lf 3288703017) (lf 9150404810258172526636) (lf 3288703017) (lf 3288703017)) (node (lf 5839151123) (lf 125351037190230) (lf 5839151123) (lf 5839151123)) (node (lf 17248821441) (lf 7969786148149640167432) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161191059) (lf 15033491552) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115739) (lf 1116994970222805044) (lf 34638576115739) (lf 34638576115739)) (node (lf 15034212510) (lf 138004279656456) (lf 15034212510) (lf 15034212510)) (node (lf 3408169) (lf 972878683977744396) (lf 3408169) (lf 3408169))) (node (node (lf 15944730714125) (lf 7527109337371195686940) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 8412634131997808754742) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 137999849668640) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277145) (lf 7305766419586253045782) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597575) (lf 123154362794024) (lf 1044931881713664038) (lf 1597575)) (node (lf 22542605918217) (lf 105558888153128) (lf 22542605918217) (lf 22542605918217)) (node (lf 927853687049044106) (lf 126456722931776) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1126035161941164210) (lf 1130525565414785092) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112711552868493) (lf 1008908577555300359) (lf 130857454469230) (lf 112711552868493)) (node (lf 3959857203) (lf 900814489514475564) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 15033172058) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 1044943974328483848) (lf 3383707) (lf 3383707))) (node (node (lf 1220741) (lf 136348770959466) (lf 1220741) (lf 1220741)) (node (lf 12684992669) (lf 13422362676) (lf 12684992669) (lf 12684992669)) (node (lf 17181712606) (lf 972854493581082636) (lf 17181712606) (lf 17181712606)) (node (lf 3375413) (lf 909808493555613716) (lf 3375413) (lf 3375413))) (node (node (lf 14966579355) (lf 900805694495195164) (lf 14966579355) (lf 14966579355)) (node (lf 15369543875) (lf 125356540198966) (lf 15369543875) (lf 15369543875)) (node (lf 1117020816129425608) (lf 1130507971080994852) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539301) (lf 6494001596149522546714) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483200005) (lf 94564040146951) (lf 8191327237512327004198) (lf 2483200005)) (node (lf 26941055131661) (lf 7114244136) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756131049612) (lf 13422510152) (lf 129756131049612) (lf 129756131049612)) (node (lf 1693419988264583256) (lf 666607513789169672) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302673) (lf 1026930675263766600) (lf 1044957172628963398) (lf 1302673)) (node (lf 30239992635415) (lf 1116987273641639980) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 1035953265735155812) (lf 16711885001) (lf 16711885001)) (node (lf 3293455) (lf 7969660049559096819724) (lf 3293455) (lf 3293455))) (node (node (lf 14564139159) (lf 85767947091996) (lf 14564139159) (lf 14564139159)) (node (lf 105015844192414) (lf 136347495645236) (lf 105015844192414) (lf 105015844192414)) (node (lf 59930162520101) (lf 1130534358286712852) (lf 59930162520101) (lf 59930162520101)) (node (lf 3408193) (lf 7969876226739257507860) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 85769021243420) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 918836585679126586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742797) (lf 1130522264866586662) (lf 7315742797) (lf 7315742797)) (node (lf 3539313) (lf 101166210138144) (lf 3539313) (lf 3539313)))) (node (node (node (lf 188423) (lf 9328869428) (lf 972878686393663536) (lf 188423)) (node (lf 1062952877763625100) (lf 837764092583641132) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714443) (lf 1026932871938129996) (lf 16040714443) (lf 16040714443)) (node (lf 1007723) (lf 6493992579054663139336) (lf 1007723) (lf 1007723))) (node (node (lf 3288604689) (lf 1106006) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669463) (lf 1116987273641803820) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869901) (lf 1130480481410842632) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 909804095509102604) (lf 3277083) (lf 3277083))) (node (node (lf 10404224881745549475850) (lf 864776894657495068) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1153027620231151800) (lf 837769592289312822) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 137999044313114) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 828753600967917590) (lf 3342663) (lf 3342663))) (node (node (lf 55528894308389) (lf 94561490010152) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528713) (lf 126456320278586) (lf 4899528713) (lf 4899528713)) (node (lf 7449927727) (lf 1130507971886301232) (lf 7449927727) (lf 7449927727)) (node (lf 3391869) (lf 1071965570347876384) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 1026906486276390940) (lf 1044931881579446308) (lf 286739)) (node (lf 88858040197222780681601030) (lf 100061329932328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044953874296242312) (lf 1008911876090445888) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 679987) (lf 122058139721822) (lf 679987) (lf 679987))) (node (node (lf 614411) (lf 1008906381149601846) (lf 999906881764573252) (lf 614411)) (node (lf 4362477609) (lf 837764094731173932) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 123152416637014) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 882806691161735176) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 125351439925259) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 105558888153140) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 1130484879725854732) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 8781541968785162420236) (lf 3195179) (lf 3195179))) (node (node (lf 51129505521677) (lf 102265050841116) (lf 51129505521677) (lf 51129505521677)) (node (lf 1613893) (lf 1008906378532274230) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 138001460477984) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391835) (lf 7969885235038023893014) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 7113867275) (lf 891813892429758502) (lf 1335443)) (node (lf 1333091880732508168) (lf 105560230330408) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 113263322349706) (lf 918844280918343752) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023543) (lf 138004280164422) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 102263910383674) (lf 8191327250706466537534) (lf 112711552966797)) (node (lf 12282388643) (lf 109962706092076) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 126450951569498) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 5534689831825006821388) (lf 3260681) (lf 3260681))) (node (node (lf 1252047976952643590) (lf 1138794) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 35738356211759) (lf 1026932871938015284) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 1130488178797658132) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 7305658332095684329492) (lf 3522869) (lf 3522869))) (node (node (lf 999903581552459926) (lf 8265060165114212745244) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490495621) (lf 864793389076840506) (lf 13490495621) (lf 13490495621)) (node (lf 136355080077512) (lf 1130525563267301412) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359083) (lf 792718200034115610) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000343173) (lf 1026915279751708683) (lf 855780690384781354) (lf 10000343173)) (node (lf 11068532859376786292772) (lf 737320) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 647243) (lf 123158724870216) (lf 647243) (lf 647243)) (node (lf 141303956299961) (lf 7969660047360073564168) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1302663) (lf 13422878792) (lf 1071984269159415896) (lf 1302663)) (node (lf 65424633159703) (lf 1116987273641672748) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272265) (lf 136354743648356) (lf 15101272265) (lf 15101272265)) (node (lf 3227925) (lf 5682272791614206427148) (lf 3227925) (lf 3227925))) (node (node (lf 14564139145) (lf 10469310492) (lf 14564139145) (lf 14564139145)) (node (lf 175926223028256) (lf 1117015860944044084) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134604253569890156580) (lf 1130494776001740822) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3547567) (lf 8781541973183208931348) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 8486511165991677591580) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 1008908577555529786) (lf 127007083520195) (lf 127007083520195)) (node (lf 892973) (lf 138000520839210) (lf 892973) (lf 892973)) (node (lf 3473779) (lf 891809487940616224) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1237127) (lf 126452897726516) (lf 7305766433879904206896) (lf 1237127)) (node (lf 4228259887) (lf 94564040212524) (lf 4228259887) (lf 4228259887)) (node (lf 1071978770998051014) (lf 8412724216084984234060) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1007725) (lf 7969732104954111623176) (lf 1007725) (lf 1007725))) (node (node (lf 11879456909) (lf 125353654517850) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 864791188308672564) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241755165) (lf 137997836353544) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 828752500785184780) (lf 3522845) (lf 3522845))) (node (node (lf 87421711769747) (lf 85767947190300) (lf 87421711769747) (lf 87421711769747)) (node (lf 1597507) (lf 837769593363054646) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 137999044395034) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260747) (lf 8191102048734865047574) (lf 3260747) (lf 3260747))) (node (node (lf 55528894275589) (lf 1008900880973791272) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973286921) (lf 900825484362317888) (lf 5973286921) (lf 5973286921)) (node (lf 1958118) (lf 1130512369932877872) (lf 1958118) (lf 1958118)) (node (lf 3506557) (lf 127558247759904) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 10470121500) (lf 7969885242734605287460) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 100062672109608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829040083011) (lf 12885639232) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023635) (lf 1130511271360757822) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 100062672109579) (lf 127556637884486) (lf 1155085)) (node (lf 106114751766673) (lf 864785692495446060) (lf 106114751766673) (lf 106114751766673)) (node (lf 14497235140) (lf 15301640278) (lf 14497235140) (lf 14497235140)) (node (lf 3260675) (lf 999900281473581064) (lf 3260675) (lf 3260675))) (node (node (lf 29139004465157) (lf 1117018059967332363) (lf 29139004465157) (lf 29139004465157)) (node (lf 1126004373065261210) (lf 1035933474257109044) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6510338081) (lf 1130493675819008012) (lf 6510338081) (lf 6510338081)) (node (lf 3391789) (lf 675621310113693716) (lf 3391789) (lf 3391789))) (node (node (lf 86322065875085) (lf 864776896402423836) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 1026920777310224438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 138003608223776) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277151) (lf 1044953870872805398) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1089541) (lf 327691) (lf 127555698212902) (lf 1089541)) (node (lf 58827831877675) (lf 112156226453544) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167996941) (lf 918844282260521032) (lf 5167996941) (lf 5167996941)) (node (lf 7986798679) (lf 138004280197194) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046286980976582794) (lf 105562176667712) (lf 1044946177378304068) (lf 7527046286980976582794)) (node (lf 837769598262853778) (lf 8412634126500250615852) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882121) (lf 16643981402) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 6124985642184786214924) (lf 3195149) (lf 3195149))) (node (node (lf 12282224791) (lf 16644137080) (lf 12282224791) (lf 12282224791)) (node (lf 1432179870104207406) (lf 13690830900) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 6913024067) (lf 137998641741844) (lf 6913024067) (lf 6913024067)) (node (lf 3391803) (lf 7969786154746709934100) (lf 3391803) (lf 3391803))) (node (node (lf 1297089471455658000) (lf 112160655638556) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 125907840311429) (lf 7527172404258653405242) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076801067) (lf 1130500274633703462) (lf 61030076801067) (lf 61030076801067)) (node (lf 3211631) (lf 999900282681540634) (lf 3211631) (lf 3211631)))) (node (node (node (lf 11074117765) (lf 11543085067) (lf 15570763818) (lf 11074117765)) (node (lf 103915728511141) (lf 15033172008) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 13422641224) (lf 5302214727) (lf 5302214727)) (node (lf 141303956054201) (lf 6493929528659879837704) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1187857) (lf 13690830855) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 9150593961442522431532) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133398212635) (lf 137999045009434) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211543) (lf 6051225687487578062860) (lf 3211543) (lf 3211543))) (node (node (lf 972878684649324680) (lf 7527046286976412385308) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691421873) (lf 1117018059967332404) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307497681093) (lf 1130507970141470742) (lf 130307497681093) (lf 130307497681093)) (node (lf 3260741) (lf 6051225692985136201750) (lf 3260741) (lf 3260741))) (node (node (lf 1017911383462019235) (lf 8486529180390187106332) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1035937878814244998) (lf 12482986042) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676941) (lf 138001997414442) (lf 15906676941) (lf 15906676941)) (node (lf 3424633) (lf 122058139484192) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40134926016521) (lf 136347495333899) (lf 7969885249331675054128) (lf 40134926016521)) (node (lf 7449468971) (lf 1116987273641361452) (lf 7449468971) (lf 7449468971)) (node (lf 630857) (lf 1026932872340865100) (lf 630857) (lf 630857)) (node (lf 2056429) (lf 7305658325498614562824) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 136348770959450) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 100061598367796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690001999) (lf 792708309462679560) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277089) (lf 999876089398771724) (lf 3277089) (lf 3277089))) (node (node (lf 711654513434574986) (lf 10469408796) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033746499) (lf 7527172402059630149686) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 1130511268944838682) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211601) (lf 7305703369191469744150) (lf 3211601) (lf 3211601))) (node (node (lf 125905692565637) (lf 11543085096) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906183) (lf 900825485704495168) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040902862) (lf 999895882152001584) (lf 16040902862) (lf 16040902862)) (node (lf 9060401163) (lf 7010510435711887654948) (lf 9060401163) (lf 9060401163)))))) (node (node (node (node (node (lf 286725) (lf 85765396856839) (lf 828759099465662500) (lf 286725)) (node (lf 125355869642884) (lf 5771788328) (lf 125355869642884) (lf 125355869642884)) (node (lf 128106595131529) (lf 8412634137495366893632) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007735) (lf 1130534360165761072) (lf 1007735) (lf 1007735))) (node (node (lf 9740205152083120300038) (lf 864791188308672523) (lf 882809992917844030) (lf 9740205152083120300038)) (node (lf 35737416622121) (lf 8264961094718503436332) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 13691076684) (lf 1728595) (lf 1728595)) (node (lf 140754267504828) (lf 7010555456314998652936) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10134659219) (lf 1026943869403299936) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 102260621656116) (lf 136352328261814) (lf 136352328261814)) (node (lf 1576312102422495310) (lf 1130512367248523272) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3227943) (lf 8781442889593360089100) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 819740901202378780) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 918834385313693750) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 138004279803930) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359063) (lf 891813891356016662) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1138823) (lf 112159246352424) (lf 828759099599880230) (lf 1138823)) (node (lf 126456052375686) (lf 102261695397928) (lf 126456052375686) (lf 126456052375686)) (node (lf 99740291179273090748661770) (lf 9150611986836148224064) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 138004280098878) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 918836587893719098) (lf 127557845844056) (lf 81000834017446539126980612)) (node (lf 12886352016) (lf 105564659515436) (lf 12886352016) (lf 12886352016)) (node (lf 48934106587159) (lf 1035951066443415642) (lf 48934106587159) (lf 48934106587159)) (node (lf 3449251) (lf 7969876220142187741192) (lf 3449251) (lf 3449251))) (node (node (lf 10537312403) (lf 15436144742) (lf 10537312403) (lf 10537312403)) (node (lf 12685107357) (lf 109957203165236) (lf 12685107357) (lf 12685107357)) (node (lf 140752589668568) (lf 1130507969470382092) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244337) (lf 81366679289876) (lf 3244337) (lf 3244337))) (node (node (lf 103364630315148) (lf 7527172387765978988572) (lf 103364630315148) (lf 103364630315148)) (node (lf 125907571876035) (lf 123157516910646) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608659657) (lf 792723702625468452) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391845) (lf 738675004102967322) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 819749699509993516) (lf 8781505954281794551846) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 6040502312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 109958277021768) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 138004683096174) (lf 16577781943) (lf 16577781943))) (node (node (lf 9961593105863934033926) (lf 918844280247222279) (lf 1071984267817238596) (lf 9961593105863934033926)) (node (lf 1499191) (lf 1008900880974135340) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 1117015860944126048) (lf 15101272265) (lf 15101272265)) (node (lf 3211535) (lf 7231790286609372577804) (lf 3211535) (lf 3211535))) (node (node (lf 14563860629) (lf 864776894657396764) (lf 14563860629) (lf 14563860629)) (node (lf 105565935583414) (lf 704564) (lf 105565935583414) (lf 105565935583414)) (node (lf 15504007363) (lf 1130514567077117972) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 127555698065428) (lf 3309887) (lf 3309887))) (node (node (lf 1335331) (lf 1008892084881145884) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 918836584605384762) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941613) (lf 1130511269750145062) (lf 1941613) (lf 1941613)) (node (lf 3441009) (lf 882795691481792544) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7231862348606289805445) (lf 105562444922932) (lf 882806693846089776) (lf 7231862348606289805445)) (node (lf 1062952877965025444) (lf 868392) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7449862223) (lf 112157300277324) (lf 7449862223) (lf 7449862223)) (node (lf 1121531562716496056) (lf 738665108095631368) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214731785) (lf 126452897726550) (lf 2214731785) (lf 2214731785)) (node (lf 135802505339063) (lf 125355869110316) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357961242) (lf 138001460928574) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162395) (lf 76968632778764) (lf 3162395) (lf 3162395))) (node (node (lf 50029725442067) (lf 774704904928591900) (lf 50029725442067) (lf 50029725442067)) (node (lf 141300197695665) (lf 16643981364) (lf 141300197695665) (lf 141300197695665)) (node (lf 1044961022799544484) (lf 1130525562327777302) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227975) (lf 738672805079711766) (lf 3227975) (lf 3227975))) (node (node (lf 24741763391493) (lf 126454307012636) (lf 24741763391493) (lf 24741763391493)) (node (lf 48933166964805) (lf 9150611983537613340730) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960527) (lf 138004682096682) (lf 7449960527) (lf 7449960527)) (node (lf 3187075) (lf 999906875724562464) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 918820095219302428) (lf 7453277329477995986980) (lf 155659)) (node (lf 56628003282983) (lf 136347495333928) (lf 56628003282983) (lf 56628003282983)) (node (lf 1044945627757707400) (lf 1008911876090413120) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1007667) (lf 118759604789336) (lf 1007667) (lf 1007667))) (node (node (lf 106507) (lf 918834388870463542) (lf 127556101013566) (lf 106507)) (node (lf 4362477613) (lf 100067101294636) (lf 4362477613) (lf 4362477613)) (node (lf 6107586579) (lf 7114276950) (lf 6107586579) (lf 6107586579)) (node (lf 141303889002688) (lf 1044931879700398088) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10403111059) (lf 15033171979) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 12482723892) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269275294) (lf 1130534357481406472) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457321) (lf 127555697999884) (lf 3457321) (lf 3457321))) (node (node (lf 51129237069845) (lf 837755298638151708) (lf 51129237069845) (lf 51129237069845)) (node (lf 14161633475) (lf 918834386655871030) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 16844668960) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293529) (lf 7969849206241004863510) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1204363) (lf 125351036780551) (lf 8781442903887011250214) (lf 1204363)) (node (lf 26940786663433) (lf 105559156588584) (lf 26940786663433) (lf 26940786663433)) (node (lf 927853687049044106) (lf 1116998268758081600) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 991349) (lf 1130534361507938372) (lf 991349) (lf 991349))) (node (node (lf 95118293049477) (lf 1008908580441292858) (lf 7969885257028256448574) (lf 95118293049477)) (node (lf 3557187603) (lf 8265042159511796252716) (lf 3557187603) (lf 3557187603)) (node (lf 52232641470535) (lf 125351439925338) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178761) (lf 8191327221019652587528) (lf 3178761) (lf 3178761))) (node (node (lf 10537312389) (lf 868359) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 112155958018100) (lf 1564735) (lf 1564735)) (node (lf 17181712600) (lf 1130525561656688652) (lf 17181712600) (lf 17181712600)) (node (lf 3391797) (lf 6493992585651732906004) (lf 3391797) (lf 3391797))) (node (node (lf 12819095703) (lf 109961632350236) (lf 12819095703) (lf 12819095703)) (node (lf 13758963909) (lf 126456051843126) (lf 13758963909) (lf 13758963909)) (node (lf 136355080093924) (lf 1130511269615927332) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359079) (lf 828753601236353050) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630683653) (lf 94567328858156) (lf 1044957170481479718) (lf 4630683653)) (node (lf 24741897609229) (lf 704552) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 8412724213885960978504) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 206716307161204) (lf 828743704423596040) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695889) (lf 1035937874518523976) (lf 8191327257303536304202) (lf 1695889)) (node (lf 34638307581975) (lf 11543429164) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777865) (lf 126459138850916) (lf 1777865) (lf 1777865)) (node (lf 3326223) (lf 8191020978444014092300) (lf 3326223) (lf 3326223))) (node (node (lf 12416360585) (lf 1008892084880736284) (lf 12416360585) (lf 12416360585)) (node (lf 1581121) (lf 737332) (lf 1581121) (lf 1581121)) (node (lf 55531981545509) (lf 1130488178931875862) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440961) (lf 7453376399873705295892) (lf 3440961) (lf 3440961))) (node (node (lf 3422871587) (lf 1116978477548650524) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768226848774) (lf 9150503897146556252218) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742765) (lf 1130525563401519142) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 96760244813856) (lf 3359091) (lf 3359091)))) (node (node (node (lf 319495) (lf 125351036878855) (lf 999900284157935664) (lf 319495)) (node (lf 8707709976289488437388) (lf 864785690750517292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 112157300310092) (lf 14966972615) (lf 14966972615)) (node (lf 1007707) (lf 828752500516749320) (lf 1007707) (lf 1007707))) (node (node (lf 270353) (lf 704523) (lf 270353) (lf 270353)) (node (lf 100617327796375) (lf 11543593004) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 1130484879457419272) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 999876089398689804) (lf 3293467) (lf 3293467))) (node (node (lf 10404368996933625331722) (lf 900805692213329948) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1153027620231151792) (lf 8264979114614571089974) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61029808365639) (lf 1130493676758532122) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162443) (lf 7010510428015306260502) (lf 3162443) (lf 3162443))) (node (node (lf 55528088969221) (lf 819749693805658152) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933166964745) (lf 12483117114) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076833871) (lf 882802292242808880) (lf 61030076833871) (lf 61030076833871)) (node (lf 3416479) (lf 972888576092618784) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 85771235967004) (lf 972878685588357156) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1008906378532012072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1026926274868363328) (lf 1663051) (lf 1663051)) (node (lf 111830139851395718072385586) (lf 138003608961118) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1155211) (lf 1026920779659116598) (lf 127556503666756) (lf 1155211)) (node (lf 3288670225) (lf 837764095804915756) (lf 3288670225) (lf 3288670225)) (node (lf 14564352197) (lf 15033172054) (lf 14564352197) (lf 14564352197)) (node (lf 3219847) (lf 891813890416492552) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 125353654567012) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 105559156588596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510338141) (lf 1130485979237498892) (lf 6510338141) (lf 6510338141)) (node (lf 3244331) (lf 8191327223218675843084) (lf 3244331) (lf 3244331))) (node (node (lf 51129237020685) (lf 7379562406379015110684) (lf 51129237020685) (lf 51129237020685)) (node (lf 55530505150531) (lf 1026920777310191670) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 138001997414432) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 1044943975268007958) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 9329000488) (lf 909828290939273254) (lf 1597587)) (node (lf 1333091880732491784) (lf 1116998268757737512) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1679437) (lf 918844281186779208) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 1130534361642156102) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 12482723851) (lf 1071984267414585406) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 918828887755554860) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 15435874394) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 5682263784414951669772) (lf 3293449) (lf 3293449))) (node (node (lf 1252047979033059334) (lf 16643981319) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 34638576148527) (lf 1035940071326974004) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778806339) (lf 137998641659924) (lf 6778806339) (lf 6778806339)) (node (lf 3359031) (lf 792714901499232276) (lf 3359031) (lf 3359031))) (node (node (lf 35736342732817) (lf 8412634117704157593628) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907571875973) (lf 8265006138411358617658) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030211084331) (lf 1130534359360454692) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391851) (lf 101165404864538) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074084997) (lf 94565113888779) (lf 891809487940616234) (lf 11074084997)) (node (lf 11068532859376786292748) (lf 1026943867054456872) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 647239) (lf 1026930673317609544) (lf 647239) (lf 647239)) (node (lf 136905775456473) (lf 8191020976244990836744) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1695879) (lf 112159514902604) (lf 1071984269562069086) (lf 1695879)) (node (lf 11437512784544503578662) (lf 11543461932) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950553) (lf 15435907174) (lf 16711950553) (lf 16711950553)) (node (lf 3277077) (lf 675616912067182604) (lf 3277077) (lf 3277077))) (node (node (lf 101165137297544) (lf 774704901304713244) (lf 101165137297544) (lf 101165137297544)) (node (lf 1441187619047604256) (lf 15033172020) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 107598678076771388835266596) (lf 137998775959574) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178821) (lf 1044953870738587668) (lf 3178821) (lf 3178821))) (node (node (lf 12013838499) (lf 1008892085552283676) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 12482953274) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693645) (lf 16845832234) (lf 7315693645) (lf 7315693645)) (node (lf 3252619) (lf 127555160375328) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 126453166161972) (lf 7969849220534656024624) (lf 1368199)) (node (lf 7449485359) (lf 1008900880973856812) (lf 7449485359) (lf 7449485359)) (node (lf 6510207049) (lf 1008918473831350348) (lf 6510207049) (lf 6510207049)) (node (lf 893021) (lf 1044925282630533128) (lf 893021) (lf 893021))) (node (node (lf 11879456905) (lf 7114276875) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 900819985864507444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839366271999406604316) (lf 1130493675550572552) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3178785) (lf 7453223273088327909388) (lf 3178785) (lf 3178785))) (node (node (lf 102815008792731) (lf 1008892084880834588) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 102266795671606) (lf 4765294659) (lf 4765294659)) (node (lf 65427854647335) (lf 1130500273828397082) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342667) (lf 792716001010860054) (lf 3342667) (lf 3342667))) (node (node (lf 88253503491431971867082756) (lf 1026915279751708712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119310502125765) (lf 8265042170506912530496) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040902862) (lf 1130514568956166192) (lf 16040902862) (lf 16040902862)) (node (lf 3539325) (lf 747687700915863588) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 94567328481320) (lf 8191327236412815376420) (lf 1138821)) (node (lf 127005875298467) (lf 1116992771199516712) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 8412724209487914467392) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 1130512370872401982) (lf 2023603) (lf 2023603))) (node (node (lf 24740957888517) (lf 100064887128118) (lf 1071965575314260038) (lf 24740957888517)) (node (lf 105564995944592) (lf 8265006130714777223212) (lf 105564995944592) (lf 105564995944592)) (node (lf 14497235092) (lf 15435874390) (lf 14497235092) (lf 14497235092)) (node (lf 3285391) (lf 127555697967112) (lf 3285391) (lf 3285391))) (node (node (lf 10182836931262867980292) (lf 15301927012) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1126003273486450842) (lf 1116998268757737524) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510321753) (lf 1130494775330652172) (lf 6510321753) (lf 6510321753)) (node (lf 3440941) (lf 6493929535256949604372) (lf 3440941) (lf 3440941))) (node (node (lf 86321998758028) (lf 8265006121918684200988) (lf 86321998758028) (lf 86321998758028)) (node (lf 11953940559313576148996) (lf 100062672404534) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076843046387410583718) (lf 138004682096672) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3318163) (lf 747682203089240090) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 1138728) (lf 1071957877524906022) (lf 872488965)) (node (lf 58827831894059) (lf 1008918473160097832) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241755205) (lf 9150503904843137646664) (lf 6241755205) (lf 6241755205)) (node (lf 7986798647) (lf 1130534361910591562) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046286980775231620) (lf 1035933476472012864) (lf 8191327254005001420868) (lf 7527046286980775231620)) (node (lf 1387172460461703204) (lf 918828889097732140) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769417) (lf 1026943867457142880) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 666609713483513868) (lf 3244301) (lf 3244301))) (node (node (lf 100615985488019) (lf 774704900767809564) (lf 100615985488019) (lf 100615985488019)) (node (lf 1432179320012849198) (lf 6040502324) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 7181459523) (lf 1130500273425743892) (lf 7181459523) (lf 7181459523)) (node (lf 3473723) (lf 1044931880505704468) (lf 3473723) (lf 3473723))) (node (node (lf 1297089473536073756) (lf 85767947468828) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 15369543813) (lf 900822186095870010) (lf 15369543813) (lf 15369543813)) (node (lf 61030076604459) (lf 101166210785318) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 127555698114586) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 11543863340) (lf 127556502716458) (lf 13221601413)) (node (lf 97318390243469) (lf 1035953265466703912) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 136352864600136) (lf 6375989323) (lf 6375989323)) (node (lf 136904835801273) (lf 7305586267904576503816) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1140957193) (lf 13690830859) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 123156845821996) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905947) (lf 16845283360) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 6125012663782550487052) (lf 3227927) (lf 3227927))) (node (node (lf 118759605059720) (lf 774704903586414620) (lf 118759605059720) (lf 118759605059720)) (node (lf 106115691389105) (lf 15301640244) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 1130511268676403222) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293509) (lf 6125012669280108625942) (lf 3293509) (lf 3293509))) (node (node (lf 1351717) (lf 1026906484061798428) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 8412724206189379584058) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906676909) (lf 138002265882666) (lf 15906676909) (lf 15906676909)) (node (lf 3449251) (lf 15570763808) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740061023700435124228) (lf 1105972) (lf 8781541988576371720240) (lf 9740061023700435124228)) (node (lf 4228243495) (lf 11543150636) (lf 4228243495) (lf 4228243495)) (node (lf 794701) (lf 9150611993433217990732) (lf 794701) (lf 794701)) (node (lf 2056381) (lf 7969741112153366380552) (lf 2056381) (lf 2056381))) (node (node (lf 1812111379) (lf 737287) (lf 1812111379) (lf 1812111379)) (node (lf 12953526455) (lf 1008906378532012084) (lf 12953526455) (lf 12953526455)) (node (lf 52232909938767) (lf 1130500272620437512) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195173) (lf 1071933684510441484) (lf 3195173) (lf 3195173))) (node (node (lf 837756402579759242) (lf 7527091322972686172188) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 6644359235) (lf 900819986804178998) (lf 6644359235) (lf 6644359235)) (node (lf 128108608643271) (lf 1130512368456482842) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244369) (lf 7453277321781414592534) (lf 3244369) (lf 3244369))) (node (node (lf 94569074278532) (lf 100059182432296) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125705) (lf 109964048269376) (lf 119310502125705) (lf 119310502125705)) (node (lf 909421) (lf 1130525564072607792) (lf 909421) (lf 909421)) (node (lf 123154362793995) (lf 7231871364596804927524) (lf 123154362793995) (lf 123154362793995)))))) (node (node (node (node (node (lf 548869) (lf 85771235524636) (lf 7010555471708161441828) (lf 548869)) (node (lf 1368103) (lf 6040223784) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 918839884214009920) (lf 128107668906121) (lf 128107668906121)) (node (lf 974947) (lf 138001461477438) (lf 974947) (lf 974947))) (node (node (lf 13490004101) (lf 900819990092513334) (lf 891817192172601406) (lf 13490004101)) (node (lf 4362477615) (lf 8412535047308448284716) (lf 4362477615) (lf 4362477615)) (node (lf 6107619411) (lf 136353133035596) (lf 6107619411) (lf 6107619411)) (node (lf 17249018081) (lf 7231916385199915925512) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403094675) (lf 1035951068658057312) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1008908577555300404) (lf 1531963) (lf 1531963)) (node (lf 15034212558) (lf 1130514566271811592) (lf 15034212558) (lf 15034212558)) (node (lf 3260711) (lf 882806691430170636) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236557) (lf 100066027552796) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 918834385582129206) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 1130534358689366042) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178841) (lf 999900282413105174) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1204359) (lf 9060401192) (lf 7231916401692590342182) (lf 1204359)) (node (lf 1035927981061849222) (lf 12482723880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385855918090) (lf 125357211287616) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 1130534361105285182) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 102263910219834) (lf 1071975470918910040) (lf 95118293082253)) (node (lf 1466419) (lf 7527172396562072010796) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 123152416637018) (lf 52232775721031) (lf 52232775721031)) (node (lf 3482023) (lf 1044942874816839688) (lf 3482023) (lf 3482023))) (node (node (lf 10537312389) (lf 15435874315) (lf 10537312389) (lf 10537312389)) (node (lf 12953559213) (lf 1008916274136809524) (lf 12953559213) (lf 12953559213)) (node (lf 15101313240) (lf 1130512367516958732) (lf 15101313240) (lf 15101313240)) (node (lf 3260721) (lf 855765297221861396) (lf 3260721) (lf 3260721))) (node (node (lf 10671579287) (lf 900805693421453340) (lf 10671579287) (lf 10671579287)) (node (lf 13758931139) (lf 1026920777712959542) (lf 13758931139) (lf 13758931139)) (node (lf 136904835915977) (lf 1130500274499485732) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424613) (lf 6493992588950267789338) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 837764098019508268) (lf 7969885243834116915238) (lf 2483134469)) (node (lf 1417261) (lf 123151745466408) (lf 1417261) (lf 1417261)) (node (lf 129756131049668) (lf 13422477384) (lf 129756131049668) (lf 129756131049668)) (node (lf 136356019617974) (lf 5460866824533992112136) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1187979) (lf 109960223178824) (lf 8191327255104513048646) (lf 1187979)) (node (lf 34638307680295) (lf 1026915279752052780) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950553) (lf 15033253984) (lf 16711950553) (lf 16711950553)) (node (lf 3244303) (lf 7305577262904345001996) (lf 3244303) (lf 3244303))) (node (node (lf 12416376969) (lf 918820090991149084) (lf 12416376969) (lf 12416376969)) (node (lf 105565935583390) (lf 123151745499188) (lf 105565935583390) (lf 105565935583390)) (node (lf 15504007331) (lf 1130522263658627092) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 7305766418486741418004) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 1026906483659063324) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 8265060181606887161914) (lf 56630687883331) (lf 56630687883331)) (node (lf 893035) (lf 1130512369261789222) (lf 893035) (lf 893035)) (node (lf 3457393) (lf 909817289648668704) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1105927) (lf 109960223064116) (lf 891813893100847152) (lf 1105927)) (node (lf 1062946280693858444) (lf 16643981352) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893198023) (lf 13690912844) (lf 13893198023) (lf 13893198023)) (node (lf 1153058409375531192) (lf 891787497707929608) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 3288473609) (lf 9329000534) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 1035922479409578028) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584816600607743361050) (lf 138002266234954) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195163) (lf 792710503452639244) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 819740897712701468) (lf 50031738724379) (lf 50031738724379)) (node (lf 869299194305118384) (lf 7379535399074901999670) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1062975421309026468) (lf 138004279771158) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260743) (lf 6493992586751244533782) (lf 3260743) (lf 3260743))) (node (node (lf 55528357437477) (lf 10469851164) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 125356808634426) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960495) (lf 101166881923120) (lf 7449960495) (lf 7449960495)) (node (lf 3219847) (lf 1071964470836232224) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 85771235835932) (lf 7969786163542802956324) (lf 286731)) (node (lf 56628540153895) (lf 426024) (lf 56628540153895) (lf 56628540153895)) (node (lf 8560262138234951729288) (lf 1026926274868330560) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 811091) (lf 118759604838488) (lf 811091) (lf 811091))) (node (node (lf 221195) (lf 100064618528822) (lf 891820490707484740) (lf 221195)) (node (lf 3288702993) (lf 7084387488397454164012) (lf 3288702993) (lf 3288702993)) (node (lf 12470404365078690807826) (lf 737366) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3162371) (lf 8781442887394336833544) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 15033524320) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 900825483422728244) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269275294) (lf 666609718516678668) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522857) (lf 7969876222341210996748) (lf 3522857) (lf 3522857))) (node (node (lf 18143888187405) (lf 8264979100320919928860) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 112162400469046) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 138000520839200) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342681) (lf 8191210135125922136086) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1335435) (lf 125353386082344) (lf 855785095410728998) (lf 1335435)) (node (lf 26940786647049) (lf 1008911876090232872) (lf 26940786647049) (lf 26940786647049)) (node (lf 113263389532298) (lf 12885770304) (lf 113263389532298) (lf 113263389532298)) (node (lf 958565) (lf 1130514570432561222) (lf 958565) (lf 958565))) (node (node (lf 112710479093893) (lf 1026922978950807610) (lf 8191246185913173721150) (lf 112710479093893)) (node (lf 3959873587) (lf 8412616112101741101100) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907527) (lf 1117018059967332442) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211529) (lf 1044953869933281288) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 1106026) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 112156226453556) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 1130534357749841932) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 7305649324896429572116) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 918820091662532636) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 12214681654) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108541542600) (lf 1130512369127571492) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408231) (lf 7305658335394219212826) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630814725) (lf 1008900883859898412) (lf 8781650069469870669862) (lf 4630814725)) (node (lf 26941055082509) (lf 123151745499176) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756131000460) (lf 1008916274808094792) (lf 129756131000460) (lf 129756131000460)) (node (lf 1693419988264583256) (lf 7231790284410349322248) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302667) (lf 109960491778120) (lf 1044953874362466378) (lf 1302667)) (node (lf 65425170161703) (lf 1008900880974168108) (lf 65425170161703) (lf 65425170161703)) (node (lf 2040025) (lf 1117018059967381604) (lf 2040025) (lf 2040025)) (node (lf 3178773) (lf 1044916486805815308) (lf 3178773) (lf 3178773))) (node (node (lf 14563844233) (lf 1026906483658653724) (lf 14563844233) (lf 14563844233)) (node (lf 35738356162593) (lf 1026943867054456884) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604257418382426180) (lf 137998775877654) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473729) (lf 7969885233938512265236) (lf 3473729) (lf 3473729))) (node (node (lf 3422904355) (lf 10469720092) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768159698950) (lf 112162668904506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893029) (lf 1071947978631921702) (lf 893029) (lf 893029)) (node (lf 3391859) (lf 130849266024480) (lf 3391859) (lf 3391859)))) (node (node (node (lf 581639) (lf 125353386082356) (lf 127555698294832) (lf 581639)) (node (lf 3288719403) (lf 918828887084269612) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 1117004865827717196) (lf 16040714439) (lf 16040714439)) (node (lf 1007675) (lf 7010501413119470108680) (lf 1007675) (lf 1007675))) (node (node (lf 401425) (lf 1138774) (lf 401425) (lf 401425)) (node (lf 105015642742935) (lf 136350985551916) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 1130485978969063432) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 1071933684510359564) (lf 3375389) (lf 3375389))) (node (node (lf 10404369013426366930954) (lf 918820090991247388) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1153027620231119024) (lf 8412553067204515938358) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 56631493189671) (lf 1130494776270176282) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195211) (lf 7305658333195195957270) (lf 3195211) (lf 3195211))) (node (node (lf 29140078338053) (lf 837764092583575592) (lf 29140078338053) (lf 29140078338053)) (node (lf 5973286981) (lf 136351925076026) (lf 5973286981) (lf 5973286981)) (node (lf 13503516619794991923246) (lf 1130511270421233712) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441021) (lf 999910174259494944) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 10470088732) (lf 999900283352629284) (lf 548899)) (node (lf 88859811120682653817520134) (lf 1026920777309929512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081294923) (lf 105560230543424) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056439) (lf 16846225592) (lf 2056439) (lf 2056439))) (node (node (lf 1269899) (lf 1026920779927552054) (lf 972886383511928902) (lf 1269899)) (node (lf 4362477585) (lf 102266124582956) (lf 4362477585) (lf 4362477585)) (node (lf 14161584277) (lf 1035953265466703958) (lf 14161584277) (lf 14161584277)) (node (lf 3227907) (lf 909828288926007304) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 1117018059967332359) (lf 1220629) (lf 1220629)) (node (lf 1126004373065261234) (lf 1008911876090232884) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510338137) (lf 1130488178260787212) (lf 6510338137) (lf 6510338137)) (node (lf 3260715) (lf 1044953870201716748) (lf 3260715) (lf 3260715))) (node (node (lf 10478164982626875817996) (lf 7527136358968959959068) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 55530505183301) (lf 12214517814) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394310) (lf 138002265882656) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490139) (lf 8781541974282720559126) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 136348770959400) (lf 972878685722574886) (lf 1597603)) (node (lf 32438747504683) (lf 12885426216) (lf 32438747504683) (lf 32438747504683)) (node (lf 5167996997) (lf 8265060189303468556360) (lf 5167996997) (lf 5167996997)) (node (lf 8121147479) (lf 1130522267282505802) (lf 8121147479) (lf 8121147479))) (node (node (lf 7526974222789667537028) (lf 12483387450) (lf 7969885260326791331908) (lf 7526974222789667537028)) (node (lf 12550824099) (lf 918828888023990316) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348809) (lf 136347495776346) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 666609712812425228) (lf 3326217) (lf 3326217))) (node (node (lf 10256777044238822162438) (lf 16644104312) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11732417495893935570990) (lf 112157300195380) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 6778806307) (lf 1130493676355878932) (lf 6778806307) (lf 6778806307)) (node (lf 3522871) (lf 1071938082556952596) (lf 3522871) (lf 3522871))) (node (node (lf 53330676293661) (lf 8486421093999130017820) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369609413) (lf 864793390150582330) (lf 15369609413) (lf 15369609413)) (node (lf 59930565173323) (lf 137999849701414) (lf 59930565173323) (lf 59930565173323)) (node (lf 3441003) (lf 1071941381091835930) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221568645) (lf 94567328989228) (lf 972874282441244714) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 123152416636968) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 778319) (lf 125357748158536) (lf 778319) (lf 778319)) (node (lf 141303956185305) (lf 5682272789415183171592) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1695903) (lf 1008918476045942860) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578646) (lf 8412724198492798189612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885001) (lf 136354877866086) (lf 16711885001) (lf 16711885001)) (node (lf 3326229) (lf 6493929530858903093260) (lf 3326229) (lf 3326229))) (node (node (lf 118757323341960) (lf 6715389547731715719196) (lf 118757323341960) (lf 118757323341960)) (node (lf 175926222913568) (lf 1035953265466703924) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604257418382180388) (lf 1130500273559961622) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3195205) (lf 8781650059574266019860) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 9150593952646429409308) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 1008908577555562554) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315693613) (lf 138001460477994) (lf 7315693613) (lf 7315693613)) (node (lf 3375481) (lf 1071953475719790624) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1630343) (lf 136347495333895) (lf 1044939578966261808) (lf 1630343)) (node (lf 3154468903) (lf 1026915279751774252) (lf 3154468903) (lf 3154468903)) (node (lf 647241) (lf 9150593979034708475980) (lf 647241) (lf 647241)) (node (lf 1711434936395595868) (lf 6494001586253917896712) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 96766755176584) (lf 9329000538) (lf 96766755176584) (lf 96766755176584)) (node (lf 9076653869361651925142) (lf 918834384642424884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1130494775062216712) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 828753600296828940) (lf 3211553) (lf 3211553))) (node (node (lf 102814874558611) (lf 1026906483658752028) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 7527136373262611120182) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 138001058578458) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457357) (lf 1071939182068580374) (lf 3457357) (lf 3457357))) (node (node (lf 88255274378863047984037892) (lf 94565113888808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 8412616123096857378880) (lf 128106595147973) (lf 128106595147973)) (node (lf 1958094) (lf 972874284790382640) (lf 1958094) (lf 1958094)) (node (lf 3383707) (lf 6494001601647080685604) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 9328558120) (lf 101166210170918) (lf 1204357)) (node (lf 100066766635142) (lf 12214255656) (lf 100066766635142) (lf 100066766635142)) (node (lf 58829979639883) (lf 1008911876761583680) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 1130514569895690302) (lf 2056419) (lf 2056419))) (node (node (lf 42334217805837) (lf 1116992772475125814) (lf 972888582535184458) (lf 42334217805837)) (node (lf 12886352044) (lf 8412580083304722071596) (lf 12886352044) (lf 12886352044)) (node (lf 118761350267028) (lf 868438) (lf 118761350267028) (lf 118761350267028)) (node (lf 3318163) (lf 1071957875511640072) (lf 3318163) (lf 3318163))) (node (node (lf 1243008891726479364) (lf 15301640203) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1126004372998078618) (lf 12885426228) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321697) (lf 137998104870924) (lf 6510321697) (lf 6510321697)) (node (lf 3457325) (lf 6125012668180596998164) (lf 3457325) (lf 3457325))) (node (node (lf 103364630364308) (lf 8412580074508629049372) (lf 103364630364308) (lf 103364630364308)) (node (lf 11953940561512800755716) (lf 12214550582) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870068535266164902) (lf 1130494776941264932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490145) (lf 84665214173210) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409359877) (lf 94561490010123) (lf 7305766428382346068006) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 112157300195368) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167947789) (lf 112163608428616) (lf 5167947789) (lf 5167947789)) (node (lf 7986667575) (lf 1130534362850115672) (lf 7986667575) (lf 7986667575))) (node (node (lf 647185) (lf 105560230330375) (lf 1044953873959813188) (lf 647185)) (node (lf 1387172460461703188) (lf 9150503889449974857772) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1549291054346977352) (lf 9150612004428334268512) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3260685) (lf 6493920523659648335884) (lf 3260685) (lf 3260685))) (node (node (lf 819742003734659206) (lf 85765396955164) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405495) (lf 123151745466420) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504023779) (lf 138001058529300) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 8781442893991406600212) (lf 3522875) (lf 3522875))) (node (node (lf 10625756967207516209168) (lf 1026906483659030556) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 8412634141899923931268) (lf 8265042167208377647162) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 58830516477995) (lf 101166210834470) (lf 58830516477995) (lf 58830516477995)) (node (lf 3309935) (lf 8191327230915257237530) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074183301) (lf 100064618266676) (lf 1071965570347876394) (lf 11074183301)) (node (lf 130304007577765) (lf 125351439925288) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 112156226535500) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315186392) (lf 7969669054559328321544) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2214731789) (lf 123154362794070) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 8486529189186280128556) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 137999850315814) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 693631311247785996) (lf 3277079) (lf 3277079))) (node (node (lf 118759605043336) (lf 774704903854850076) (lf 118759605043336) (lf 118759605043336)) (node (lf 141300197744825) (lf 15435874356) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108474179749) (lf 1130512368188047382) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342661) (lf 792716001010778134) (lf 3342661) (lf 3342661))) (node (node (lf 29139809902627) (lf 9150611967044938924060) (lf 29139809902627) (lf 29139809902627)) (node (lf 1035941177349128326) (lf 1008908578226700346) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906480301) (lf 138003205521450) (lf 15906480301) (lf 15906480301)) (node (lf 3473785) (lf 972881979022753824) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9740205138888510980100) (lf 425995) (lf 8191327243009885143088) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 6863008545114027376684) (lf 7449468967) (lf 7449468967)) (node (lf 6510190609) (lf 125358016593996) (lf 6510190609) (lf 6510190609)) (node (lf 2105581) (lf 1044926382142177288) (lf 2105581) (lf 2105581))) (node (node (lf 5570207763) (lf 1106010) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 1026920777309929524) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913153249393756520526) (lf 138001058430984) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3260709) (lf 828759097855049740) (lf 3260709) (lf 3260709))) (node (node (lf 837755303000948874) (lf 819740900128636956) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 13356277955) (lf 8265042165009354391606) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643239) (lf 1130514567479771162) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260753) (lf 7969786155846221561878) (lf 3260753) (lf 3260753))) (node (node (lf 125355869642914) (lf 102258474123304) (lf 125355869642914) (lf 125355869642914)) (node (lf 128106595147913) (lf 918839882871832640) (lf 128106595147913) (lf 128106595147913)) (node (lf 909361) (lf 127555160989744) (lf 909361) (lf 909361)) (node (lf 1105931) (lf 7305658340891777351716) (lf 1105931) (lf 1105931)))))))
set_option maxRecDepth 524288 in
private def p40371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23433e8de5236e470406981b1035a06a47218d691b0e06840c3810100d645ec8d480c504ee374410f82c502621b6c34a86e702d608f44f351c18d4a46fc33891c0a36f1a948df8671236e47068ca8346a36f34bc3528d9d0066468c6c381871bca19f433d826b03a6374413b806d006e037c04680d7036206b42198e431ad238f48bd810109be46da8dfc67d0cf609a28c2c6a50cfa19ec33880cb068e0a6c13486a50ce2032c1a3829b1c0a0d348af80cd018e091c33e8679015603c421783711a1a38f4170806901263744138822d230946f62348510a3771f943b051b988aa01bc06286c30d8e1a4434c87790eca120c27c83c8a36f05b406286e70ee71f9c362400b82da1b9c37586950d3a1b143b980c50016108a352c6a51c3146d637587bd0ee508de03580910ce246a4062823704722fb28d9c69123631bd40dd51a9820201ac8d451af8ce20d1c06c834d08a246b60dc91a7818a461c37a51a58ce2468604b817ca2ff45fc0c380951a5d4596311861700e601d417c91648d4b19c43528e0506ba0d1c065829c8d4b379435282491b6a092c697805b012a09bc3388d9d234a34348d38183016a032c8af817d058a0b8c1708d871ad2374408081cb2341469e03480eb04de02448d381b1035a06a47218d691b0e45ec8d5c101018a46a636186c50d8e1a4434a86990dea1b9c36e81bb02da13e409951a784de0244338834b068e0b841a684771ba1469602d80950cfa03c40fe80b5006605340cf91a3835245aa23bc22d01d601b40dc86f50df21a4434c86c30d62031423b8084a34301b411681310426467e36f87bd0e0d4676098807d23371b648ccc7e50d59464e37b91838fce1b42352d1931c320d74702918313f61a9433881ff1b6a08a46e882e10695464e8c18671068d460e8c9884d1096379406581b1035a06a47218d691b0e04048c18e3d226238d42588ac2a32f1fdc3e65193836206b40d48e431ad2361c26f8e3d2262464c71a519586ba38628c9c4b11599445e04c9116a3231a7c38447b58fda1ed28c5c709018a1a7c36542058ce2462a0ffc1ff004208128c7c097231546360e582129c7f144472146a58d4a459471f518b821a06028c4c299018a1c8c8c3c7e50d85461607782990e461a4436180c508a611548bb51839b0e36748bf917b011e19c426f8ad1152608f40b686e70d2a1b148c0c0ed018945fe0c18185030e352c697917d80b202d28bdc46108ba45de71a91311c79459633880d3069538fe3528671068a0d2c0d881a91c7e34344fd8e1906ba3814116822f1ba221646da4e3f9c3236746c38e430cfa19e40a9814d1c7e14a46a5819f0a3206144b0515f8ce24576065834a95d301d442cc1d3043d1a9635286790c2e2164180866090b31a948ae865d1c311a9672286a515dd1f1e30186a78d4e1f1a352c6a50c6e2b32355c371068d1a968ae84b50c961f6c35287c50fae1aac8af8ab315da21642e38603050611ec560917715d227ec1498aa522ca34341f5822d1c6a162c6e851658cfa19e430f861722ca44c42d0917985c20dc28b2c67b088e112c1dd9164a2ef1eb45598aed0a7215dc1e28acca2bf2bb425a84070b4a343457489fb0b8e18d429c864b0fae1f6c35586a50f5a1f142bc822d0c0545768ae915ea2eb01dc1bf83daa2e7008c8b8c03703f9457e8af8aeea2cb03c404547e98fd219da8afd15f22c945be310916d8762126a8b5c67122d3025c0c05165a2ca39128b3c46d0a2145966b48e3f19d22bb48b28ab30b4a2ba429c86350c9a1f5c35587ad0aee12ac56651659c7e458e25d8acca2c30b8470c515f85c638628aec6790c2e1cde18086628d531aa439b515b86261ce435587d70c9945068a08738a2b3075c0ec862aa2af132c8aac5a70cbd44f689e8738a2a71f64396c7ed0e5945461d6849aa29f1f6c352914d8e9a0d428a5c28306a1452631d83c50965451e321868905fe198a3a4c6ab0e911cd63fb8734a28b06dc1a951438252067a8a0c7f70e55446e15f87d18cee446c39747918fa21852377c7910fee1bba89fc7f70f2144f63fb87d68f0b1fdc3c2431b8ce20c6a89dc7dd0e5d44e62ed83b7088d44de26386870cbd44d61cc80190eaa1f94347513383aa44b2215c387085544c604c8467070e10ca897c6870ccd0c763388323063944b6338831ca257032c0668508a2530c9c342512787d23aaa892c07707ad448e3b385878f7a1b7a2bec3d90afa161c315512181a2035401c511f8c5e155c88ec6770f4e446e3ee87eea23301dc23383d6a22f11a4219511580ee197c32083dea22711c406c51118c821992887c67117d9443603880f50115442e0389109880a022a215c09908ce10aa285cd0709be3422283c50b01ae141a883c67706a21fac3f6874aa20b0cac342510386521a12880c4eb0cda10742e590ff89c643f633b879121f71fdc3f450f98c5a19342a890f78fb21e963f687a4a1eb19b427585d921e7094c878c6770e3e1f243f850ef8c4243b62ef8684a1d719b4275841d09cd43a6343830121cf135433150e5822a05ea871c62d097a1942327c62d0c72193a870c491092600e286fc66f055e0cbc18850dd89d219b427c848709c5436e86d84b909762fd286dcbf3097a30325bed0db16fa12f45c950db897212ec5bf50d9841e08c2325c62d0c95435e23d848118ed) (ReplayFast.packedGroup 6 0x7a41b891f70b2a0d141628aa51c1238544fd8461050a0a446ac8d7724cb12c4080922aa36b09bc1388db6a2c301ac6f08ddb22c246d2931d255069548b6230845d2459498633881ad05c60d2a92fc0f12415497608391a2a4af495c8e9525b83a607f28bec0cb019e45f292cd25924b6344c0c28d16a4b7063c0c38d32a4b334d46b5818b1a3149360a9924ca4a319c492851418c62450292bc67124a2495606b85f6a4a711442fb525186960bf41a3514185564502927c1530c4249360a6849ca49704c408080fb1a6549261209247818a1dcc38947118fca1c428e1cddd2262376a8afc1cb2386457c5325245839615cc10d5243a3c24632920c7d50e0948fe0988d54a47b08a41168cf4a4771f5435852399a0e44c4682521d80da08b490e5237812236da91ac0eb1b1548ce2de8dc8a463060c0dc46998d3246fa917c45f08c648b66e491311b8d48ae03580c523c604da914c0ef0189450615e91410625489e3fb8738a44b035c1a5522381d6039c67952218c620af490fd1530c99487601f807ca43737242b98e2ea4331f9c35d5217858a46328cbcd6f1afe15cc8988d7ca1f7185433b90fb0f991e8e2a88615232e1e8a90ac5e31971484e02d80b4a423024403681cb23f20904381920f8fce1c4a8f0d1e10e09483636187e50d71482e04a8051016948263388beaa40f19f4902c141033d212e33e805100a6068a351c45f08c638ba34fc76b018a1a8c36646918e021c24348869f0d5a1da442552038d32480636380c49097212c04051ff818a0f2c36391fd8faa1d928fdc06d00de371a8fcc1cb042947de33e86790ce2188c30b82f906e20d128fac37b23e712c41e751f18ae60f2a8f7c45f08c647b66fa91311be547562de837b09be10a2102c097040947468988e30a37f1b74098516181f204048d18d729bd335f48988d7e9b4f040434e400ba3a6002a34ac07d000604c2005c6a5001637a48df80750cfa19c4170834b043e033c06b81b1035200dc0e281d3034210cc8b086951b1e35d46908da71ba637f46fa818709be09344af469580d607a48e891d50d2a09241258d1aa3ab09d46cb8d291afe38e4075818708ca46aa8e8c67d0342347c6d08d731b1a37746f0824f030e137c4af5161835a033c8e88d54801701d400581d322c247528f5d1e301891a7634e80c4a3d31f5436e51e7896235628f1c6dd23c31f54363469d8d3a1b228eac6a50bfe37a28bcc69f0e51212e00383ca846f16f46b041e9811e02446b9400b8cfa19e4338800b22f104863f286d88017002c33e867b012a099403a86a50c3e032c0d881ad0352212c048827b23c6478410f82e123aa014404580b9016a060c0cf812100720e842b38d77046e09240f491e581da363a11bcae503db07ac53e41e98492363c6ab8dfd08ca08da0f2c1e503da07a453b51e39b4e35446b68d891b6603ac23291ab012a060c0c280b500b234da8f0c6a5012a002c425827b012206a40d681b1019619f433d826523a6363c6ba8d571bfa11948ee8cfd00a202d40c180ed2355477e2de84df14a146ae03591aaa3bb01ac02080e523b301f48ebc0c5230f461c35651d38bfe1a928dac4b1026d4586170821e909701d410f82e11ba9002e33e867b012a09943528021006600dc8d1884b23ae032c06b81b1017202d4219819f086a060c00581ad22c1002e01991a3038a19f433d8265012209ec8e9806b001647646ba8dfd1bea040423284df0b7a109c8da816ca3b71ef437551d9845e092434a8e0b029a341a34ac27b0122117c2de8ad104821c4c34a86c5018a03ac6b584df1b35002e6d38d6d1b1236cc6d8810101d6002a8ebc67d0cf219c48bcc34722f20d2a8eacde9045e33fa8e9c67d0cf6099433891d106960b841778d58a3a300cc8d1803701ae06c40d684331aae35446a68d611aca09242de84df15a145868b08d54909719f433d82650d4a212c17089fb14ca457c6ea4dad9b5a33d41f38daea2bf19c411d8a26909700cc8d18037004219f433d809504ca19c41a2915f06960d3405c80b501ae06c40d68435030610cc8e88d571aaa353c6b28d511a9a358413a809101d6119426f8249109646228e8c06b22c2474413d80911bea36c46cb8e39049203ac2329188a3a316f453251619b1a374c6b98de11bba03ac13a808f0202002e23284df00151a9633e867b0d4a45841329185236e38628e7c34d037146de338835d232b0b841a25185a2c236d48db91850c4237448ca822b1a1a39140388051011647362028407093546568b08db51ba2071c03691b7012a461433891cd1c0a37940488277239e46541a58347058a0d7410987050faa459436380d908a203128cacde504ee024403686710362390c8bd80c50d8e1a64382918d058a46528e7c0ed1b3946568ca83448d3b1a7436f8130a39b4584352867d0cf647261418264a38709c40368671018a4624363834d0d320d1438282c5042545868db86a5048e19c412e8de51c0a024413791c3036206b40d48e431ad2361c6ce917b00d603ac06286c70d321c148b08dd1239246248c691cb869a0b141a251c981d608b46868e19239246a28ccd1990e0147260a68d9d030a352a8b0c07503a6458410f51c78b4a080a8e2c7e50e01470e8db86a504ba19f433c867106960d1c8e0c2fd06e146de8db80cf238146de6978d9d01be)) (q (ReplayFast.packedGroup 6 0x2eda3b9c019018a1dcc34947198f3a1c6296ed2dd1b0d4b7e2198db0a5bb0c346f252db886637d23acc7d50eb11dae3a3876aa5b303cc6db82791b864b5e1ae82a4a5ab114491792d38bee3742376c7450f3a1bb2906d20d01894b4636280c4a59f03946c5524b8ce2492c098809701f205fa966cdd3061a37aa8cac67123294b2e0c181870f76348a964c30d02d54b1e03480dd258d34de01e803f1a6e344c3dd8d3ca58f028403f92c5a4761af2961c10102614b06186823e89cb13a424384f909c94afe27c8cc0a57b19c40d48346a57717dc70252b9812208fa0bec0970cfa19c414e80cb01e605f4953d16b020e0692928c28906ad487e04b867d0ce2007c02f805b243d1d2633d826a8e5f05cc887807924ba0c0417e820514ca19c45f68c2f16c6336431882ab0e921cbc15f82bd022e08bc0ab8357096a1d4432887530fc51cbe3a48a6502e6443c03c925d05fa30bc5b1830119b218c4102867d0cf61ccc39787530fba1f8c3a6835705060a243288aed096a09a492b81568e9319a45328173221e01e492e867117da0bf46178b630e920814311861724a20bec10382ab0c620d3c9538a6502e6443c03c925d05fa2d8c33e867b03ba078c57692b784ca450613580f305491d261559141062608bc3a452518352494292ec2050c46185c0aa925d05ed4ad62fb8d9c8e771fb439d52b380d203940dc8131256347a437c47178f7a1c5a957c0cb05494ab633c91a6a51719e494552a981e64aaa93bc7810e8e1b02887d277221e34cc0a88d76a53f0dfc1eb52779b0219e46b5852d0a42331a6b6cd6d242703cc12e829ca34f14b4283510fa21e35d433e8117033e35dc0b982fd13ce49643dd8d6d01e60b149098d7924ee0b9c6a6829d00d6492c6b981e9048e1b7c13c81c90f7a469a93bc1731aee0bf45328d6f24ee08ac946c14719e1484e8878d750cfa045c0cf8d7702e60bf44f392590f7635b407982c505c20b8c6b78d4d053a01b40e3924b048e1b7c6b981e90f7a09dc8d3c7170481443e08b8621093a35ac0b98d7705fa29940a98cf1045a35bc1708d79069e30ba3ddc09501e6097490947398fb61d320b9d1a702e632e4310849d0992331c2838c9f09f2360a27ec5130a0d05ce5328739221e469c94f8baf040a025c4978335126213f494680d7035635940b98d53044a216410f856b1aaa354401b81c516c6078c21982411ac21c4c22e85f70fce1eec6b44173840a13f494680cb012e19e433e927324f20cb41b6892f0ce2083c66a817302fe06949568d51255208ac0288ceea55b19e433e927324f20cb41b692ab84ba0a820b9c0cb040a34c404b801f02e64aa44f3818f1a2a097405a528d840a13f404b86790cfa49cc93c832d06da24bc338817d22d60694019801f01e6087c6a9820f19aa4a34954cd5116c608ac0f58cef19a2359c2d2808a89fb19e433e927324f20cb41b6836b125e0b3416884fd22d600cc10f867d012e19c40be81a5197219a466f830316c64a3466c8d9f03c62bb40598c8509d61744951c64d253319dc3ec87ed0fd513f61668097125e19f433884fd034a279c0bf8033043e34e40c78d1c89fb06ac06582cd040a025c33c867d24e649e4196836d125e187c33d867109fa05fc019801f043e02d405b825d1b3e2d8c0f58cd1125b0edc2b344fd859a24b4498867d24e649e433c832d06d6060c9518d392532373407d815319ee03940dc84fd0df247a409952a3859a0abc33c867d24e649e4196836d050624bc1128b630c624a8c57681e3254d4a8e318892f10b20b34157828301664a8c66881eb254f0af411892a58e621c363e4870ca547321430f867b0ac61694950c47b18b54a7e8d38739221e24bc532867d0ce22ebc19a8cb9126624c46b582051a9e0b346c5822510b2087c2b58d8d1b1200cc01b81c516c6078c0bf818115da09040d280d701661c4c21985f7190a1f9c6cb8d9d082e1eee3dd85eea53b0fac8c3c0c5230e01fa94dc01f00a2487e0d2817ea34f19c490f8097020e04a40bf44fd866a32e427c84fd234e06fa94cc6790a52354c6c58dcd1b9612a428c8c92a43f1ce4196927324f24a546a681171aee0c0c5d78cdb221e1ce415782d116c6336490f82bea52f19f433c814d06d54a5633e867902860daa949c4c909394a462fb8d688e731ce488752898cfa032c944829ca51f19c41ae83448e731ce45d7528d812e19c40c0817d0cfa00cc00f8107251207f2945c519095213dc2948c92a51309740d25287a3a636ea3c9c7ed0f25456e2d185628e730abc334873919b218b431c915a8e730abc5b1863114ca19a433883130e721fdc39592871c0e49ac6bb52878c3e19ec3108b63057a0afc0ee81eb022e33442b1865d09394a1614983508fb71f743ed52838d960312940cd79040a356a93fc2051aed49f631882ab057d49ee2198e1ea4e70d34939910ea4f319c49398bb6a4ef35bc6bc86230c2e19c46a682fb059a49cc5b9527586ba35da939cbaf065e30ba3a4c3510e921ce2938d1f90be315ac2f8526f85560af2936ce1f08be389a935c1a9069508160d38204a4af025c3389256a4d3025c338803d007e34946a09257820e066c0bf51f79ae616f46bf46aba3a6495c141867d0cf219c48fb86aa8a17142c678526788e217da8fbd257050619f433c867101ae06a40d681b10bf6) (q (ReplayFast.packedGroup 6 0x6a40348239000649a4098827923d508e6074930d1c82089c0d480d701a6033c0348671047205fc019803501f210cc09886df0f7a1b243b380c504f209ec1108e1f1c4e15ac2ca91f51c3908e603c8239260606a411c92e703064c3472081610e5e01a406286c902061ef435d8743049608ec19e8deaa5cf09e41378dea8473060c98681a901ae01a411c80e90206031413c827b0bee389a871c51b09622f4a081ce41044e06a410280690c46185c36186c70d921f943ea87bd0d5a1bd436e807f026203ec08192e725fa06ec5cf82f706022d3465d8631057e454c87152e79a32495c69a42398306058439780690136037435d82470472093406286c30fca1bd497381d3243e07f235dc0dd261a390411381a901ae034c03480a1258e1af435d83e10faa1f9c36e86c5026a0314258827904f63874713859507b94c367208227035606a406580cf00d219c47118d9b1bc203940488279261a031436186c70fca1f5435c86f50dba4bb4098834d069e03e400180fb1bfa05fc6a4829d0306495c12380a11a594c360d580d7260e38e48988e3108c617dc721530781ae116c22f8e311c8647862ca85fa9c8347840d582c5083637346f081610e5e035c06980cf043e390401b85ed0866390c2de8e38a3c3106c8f092cf9b6e106c91681a91b864b3c0b0872f01ae01a40488279018a1b1c3ea8765260e37242de92d2a60f106c916822701ae033c03491310866371c1b9838109620f241f38dc4a3c3035c8f092eb88ca17dc8bd51e1844e06a48f087650ece1f543de86c70dbe4c1c6eb92eb04f6389c2f68e24a60f47843b287d50d8e01a49868d8d01ca4c1c6f180930bda0314987c2811bc94c368f087650faa1b1c0b0872f01ae01a40488279018a039498385bd25694c2e06b80cf00d201e46d89131086636bc1b98381096236b41e45309a5f636828f0d1e1260f0b1411381a901ae034c06780690ce2087c1128033006e05fc21981831b2e387c6ee80e5012209e406286c30fca38ec37a858b037238bc197930589622f528f0c2c5044e058439780d300d247842de82251bc615ac2c591f51bb54bee0698858a3c30b1411380d300d208942b591f51ace38d42c58e449acf16542f68e32844f106c0b0872f035606a410280691aa6353c6ad8d6501ca4bcc6aa809104f2031436387d50eca478416282271ac216f46b38d68844f035c06980cf00d244c42198d5f006e0dcc1c082271aba15ac97ac3e7079547ce2b582209acf17b46b351e1840a06ac6b292f30352356c6aa82791a9e03940348091018a1b243de874323c2355c1a7833aa3c308140d58d6525e606a46ad8d5504f2353c07280690122031436487bd0e86032c8e7c33b110b0d3415245ed81ae16142fd441b82c21cbc0d581a9040a033c03486230c2e19c410382fb23e617b46a78d5b1aca039413e92f3110a4bd48e780c51a2a1b0c362803d0fca1f9c35c86931aaa072c20d817f0306028411d8b74910b08140d485ed1ab609f46a780e523e6188c30b820705f6058439780690cfa19e41b68d57045a0d3c44292fa8bdb01e48f085ed260703949118d8e8bdb47848f982050352188c30b820705f6058439781ab01ae01a4982822d1bfa363c6e993030bd94c168f9930504fa1a528ced18d1b191a5603486950f3a1c241098013000a467234ac0690d6a1b8434a52f188ca45ea8f0d2f123e608140d486230c2e081c17d8a1e8433478410c5305a3e608140d486230c2e081c17d81ab00d249a46c98e2301ca01f435993038f7a4bf45cf53019b2e44c46ca52fd8df61b7c06780690ce204c409a80f909f205fc97cc18303754bc606582a504564bf48f98069069a4bc413e92f91b4206ac6f080d701960a842fb825d1bca347c232808d018a0cec36492ff8f7a1d0a97ec0cb01ca03746c492ab1a314be613e91f302c21cbc0d580d700d217b43de874306754bb606780690ce24bb2978d1f302c21cbc0d581a901ae033c03486711b2603946eb85ed0f7a1b7c37d92ed826206e407c92eca3e7058439781ab0352035c067806925f20b349788d931c46082c10780e51bae02442fb8e2708ca16f40628e1f0d8e44c421987d51c3a0dcc3b291f2a5f3058439781a9040a01a433e86791a9e356c072827d25f20db4944822d069e230c97dc2051a9e06a46ad834f0356359497986712312355411d8bb8a5f308148e78d15007a06ac6b292f30352356c13e8d4f01ca01a497a80c50d8a1f9c34986c30fca1bd435686b902c21cbc06580cf0ce201f4104841b02fe060c0dc80a125ef0d34123829c883708146a780d7019e00d407c8107086600646988d610836063c05151cf840a06ac6b292f30352356c13e8d4f01ca01a497a80c50d861f9437a86ad24ae34c401f807d045635448e787baa5eb02446aa52f388ba11846b091311abd4bc60d48069059a49a46c980e500fa1ab43f286c30db24bac977c2771bad4bb60c1817ea5d706a46c980e50356388c03492eb1a8203ec09984b11c3a44c470f809308ba0312975c1a91b2603940d58e2300d2495c692808d25d3115c06252899bd60b346ab51cf830608146a88d4f239e4a22973c0cb0cfa19ec1358d89239e0a722f6c277039602443648707018a086c2b585ed0bf645ec72152e58ce249aa971c10101220c34166816b258647a437452e1a4e6) (ReplayFast.packedGroup 6 0x82e0d880e50206035c067806908361ba423a86f90df61f543de86970d621b7438286c90e4e11dc03e822d041608246ba8dfd011e0404062801908ba0dcc96d447781ca01a40008003026611dc116820b25d237f223bc0e501ae034c034808507c211dc6e98dfd04ee47e4258856b07ba37ca23bc03d000a000401d80e500d209c4691818308ed11d637481b101ca01a40e081b9030611d436c86df0fca1ef435687230d921c1c394807d00760004002803d0e4a348e06b80cb019e09c414c80c5042a091c2f480b50bee34ba394c1b1045a1c9628d8dfc88eb03940dc81c10cf219c420d82c5068a19f437483710362040c23a822d1aea37f40c285191a7a05446fc447581ca06e40e086790ce2106c16283450cfa1ba41b881b1020601a4699808f020245c409987250e52348c3ea879d1bfa1ac43658271010a11d40624d339b0614646918d81026603ec0a88d32a2e3060c0d88101030a061c0998d231bfa34b46a482710532367e123917c9a4713e452946e988360b140d880e5251e38543748da91ada1ac43ea86f911c3146c0e046e9820635dc04780e500d24b2c6ea91a904ee4ba220dc1030dd2106c6ba8d7706ba238220dc6e901ca01a4047810125864acc36c86df0306061c3f287bd11c21ab436487071ada106c1ae8d229adb01a4115804100f9348e69187bb1b510f0e11380e5020601a41e18d6d0dd2367c6bc8deb02024b0c95986d90306061c3f28e411a4a1ab403f87bb008236aa6cfcd6d078604bc311861705f6089c08180d70c3e367c3978d730bee361c8fb85bd2262465c2d08bac9b3f039413e80d700d2023c08092c325661b7c36e87bd0faa1b243a080c5066e17dc18681671bca17945ce4d6d8786040c11380691ade370c96186dd0faa1d046db82791a730c3419b43c3825e040c0d9822701ca01a41e18d6f1b86367c68e8d6d030634e40818d6f1b8636dc186867d0cf219c41b68bb89adb040c6b780e51ad9367e0818d6f01ca061c6b6c6bb061a36da69cc08f01ae1eec6db8d9f04f20c340e486bb030a34e48be8247047e17dc3898dd10fce48bc96846bb8202023c6d8816a8787040c07280d701a601a433e8679059a35e46e2808f02021aec0c181a11ada06e41b686f90df61f543de8dd70d2e1ac436e86c904ee04cc062917100fe00641f083c306e60f5c70e5171819601049558daa8d77040c1668d79011e3714072812f0196033c0348e4122e200ec01e8041008634946d58e1b016a02dc3dd8247088a4a2470f822d04e2114c8c4422781ca04bc08180cb019e01a4338834d044e0b141a286bb059a35e40478d6d1c8237148b8803b007a01040218d251b56386c05b87bb088a4a2470f822d04e2114c8eb8084a2e3040c6bc8101011e04bc0d980e501ae034c06780690cf201fc35687e50d1e00641b984330a0e387c296837706f6386c70e83f507ad37160e58dd69adb19c41628345059a03940c18dc503761be43ea86b11ada39061f080d701a60fac1f88e1d253e386a6e2c1030ce20b141a2812f09fa06ca6b6c67d020606840c18671058a0d141668d79025e06cc27b80e500d201fc0428041045a35b49444db18dce1f9c37b8dad89fa06ea35dc34d0ce2089c1628345020619f46e1832f1b82450c0818d6f0cf219c44c98185036e34e45f081510a59089e1a680e50206032c034822711c235bc04792c30db21b7c3f287bd0d721ab436492d5018a36b46cf804100fa08bc6dd8dc1053a4b6412386bb1a3936b607280691b5a01f401e8d1d0f7646d46dd4dad820635bc047834d01ca032c1428dbb0f760a7468e8247007a1aea470c10301961ba447082a51ae9238637480e500d2023c96186df0f7a1b2438392af08351ba6072822d04e21a5235dc1870141106e06b8dd3039609dc062821b23de15ac2fd8e04844f0d34081867d0342089c35d808f0cfa040c0d080690d764b0c36c87e50d5a1b7c3de870711c208ac11686dd0faa1ba40808183083605b40b584df1ada37f40d892cc9adb484c6d98da103624b8c6d548e181ca035c034869500fa09dc13f8005042e15ac2fd8de48d77039408186bb0d2a09dc6b946bb820608b411588e08837060c072810300d2106c3de86df0df64b0c09a81bb1afe144c89885071afa12c46c1441b81ca1acc35d841a91c335b46ba46bb8e0e1b2433e81030342039406b80cf00d2010c35d9131085e111471484551bb209dc06246bb808200146d888e1045a1aea470c0e501ae01a434a821704fa09fc2b58e1f0bf6461220dc67d020606840cf806900f201f403f822d0456106c6d886bba42637d220dc05901ae033c898842f086611146d680b322e1089e33e81030342060c072812f01ae033c0348d6f011e040496186d90dbe1b743f287bd0faa1ab436486e902d605b41138dc9226210bc2228dc71b8a0fac021807e844f023c311861709be37340d882fb1b8649cc198841f0189040e0d5841b02064b3c6e64103844e06ac06b930d04724bac08142398cf202440498d8d238612c4295851b11c1040e7208227035201a411c8dd71b1a039435d80c50d8e040c3ea8003237d1aee06b82810bee3792081c2271b1a03940d48dd7261a390406580cf00d219c436186c70fca1f5435c86f50dba04c497680f9069a0d3c0bf8dd303060a740818247014108e60748e41044e)))) (q (q (ReplayFast.packedGroup 6 0x82c95580cb01a6074c19b52f3895e43ea19bc21f058a221419b52ed81960a82975c103041607a422a806924aa4aac06286c90f7a1d0c36387d50eca0b4406580d3079615ac974c225053a0b141a68336a5c70d3414e52df8042088296dc67117b62f5426f92d98962358296bc10325ab1cbc969d1f71b0d4b3e2de8428a577040c6b98069035e355496186bb256b0cbc0dc52ab84f24c3a94fc6c70faa1d941b9803700d20f9c8f983caa5230b1410f52898866377293dd1b71c2948de8db8d58a45f48ec3be51f180d248ba168c20b05a247c46f5800b0bda3802917c4b10266448c1e651f185a2035c8f891ef257548b62de8beca3eb09e41868015002e05c42108244a3e3040c0f482d11ba609e403480c50d921ef43a186c70faa1b7408182d11aea082c6e9830d01ae034c06780690cfa19ec6c791f11bfa06bc6ab810102621aec1628183030a061c69e8d2125f609948be51f19ba609e4186867117b60cf426f82c51bea10cc01b821e85a3035c2fb82d088370c345dc42d188363674081820b0836002c8bd8d931b1a0f0c6b5830d0836040c10581e900d2031436487bd0e860cf4162867d0cf619c497d8d8904ca092454b42c985a20b2487d519da26238e28c4c4b1245538666eb810303d2035c06780690082072400c824106e616f493d441b8416035c067867d0cf219ec2fb800b06da45ec8e8841b069e0a4c7138dd71c0e389470c803703a610cc1328e1f0b7a27da70cc20b020635e40f480d300d2088410f858b058a0b9c70e8d5b08c6369a20dc20b01ae17dc00586790cfa0db48e8917b020619ec338919d2312361c6f28a8f04ca074c105810325ba361c0698069043e386416282e7066e35a420d8740a313040c10581e901ae034c067806923e2462411791f5043e4c2493c803703a616f496f51f5820607a403491f1018a1b243de8743058a0cea8cec103041607a40348d791c4e47c4062919d231147c62f28c2ea3a30a2c1468a36a33b08bc3638dab233a1f5497d8d5b0dba0b1496146a38d4638d422d8e3ca37f388c0d78d5aa3531b0c0624a8f869e0c34547519d9b56381c17392faa2f74b9c1398dd68417035c2fb820a976b0c3428d8bb49bd307a46b981cb0f9d1d8622e84611bd10b3e1868bd68417082c0d682cf0d631ac413f82811b851ac66e8827d1c4d0b3e074820b035a1ac41678dd11b3a389c7218de50206361c047806922f6031436287e70e261b9c06b80cb019e0c340e5823f048e45fc0b5816f002a137c71e9131085e10cc71a8435070238b41f391b8859f03a410581ad0d62040c1678dcd1c46360c6f0830d0ec2117c2318e2ba3a238e23b0cde10396040c6c1808f01ae033c03480c50d8a1b1c3f387d50e261d9412285bd1c7244c42198e3106e60e042b992f51c550b3e23280e90206035c0678069059e1cbc0f48d7323ee03142de913108661b1c8cb8d7d06e60e043ea8d7b0eca4bd2167c2cf1b1a11940748069011e031436387d50eca0b3c3b086c90f7a1e6c8b884df1bb945c628d85009b03377426f8cb48ec3035c0678069082a10cc1b983811bb236dc3b091c2859f03a416747618ae64bd2167c0cf01ae082c0d6846500d2023c06286c90f7a1d0c167843306e644c436387d50eca1d846c58d9507d647c23b0c6b1041619e429580cf01ae06b42328069011e031436487bd0e860b3c217843522621b0c3f287790ce21d841868d338a362f823b0ce1d0a360fac24142cf859e1d8470f42cf8cd219c41868bdb067a2fb426f84dd09b216ec2da8dc919ce0b1e16782c721f51c2633887091b25348e2de8bd88e13365c18685bd09be2f62105c20b0e1235523e7d18b04291c2610580d72522082c6a986b11aca4bcc0818d4d0e1235843b0c4df0e4f16f465c470981ae033c0349131085e10cc6af843506e60e042b98d5d00860f9c1e587610fca1d541cc46b18416040c31186170ce206c40d782fb1ab635346a986b11aaa0c34384820f16e91c2610581af1aa649540818d4d0362356c6aa830d0e4e023c13e8d4f01ca01a433887290e122faa394cd690c3e185c338824517d21c4c2d087e722621b146b0845f01891c2630f86171ad216842de91311ac11ac610581af1aa606c46ad8d4f01ae1ac4948872702063534047827d01ca01a439487090f3a1b2c22c80c48e5309f43388213065e289a358c20b035e354c39381031a9a023c0d88d5b04fa353c07280d700d21ac410a856b0bf635a42b98d5f2262358422f80c50d8a1f9c3898d55061a16f4122472783963552358c1af0416040c6a68d530362356c13e87050faa1d046aa830d06710f0e22f84632601082e10583c30d6204bc3118617065a0bec0818d6b059a19c46c68725861a2dd2358c20b0d62364a391c5bd1bad1ac610586e91b360f0c0818d6b0e461ac40818d6b011e035c6c8835d1b1e039c95a8d8f08ca457c6c64723819608b46c892d71b1d1ba60d88d928db31fb43e786148d630f0c10580d70ce20d1416286b104fe4ad2358c069233a1c243ce86e1258511de0e5830d08eb091c11f441b8faa1b7496143c38416362a113c671173e0cbc5ed420b844e0f0c105841b08ea0b149478dc088eb089c1e1820b036237349169237020635bc07280d700d24b0c36f87bd0d9203146db827b25a5106e1e182270416035c6dd85f723a5) (q (ReplayFast.packedGroup 6 0x91c0b88013047d36d66c68d1b1bc214040db9295183536be36680c48e130c3435dc67124590f0e6b284df1ac108de72184df22ed05960b1820b01ae1c240d881af02ca36b411b8daf1a6244c48f0926d061a36c435d83c29b6335a422f8d609a6306bc0d88163020607a46ca8db11a6136be6ed91e119d136b66d6827904f638748f08e269b5b375c6ed91e1255508de0b28709035e06c40b18103041607a406b8069018a1b143f386e70e2634c489891e11aa236b40b580130202091411b8d689b5b1c240b28d510d861f9437a81b1061a36b46c94d518d8e1f5436e86c30fca1bd40d88dd725763632698cd5f1bb6387408092c882cb059492a8d3087870f0c6ce4d3182c611646984d3f87c20f5a698c45322ed33a68e1845f1bc9059638481b11a7e0594164d2ab2625059638481af1a7e059c0c1816305a2040c0f480cb019e01a406286c30d8a1b1c3f287e70faa1ab437a86e70e261dbc36e8d6708ea44c40b28d9d0dd2365c8fa85bd084a090c21a809f048e02ec68c416582ca13b40b38183035e06c40b182d1020607a40348669030a061c69892fb2586121c16285070a2607046748d510b6a16ec2de8e1f19ce0b226a8c10303d201a41229273000a390403f4ce9858a19a46748e2722ee49cc2df85b9059134c66988d150f76354223ac1831b2a06140c38d431a4e1eec8be84751b5d359e081820b03d201a406286c70faa1b740b180d31bb6355496182c5044a162c6f14d3f82c6082c06b8d670bf51c260b18103041607a40348671066e367c38481b31c321a9413d80c50d861b1c3f287d50dea1b7469f8db51aca472c6cd4db59a7e082c0b1833702061c240d98e190d4a09ec6cf81e909be36d48988d97235635826dac163020607a46ca91ab1abd34fe081820b03d2058c6cf8069066e1c240d98e190d4a09ec06286c50fce1c4c0c181671b6a34fc7184db582ce060c081820b03d20b440b18d9f00d20cdc38481b31c321a9413d80c50d8e1f5436e87650d8a1f9c38984df233a44c46cb8d61030a061c6a28d290f7645f41238db4a33b05940b386790ce2357c97d84f90a562f8270cc2d10416040c0d991b702c6035c8f08e088e13082c0b18d9f066e040c0f48069035a35741868279018a1c2436287e70dce1c4c0b58013047e091c08181e900d2031436487bd0e860b4406592e30671367e06b85f725e238c4983919c8e13060c0b18337035a357413c830d020607a403480c50d8a1b243f387bd0e261d0c92a87091c62390c69fcd9b226206140c38e391a9234b42de917d048e090a384cd5d04f20c3426f9177067234fc6ca91310e1134fe33c8671030a06dc5f085290296051469f4d5d9c3a388c89884df1c3d0cde8e184df1bc1058e08181e900d2495422a81631b0e35cc6cf827b0189058e0b1867117b6058c8df83371c3235740d886e90d76356a6aed1bf08aa495408181e900d206cc3528d5d018a09ec94f81011aa935766ae8e19a37e115492a81651c3206c494f930882c7058c8df833708aa495408181e900d2475491b80c5262a06cc98786a4a46f46fc19b82d10206082c0f486c50fce1b9c0b68101246e356a8eac163237e0cdc22a9255020607a4034816923aa031494f931583624c4e6eb827b1c4d4a7e08180d7019e01a40d986a504f635546f084b109be4bec6ee86df08661ef41b983810ece0f241f38dd8a3ab0cdc36187e50dea35746d686e89abb1b1c3ea86dd0d861f9437a91bf05a2082c08180690ce206cc8db8d911aba472e0dc91cb258535768df84550416035c06980cf1aca137c6b08433253e0e046ae51bf866e115492a810303d201a409781ad237e375c713827b018a1b143f3876f2626475470f53138206082c0f4845500d20cdc92a8e271bae09ec06280d701a6033c988c433253e0e0470d416382ce058c70c81b124aa386435281ad26124c3e13d930d9aaa3784985c4b1191d4c2670c81ad05a2082c8db8455020607a403480c50d8e1f5436e8d5925f612c470a4e1983060cdc22a925505a2040c0f480691bae389c6c9827b030a061c0628d411a4a1b143dd917d0fce36ac12386930e26386219bc45524aa040c0f480692556031419b8d9ea60319c45ed830d1aaa37842588504a5eb0b1419e4db5820607a411f8243039236d46d985bd2615367e22a92550416040c06b80d3019e4b5c219929f070235ea19bc10303d2115403492552556031436487bd0f361b1c3ea86dd0d861f9437a833725ea36346cf92bb22e345c46f052f5866e040c0f4845500d2495495580c50d8a1f9c38986e705a2032c186816b002608fc975c2470541367e19b810303d2115403492552556031436387d50dba1b0c3f287790dea035c0678d8d07d64aec6f084df0a3637742418435085d346e6c681851a750cde19b810303d2115403492552556031436287e70e261b9c68d830d02e20054009823f048e0fac9754d1b8306040c0f4845500d2495495580c50d861f9435682d11b1a0fac0c38d1f0f763684020807e866f060c08181e908aa01a492a92ab018a1b243de87430d8a1f9c38982d10506059c19b92f5260200140208d371b42346c6cf823ea60710d42415301820607a422a806924aa4aac94e52fd87d601fa6a8cd551a2a35448be8475839211d297dc06902654bd60c38d8d1b120724126823e866f) (ReplayFast.packedGroup 6 0xce6978827900d2031436487bd0e8619c470283390526289a901d2f100d2031436487bd0e860cf419c82c5069a01d433e867b054a03cc42c91f984d60a7a8afc069018a1b1c3ea8765013234c41b991f10865338e07480c486fb03a410580252406185c16391310c3e1684978808f24e6457c978808f1c4e09ec03480c50d961e743df86c70faa1c143b284d909ba19a433892c90ae647e45f585ef045a171c1878ce306f94b269438dc2a2bf38746e3915f1be549ce01292f10416480c7138617058e44c430f85a10ce24b249394d339b2a14ac69952c9811e09ec03480c509b213740b3830f259248da96bce1d068e0d7470452c98d861f9437a810325924a7e94f851b1b2948de08186711b8648dc1a352c98d961e743df86c70faa1c143b2827b020601a43348671039615cc8f9821b19ca4aee162834aa53f19c470e8347069a06fc6ca5203804a185c16391310c3e1684105808f0ce20c349399202a5130e04930c0f3089d480e0748dd104f2185c898861f0b424bc403480c50d921ef43a192029c33386421952038ce22fac19e820f144d082e08186710416480c19b8dd706960d1c16282ef069a35546c6810109624acc0b38bd4a46f0d746e04e278d4a389a901c20b058e44c401292f1011e01a46f28db71bae09fc07492030dba040c338834b058a45846aa92611ba9082e163802501d248dc19b92ab0132136426e830b019a082a185d2f1011e01a495580c50d921ef43a18de506164a54670d2ab110a0ce2185d2f1011e01a495580c50d961e743df86c90f7a1d0c36387d50eca37946708669061647cc2b59289252b17fc6e9528980ea473e11282c5239d47ce8f985eea46f009491b8de4a4e72fb42f18beaa46f0094978808f065a1ac403480c50d8e1f543b28617058e44c430f85a109b213743348671066e33846db857319aa2fac18591f38b8e0df603483eb1a620f341be92f2a3e303341524e419c7a187c30b86711c81457e116915e9c83168490d8bea858f137c07480251c7a136426e92f1011e040c03486711bba09ec06286c50d8e1b243f387d50f7a1c4c36e87050e860b1c8ea8e1f06960b1472051d5861a339a8dcc5ff1be9339e33c86710a5634cc6cb42c784f6040c3388dc9058e387c1a58347058a4632163cdc9039609ec673808f0cd20c3411f8245067a17342dd82c6a31b01a48c6822d1c160d746fa40259aa200942fb4d2988a601a41bd8d289a6301a4694c3eb079500960128e3908de38c46988e231bc219c4081834b07d6009471c837b08a601a48dc8d28a37f0d7470a51b9858a38e422980e9011e01a43b287670faa1ef436386df018a09dc6e68e4185de4b0c1e14d31804a11bc71883eb06f6114c074808f00d2378413c80c50d8e1f543b28d29879611d62b585f2841710bc219843506e611d20b2c165018900962fb80250416137c237846b1c5e34c496d420b9aa2082c13c8e4109be00940478069078604040748457018a1b1436387e70faa1b9c389876502d617dc22b80d101aa03342378e2f07d6359c694823e8417137c6ee820b013211ac0158432951f092c5474e4180e6009410582791aa217dc04784df01d201a422b80c50d8e1f543b286c50fce1c4c37386c30fca1ab403980d1019a11bc71783eb1ace08fc694816b1b3f000c03f4d6780d2071400b81cb079647cc6e44d29830619ec1238d29016a02ec02e84469a5319ec338844b1a52027c5e7420b89be082c8e1402582ce05a46b380251aca040c3388d9f1c460d2c1a382c5069a4acc6cd4e1980560362012cd5100491aae12486aa99d3470c6aa846107d647c2012c02509be359c0b48167020619c41e18e1f06960d1c162834d2566365a012c4df061a33a4012802b01aa4a226b3cd671b3e388c9308e149b3f0c346f04d6780e633a426f8d311aa311ac2fb4d319c3e49847054ce9861a0cdc186820b89be040c33d8ddd013211ac2178433086a0dcc1c0844f041611d604780e907d646e2105c27301b203cc6e941658d8e48ec040410381d2040a0b1c6712609040e105810301ae058c0b28d7d2262478496b42d18e4e387a0b2c16502c6040c10581e901ae01a43388d9f036206bc6d6925505a234c4898847519d21b9c3f386c51c320312674c16d02de04041868d5a88eb035c1058163036236b408181e900d233a46a880c485a349546cf81b102ca058c3388d6705a211d48988e19a33a49b223ac4591c690b466b3925501ae082c0b18d9f036236b40d7816505a2040c0f480cb00d2031436186c50fca1f9c35686e70e261dbc70c8475226246fc0808171061a387c72092cf2397001c03f51bf9ab635848fa92ce88eb387418684749acf495406b820b02c6367c0d88dad035e33a46b34d9f8416367c92a80d702c636b4352827b05a236d68db8dd49b3f495410582d102c6367c0b2810303d201a40628db5236e1a948df8dd52262040c0f48069018a1b143f3876f0d861f94356816523964b3c70551cb81ae034c0348373000e0f5c1f0807ea37f058c7044db58d921ef43cd86c50fce1dbc38986e703d206cc6da816f02da00548b8830d1c3a389c89892cf1c3d45c636487bd0f3645c46c64db58196033c0c18db51c3246ac70e8d93226206140c38e1f1a8234942de8059084e10d405b51ab8ce246761868bda9c333674713917f061a))) (q (ReplayFast.packedGroup 6 0x36ae8988e1f004a023c034867b06e6001c00a8377010205b470d822b030638946d583f70abe018c3dd844b077d38a66f0850108f2108c8e14d1b859e01a40128d1b08a2023c35880c51c5238b433c8481260314ac6554e2d804a4bd47168cb918960f542f18cb49c5b1b143f3876f0dce114406680d1004a023c8bb8de508460c3421a8437087605bc7168d2f0306017405b52f58d861f9435691ca9c5300943388d2797b60c346ed4d1b88a2023c235846f1c5e371c13e80c50d8a1f9c37387130ede11dc68d842288ef09f406680d1011e10d421b843b1c52349c02e8ddb08ee02e268dd1f51bb50b3e012861f0c2e0f0468d85f70b420b3c6e192ef1c4d0b3e68d85f70d6211540478069059e031270cc0991c314b7e9678db6859f11542fb86c70faa1d9436287e70ede1b0c3f286ad004a0b3c96f809908660dcc90a8d30a5bf0fac22a83c1004a023c8e58d312436178c21442cf8cf214ac01286711c8636746f2851b059d472e03491ca9a370f04012861f0c2e346c6e192df1c4e4bce2d092ef8ae632d296fc455011e01a42358e1f1a6e4aee23a8d289a6f1d943ea86c725de031268dc3eb08aa0a0c047806925761ac406286c30d8a1f943f386ad0dce4b7c06a802502c2040c034867d0c46185c68d813f05ea050c03f819f008234da96fc08f00d2031436487bd0f3600949804cdd80d2337295dc455011e01a495d80c525b709e496bc27d1b6d4aee23584550d8a1b1c3f387d50dce1d9491b84751a614a7e06a86230c2e346c09f814b05e9346e04780f9020a05c40b6830d1a3548de012808f002a0dec0b8830d1bb900960748024a37317dc71341cf818a478c0994025804a040c0e7851099bb01fc00383c889c30bbc1a544db813210ca0e7c1cf004a11b42388e2709b613842b6c5ff1be513860818671039e009423692d709b7073c01284711c4e136c66e802508e2136c0e78e27253e09ec2348451011e01a48dc80c50d8e1f543b292db1a51136e0e7802508d248dc26d8e1f236e382a26dc4db039e00942388e270d764a7a26dd237004a11a40e781030ce2059c0b484db1c3e0d2c1a382c505de0d346cb92b31ac1136e228808f039e00942388e27253e09ec03480c50d8e1f543b2830f246e0fac27084db0ada34a291bc1cf004a11c4713929f04f611a4228808f020601a433880c50d8e1f543b28705246e072c2b98d2904364aec70f529f804a11c494f81cf252a389a96dc5730bfe36ea964c27504fe36ea94fc1cf020619c46eb9273868e0d746ea41cf81d2073a930c2cd241316f45b951bd80ea03620e7c025020646f40e7520387e2120a6b3c09908660e04015842f0cf6498406c41cf804a040c0e784510a21337e1a78bb6839f480c0128103039e337c38492c899bf073c01281030ae31444121c46d08e238d20e7c025020614449018279011e01a406286c50fce1c4c9398709039e01d436387d50eca0c341f58d67047e091c8dc81d1819a0a820e7d2730bc20f049018279011e01a406286c50fce1dbc38986e7061a187c30b85a1039e486c90441cf8bc2185c1e0861f0b420c3413c808f0cd219c427084db23ea16f4212824517d2090c2ec81cb03a2073c2b88cdf21f549ce012929f25b601d49018279011e01a406286c70faa1d9436287e70e261b0c3f28779061a009408186711a5249cc2b58435083a10ec96f88b30486144412380cd08e202e4697529f804a4a7c96dd2671c794a7e9018279011e01a406286c50fce1c4c36187e50ef20c34012810324e610741228511039611c46e8527387d613f42415203804a480c08191bca4070094081915f240649cc1408025011e040c03480c50d8e1b243ea87bd0eca1d0c96d8ddd253e473e97191cf25294b8e0818510a39f01d414080cd1a5215ac8e752dba4e649ec01252c9a2ce38ba93dc281011e01a406286c70faa1d940818ddd1b6e49ec94fd1671bb549ee2b98d28a4e700948af8de4a407459c3514695859a1a528dfc27304fa36ea8afc103041711c428841bf859a48aa012c025037e082c8988e31237e03a46998e2306fb390c1be827b08c6023c03481cb058e15cc8af87ce9a6703a4047830d1c8634cc2ff8dfc9a6744c46998e431c62118c13d8069018a1b0c3f286ad0d8e1f543b2920300ea1b243de874324e634c42b592f5044949ce04c83730866033467052039c8638c423180691b9a15cc8f9d1cb079546fe0df8de0a2bf08b46fe4d33a2620fac71843398ae62fa2105c025037e390c71c820b1c4637842de833906fb373493d800a867306fc1638dfd045a2992163c1030ce246fc1a3420b804a06fc72187091bc106fe074820b004a0b1c1be83391c4e06fc66ec00b0d9717fc6f541bf804a4bc4047820b058e0df419c8e2704f601a406286c70faa1d9436187e50ef206fc89886790ce22fb469984dd8bc613661f5809900d249ca0dfc08f04f6136426e8167061e01a406286c30fca1bd48988103253e0fac0df856d8ae215b430b86690cf2178c2fe8c5b21f618b46728cd9236e132c33141bf87d601a406286c30fca1bd436387d50eca1b2c3ce87bf0cd2457c8f983cd069a13e40df8cdc8673023c18680e904f24bc403480c50d861b1c3f287d50ef21d9490183390ce22fb4898809925e201a42f185ff1be60fac939cd31079a0dcc27c93030861) (q (ReplayFast.packedGroup 6 0x46142d085ff25de36ea365c2c7004a08648c642cf8d96389a163c5f7004a086416382cf001646366d682c907d6023c03480c50d861b143f287e70d5a1b9c38982d11c520c348b0c5ff1c4d38a6012808f00d205c4001801301020a2c11f4dad8ce24b345ed4d338bfe3792167c46b08e20b1c1f58219004a040c0348671059e0d2c16282e105de36b4699826f1c36323411e8bd09a670fac0478069018a1b1c3ea87650dba479c70a8d3325b1386e6fe84b11aad36b61e08de11bba35541bd916109621b8c3b583c8858f08641638e09011e040c0348671018a36b436387d50e0a386c1a59185058a49149434e1b858e36b41f582191c12009470d8e292356370a714c08f00d2031436287e70dce1b0c3f286ad004a05841168d1b010215cc0018e2725ba05c270dd1ab1bd5382635892c9230936b610c82c705a34a546f242c784320b441638d67a36a09dc6dd42c785a2040c33882c706960b141a3846b011e01a406286c70faa1c14699918d1b9134ce04780691c520312168c3eb0432023c6e98db704e20b42163c3eb1a6611ac10c808f00d24b9c16380c49a6708640478dd31bae36dc13982d1845a11d468d4219820608641688d2388a2115422c845322ee47846b38e2e8617146c47842d185a20864081867106960bbc16291b7065a0c2c70491b885a30c2c0818d3305a217dc6918e2322ce3872691c025020614443388e311bc2390c898830d1a4638e2168c08f00d20c2c10c8d331b5a031401291cf1c360b42699c30b004a023c081806924e617dc16480c50d8a1f9c3b78d331bae389c91b8d671c3d34ce36287e70ede040c2888025011e390c6f08d33246e38e2939c30b043201d4012808f00d2473c16480c50d8a1f9c3b78e1b1bae389c91b8e1f01324c4270dc6c90f7a1e6c0128e1aa39f0c2c2fb437d88762352185c219020619c4185834b236e0b14177837d1b6a1a94704c08f00d2375413d80c50d8e1f5436e92c31ab136d62378e0899134ac40e0437d86160864081867106960bbc1a3834d236e0094047806919121a948e7837d08d236d413d80c50d861b143f287e70dea1dbc2838513246e07046cb523786f64b3a8f3c3c9002a0dec09b8d609b6b36d410c437d86fa37828e7c02523ce323a644c30b043246dc2388e1506160864081867106960bbc2388025011e01a464491cf018a485411e8cb8a42b19c45ed51cf88d60c2c10c81030ce20d2c17780690d8e1f5436e8e291ac204048cec4b1026538a636387d50eca4aea644c6790a5636346aa851b09623222185c30b1c5200948ce82d19bae3874713913105a1467671482c9011e01a406286c90f7a1e6c18580250ce2386c8ce8e2d9bc211b46ed4e1b8ce22f6c280830d0a363632185ce29059200940478069018a0c2c36287e70ede38b47118e2708d2387c1bd8e1a9c5b086471482c9011e01a406286c90f7a1d0c36387d50eca1b143f387130dce0c2c0668075004a38b41868171002a004c698823f0ad6091c9744e2d9bc211a436487bd0e861b1c3ea87651bca473c6ee430b9c5208640128103061648547168e06a42b4c2c6ad430b811e01a406280cd004a19c48ce86c90f7a1e6c10c80250a0a14042568515061538b603a82e7043e00cc09f4e29804a19c423782cf1a4f349c70e4dab8cf2146c98042cf88d611c40478069059e0b1c0628d9f9b2609e46c642cf804a023c03486790a560b1c0628cab0a36388c13c8de0858f11d436387d50eca1b143f386e71a5234c491b8e1e8433040c10c845108aa14446ec421984320b3c0818511058d086610c82cf0ce2040c1a3835d058e459c70442c79b5619e42958d9f058d36ae0818671068e0d746c84d9f804a36a210ccd9f059e1a943388103068e0d7410c8dc09b53146c655421982060b3c338834b058a0d1c1ae834d011e01a413f8573018a0864361822b0fca36446d486f5259606e210cc2190189367e167846f0ce2040c1a3835d1c120b3c3388103068e0d746e082cf011e367c13b8671020649ca6cfc1030ce20d2c1628069018a1b1c3ea87650e0a11d46988017043534fe27990fa87af389c6e1861f0c2e0f0497942cf859e0f5c22892e287af0f5c6e182cf02061444012808f08da11c42348e1d1c4e387c2b9837b1a52386c3b187278fce1dba1ebc3d708a2115422c84530bee45da1ebc2cf02060f5c2884477813210ba1ebc2cf004a023c034846d08e211a435880c50d8a1f9c3b783d71b8e37246e8837b25bd0f5e0478069018a1b143f3876f0e2611a4236802507ae0fac1218e2f08ee109c2de8dda87af11c4234808f00d2031436287e70dce1b0c3f286ad004a367c93d8de4859f00940478069059e1c9c6ec83d71b86387403b91311c3e17dc3588e27018a1b0c36287e50fce1ab4373876f1c360dcc69f8daa9bb3115c2298e2a87af1c9c16780250bee1ac4716808f00d2031401286711bb20f5c8ce86c90f7a1e6c36287e70ede00940478e2887af0f8403b837307ad376636287e70dce1b0c3f286ad004a023c03492f51bb2367e1868d9f02e1376636487bd0f361b143f3876f004a023c6f085011896145c8e18ddf08460fd421b8dd89c5b187c30b8e350b42485465a4d1b80d2031436187e50d5a020400287ce8e4f0b3c0128d1b1c3a44c42378e1f1c4e1c9c6eb4e25887243ea70dd2cf1bad) (ReplayFast.packedGroup 6 0x1084081867b037e249c67482c7013210bc21992892379249e0df8025020619c44938d23013244c42198d7d006a0602691c421037e040c67482c699c719c404b8103030203e410280250e5e01a4049845f0b7a36dc6aa82cd02621b7c3de86c9018a03946c64ce18ce2025c081818101f208140348de51c86338404892f10dbe1ef43648de30189249e30b84210c3e0f042d086b1037e009408180691a46105404c8433006a0dcc1c0916b1af6361c8cb83e708c60f2c49387650faa1b1c6714de381ca3672691c4210d6206fc0818ce901d20f0435180251b0e35bc6bf85730d3d33a633e8671236d0b1e01292d4848735549598d8c837f114406a80d10842040c034867101d206fc1218ce925560b1c1028181006603e41108d23082a44c48e18d5f0122031434cc21f0d8e0b1434c4d23804a1cbc239858b1bc639142de8e3a99d306fc21086b119d1090e012872f0206090c8b384691bb616f47174ce981d21144068810300d219c41638205030203e42da84152262470c6e38d5f01220b3434e45b588a2009439780690a0a024406286c70faa1b7467085bd1b9216d46b04ce180d235a42da8dd08a0b11440348ddd1b6e355404982cd018a478c91f42c7804a1cbc6be8d87226247da0dfc0d501a2108408186710a0a06040198107255606fc110856b058e11a426cc3eb01d21144034869f1bba3514048803f230d0b1e2108505040a06fc06a867101a2040c0c080330442087c162856b25560fac074845100d20b1c9868091018a1b0c36387e50faa1ab43b291f2858f0f04239867101a2040c2828181255603e410280e908a201a41638091018a1b0c36387e50faa1de43b286dd09b204c46b242c78ce20344081850503024aac07484510d3e081407c8ce91bc106fe33880d10206060407c82050c46185c17d81bf08d20b1a28ac5bd1aa90b1e95580e908a2009439780690a2a336c04880c50d8e1f5436e82c700d215cc6b485b5859a04c228ac3c10c2e187c2d080e908a21a7c6e484dd8a2a35820dfc2050c46185c17d83c10c3e168433880d10206060495580f9006a0fac0748451004a1cbc0348473086210d426e81bf261a024406286c30fca1de4241851b196a178c6ce44dd8782185c30f85a11c8637346b285730a2906fe95583eb01d2009439780690b6a336c04880c50d861b1c3f287d50ef21d9424184dd09f235a40df8dd099b737942b98db68b6b0f0430b861f0b424aac07480690b6a024469145b59b6e355428ac2cd175914160748451019a009439780690cd2336c6c3828103d235cc8fb85bb0b6a11a46c180c50d861b1c36487e50faa1ef43bc87650e861e6c26e8ce10a021414184851522bf12bc25690fa9a47031436186c70fca1f543bc876509b1108601281030cfa19c407484211af2025c8d28181004e041c6918025250235e4934806908a211ac238846f1c3e388c70e837b22bd108621085f6a31319ec04b80950132345c225837d1afd1086210802508de114406a80d101d2040c03486711bb635f40488279040a06040628d5f01f21b1c3ea86dd0262479c1668dc688430094238846b084246246bf8e39040a4c2c6b05189a31211c422880d501a203a408180690ce2473c1028181006603e4110856b1a521a7c3b382790f7a37846aa86df2339473e012845101d235cc13c8dd8a3130094238846b08a2034407481030ce2473c6e48ddd1afe38e413e80912311473e22892db231b03a46ec442181d20094081867d0ce210846bc8097234a060401381071a4600949408d7924d21cbc034845108d611c42378e1f1c46463470e51b7812e46940c08027020e348e8e780d8884303a42fb847108de11ac22880d501a2348c13c809100d2031436387d50dba10848db91e7804a040c03486711afa08140c08d5f006603e49488130a36f009408180690ce237646bf8e39040a06046b080f923391086691809104f2114403480c50d8a1f9c349846f08d603448db8091004a1cbc08180690ce235f46e38e2f0302072c21080f9020e006401f8d42a36f0094238846b08a2034408186711bb235fc71c8dc9231308140c08d6101f2380616691889a470094081867d0ce203a47008d731a46025c8d28181020e46dc8de91cf81e606928dbc0251ae608146aa8671012e040c0c081071a7600fc397806908d611c42378ddd1bc2376c8c6c42122bf0fac258807f079238a68dd86ac9c0317dc074846b08de36dc6ed8ddd04fa11446ecc4750d3f01a4049869f1a51009607480249967370c713861f0c2e168470e8573196536d626985249b5b0d3c5d94d278a22388a113c227183515b68f78e04884f44c42d042c7a4663742012c02508aa11642298dd922be45da10cc30d059a2daa012c2191a4e36b400591850bfe0b1c10c8d271b5a002c8c2856d1c12023c03480c50d8a1f9c3b78dd3226237d4012808f0b7a4b3c213837708f637bc70083f7189136b66d685ff1a4e0b240478069004a0b1c6d69161018a1b143f3876f0e261b9c36187e50d5a05848bb8de525ba47d4714847b084536b610c80251b59349e16381030ce2349c1a5918d0bee0b846da518d843246342fb81030ce20d2c162808f00d211bc6e3822d04e203149218dda9a4f0b1c01286710bee11bc693518d9be61b2e23785f6858f0864012861f0c2e0f0416386cb0016))))) (q (q (q (ReplayFast.packedGroup 6 0x389c1eb85730b7a2fa40b3920513c5349e1868e410a2233a61868671245a10cc7214ce3a5a6443a36ac163037e140436a872f828e382a36ac617037e187c0f481630a0216d48b385a1048619c436a8dc31c3a389c2b985bd19662fa40b3920713c51b5618691fb0e1211440668dd11b3a072c07680c50d8a1f9c3738713047e091c8bf816b01fa05046a545b58b6a387c8ea8e388b6b19e429585b51c461c2472145b589be46ac6c98e270a3616f46534501804a187c30b867119ee34046838d0d061a16f45ec850b22ce168419c8d04837f090c2808d6b01da06fc2fb45018bee058c1218471037e10bc26c843301da366a26cc0ed1b2d10ce18684df242910be0768d92884300940768cf28617187c30b8ddb0b42336c6c041639bba0c2c6f2845f1b6e01b46b9824303d236340b191810a22379422f8de109be45c20b1cd8d1bba379422f8db700da090c8c08de508be36dc036802519f21b1c3ea876502c638b41bd8cdb07960fa40a48dde82c71b243de879b0d8a1f9c3738d8d08be375c26f85010a32058a185c02519f203d46b98ddd00e6090c33c8d8d01da06fc10580d90a56378426f830a8487090c13c82771b85090e96b8dd6837f11bc8fd847108a207a406281bf048647c2163c4df1c29090e33c8471004a19f41b5928d004a090c0a38d008487009418681470a1648520dfc6c90f7a1e6c36287e70dce11446eb8ddd1ae6376c6f08d8d09be146c27f84a702c74a7c6ef41038f7a1b52012c163058e03a401281031aa2002a081c163058e03a401281030ce20d2c17782c5068e0d3404c81bf234a06042da8ce9030603e4235824304f61a920dfc10302c603a42178025858e02640818671037e00940c08035086611442358e0919c5009616381bf2262058c01280691ade35f46ba822d04e2136435284630ae637a2163c0e902c61084081867106960bbc1708d270ce20b1c0818163069601e492e42c7804a1cbc1638d73047a17dc6b58d4d0cf219c4238846f1b0614ac8718d7c9a4f058c21081030ce20d2c17083470cfa19e469383710b6b19c404b8103030203e401991a50306058c1a582ef058a0d1c1a6807500d233a412180cd08a202448d780c50b6a353a693c1630842040c217c67106960b840128d768843058c31186170842349c102842f1a874af4972835d05f1349e07280251ad510860b181030c46185c3388421068e0d2c1a682c51a4e025c10291a503020be40c180f906ba359c1214d278ce2058c0818347004a35bc13892751ae910862108163004a1cbc69385e50d49349e92984218842338e33880970206060407c91a5030608140b18069068e0d2c1a682c50486024406286c30d8e1f943ea86f50dba06e40988d4e884306fc0b1832d004a35d46bf8d6f0842114422f91b8884308b40128d7f0126058c08180690ce203143638d730faa1c1490b834a837f058c01281030c46185c338834706960d7493f82f882c700940818671037e058c6bc8deb012e060401a84211c3e10cc2359160884300940b192811af219c404b8103030203e40138033037e10bc39780930842370c6eb89270b7a389c3808ce180d216d4062470188a2116c8f08e1c884306fc0b18deb004a35e43388097020606040838d41085e487435687e50d8609c40498069018a114422e8d2682c706fc21089271aa210540b191770bfe47b20b1c099020619c46708701234a06042178035020e10cc218845108d2058c2ff80691bca350c6a54163830600943978dfd1aae386c69e8dd302c600fc04883eb04764b1c56680b31a4133861028701804a1a666c385ff1ae914162588b9689b344c4012810300d211ac26d8035070245ac6bd8d751afa35bc6b9804307ce039c11680810d5a1f9438092708843108426c82c70ce2025c081818101f200cc0df842f040a4aac03485051ac237740488699018a114497885111c711a6603a85b580d21a62282c42109b20b1c33880970206060408380f9006a00cc0df842f040a4aac2828069012616d4062845108ba117c71f45b5804a1cbc03a80690d8e1f5436e85b50b7a4a4491f45b58d861f94356807500d2352c71a803f00fe0f84722858b07b513660df84210a0a1ac4163842f040a16d426c91ec8b6b108435881bf058e025c102842f0ce2040c0c080f90b6a338c9718ce08a0b10840df80250e5e10bc69182c70ce2025c0818181020e4aac1e086a300d214146ee8d451a87024401f929c8a0b4aac0348093018a1b0c3f286f50d5a00943978671012e040c0c08107234a060c28285bd1b3a34ee1a781b88a2b14546b44d239bea374c2de8e0489b337246b0822d0d2910be07280e71b1d10862fb81bf020601a433880d101aa114423780e9084208140c0803301f2041c493842f1be638bc6af8d430126031436186c70fca1f5435686dd243a04c49488dc6885f06fc33880d1020610840c08033124e041c06a842f044215ac26c4927a5ce45ec6e9450581d201a469d803f25f910be33880d1020606fc2108181020e03e410280e908a201a48df85050122031436187e50d5a10bc6fa8dc9243a3512217c451037e46fc8c64421804a03a423784511aea35fc6be82731bb106fe012872f020601a43388421037e35e47138097030249a401a842f012209ec2de8e1f226210cc70e845101d24a72217cdd7037f) (ReplayFast.packedGroup 6 0xc3411b86c50fce1c4c11f81cb0a0908fe0788051012a19ec11f8245048e16f405c8447221639122dac163041619e433e836d0d6219ec338826903421aec2da8163041619e433e836d0d62068435d81cb00da46fc04786d50fce1b1426c46d5861a023c3898709047e092c69746bb9b1a347c1a78187134515c601286711a1a33e467985bd061a337a0b7c1630cf219f41b68571078608648df816f08663732358c6711a464b345f6420ba4aa082a2dacd8b151e34722b8c6790cfa058c1b6830a8417058c1058ddd061a37d433e867906da365c1a786711771142e36480c487af051c17d43c38cfa19ec338826903420f0c18683d70a16137c6cd8a8f1a59142e3388bb315260d3c1258d1887af19c46c78d211bfa061c26f898c8787374c68f8d8d1bc2061c1a784df13350866012867119f233f4679850b061a36b2105c2191b6e0c340b18dbb0cfa19e4338836d1b160d3c5d984df0416373211bc453245108660b18219237e19f433c836d046e082c0b7c0f100da023c185830d0396136436287e70dce1c4c11f824724160f5c0c1816f02d604041e144d988a6031407791e487af03c433e8337a40a482a185c6790a56374c6c68de1069e137c28d8c12846f19e433e816306da19ec22581a1041619f433d82690cf219c42958237061a15c426f898d178a2f5c5d98a93013e06dc68c42378cf214ac6e98d1f1b1a378421d834f0a36300a10cc02519f20c3410584d882c7058c10c925519c5086611b8dd702c608dc10c8dc31c3e223471385bd0616185c0d986e924da1ac46e2806d004a340404780d70196034c067861f0cf610bc06286c50fce1c4c1208247066e014405c837d088e16641bf83f907b10cde70f867d0cf6349422581a10876061c4dc430b835e16d211bc6230c2e08dc6e4830b05f635841668ddd0ce21c92185c237004a1cbc683423782c608dc311861713c60bec446821907ae032c069830b00a20df4391830d0d76391211bc6230c2e278c17d888d04320f0419b830d0daa08da19bcdb71aaa0b3419b42378ce22dcc5b585bd046d2d9e012850b235633e24f1c163035e032c33e867913c6051c522c36b0549278e33c852b004a142c6848da919e5223692a81628e53054c8d347238196034c012867919f20144351c50701161376269852c861719f433d867108960684351830d06161c8c1668d8b09ba3472391c6711a9e137468a46a39b1a36dc68f8d550876061c166897c8ae319c46968d9b09bb061c21d898a89b319e429580250ce2142c6848cf30673146c5eb430b8ce22dcc5b5841d16d108660b180d70bee086470f8e270e46185c6e180d70bee389c70e8573004a340430f85a10cfa19c46598be902ce278c703814d033d086630b816301ae17dc30f85a10c4608646e48e3d24360c2c17d84dc861719e40d78d970a5638e428d8cc28433058c06b85f70d62185c30f85a10c460c2c17d84d904320ce43848db686730b3419c830d1aa9086633882190a030c3490443d7804a33e418683d689b3185c30f85a10d46023c012867b0ce234346e88d691c6a367496e82cd020203b45b98b6b16e248ac20e83c516d239145b38405088d0c2e0b180d70bee06bc674830b1bc10df61ff808a837f4834052416382c606fc671837d09b2140470f8e270b7a15c428885b587823574673457188da16d2280c6230c2e0bec338830d0a0237246b082cd16e9140618683c10c46185c17d86710a021ca42b88bd90a2a16f41668dd08ae30f0428085110ae11ca623686d5a35615c626f83c3059a3732280c30d0ce22dac5b984df0b7a15c472144d986fa06fc671802509b2340470f8e270b7a32cc26f8e231c0e054c95644d98c2e06fc30f85a106fa338c311816305f619c418684d91b92358471e921b059a2dc226cc37d037e338c311861702c60bec12181e919d2136428843398ce20b346af8d690a2a0ce226cc30d0ce213645ec8b6b0b7a14046e844d9861a0f5c26c85010a0b1c246e84501a3f6072c1668d5f1a9e35a428a857301da1ca226cc0cd01aa19ec3388b730b7a10745b4844b088e3914028910887af00943388cf719de4984686437d837e338c311861702c60bec6eb8db71aaa0b3410c83c122ce0cde19b8b9e8433187c30b8ddb0b42336c5d641bf8c46185c0b182fb004a19ec0df910f1af235fc6788d6f1a9a01c407a82cd043211bc06c809507ae462210ccd6f1a9a0b349338d7d0a0a360a0dfc163037e136403b83c108de459c311861705f619ec10c80f501b2025422585011c3e35741be8d248a0319c41868881115222cc45283c3083a0b346e444d98c46185c17d824303d247ec2fb926708a2136470f8dc31c3a388c6ad837b0962137c5c88a45041e0f3c2178d3689b3499c2fb830d08a247ec90a83c30a0204046e48e2f1c721364700450188a2137c1e18dcd1b36040416680ed0d390866311861705f600943388cf719de34042858218837f188c30b82fb004a19ec67c8dd71bba36dc6aa807101ea0b340df846f01b2025444e889107af112c20e888c837f35549338ddb1bc212c426f8b9082c7058c0df8ce30daa0f5c8b383c10a02387c6ae8e270b7a339e7118d930cf214ac28d8ca68a03459c1e08ce3061a14043848ce71c5514068b383c1046e46aa1ebc6170c3e1684280867d0ce2349c70f8dc31c3a)) (q (ReplayFast.packedGroup 6 0x355c1a784a50596116c6d886991abd129603788bf1abe1a6428a42d3812608140128cfd244633bc679806b069e0b4c67680fb094a06ac684845d018a1b0c36387e50faa1bd436e81c1026204cc16284f9044d1296012820519de01ac04991a5030606e437d87bd0d920314228845d0a223422169c02519f233f433e867b24ae33ac134824b15490b2601282c9249e3402167c4a9039d08de0758093046e14848d986c28593009431082c9249a341a164c163040a188c30b82fb0cf219f40b7836d044e46fc0b08173059e024c20f82c902a60b2c16980cb01b6129406242d382c605bc10286230c2e0bec33c867d06da089c0b08173083e0b240a68153067201c420e808b07c2081416791bf01260b2c23a86c30d8e1f943ea87790dba12940d584d903060b4c07d8d3d1a8e352428b848301d634d226cc205059e025c338817f249603e416681331b9612a46e644a5840a0b3c04b8671234a06040c180f905a511d604984d885a71b0c36387e50faa1bd436e8131059a36ec6c592351a750b2e1028d4f1aae03ac1a780c50d861f9437a81c10372358c28c81831aca06ac8d242c9844e05840b9841f012646fc10282cf012e00943388cf719fa488c6778cf3059a0d3c06286c30d8e1f943ea86f50dba05f46768107246205fa0bec0fb026105be0b7816302fa387c7038161004a340403a80f51bae106c0b9821f0b7a00cc713925522d505f60b7807502c6081433e86230c2e19e433d82c906d60bdc0be885922810b260b1816f00ea0b4c10f803322d606ac102816102e60b2c065815301ae19c404b817f0cf214ac1648d971ac238dc71c84338a3212a464a42c9830608142fb82c90a2a01ac152834d0866114c04980ed23590b2e0b780251a0e33e416585bd1a190b4e16980f5083510ce6c685bd1b3910be3588de085a705bc0b180251a0e0b2c1698d0c88370bf415242d3804a33e42de845f04f20814677806b0126108406286c50fce1c4c3b782d302fa091c12080170392109467a843b242633aa169c6c90f7a1d0c13c82c5069a0cea165c2190415090e0128cfe82df058c0b78e1f004a340419c807101ea022c1f080931b2605849408dc3040a0b3c311861705f605cc1218dd70b7216fc2178453018a1b0c36387e50faa1de436e8e0708a600946808ce50cd205340a98d411c4203ec29081310266120c16582d3094a3892185c30b044d0f0e07a82a48673014c04b867d0ce24a6a185c41d1ab20ce45c7416f82c60814311861705f605bc07a867d0cf20c2c5224339859a3702185d24f02dd0b460f590f8859f01ac0368d5282df05840b98205004a33dc6838cef04fa0b340b78d0d0b7a33e20b7c09300da00942108453018a1b1c3ea870508ea086c0e58cf882c705bc0b18ce31b0a08662c285f282df086470f816303d205bc16787011b2637ac07589270d32387403780c50d921ef43cd86c50fce1dbc1bd8dd719ca19e433486710bee11c42958e2309be146c673842317ae13fc2dc85bf08720c3c8af42198cf219f40b7836d0ce208646fa8d971bba0d3c20d420183a6080210cc16302de19e433e836d04320ce4168830d07860c2c21985718196033428844338cf219f41b6830b00ea1a8a185c30b08660c346fe8d9b069e1aea1e1c67b0ce2014c028884b00ae4964226898d132210744c5433982c61a640b786790cfa0db410c892703d217dc066847107860c2c36a805109b21b1436387e70faa1b9c389876523ea17cc34c86d500ea15ac2c2833907c2022a19cc453079638ca10cc02519fa0864933857082df0ce40128d010dd205ba19cc16f067200943748d0686730ce40b785b50dd303d433e8679054a1ca41b545b5804a34343848cf88673499c0b7423f81da038c68c420b804a342a0b7c16f047e387a0b7c16f1c7247546ee416f82c6082c5b380f5054a07a433e867906d605bc2da8d9b01da114c33c852b255619c419c85b51c86378418685bd039222c492382448b6b19e429584df086636a46c6420b82c62d9c07a82a50416494c34c86d50dd216d2105c2791b3e082c6f046e981da36342198d9a8dab19e4295867100de376c7188d95061a146c455469988de47822dac1e90b6a031219cc6711b4236cc6c4830d09be0ce22dac6c50fce1c4c36187e50ef219f433c836b02de03d40f480750cf617dc15080d1048e09ac028808b252e0bf41f0819f043e02dc0e28435258236346f0851b090505be03a82fd10b1058e0b781630b6a499c34c45b582c605bc6bc8d6f237e35d46b580eb1afe024c0368d830ec2031436187e50dea0d3c6c18d6b01d623820b7c16f02c6387c1679267047d14060388055011508fe6c98e230417137c6d5416f8416058c8df867d0c46185c33c836d047e05bc6e48df51b2e01b41a780eb0b6a38e40d782fb0e4635820b7c23f02c6082c0b781af0c46185c17d86790cfa0db48df86710daa1ba46c58d8d1b3a353c16685008dd3089c047834f01d649e420f851500d6031436487bd0e861ba42de8db70e470b345bc46e99ba237941668d388dab19c469192cd25c11aee3388bb3176e137c358c5bd1c8508fe0b1820b047e37d42ff8e3c8b6b365c047867125e2031460d8bb90d86059c3f285058dea06e211fc6790cfa058c1b6820b237e023c358816f0ae201c42da809501e2036423691fb1a66) (q (ReplayFast.packedGroup 6 0x1a4041407f80d201fa042c0690109170e33585c28b8319ac2e044e38cda138a2a9c62f0aa51556317855482d7023c0b5421380da084a052c08d01490906048824082db023c0b64171811e05c21e5c06f0795028604680a0884b024c21243c980de0f221e7c06f079d0f3603783cc842f01b410b421b80da086a10ac06d042904de0358136826701ac099413580d604d2211c0930845028e04680a2858318c416042bf8c620afa161c63105850af631882bc8853024c214464d8c5a1932188c66f0621139e33684e6862b19bc18a43138cde0c4a328c62d0ca1155e31785568a9f18bc2a745518c5e15423abc7dd0f211d4e3ee87a68dbb1fb436e471b8fda1c6a378c7ed0de11a5e3ea86968ea31f543c446d38faa1b4a3a3c7e523511a3e3f2868e8e8b1f943b647438ea61d4239fc7530e7d1cce3a987328e431d4c390470f8ea61c3a379c7530de51d063d0879e8e5f1e843cb47298f921ee2392c7c90f611c8e3e487768e3f1f243d446a18fee1a8238bc7f70f651c4e3fb87ac8e131d1c3c747058e8e1e02380c7470ebd1bf63ce87be891f1ef424746fb8f7a1e6a375c7bd0f151ba63de86fa8d271f9c34946e78fce1d5a372c7e70df919de3fa86768dbf1fcc33b46dd8fd619da36ac7f10ced1b463f786768c2b1f4c30a46a18f9a185227ac79909e9123e3c1848e80331a8400c469b8d36006234bc69700311a4e34980188d1f1a3c00c46cd820204c603581308d9318c493744e58cda1392363c64122ad1b16031910a817b025405e40b9812a02e210fc075043d10b604c842c88630264218422380ea088a110c0750441089603a8224863319c418c43d980ee0f6209fc073027d02de04a80b6816b025405a40bb812a02ea045c07101150c7e338831e862f19c418b46c3812e43920bdc09702f505e604b817882ff025c0bf43db80ee0f6a1eec07707b9031620a80c4804b009491c46bb870e4462358c05522191a8e0128d0c8b6b00946844515804a341a27fc0251a0913660128d02894b009467e4475804a33e2219c02519ed10be0128cf4883f009467943df804a33ba1d0c02519e10e460128d0086df1abc3f386d1023d0d9e04780fd030a05aa19cc731066f1f2438f430b8bbe0992169c2d3030e061476442d39dd6062c795429984e603ac1a78298859f0c9c87642c78bbe111a11fc08f047d091603b83de847f05c412287170dd508f63ce8744846f1c143ea8740844f0dbc3408366818b058c3118617018a08146a140c5844e443c0b180c5251e32e40b18671069606c41634227818a058c94786710696035c6ea85bd0bee4612062c2370c2e188c11382f9047a031433e81a1028249644f3423d81ea058c30b862305f2459433e833702c606b407a809501b2014433e86230c3e188412e81410116076c0cf8139007202dc1e883a1072103160b186170c46089c17c81ad0cfa187c33d81a1018a459c93385a10d4a338c2de8db71b1a347c6ed81870ae6272420e844b136d031633e81a1046e185c311822705f219e433d80c51ad6360c68b844b0a56146c21d823f1365031611b86170c46089c17c80c50cfa068411e84df101e08fe0a09258847b03442fb842e818b058c11b80f50c2e188c11382f9035a459404980d908a208f46c58d9b1b1a3464036827709be16f48c2846f047e3654062843b06f61b3421182cb8e8e1dd211ec163046e185c311822705f206b48b282cb02c6185c311822705f206b48b2823701ea036433e81a1012619c46ea85bd230a11bc11f91fb028249644c6823d235d0b2e07a809309be37346f08d2d00da09dc0c380df235d08de121822782c619c41ae92af068d06063f286e482c708dc0b18e0a82df009c167416382de08dc703892702c605bc11b824303020ce403881610c46185c10282f702e619e433e8369012e19ec3388227083e0c2c169916b02fe032c0d5821f03a6099405c81a5029e0b2c2198d9085a701c4167c033043d06060b1833900e208dc102867b0302032c04582d324ae0b3c0ac42d38cf6112a0c0c163067201c411b8205012e19f433d8671234a060408381a502b203c404582cf8806111a164c08d01c2093c02380a0846f05bc0b18161004a0b2449382d32502340470f8d931bd601ac0a6809301d6350407d81531c4208dc0d58e2309b20b3a11bc16302c24a046c9816f1bd6387c0358927234a060c11b42d38cf219f40b7836d02c6081401282d31a0e37d46cb8d61029a03ac1a781531c6e11d40d58e390a5212a428c8c0c88eb38dc1028d611a8a03ec0358d97234a060c0dc86f90faa1b7409984a9255a38e2169c16f0592249c33c867d06da058c169814d02a60b2c03584a5035613642198d351b32366c07d84a909fd10ce33c8529086603ac1a7847489b31174983447580d6024c04b867108ea05fc0c191ac886737e42198dfc88eb01ac03a803301f2087c1628475026112960b1816f124e0b2c03580970ce2060407c8453094a136427fc13308eb1b7c3de86c908e913666cc84a9255a366a252c163234a060c0b786790cfa0db449382d3059601ac04984a501d60d3c8d644a582c619f48d281a501e219c404b818101f200cc049816f124e08146fc84a51a464a2c9568dfc894b01d434c80d9043e37cc23882c51c3603b491542cb812605bc49386790cfa0db40b182051a9e) (ReplayFast.packedGroup 6 0x17744598dc9115d0b4e6ed880b064e026404a826304d60a0c1ae85c51b9a202445982d30b7a180a408c3031276220412688471bb6202c19386391bd622a433684ed10c622b434588110d09218e08b88910fb21cb443188a785520afa435c095012e068a126c3031276093443588809123193c25c88a690d7208431c886303c620a61549220902317147004419882e10643b94809812a025c6b88d9c900318e431a88988f7b1f44364424d860624ec6ed87bd049a20a433782471b56367c400816711e222442788e04900319bc4048801102218e41458e010a3e3f32414c23b1b85201e3ec872d0d910936123801d005e201c6d5824d03fa377a403c247018e025404b8edf1bb23e9412782a11f65093604a8097049a092477047bd860624ec6ed87bd10122004403863903c6368436447bd9bea0d8c6e9830312761ef46fe8247003a00bc0fe836306b2087c0a68891105237a443547bd848e007401781fd09da059c6ef866f048e367c3de8e0510c11ef61238d9f0556078c41a823b0f79381631c8e018c5a4a8a6fecdcd1bf308ec4994df58d16091c06780c705420d2c1b64dcd9b9a37d40c3818b1e4937d66e680951d7a06147724deb819e02641a581629b57091c6d54dc39b8620526f4c1e31bbe37a41868ffb1cde08b48034de9a0063d941668ff49bcb10742714de39e323acc0c38f1a9bbf025404b8edb1f4a092c7d34ddb865236b26ecc01d005e07f26ebcfa3059a3d6a6eac2cd1cae08ac7ad4d719ae20b3478c8f59031e3b4a6e9c0cf005a04fa2bdc57b0c5535c604a80971f3a3c7c0c78edc8f7b19bc04b83151ae21ef23e3c7c70da9374636a871f0a9d373604a80971dbe3e7c0c78f209b97371c1344dc98a6615426e3c0c70549371600e802f040523662e385d111b1370e0b388f69b6f19bc36e4d9f8b8e174c42b49158b9e171c48a4d9d812a025c6ce8d9e8d5318e43544d9d9b3a3c9c0c58ee89b3f367c7d04db384be0a826d0c7331b411aa616b864b0d521f8a6d8c2ab223536b604a8097034136ae06382a09b531a9c36a4da18fc619326cfcf23031e3b8a6cec185030e3b0a6cdd19b0261366602e80b88c1f181c30784b29b2f024413792829b2b074c1104a4586fe29126c9c5730799364608081ce9b1b024c22e87469b17362c28b85211fc9362e85e851b1fc536266c490cd0a363fb26c4c5170a423fba6c3c3f12121361623783dc9b073c340228f449a8b173c6a24d818aae35fe87b864c9afb14cc2aa4d7b81b235e604b912c9aef10ec21b8ec49aeb0a348834d738c061a9c3ef4ce199c20f226b7c03d0876028a6b5c04d023d35a607d81011d69359e34986ae839f01ac0e74d658abe080a6b1c063007135862a28d5f8c8a18aa6aec5670bb6177405e4d5b84de072412482409ab3033411080210115355e0d3810d027d34de2338d369aa747ac09a4d4f865a0c5a6a6c0f30171352e89d874c9a930cfc15883169a8f02cc0d24d458a6215423d1c5310f45350e34486849a83041c0bc4d3d875a128a69dc5cf0fd134e631285609a6f0e1c1ec4d358c621b52699c2a90e660af2698c4e90a45340e2e48d029a5f19d404680911a2934b61db84a09a4f0ec42514d258726126a691c6e70ef534863ec864a9a3f04b42504d1d8a86150401c4d198e720d4a68bc1290939345614682549a1b0c8c3424d0b8cee18143254d098fd20aac91383149a0f0c843424d0585560c52681c093012233f2680d2990c9533fe0db819699fb14cc2e14cf9803e07f267bc37f07ea449230ac5790e4a185267ac1b90dee0282679c05d016d33c6186833c99df017c1014ceda4321d8a675c3cb1c520202674c04500d6037c672817d19cf048435c4ce5831e0282671c04307ce0f2c670ce2900fd2a3e0258a8e99bf014405b4cdb834e04340bc4cb3819a17da606c4d30a4d2fa605086f703752ee607a8bb780ae442a5d9c2cd02612dc60718049087e02922c8c055080e022a2c6c58d0b2218aa1c5c38b071218aa5b3d19904292a4e0e38d6d2332084a547c1e3023929161fb83d893c7115c3a349c980e606b406c49b786c61a124c8c03d07e210fc03f88e1a58a028a45fc121236122c60d6835d05c60d0a42cc34706920c9442c48ab89d21b42446c30d02d52166158912c909706c4889480f8a42120a3fbc37507911fd6082813e8fe706ec05186f7a4321bda3f8c4710bf11fbe23682448fdb48bc24147eb86fe1f9e23691248fcb06040b6431185560c423eec43f01451f5615e872d0e960d423e9c52103751f3e1fb91248f9b160c12247c98266467c10d47bf8abe19742d947bda44e1fa23dcc37f22491ece01b83be8f630fcc04247ad8dce10d41cd4137896204da3d4c74723611e3e3c781ba8f4f06c428447a182061a6a3cfc37f04891d86350872a851f0dd41e54267851e1d82131c2670d06098a3cec5cf0db91e6e3bc84828f3344742aa478f8f1e1be23c4c0a10f121af23cbd23b01091e4635e878f8da6047a1c2c6770e860d4a1c1c385070618aa3c5c07d23361b323c4d23b00f91e0e03a8ce0837f02340df478180da1f3a2bec0770af91a7e22d869e8d2301bc348477781224b023bac0e9240508e627b82388edf024c967476d811a4b1a1bec07706f91d9622a8d308ec309dc908475f87e6449a040c069010101f6034807c8107)))) (q (q (ReplayFast.packedGroup 6 0x370e29f85629ae3370c73f4cef8b6616c429f856699d703242d985dd0541338e298854e919709f434a48c98abe33ba2cfc72d0585166e2cf86190b3522e60c78872912b177c059844e91271f64447c72d0579220e0f885d70aad21ce3c880a290bf209474a4849802e001467544c1899e1302413c077104e0fac1f88f48904f01dc0388e5107c6393a412c3eb07e2423a411c64305fe2122260cdcf098201dc03a8071003600a4756904b218e0fac411822b2146407486883011126080a411c07700e2208c41544c180ee01c4260882b104e12dc411c82308160eb423e8824898301dc03a807309821a248a383031b9e40e433190991f0e190444744c1898201cc038830102b9130603b8071003600a42608895082216a42d3820310be21cc44181eb01920a9403b807320163d9c447c4ab111d1f5615487d4912b1304064807700e2006c0148895040622e41f483f31ce208a41528e889173225445c88671192221c4658521055207ac15e872d0e9623361498356912b01dc03888930ebe221c10788cd0c823522449c5a3112a120444948bb86ea338a260c649019201dc03a807300e2006c0148d71082216a410182a51bae130472c8e77095622ea260cdd708aa244403a807301d237647b184ab09821bac66e4dd980ea01cc11780411ed201fc25586b30dd613026ebc07700ea01c473d8fff045e40a26b8c91101aa034c03b80751ae214248244d7181aa034c03a8073118e12ac2848f72922301dc03a807107d20fcc73d48bd8ec20af244ac5a30b5235c2441c883041e0a4c45e48838526220a439c895041e244242fc85f041e21ca6eacd451ba7208415e490786ea0e62449c893041e241a472c6af0dce0e6245dc2931175223e472888f041e209a6e7c0d501a6143a6e6d04d219615cc86a4d0d8ce234326e1c2291d19351e1958d469b5703ec0e74d9f81920a926cec22d045640126b8c887041e23326a4c07700ea14fc2ce4d07845a419a66ec6b30ece0fac66e4b6784e21e02348c691042924ce312862903b524a60898109033d248e1588323063124861ba83e5079123be4df84b913a1239e011802b006200dc870849e8ee31d643b848cf88de0f6245bc0cd0bf1228e222889f870210b244ed159043d2266192868482e3137c0b8489780d64a0a448c38f0c5521d613b821a90c3044409f429581e2022a133c0930b7a072c14a82670f010a561458241241e0a54968485d8642352242bc07300e2055a427c075044200bc06c46ef8fb21e942a741978dde065a426c6711a0d200e2ea8802907b1a2c8944837894612441df483589964542418c61105812026299854e90070e5c2a7480190021c7c2a886070c2219348a982c090031cc43ef82c10c1219323dec53f1005195633f844e8beb178c29c85c08ab30cac2ef80b304d10e961d283b500710da602e80bc857720f440082bb1132156444b83691a8a07ac430436990020aec2ac88970b9e226442786890f4a1f0c4048327049a033c1a583690506180a2acc8090d120c9c6f588a887cf18c43de42bb925222dc157824d10122004344802f043e19bc1938deb01a2031c04a8031005a18f410788310bba17d432a826b05762124331855f0b2216a42ac83d90c5612141f385e30a72373c30a43e7919e39e481883e7206520c6107824d100220c432ac0d10bea093445b8801005e087c6e980cf006209141a588350caa213449988370bc6408a426cf6d208a40fc82085e30956239a41bc097061a40dc4778f5d09563eba41ac09720423ec4186904290631a244248663099616ba400c8b710120c9c12680d1012a20c42d685dd0bea09a4135828303ba200240fd01f206a16f481e4801805e087c4008923113e20dc495820f0bc640f2400c8010c9a1f643ef872d0e1a1b24430887521b2207a418c24d109a20c406888350bea178c855484d849a034404c884d20b642842fa89210b7a42aa426c24d01a217d4017821f109a213c85547c58ea61f12427c5e311392136107903a90931a243304845822e0b02420c6d122760af240ec689099e198a0cec095012e0672207c3b1081d206e5b38080901b416c786824b20dd202645b885d1bb6206c126890302ce37e404b8fb4900716942b043598a6218bc87d42d3883a4372126cdeb1ba60c0c49d824d05a6203442282af003a00bc04b821f103a22446ed880310920d640fe88411012045c0a682bf0e56213491381670626375c6ea8fab045e3982424c6390cde2124427868b114621342768e009093026404a84f11c0a171442b844b109122be15f88ad8e661f8c325489186ca0d8c451889090af172c42b48a38b8a1a12448c80d06c60d74017821f108a0abc3378dad1006202408b884d09da18b4368913b057e2102406c8a31122376c31c866f0c5a22b42e285df101a4a8c40ac4f309da2352406c6390cde204c40688150c9a14cc3ec87a50a9e10f470048ad864e025400e802f040609aa448c89106ca0c9c454c5dd0d0920266e68d9d061a2022448c3271103025413482630bba3712431c4c50935211e2a888218e3e1cc2169c3031276220431c82d310231f6432642d3849a211c4088dd3060624ec4408ddb10160c9c31c8095005e025c3d2821f104219343ef870d0d4e0b4c0ee886304d20a0c1ae82311b3a20241668de3030a062c76a48638b8a) (q (ReplayFast.packedGroup 6 0x3b6a411c5a3112d166e2d18823043e166a76dc6410b2d3b5689d82c28e571cac15e459f8b3e1f62769c8a71a960d5a39cc3570e7219326c3cd871d313aae161913b0f293a860118202909321240ae4e8b853609b273fc3c50aed39f63258e7b8c6e2d12739c3af0acd2446488864e9a3334643274e71877639be0fd85669cd344ec15f4d5380d6354a433c36310cd34263378d089ccf173c6674e61a532194272fc639160118ce31c863305f62c0272cc66b16c5395e25c8d009cab173c2e38b5897d3037c5f44d9f81d6367a3f9c0df0fe533760748cdc9003173c4004cf184f233c234fc0e90d3d38f62e78e3c814b011c05248df80da237a6c9c4631b251f7607187dc99cb0114672499181c626423bbc2790eed1dbe22f876e8edb00f43b64e3583ae38d270dc4531c3514360d5850c9ca706ac0bd48c9808a23226bec5c91af92076181881c89c306b427045f58b8e17d2728c1b1069105f6035817c86fb03d41be4e4f8ce205fc01a91a101ae136c0d481629c9b06ac7104e158afe385214ac051052937ae3388dea9c9715cc3484d05811e02446824e498cfe36d2722c46d19ed390e08b84a09c83045c1614e3f85620bd271ec1eb0aa138ee33f8e398936186c3314e378f86180a71ac2dd044538ce0e982229c63030c1e64e2fa33601fa716c05524b521263fa815e8533092414c45fb88d617ea348c8490d2121d60e588749c57428485585bd20b538962e385d10b9e31ea711cc590bc6316a3afc6450a7e165a245c48b0ebe3aba245c3eb09151e2601e87888f8b173c2ab87c50c05388608a916899bf03c466f4e1f8c560e0c70ec5470071386e1bb843708450d2e1a58349064244b24b1c583119d1e2606e87888a1b11a4286493f927e386c4aa81eb12c5386e0f181e712ed24fe49e894f03e224fa179c09900e60bcc17691590c560e3c01c4e158c32187c3128e0ba2b20882691c3991a46120a6cfc18f1b3d1fce02287f296cf071c5b34df58e0608521b1c363099237d2703d14f0ca1365e95c87191b2d37f60c78cf581be33d26fcc4ab11d50d8e1b1811710ad37d6240890a9bbf12c40994d9f849e0282675c28d06ad2a4e07d811e936f132429648c9831e232246fc09103961a4a464c0df01451fce0c787f29173011406f88b8904f1584244c62509410d8e464848900ee01c41b18dcf1d290d8e2448363104d23261f888c886c705441b140a5849e0292464c07709120fac847836302a23d2244bc53f0ac1183e3ef865089130d8c24c860f091201cc03884c907d639246fc8e4a86cb0d944db460f8c1e0d8c244889700ee01c47288f5111be197422b80e900ea3ccc1f080671192480491d85b30abe35b479748df80ea01dc799827104fa3ce47a3835d1b3d232606a8077011a024c76388a31e99225e24c83628ffb08ec86f47fb8e660b0a307c36300ee01c424c8e4d07d63d0a259c6370c950d8e24484f700ea01cc038802906c633ac259860f08c22a4c3fe8e8b1cbe39f4077827107c612c475287fb1192225c7399191038e08a410982c5059a3a846fe8ddf0a491ff61f4860f80ee01c427b80731d52397428b84a90a4e237a259c3eb07e601dc245860f09ee01cc014907b1f260fc422b822d04e242dc46484b30a4e3fa428d87fd23b937a63269153057d377e069868b069133ae03b8ceb07d60fcc7a74ceb80ee01c46ef8e5086c733ac6f483631b3d33ae6758de980ee37d41f583f3212d2a4e1f583e9152533ae2448ceb06ca367a675cde909ee1a142948d9f19d60fac1f48dfd80e601c47348e5f1bf3146c25888de99d70f8403b8df909160c0c6754df980ee01cc0388e671d52148472e84a911bd2a4e0388eae920b072c3c0482b8bae07c416187f99042155a244c82b120a12243fc852c8fff08ac54947f98d161fe41f580771b3e0fcc83d47f987d6183c116883889132414415848900ee01c401487f91d52183c75583ef1d462324738852d0d16367c6fc8e888ff301c401483e91d5e0f8c22a8ea5119239cc296807500e239f40e380731cbe034c033868b1b3e39a474580ed04e208a43fc8ea106920b1410992410ffe48023fcc27100ce0b341a782130ff2462a6fcc229107137d603b80711d2a0fa474c4b6784522d9a355c6ab08e937a606a807500e200ac26d8909818a1452482c4c910572414244849910560fac03889091b9f0f8c7494909920a0544244490590560fac06a80d300e224142878eac9057373c2448909105601dc0a888249b9f1224484807700e2054474a490981aa034c03b89050a12431a415c4810982242441584889acf182415f490589021304482890892231f6439688a6905720ac482c4bb11bd20ae24c860f00ee01c40148ea90916232441584b28c1f01dc03a8911208d12ce1f9901a89170fcc864448989020f8403b807500e200ac00d8dcf1e6639444138f51091612241df855f096512262408dcf00ee01c47288f511e860fcc7a7865d091624243fe83f101d2209c03a8f3300ce0edc46f8489120912ce4158f2e8917373c6f444898c6e192c3ec87d70f4a1e1430784b30aa612242458041038e359c6b64de980ee01c472883f309923d3a6e7c3eb1b9d20ae115882a9bc71a843eb4ddf87d2394a6e7c07100e6055c26480711b9e39526ecc76723fa161c900800d0265375e29985c90aa1) (ReplayFast.packedGroup 6 0x10c2160c1a3226246a43358631082a17342cd819b08ee11ac44b91651ac1066e19286710bb60edc16086850ac2195c24d84a3089e066c8df459ba352068c2cd85cd064a19ac31884151a8619dc3f48733227e359c86e8cbb173e18e472b4d679ace10c41c683810942045c4538b969acf0c942ed83b70582159c0ee8fab172d350e2749165197644745cf459b8b9a44c43358631082a21742cd8d51112e350c6b0c6d50fd21ca489f85f5196a437464e4d43a262225c2e6841509d2306c65a828d0bc617d43da8e368b3721742e683250cd618c433884150d1a1a142ed8431071a0e046b091ed0daa1ca46b385f519ad068e56e91a90346217489883250cd618c433884150b9a453436a872923ee350c2ed8477086211ac01b859b23e547de318866b0da21f6c6648ba523d718e43264f219e4212828a6d1a903460c94338914d23d6350a8f1cb9909d62e228a6d1a9034621741928cc922ca2e9488ec6390bb60edc16082a90ace0e3e0ee9220858318941c741a395ba308488e81a30cd618c42e686770e663eac5d2866b0c6217343f4913f0cee1ccc19284150562478c89682c102c2184c2738caa83470c9433891ed184244740d1482385620c9418b41a39dd20a348a691f72406045c0968ed5065a0a342e68325082a1c743db82590bea026c18b82b70346459466185db1045480e2e691ef22763eac5d251f78faa2e928a6c3250562478c18b832d1daa45328fac4cf23194536146914ca3c70ac41928317064a0cb48f151f38bea330a8f1c117051a17340d2809b23c609628f7c28d064a1c7412c809b034947b6346868523d7176c8b251e783d627da8f2c66d1971478e19b874f06a1135e26b9110a3c3078c7d551d58c723e728e7c6dd0e960d5a8e1c5d315d546fe314912ca3731a2442651b789e213bc4dc4aed8ba62bb28d9c381086146be2e885d3157946a66638cb923522bb42e9866d0c6210548d751b18c722eba8d7c6df0e5e437464f51ad8942126c08b84b51cd146ae25c8c9ea35313a465c51778c6e3e721c7c3b70942176c77486270a860e3c89684db020e035c8bb817aa34f0e341c783810942126c08b84b5234e1714734ce690c0a183445751a78ace07742cf4c93a1f21f64308888e90032b6465e81f10ba6200408b91a70726324a8d3c1f10ba6360444191a58c12374a649c4a3096a324c76f86370c2243e28cfc0590169167e2cf8650a33b13bc2748c6ca32f13c427489caa31b04a4251518b95da175c6684c45897212f46225189890e138a8a5c1f1229532a60f881eb13e531be63784eb09d231da637cca909de31ba418d13b1061461e09484a0a30b111425151818c8a151c31549d783e207ac4fc49cd939a32a427689d6939b13a427889cca2ff2cc42758b46a2a7189430d9152a2f72d342748b54a2ef026468f80390702113c0cd84a0a2e345c44ba84ed168d45c627484f112e539a63168e68a2cb459427484ef18e12e6e5d084e91735459663c84eb1955458631b8c8ea2bf184c8a0515989d2252a621c4bd1885455e31a8637193926764cd84e91339454e10e85a083470c940d18f58a29f18b46804d678c5a1b4489d849b094212d408b8d671f391ce60db8738a2971b448a0d13b0ea60b047218554a25343dc3255127822e229a88ecadd03c6296a88cc4ef13a539a67ce86d10c1239a2889c6351901443e25d8c90a21b078c52a510b89762cfa884c1e714113ffe2e48ffe9c870e4c72150ed899a12725b3c0eb16cd436686c84ef09e226d2872c4ef09e2265a871c4f31299436663984f313a1387e3228e1ea1ab172c63150bda17a31e4865c4f313b142f627784f113754266660907b89de31fa82dd05b166213cc4ba505b89de13c44b74d338c6234ca826c289220d38fe17e8e3e9f0f13a47c35049a29e19326bfc5c91afe2022822c1eb0fa927c60f881eb13e13d967b2864aa0834474404501b8e66406a81fc7530e99408e15486d91a4140860f390f8a037182415e500383e23dca7ffc5cd153d3fee31888409feb07ac4fd4fef8e261f5a7f6c5310c6a43e27f2c2a90c7a1a827f1c32d22953ed641082c29f6707c4449c8930c9d226633888989f63016c05e4faf83e23eae15482bc91230e3444847fb8ff619da7d2c5c91f493e9e2e685cb14dd34ce699867698f731ec2eb85d5157931ee57085d918f53e962e685cb15753e8e0db83848de718dc4e143558de61d0c0db8323063a0c5c0b0832d19fe0d5404d828304d13e862e585c918e531f62e585c918f93e7e0ee826a9f3b18c46804d618ce20ac46b04f878552121c87d4f738cd614cc2e48f6da23a1542449c2a911253d963ec879321b93d8e06684da9ebb49f415f82a916dd3d6e25c8c8c9eb30264870849b093a0e047a8c1250071068e04c8381093200e40bb81a29e9b18e45cb4f4781ae0d2268fc3b91a3d349625a8d249e8718b43178b5a9e6712f425d8c929e5f0d8c46948d186c62342677ccef0ad13cae26691509e4f18dc72b4f25822e49f2791c5cf1cc13c8608b82be9e3f0cb416a4ee980563ba278dc6870d093c662e78c989dd718dc64d4cfd8b9233f2774c0d509b53b9633585390c6a1b644084db18cde18c46d84ee3875e1ef2770c1a7021a05ea76fc8930ca13b4e1498ed29dbb0cb48a24edb8dba1b443ec913b1ace193244bc5a30a7e))) (q (ReplayFast.packedGroup 6 0x46fc69292a3033645da90bd1d5151145de274866d242e2b248c59176a42f18bc2eb9294a1bb46fc69292a30b9213a433692170b92437290bd177159943763179294965b12e425a921721ba141c7d283a3165a10c420e8d88a21317240f39108a04314cc2e49020a37f2d8c69283250b9213a431791bf1689183e30785509a4b4a8c0cd918b169a208e65c8c8f0a6618dc1688a528aab07c42eb862f104612140f8863905520af439887330e3e1f8c2aa8d250c954aae146851f06ad45ee31781f10da21d4c89d82c3057a045c308917b09414a8e95191c302c21d84274866d252e18bc3f4913f09ca3282880c39309452ca63b0862f16c22d0c27c848722022ce47d2848116514a8e3b08cbaa53f1724884529d8c6e18e45c8529b8c5a29f48118a8ca52f175c2e48aeaa4ef49dc241529583e23402307c71f0c1d43de87b8650a523072c6cbc26f1b2d22f62e488bd2211408e31c9022a51b07c48844de39bc6193a945c63721f13c8e3178f22a213192c87bd0f71b91400e31f8c948ec31d84801819b19811d868018761198d22f60f8910890470aa445e476190462174299866b200618bc655876115b940fe81f83509047400c9458823065a308456e8b55051a14cc1a8874b0f4a38f452d528b95ba32ac299866b0c5e1d865d28c9516aa07c415484870c7e1d847d55289947a13ac52740af815e069293fc7531a893fd60f88ff4a00749fc8015287855218fc3ab527f903a186c9404ff59fea29f2801c19b2316400a937c6dd0e9633aa801d0030336479493f8161193632c427284e90e5e1b7c3188b5ca2f70e4c2aa50038c5e49fc0b091e5250e400c566926f15a9400e80184e922f632e40f8812923ea14cc1c992710aa9400e31791e50fd244fc8018b4d09ca2d12801c62f251213948018c9ea51318bc8018cb8a50f306c608926f89d249ba940c129099e127293fc325228520860f58820a317171c8c5527b83c62972820c66b208120867d588211b9149e6336866b15a149d60f88dd39ba63722939c66d0cd632b2938c75323dd49be87e84e48c7b14e431e85e3041e15e27d2c3ad1eb12246235889109b521060f8884098f73e9463d526d871609127b9c62f1ee549a620a8446945b0a341458a2ca4c311a423b525d8516180a92dd1830ec5496614687c6a4a719b43358c6ca49f078c529524d86021992925c2e1062d491e20e85f486330d2418c47c1851a180a389c7130f8128be5178a9d052627ca517c28d051628ba922c66b19b13e9e234842c8e2b0aa488d469783921a5c38a92b88d1f1a3c3aa839a966f14fc2b24a799f4e2cdc53c52438cda19ac6534d5f8a7e357a8f2c66b23c934066858733057a18343048d00a47f48fc2e585cd157148fe63a85d915b148e630682bc8777176c05783bb089d48de1458252a46b0aa431c82d4a4670a241a85231812a0264225522d9fe2146c8685229a4060c5a0d1c6390c6a2eb20cdc19b03460ec41db921d96aa486e23e84811641485e90b84bd096e2d0a90bcb29164712e45915215969612e459e5213824a12820d1d1f5034534e624d867f1a7148465a684f91689068e09481a2a41b2d1c59890eb16a1068e0d184a3096a066c5aa920b16ca396488e862d0dba1f6473e435f8c5a39820d1c1a30d1a068c2ed83250252128c25081a5033e189431480a9125a15842c8885d1aae05541af8316966f176459b520b89de13a45975209812e0c6a903c325240600e4902c17722593f8628b85211fc13f7e7ef851b2165480e15b82b9007147de0d280f102ad47ce2a181daa3db09f43ff511b8c62446a8e1c3252259305e336866b182d46be336866b1739342e3f18d0a9c6f13bc2748b86972718dc31c8b9295db1fa489f90ea8337066c1c7c5c715d9066e1c7819b076e0ec48b28e3718e211e46254e378c62470c23e83b718cd066e71b819b22ca46bc8fa8cbaa35f0c948d751c38cda1fa489f8325235146be31891af237f19b43f4913f235313940b091428337066c89c4e37a35238dc1db91650c6219ac36887db076219448d6c4b9097a311a71bd1a91c6e459486e91ad235f11f463351ad8cd645da71bc5db0336113432481a30d1a38dc8d4866b0c621b443ed91ad0c6e19328d6c64903461a3486e885d1e9a453a71bc0af012a176c86e84e911fe38dc42e892d173e077444951a9997213a48f286310da21f6c8d4847d190946a632481a30d1a21748d8864c9b4f01ac6d351a78b8e470a8a6c5a30cc944762e391aea1bb12d48c64f59825213342514f5182520692790c4b509453ba624286131e410e3e1c78ee3876e395e1d8872998f211ec629438f998e2b742e6866b1956066c3188325071e332464a84872272459463c86d50cee1fa420e87290e6644fc27385f502c2330c29f85a30aca077489682a705790e3e655819b064a0e3c8b28c7915ba331c33586310b9a1fa489f91ad090a18a4875816122590e3e324890b121e176c0d1844d0d1a02bc42e8e37174a24b41548639071d38fe19f8e3e9c6f18942a185411ea212826b3c1e305793586242849a9a8716742cc889788de44922cdc1b106350b062ed8ee28347176c44c419b9dd2068c0cd8431006e008c2678f5883470b040d183250ce22bbc56a84e90b362174546863915aa105432687d90f264374566459b95de1a3434285db234e) (q (ReplayFast.packedGroup 6 0x39c2404c5c9101124b62ed892c814b03840524ce581be33928dfc5dd237d3d0e3188f429f6719c47d950e98c8643a220cc09308311a76035869c9bb301ac6ec529587e2010c03f4ce199ba0fac2c392fb002a000c670528d89d61b42291c1b709e2148a945c5c70ba2320a745c0a71d15113604a8099089949c664f8cc709f232e242cc325012e033c42c9208a41703c405c517fa41645fa90bc5410756158267ac04519e9164e2c9862aa42b0ca40d2520d83620d1a8f7c6450b39479e2e591c389de23ea8dfc54303f2158a73ece7d186146ae06b847702c505de01c81770635094e11d8252a353022c0ab51a584920d428d1c66d0cde2f6a8c6c3ab092212825ebd18d17ae13ac5e3518d89d213bc5e2517b8d0206928a0c09922811aae25281630d5610ba8b1c32f1601455634292a703411f7602487dca29706a48b44cf9806633e28a0c3810071442621885410702159a87ec0fb02653f662de82409f6700dc01991692346035c7c3c4db02c53c9e1c6842c9dcb13242514cf18c4a159a446ce9920d608b481b46ed81fa22343768cf09b2312c46c84e7d97de0cbc5d84e6d82ee067a09dc13b0365367632282b50c5528de01f807e944f287c513832f146d2d865b08e6d1b3a3fe270cc1e30461378e0f186c89b930bd415ac2b3056935f60d7815c9ac318b47724d0995ba2b5427c8acc96c334245b042b5856a00e2133c27f04cd342e81b901504563a62684c22f045239e247fc90b11fe13e44754c4d9d3a41bc116903a985b438401c8125093930663188d0897234224835834f1fb12d868128d9d1d050426084810b0c552bc615582a916d92b4e31b8c66917b18dc5264883a2ae19323eac32f0fa905d61078af0815302a425a8883015212d40cd85ab117a302405484b5117a462c60c8c2d16c204a4251839315d607c40ba91ee917b02a425a819b0b56462c45e8ad3189922f605484b5117a30645774ad3972214cc68548bd9ac2462c5698b6503e204a445e4d618152066c25a8b9d1861342e0f890f90c12374a626d1631565302662d84bb193d2e4659584bb16892ad62428ab495a702a425a8c188ff31fe415e40a9833602a426488838336200e345852c8ddf14cc40140a981522e44377918b0252128c1c986510fb21e9440485571106479a377cb91231602a45b185330252128c73e83930ddd16ae1d69151092214b433f85ab088d1e261c9918c8b57445c29342a3849e1e22054cc4d19b202a4626924523162e443178b6513ae04a425183931afa1c7c3a986d515a613ac55f91ef181105d63a9888281530a8c15883251af231345c8819b02523e9424e84a3033e069449b8491077205d405492070a4e14448b3847122a616ac045848b18b9166e33f852c85472e4462683051a16166c28880cd08e20a8c68fd06b0bfe429a685c527033533162488cb7874e126a626c19b0d0e2e442964c1983362e76343852c972313240cd4b5981960d222cbc5b30b2d170629985c096a311ac70c4ad3983247bc5694b478c6e4122596c6450b312ca62f18e7e8b370c940ba859a917b49c46e444d18c821a1c26891548ec31a1c268852c85a3324425d88bc83370b440cd8761198122f67d28c4c8ec30b443b0819b117a333c5968b2909d232b2596c4b919312ca60cd82d1117a32640cd876105a222f4667863716b249cc8c58f9c917b0b440cd88bd09d232c245ec2d1033622f42e68ae4917b22f433582d103362b1647d8c9a956b045c24e48fb8c5a3c9a45ec19b05a21d8466945559a9e0d42168c76105a20a9c1588555117a2d446628ad9174607c415e87330fc647aa45ec2d10c5223e445e88fb0a6619ac2aa82d1056218bc55a8a85159e408c2438ac4956b07c44498ba4917b23ec2aa88bc91f71d84664855585a218a42aa88f9896a345a2aac55505a20ac447c88fb156a13a45ce8fb315a12ad6168855511f223ec15882a70336462c3178d0b0e660af40f89279242d23ee47c855505a218a43b0929715d6491465b84e922f523e65b1855591f20b4415882a70c5223ec2aa8ad5165214cc3358acd090e4a6a2aac5330b9219ac55a84e9253a155494684b9172123ee16888f90a6619ac15882a70c5e1d8472f88fb14e629c45348b2d090e378a47dc2d1056223e4299866b054e18bc3b08325168e397c47d8b44968f397c90a9109140d2ca625c8acc956b18bc8a548418c5e210247dc4870eae1e548d448f98ec22ad429985c90cd60b44158862f11f22a2c565863f1f0e2b4a47cc761156a14cc2e4866b05a20ae415b82a70c5218bc0f891410da213a447d88f918de347c01c83a7230d2ad63b08b29169520062758c7485a32d1c55a82d10ec233140cd880095db19ac2758aec93e746942a842d19ac22d1c55a85c90a6643f4562863705a227ca87ecd610a6617245a38ab503e24a2c64a4e1d8a8a38726b0cab50ec23322692c3931ac12d1e55a8b512356349455a862f0cd6172459f8b47090e12ec5938fa522fe470c0b090fd2419408631c9020a3572ad45a88d25156a22f653a8b3f0c6e22f286ec3a70941349655a876116a52ad655a92a32356437255ac5c92546437425e84b9096a46fc69284e90cda18bc94a866d064a2aa40948fa52286127455a8161090a2bb294ac5c9096a18bc0f886d122761d4c1618d7d22ef045c88050dda1ba) (ReplayFast.packedGroup 6 0x114404c845508ae11647638ecd1da20e1c892808910954d361158ec105ce3aea6b1c3831ac522de9a480ed00de114c049934d1d7e4d1c45b9200a69b2ee46bb80f5265203b42298521101e1dfc3748885910a07029a5c5f91da122de9a3806f0126114c07687470ef20dec8fe83cb0ad64c9c07684531d96203c6bb85ff080a4c1445b8ed0a68f09bc75e40ef84e2115403780ef08e211ac7668ec9012648048fe934726930fa499453478f7a12c42538eb302923b2a9a2c5ff1d7d4d0e0eb831d00660c8c0d2817aa6830d74760533f827e3aca99ec4591da14ce699c80212676022a99cc0cd26724cee1ff8ecea67300dc8925337a24a033404553358bfe3b42999c2e71d814cc61708ec0a65f1b3475a532d86f60ddc7638ec526570fe4982490581222412994cecb264f054c7604e4b81de09fc11683eb1c95206e000800f10351a5634a8eb2a64b3b04991c1470296391c1f68eca8b03051c760457b8b0215ea919c3f712c5029e19580a70349352e9198d4b1acd350624e8d171a813a961f183eb1d494c8629085171f914c7e2908fc297d730ac5f5832f17594c765d58c27065e2f9a54bcaa5151a0cbc54b530d86464c3298dc43f086e3b223b8c4370ee14c6625581348dff040c37f531788de091298acd9504d54c4e0e78dd9262300541e4530fa03240ec1158e9ca61b0c740d48316a6172bf454281f117414c265ea8b97065e304295aca0113e228c20b5c1010d7a1ae435f91e903021ba436692b502d54c1e07a930580ae022a576c5cb15d944f6337866b116523c6327913d21bd235e2628d2691ab23c446b84e911a923c627584ef11e14c0e262849ca603025433f868104d54bf61908d78a5f700c41224d758ba635d27d1c4f11f454bd62ee883ca5e7176c91852f1812e0ac418e52ef830e06ea18dc09706420c6a131c2a504c54ba62658d3ca5cf176c2b04489876e122449652e58cd6172c27986dc904317244105129a2522022971c6752581304e4e784f1195526764ce84f109da304a8cec1291a8d329e3388bd8931f13bc279898e900346744008ca69cdf17741de8e6ea5c309ac07980b6a5bf150c0fc892ca32f465c4ea84ed194d4b7633585c7229d4b6e1568119057d4b6627886dca5af173c30152d58f4a223e44786110aa507360e381cd0579085e0e3822b042d20a631c8828a21b28245a781e714e932a6654910d15ad36062e78d80a5a7184415e52cf8b9e27ca714ce290f794b162eb92c4842b09c410a52cda3761d52965c0e9252941062e49040a59303c420844c1809a1302963c64505f50c56155823b0629472619791c906a10e361c684daa58b07c44f947b380421eca961c05901794b060f589f2a57b176c1db8560a00317742b14e75876e126a70fc2b51c3d35c68008d711ce94006800822d0456404a800d001045e40aa72ec0691cb94aee33e867b04ca1aaa72ec06b00de3972073c06901ce09bc285520b806e00bc0148021064a48a23c7c0fb0f1d1dc61bb84250ee20e6a7c3c051241537967c3838102c514d6030849a81c3121c6f240a1849e038400b80070e06486437280a1014a07dc27985cf0a6a0e546e845698bb615a28adc1d305de087a725c4631c9545460768daea19b298450681f113f1431e0f181e716b51bde37b8aff03c62a1a37bc1eb03ce29a20e1c0df031e232437b81c2a097010403f5023820204ca7f0c57101b13f7e19481a08743393c1d04fbf895612fa7ccc37b08b60f2a7b7c03d00fd2abe2e985cf155d14a634584c902be14a40ab849d05fa3c560d7886086270abc18948df84ee237a644cc8902611b0638086c09dbb015410181fd0bba15823e9c0ed0fa53b4e7f08fde9d5b26044a6820f13a5398629f915a9c6b119c1c382448883110412c4e15a3e217e26face151b2a159a407c3e9101d324e1c08fa685b301ac03682d891bf237c6fa49f39926181c4f94c9399261932698c4f91a61339e318902298fb438424d490b83de1b2247fc4ed0db923ae31684f31cc1234e2e385d1147d22be63e8ccf0baa320a0b2c06902c922862c58a4490fb38d4122926d006e0ba41114857895243f240ec4611241205e22a84ab12411ef622d837b079113061ba83e5073112ce4648ce702f90356073808080cf0ec42ee87bc805700ac1b184cd11a500ae42b802b10fa019c47580d5022e242c03a80730252205c26089370c6e22bc25982a705521f8c450874305fa0bec76e88c08983242c40e83011182228441c81b71da50356485807700e612e449b84c10952129c28c8f6080cf01cc038815c80573dbc47f80d501a6143c30d80c900ee01d4039807100ce00ac013801b1e5e0f84266915120963e6475690c71a2e10b405b817b219a3c547df809306f6116c01e80dd00fe1ab48dd81210e8e0f2c10886cc918f0d8c4634f6f9ede242c25c88ea89cb059c27250ed825243b2959d127093d411e15583129ee315ac45d4f6f80ee01d40398363126e130432186411142234c26588eb208e249441c820f1ede3dc2823c07700ea12c425489251072083c82352b18cde0aac35052ad8e5a19bc1558ee90d413a5673c85731d293dbe2538f6e85ab0abc19782d4a54f01dc03a80730c8a47bc31382faa54717742448566a53b0ec43de529b8b2a08826cfc0451b3d337622a8cdc8b8317242e04e718bbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3a108c0ed1d6d04f62b581d91d8e04f47238eb704220fe41fe8ec51d96148414c81d91d8e38d40698ebb00da4c6c24187790e8e0f3e13b8ebc8423076476380d707b904f61e780d31d7609f4108820d1d86205c09e43cf8ad6076476380d7079e3b145228ece879f034c75d806d00864a541e786ad041e04843a3808f001a3ad409881a71d650a66049829883b3034c75d806d01ae11540ec8eb3035a069c0d78ec31d6a3b3475b827d011e03b490091fd10fa391c1f58a470f7e129c7658d931da217c41e583751d9e10047624d9390fa391c1f580d31d7601b40ec8eb31d6e03b422a81a71d6a023c0d68ec304fa480491d91fd0ae6358e03f800707951efe0698ebb03b23acc0d68ec304fa069c75a808f1d6e03b4036887d1c8e0fac22a920123fa358c3df85731b263b423dfc691079608ac1ba8eb91d823b3c3df8ec49b27035c2f84a4781a63aec0ec8eb3035a3b0c13e81a71d6a023c75b80ed00da21f472383eb08aa48048fe80d7148d21f60ec8eb310fa05246b147f787c61fda6b1c1d91d663adc0d78ecd0a363b2c29383e9094e310243ec45503b23acc0d38eb5011e034c75d806d1d6e03b40d68ec304fa48048fe81af1d9a035c1f0887d1d96129c523c3cd1b2628862b5934a83b311540698ebb1d6e03b40ec84b11d9a06c40d58ec31d6a35a413e82cd26e121f62038ece83b33adc22a80ed19c2391c9948eb709560fa429081d9063f1b8c38484be83b3034c75d931903b20c7a40bd19b01091ad667b8ec4879f034c75d806d23b2023c75a81a703521a54761431f859a3b0a14cce351d9108be0758eb683b306b40d481b11d6635a46ef8ecc827b06b40d4932f1d65034e18f80d31c8e4ccc11740d381a60c7c75b80e5034e3ad40d68ec303b2032c03e86ad0d6a1c448bc813d043e07140e98ebd1d720a643bb92eb1d7d04f6999831e81a70c7c06980cf1a2601040218eb91d8a074c110821f0c8a0bb409e8d62863f0c7c1e7478ba6623b0a2f6c58b04410f3e75983cf1d6d0c7e993831e879f0f3c2f68ed0879f391c07281d908b221f41e7800100064db21e7c1d910fa03941e7807d001a366a1e7c06903b2039443e878b23b23ad414081a91d850c7e1178d1302b20b74174831f0716205a18fc1591d963acc75b81d91d8e12ac18f8ecd0a32149c523431f845e0b7417081d903563ad47618ebd063e0c34510422f83b2087c0eb93391d8e08bc7598ec102a63b2c2558eb7142621f49b7422f9d7a06b40d381af02923b0c75a831f1d9a3b2c18684a7144107661178eb30b020762117c3cf045e07626a9c6e30ed60f321e7c21f006e07641e78817a6b23b3a1e7d2551d8e087c01080cb03b2022c1f08eb71d7a0244768846304f63b040a993731d9508be117856b1d9e16142c58ed11d8e032c5db8ec5058a3adc231837501da0f8c6a983cb1d861d9c0d481b10b0e35a409b8ecc845f032c1108225004200dc162808b1d9e101c5db93591d963b1476393192246205a0ecce47045e36541128eb9269a3acc76082e103b108be7678e4700d2032c2b585850b1616247688ec708c608bc75981ad034e3b0c75a8eb70502023c07288bb25a23b1490783cf043e071475e8777048e0a2c1508ebe879f034c0678d13043a4d34176813d1ac63ae2117cecf0b0a3b442c58ec708c6391c11783cf1d9a06c40ec422f9c8e032c10f81d31d7208bc75f82a51c8e3b041178ebf06ba07660ec8eb6879f3b1c2588ed10ad60b1409a86e30ed64dd41e7807b002200549b6d36d0d394d7e89181348df74d7c11045ed8bda3b3a281c4a7103a140c37d8766a6eb12c41e6487d858a3af413d8091043e074c75c8021044a032c760887d01164ce40a983e11d8e3b2c2319373895603b4989487d9c8e477476784630b163b1a0eccecf1c8e039476180691a2621f41628ae9043e089475c81d903ae3af42b5858b0b1216143158ec71da2118c6e488bb24763b1482583ed092a3b2a43ececf1c8e039476180d71a263b042f68ed11aa63b1c2c5887c9aa70a042318d5309623b340d58eb51ad24dc6047869c9aa74d446a9536fa4aa3b429b6c27b1d794da6162821e805f3acc9b484b11d9a06c42b585711d6612ac76584b11d9a00bc01480d908d23b2434f936ba64e391a9b4cebd03a63ae401b802f005209ec768936910963b342588ec70b2a4c5a9b4c27b1da209bc75f935f0ffd4d9e0d6813e883703d420d8ec09acb074c6b253659b2a08949a68eb8a6c3438431547c980d60b34007920124564904009821a801f003400787c884cf117c13342ef85de3b0a9afc5851d9d46668cc80808fff4d7c06d80f51c8e3adc3ff8ebb26ca3b1c9b08220a6cb03d4723809100d2036c1f58ce10962412c76686ad0e8e09ec9b1c7f11da14d8601b80cd04894d7e229845526bb3b2471a8ec68fff024413b822b0ffe477446582c508ae3b047618ecd26b70d74728533f89624cfa9acc3ff0b1635641ec5357803a02640638ec91d9e022c1ff88b71d8d4d5603880f501b14d4e043806900f2036c0af82e705c63aec761827d0e8e4d460488ebca69f09cc3a34dc9812209e49004087810e4d3c044c14b1d81021e0a3807308aa114c22c8ec71d923b4404c83871c6a1aec04486450b2a021c6e4534f88a2344c0af82eb05be3b3c22a84591d8e3b442c1926c8113) (ReplayFast.packedGroup 6 0x86a109c30f0b0e1acc18f8e4704263aec14e8ebf045e4a5476288a11d9d0a76019829d0595084e18f8e47061e161c35986e123220f842c980d504263afc05f82ca863f0c3c371870507c20fe41fe8eb71d8a3b2c29086fd0fda3afc165801d2679084e76783f7063d0206109808081ab08b406a8213800a084a187c10f1d6603e409842cb821e3acc2c980f9006a009c01680c11a2603649aa80db1c8e04c434e8587011e00043598eb500fe044c08a83e10afa3b3a14ec45925363b4211fc03326d105be01a84da821f00b401380c102de03642c68ec3021e3b442ff8ebf1d820b8c1ae8b58821f05bc7678111021e344c2bd85f882e30b8c760416f8b1a3b0c0b78ebb00da043475a808f021e164c07c8d0f1a22033422882111d7a08fc763829d1da211c42358ecd1d92137c37d837b0a1648046d791db23fa0b2c0b8816d0f161ef42148423061e15bc2ba85b8853b17fc75f8ec111620d7418e829c847f1e040b78ebb04223af40e58451019a1634761806d021a3ad4047859301f211b4233846f1d9a3b2476884df0b7a36bc11f82cb060e1dbc9968e47045a3b044588ebe8f033af40868eb50f023b1c236846708de3b3476491df1da11e060b78ebb04223af40e5845100da043475a808f0b2603e46878d11118a3b44238846b1d9a3b2426f86fb06f6142c9008daf0f02476c8fe82cb0ade15d40b8816d0f7a10a4211830f0b7312b42dc8d3e918b11442c9857312091e2e2289325079516360868eb501f21e2c2c691db118a11c42358ecd1d9205c41868ebc918b1e2c088810f1a2623142bd8ece918b17e43c5458d8f1608440868eb502de3aec036808f0222043c2c98d130a1611542298ec71d92163471a478b84223b44462810d1d6a023c2c9816f1d7601b44908daf059600d45238ecd0f1615cc7638ecf1c6a0f6c76483f709be386c7624a47924200d43f78ec71d8205bc75d857300da043475a808f0b26480491d91fd028e4c8c6b18e469243118c22f935c918b3b442b5878b821a3ad40b78ebb00da164c75e81cb0f161ddc7608247028e391c22c8905045633e475c478b811e164c90792d108c6117c76391311d9105be999816e8b270f3c019821f079e164c76882810f151bee1f593491c8d164e1e780330df5163e2c78592879f0f3c75d47bf80d2115c10887be90fb00dc1228e35262e0f6c7648ed108da3b342288ecf07f60ffc1fb8ecb1c8e3b146bb851706ee1dd43bd8727084a16f475e437d8bc2071401b80210ad6151c43e82c50c8a08742cc8ebb06fa09fc10d8e47238a1ab410892951ada3b1475c855f07ee1ecc89286bb019a36cc225487d8066030409f48178566454c8c0469980d6084440b83830d5a48ec0908131001a1ffc76886991d8e11546e48ebc8707084468992951d8a0e0c03f83e107d63b1c767858b07b5205e03582110002001c001804102623ae437191e91b2a1dac2b587651d8e165476887ff88b20a04900450380da3af404891d6871b118c2b983ca81ab08b406a42f38a363b1c22a8ecf080e140c7654065813203042349355013211a440b8ed11d8e3b140608d131c8e21f42b585731d7636548de8eb900ca08941108ebd00661ffc1c682f31d6521f622a82111175205e7638ec5018211a49aa8e4708aa08447b887f08fdb1dac76283e10fda3b1c22a8375124217fc1e584a71da215ac3f88ecc8fdb17fc7678ed10b0638d237ec2111d924c6c2298482803b11bc0609355003a0df476746b581ca01fa09bc3eb0422118c037827b0122142c3a38daf0b0e1ab43b586fd0d6a15cc75d8d95044a3ae4162804101024d9475984b1262204da35ac09104f6118c03782111b5e1dac3a386ad07d61ad237ec06f042236bc3b587470d5a0fac2b586b5a3961d922f7c45508d21ad47648d290ed21bf475e827b0b7a17ba3e7c27b1fb11ad62b585fb1d76089415282a1064e4c542ee85ad05fe3b022fdc56b0ae64d8a2f8cdd9079107663f38ecf027b008c1be8ebf268e3adc07583871d92024c1bf8ec508924c6c22993271d9614841f78483118a1d1c3bc40d3818209d49aa8ebe8183034c72380c107c2032c76081531d964c141f78ec481a703040ec8ec701ae0fcc1f886b51d95030610881d91d8e034c75d80c108b2115c2298ed11d9a3b240d781b103560e1c7598ec31d6a0b3409e8e470d9a161c76786b324660c7e94a8ec4827b03042298ec903b23b1c09e8ecb035b0ff435d413d81a63aec06084571d9a06c476181af1d660b3475b81ab1ad2084429087cf1911030675b80c11d8606b40d481b11d6635a4766851b027a3b2c254831f026504f62f8936a8183084409e85f11c8e030475b80d31d7601b413e850b0dd217ec75981af1d9a146c0e087cf81960d341a782a51d7d17ee0698ebb00da0844060827d24024904166821b00261a72060c21103b23b1c0698ebb01ae024c04780c11d923ad41c381a7035206ac7598ec31d9a1f24254912507fa3b2a2f8c21101a63aec2f8808f0002003475a81a703523acc7618e2f176517c67678eb70422076476380d31d76035c2f88ed10b06291476287cf04fa3b0c0d885fb1d9a4a5498d851b0fd91f3e06b81d91d8e17c47688583148a3b1410880d31d7601b43dfd20124764a522f8c21103b23b1c0698ebb00da035c13f920124764a54762829986fe)) (q (ReplayFast.packedGroup 6 0x3aec138822f003a391c11680d30d2a3b0c0408ec700ee11642298ed11d92026442540d3801e0304043813e810300c475d801d1c8e00b4116827108aa08bc1f586910ad6392c76883c1010217e2018cecf005a00c42c29334806300c4763802d050603049a282210412213a018c58b039d00b600e8e471d7e3b3c01680311d76162c08a40319d7e00b403b80c101a600c422981368063034c75e8277012200747238ec104223afc0168077006201a40609201248221d416282a501b209341ae831a826f3b2404c80d881a73af40e58277003a391c1088ebf005a01a4228846708de3b24768809125061c64069402d9d7a3b1c018801d1c8e0594764802d1d7609dc34f402d9d8e00c400e8e4702ca3b2409b8ecf018200b4768827b0d3d05961528137018202648de8ebb1d8e05942fb8ed082f33724920887482cb115400e8e4707d60844018806904fe3b041ae8ec31d7a140c6e491fd1ac504de09b82a108a200747238069001e030412381650d060a9412f8ebd1d7202440e4822b1d763b041ae8eb7034a3b0c072811304f24a0c10f871926861ddc0bc4165854a344c10b413780623b1c00e8e471a2604dc15082a508d63b24694876b0d6e05940208eb904be085a09bcec7003a391c76882131d9211a476681371d79085e1b28ec084273b1c00e8e471da23b3c20a85ef08e505961f5808280630a940b28ebb0ad63b3c060803104263b1c03b8ebd012209dc10b8ecd08da4bec06c421787ee3b1400e87bf1c8d084e0b28ebb0ad6084a018c1651d7615ac0188ec7042715cc2f98ed0806315ac0b28ebb018234dc018821308de3b42109cec908a6024c108834d003a391c034827f26823b0c941823d0676083c0ecc5e314c900c603b80d900620f620b2c56b003a0454723413d842e01048cc40d38542091c3e7401d9d9e0594768801d1d8e0ffc09e8962803b007475f93470b023acc1089329002311541f484ab01a600449894165803a4d12069c3e902c901961ff858b1ab20f7200eceb726ae007476880651d81007675b80c1003a084c76388b71d91019675b935701a62ee47628eb707fe3b1c17988b71d9a019476440d397723b142c08eb302a63b2c06984ab09523b1c0ec8ecc81a73b2c1f78eb70a42116410885811d66310429381d91d8e22dc1ba85f11d9211a4069421388d64d520bcc1791d69059625585f081df11541f1828e81033b1c75d80811d7203bc99a408184e201bc1088451019a003c06085ff1da211ac2388ec91d9a024c1bd86fb25061d1c90091910d5a47f476783c9267e129c1628ecb0102164472340ef84e211ac76486fb0126084422880ef1c8e01040b242099da211ac76484711d9a1bec1bd8093038a01bc1088451001e03046878d11040e074c75c8ebd04de092494192011b2e1c648fe8d5b07920f2c2df933f095e12b425886151d660c2417741cf90fa17b208ac22502273b0416282e705c20ba416e8eb30d323b0a087c22d045e1e5a016c585109d009e1bf9232801f084c7638455001e3b4418f8211004e043c759859301f2073a007c00f1d9a084401382131d8e043c759859301f200b406085ff1d7e3384723935508d23b2404981ce804f0844013810f1d66044c75d81151d820b141118ec304263b1c2558ecb001e3b34035859301824b4490785fb047e082414e8ebf06ba0d0c75e83072572091c14f429d845a10a211fc1131d76164c4828ebc8447043c75981131d760b3408ac10f1d66164c07c869d004f003c7668027005a03040498ec908d23f82089c211053a3ad408a8113021e3acc2c980f90066344c11f8e47061e3b442c7831f04460b1434e430f8066087c20d9344847f043c75982110b2603e4019878304263b1c1f5800f1d9a00d4060809300023b2403f8469085a1adc28484350e0a144c241400f8422084c76380f9021e3acc00784b10b2623b4915400f801e08fc75d400f821e3acc00782cd061e3b0a007c2131d8e15d47688573021e3acc258859301f20844007922a861f15bc75f80c1058a0c3c7604575821e3acc1098ec70962164c07c8211039e0c7e01a831e8adf043c75982131d8e12c42c980f9045e4d440e7431f81263b2423584da853b084c763810f1d66164c047831f1d7e08bc14e8ecd08c2364214ec02d063e3afc01380c1045e0a747f0442982a6391a18fc31f1d76043c759808f04263b1c2c980f9042211547608d910d3a3b3416282cd26b63b0a14ec29d1da2043c759808f04263b1c035859308a211ac2388daf1d923b343b5837b09621bec1e4429d84224d140878eb3063e3aec14e8ec1059a3b0c21480c1061d10a61098ec708c6043c759808f0b2603e416282110d390c7e019831f0441108e1a68e50863f084476785851da208fc14ec2131d8e118c0878eb3011e03e42c9869c8427043c759821308463aec76082cd1d860b14060829d1d7e0c3e1ae8348853b0c7c723830f053a15ac2c98035045e08b499a846f224a0f8440d8d1a884708fc109431fa67600d400f9336861f0a7422c8ed10597160c767429d806a09140878eb30b2603e422884671d92024c10881cf0422043c759806b08a211b4766859308ce3b2404987470d5a00d425483db1d960fd41fe8ec5252a391a109c213021e3acc228821101f2164c2338ec901261a72109c03504264492002c07f000a) (q (ReplayFast.packedGroup 6 0x249c9b04d5992c61ac4140827b04ea3dd48ad90528187030c16284ab026a1b8c3b583e90799354e6a9907d04f641526a9c26f04ea417a4acc4ab12b204d230ac4b126be185269fc08f1b4d34a62348f269a3742e421f8f129a333f9c21f8eee9a2702440478fb6918b146c4624d1188c60f32687c323062d340631b8f4c927b0a4c146893c99ff13142514ce1a1c21282644d075095641ca5d9c3751765310662084b1095242b2620d0af095642ca4b1c9631b292916312849e92c729144b14bb380de118c8ff4a4583a629141104b598d26127a473c071028204e4473803895eb01341ce4a4580aa29124b1c96303a6291e02a82030a7e3b72522c1d3238d28860e9875f0405268e4fc828d1469258e02a81d30762080a4acc4631aa524861238e2c920b00541ce48f989de438a46fc66f17dd233e13c8240918b114c0768d8d0f351bf637e8992900f201c32548b7a18a41742de90ba9163145c91648a19fea283c0f6c1e703d921f601f80e500f92186048826f2401213e9528234909b129c2548f8a82df06ac234816f22d520762ef844e90374a5c57185cd199d0d662ea83589007077436447f9845e16823fbce750c4a24b23fac4cd1a791fb6336866f16091f460b383128f9b18bc2e78db68f8318bc82047bf852641123dec6391bd11ec63168eda8f2f18d4326478b8b4a370a3c1c26f01d60baa3c0c30502b11dde2e38b628edf172496047378b9e0a6237ec6fd13451c668b18b0c8e072f1c278898a86270cbc18946fd865e261a166c62705991bee15581eb0b251b965a78977036e2c62365c5c713cd1b0631c8b8e8d3f09f413c901e8d3312f457a46958c7e2ec2349c123025600e2348c1391c3d193e2e987c08c2b11849ba401181da0042129c5cd04a5038627580e081cf0244073460b86523a2a054c549015116ae26285aa8bf713c467f441b899a106a2fcc4550fed17c606e8f6e8bdf129c40e45ed834e463a2dfc6170c3e17cc365859c82ef0c940bb45b9864e09aa2c9c5c91ba5163e3188d008b1b132440145898b9a49d22c0c631250d099e03682668afb037c977436180ba0e0422283be86b70d6c1b0868481ef03dc1f48ea481ef03dc1f783f31d4503de07b90b68a4b131c34385248af704b40928e1c8aeb19443ec87a50fb618b47348e43042515be2668d268a0749a427144d7899e1cda257c4f10da112b613f821a88e7104c3cf841088530c0417b441b82560ecc24f43d9843a076a1e7c4c717390e0e43087f509390df61d1849a86cb04a40af43438992345a19dcd730c990c7e29f892c8637177c686430f8ba61b42184c32f0626061468c42f78b4e135a164c5d3246d07d666b85e319b1028611481c700da093c023808d0e06028490c86e50d260b2405281f5055a13cc2e8811922350bce2e485d715410bbe04f84f321e20962175c09124910ba67da8d4485bf07ac7da8e3c85bb13c44ac42cd9c160be2165c1cb11bd0a767c38154853307ac126428f8cde0abc36c427780920e6436080a2849b18c436a86770e3e1ccc126425f8bae07c43d2872d049b4b4c2a8424988aa338211fc2ab0ff108f631a9220845f0e2c89242238d16213205fc4bf0f0e1d448dd86f9079202fc0dd42178fa6464c6b542138da2182c2a742118baa172c6684209820e05ea0ebc059016d073e68e856482f318c48834171877212820b2c60b21f104de195819e822b173c660411386420daa087c61b0c520bda07bcea507e23aa2069c5dd0acd0306195920481131f448f040818c36461c0408b550fb21e941c98ee31982173c0418556810f0edc394408383d6296a040c645174a186c47c864e8077177c0cd402f8c4e186417a402d888a46ca00ec32906d9003e07689e28007000c1e7800301860074723800f1d86044c041400f8006030c007400380061154763802d019a11642298ed11d920e1c3e68ece800700ec0018ebb001f4cc40078eb3005a036c00e8e47043e0894767858b1d8e00bc670400380064d4401680db019a007472380690e8e47643568043010a1ec40408ec48007003c759802d01b6033400e8e4700d23b3c9a8874724021ab48fe9295010e3b1400380030d3a083c3b282991d8d021e01680db019a0074723929500fe3b141f9808187d63b2c67b8ec68077003c759802d01b6033400e8e4700d23b0c0408ebb059a00ea040c0811d86020e00e8e4715d23ae4020802d022a036c034821f1d9e075c75e85891b9248ec1c1408181023aec00e81131c8d0206162800f1d6600b406d80cd003a391c034803b9d9e4d443a392010d3a1ab4920800300264a5403f821b1d8a0fac2b58a451d8d003e00780c1027e00ec0b88ec2807700b401d8ec7001e030409f8087058a03340408ebb010615cc5104083805a036c00e8e4700d205e475e4081801e0304999813e8077022400780c1027e00b4066801d1a2600ec768815f05d60b7c165926c807700ec0408ebe807700747238ecb07e6003c060813f005a036c06680c9018e344c0af82eb05be4d4c936838b0d5a0df401c803b00fd020600e802d050603da016c02d1d7900c61f086ba805b034c0408ec7005a00c475d8271003a391c116822f00d2024448292010ad648ec0418ec506fe043c4679334821f0074723802d00623aec1f0810e8107010c1f8808281a7115c766802d0062) (ReplayFast.packedGroup 6 0xbbe2ec82ee82270cfc0894d6d8ba233b26b4c3d50bed30d62788b26934b30d44d289a69acb2efc62e4d638992356a5dfcc571656173c9608a3897772efc2778bba803b1a2c00e4d5b834a067c14a85ed02ad35665e0832f1705354e2788e00832f065c2734d498726045c7904d3989ea127261ac4ed09e630d24d2c4eb134926264c484f1177d26a64d484f309e230da4d4c9a909de269262ac5cf0b8e315261cc5d10b9e30e2695c8a7022e351a68ec3931a373ba46734d1996462c9a67ac4e916492c8659384ef16412476195891c8ff3189431487f899c338840cf4cdb8c6e380200dc01b19c12d6600d8b588d27006c349469180361a422bdc01b0af5073e00d81ce996f006c6ce4ca98036347263ec01b18f930b600d922882ef006c0bb4b478036481a596c01b22812ca600d8c2c856b006c15a4aab8036480a1d2c01b0749212e00d8d7a8d53006c42540d98036036201cc01b007113d600d90e086a706dc6754189836e23320b6c2af06260cbc3548353020206240b6818109e91cae0f5853105523f943954937865e441a497c32f1f4524969628aaa923b177c059826a86d319ac62d40bd817a0da402c84a09233027c69548e38f86193a468c5b10ac5231e33690fe9183006c04a803921c232da443c645048900ae10e8b2c803700ac00d830319b514e629c8b2890f30aa4437c1171bd108f6155823c90cf425c81b8573214d20e62ea8cec86c71a2c1948370805720e401588d080e3171c1af402b9072231c41c86370056006c0388ca90a520bf408b836310ce221c1548de8907320e4015486988fe1dca41cc01b105f1a2c26e47618bc6193a064c455079101de2ee910480eb0cbc8d290de803720e403a88c10526006c4928029125d01d666d8761060224da014c63519e9006e79787610c8a006c2d28d488037336c3b0801b060223040148919105e0a4c824863711c500a64608839052620e466d876100360c04460802910f207ac1a8874b00e71e9439692d31c7900a646088390036173c9608b4710d1006e41c88c1052601d43b0864500ee01cc19692c70c4e16842f08f2f254e169466d8301003621e443788690b9e346200dc76100ee01cc196802900363cbc95385a504060324152802b09a624740f5900b1ece37e48074d198c6e0cea3b0c7611e5d33d62e385e3067533b6336928c988331047c7440f899a103a3b0ccdb060a1d8401547bd85521ef266dcf2f00e601c4266815c995301c40398f2f09a605725d9cc411f192dc666d8e3f1aad286631a86391431291e240847d17752886802865d201d209e2ed83b7104d24862d483b1099634e432f44d78c86135a389c63d0e26180a473c61b099645b20e9c54303a6158a3f9c05301151a76654910c8c2b337c163925e8a13059c60c44b38b7a41a2176d21116a90806786818f1fb9030e2908ff280cb01540e98963011603346ca80c300ca1ee452340c380aa258c0458cb303a601544b1821f011636542b580db019a032c35882951442030c6b282ed0fe612cc2848615040217fc7bc4201840217fc76b46159db208047c8450988aa0fa41628011095618541e691fd0efa1424241869d1a31142625a85130a123bb41008d8a8d3b17fc2418fd1087e3b9a259c963052a1ac42598f130bfe3c02259c05512c636540e9821f14420bb43f986b11aca12cc7b08f970a4217fc34e47f3896a01544b181d3043e022c6b280c711cd1a767bd9079028210fc3f98f388967258c35884b31fd617fc7e944b380aa258c14a81d3043e022c6ca8a211aca030c16280db09661a747a9814d21391a764b1829500aa022c06d81d3043e0b1406186b11b2a28846b284b300d6023422c87470d721a742ff8f388d3b01540e9821f1b2a28846b2814d1c5a091c5b8908e85db2ecc176814d029e425a176cbb312c60a541768f1102a63c22176cbb305da030c02a89630116074c10f82c501b602344908f291fd603ec22c869c92432ecc176806b00aa258c14a81d3043e022c6ca8a211aca030c16280db09663d4c7a48459087e012449081be8967023407d84b30d3a116468d4bb380aa074c10f8d951442359417689631b2a074c10f856b052a2ecc67680ef0ece161c67a814d029e3c2a67ac2c502fa000a676cbb312c60a5478781531e0d2ece0e9896300aa087c04580db1b2a15ac06182ed058a02341008bb3029e054c22a869d01f63d025d9c455058a1a7407d8f4b029a4242100c0ef17221d8c2a492190402091c5b8457f87c62eca176c05512c636540e9821f144215ac358829505da15fc67a8f5f1dae3dfc0a782031e3a157c0c78f790fba33b40774cf580aa258c6ca81d3043e2884176857f0ad60a5410185490abe17fc76c8f91172310fc02483e306ea03bc966839a8aff258c35881470292347a176c92105da3e4c0a98f8485db258c358829522b605040a3814917223d3c7888fe9031e33d2061c9630d62354c71680551b2a074c10f8a21048e258c0e9821f058a1ac414a80c30afe356417681470292429a2bfc57f04f609d47e68ef920ae33a40a78f348aff15fc13790611dfa3f3c0a78ce91e6d15fe8418f051fae053c6748f3e85db258c3588d590afd030e4b18d9503a6087c2b586b101863564176857f9eee09bc7c142ed80aa258c0458d950afe074c10f8645018e1ac4038915b05da)))) (q (q (ReplayFast.packedGroup 6 0x3012432c6390c9a1f64396811710ca03fc1918b031dd1219631c864d0fb21cb42648117025603fc6bf8ee907260aa4581849b10ca0de427a4bf58cd63c125f9c5c70db92676169899c962f45f492f8848933b267431c8a9d8cd62a662e38e0086f30adc896930d04110b4e16986ef06f128ae5898a9923c228aa377c6ef106f1a044db437985a604a432487810fca0de441b84bb177d20de31c81290c921e043f2864b0fb21e943968e688fcb0cac0d280ad1a8e0d0c26488368f03134c3c08d57033e1a0429646ef825213242b7819f0946355c1de91f723510d563f286ce85a718e41aa90db05a620421aac639162e1bbc094835517ea2a7424481dd1d152a7623d8c0286ab18e432587d90f2604a454e83b70bb612248c381dd090a224c58a8b1309f20d5254ec4810cd62fcc8f38bf08ddf18e432587d90e5a1e9458b8d2117ea30746eb86ef03ba300c48e8a9c9a4318e458b8c1589022efa58bcd2105a73d641c987a50f2620247d282f9180a307460782d3182925763358ed08d3735ec8bb87b08b1318e43358e00891f19ac561895d09da2c5a1bccb131532162460740ff914e2c6200cc6390c9a1f6439688a71052012c3eb873505520b643da866b0c5a17242998d031afe078407f8e050db24b6c71084ed06f21a6c00c848f0e0212ec1cc47a18b8e381207fc04b0c9a1f643da866b0c5a14cc6818d7f03c21b6407f83790f4235aa780c6291e02081c78f8d0e96070aa45814ee98c9a1f64335862d0a6635fc36c83931e5101d67d580751e5e4784774407593ee01d45124a5f94be47845704f398b9e297a79bc1eb1f553cd650b89ed258a27f275fc6510fb619ac3168f0706be3afc79a8a151e4a250279ac5330b9207ac30745e783ba045c24445e581da179c2f287a89e5f18e47d59049045248d2514c94525ca28a2794c48510c527fe28f88cc8ffb27ac3fe89fe824b04b40928ca89637083c58d4f27964e1bbc5984f2589e20d7a734ce6914622a7c8f08b189cd3375c4f8c9f1256a079c5364a858c5a39a436e8ebf150a4b147834f1d95b211e455e4eef9f5e3bba58bc5c70da126160cd898515b92c0e1578b02953b2c5c7d78a9c9e2743647128e04966725dc9728b328beb416c36e4439887217d2788c5cd0b962a02787c1dd12393c262778e049e0f259c2578afc9e0b173496c4f01926613d2763cb95258a2a0a68dc19119d526c676389b08a9b224c1c9854d1a353bf61ed83890935388631892e4901f18c4958436589920d9234ac6370d29059630281648f9303b4407424981ca0922015c54700550ea62a083a88a07124486e435589d2140a15cc6312559084e317821284e313c41aa40c1857203020b2c67302c9035613880d481d703ac9a7422b84fa1f2209ec22b027935067108d409df318c47f2480f88aa203a1f3c66f07cd30b69048c2c8a7318ec29c4a7f8f4a18b4962853310122a0c53f83930c6e4ab2777c07517c52e9e5d392c515113bb62e785c7174d3ba61978a948b130aa42c44d1d8ca21f6439687a50cd614cc68e8808965f13b45974ee78d76111a400c80110124262771c4970c553b765c784f3130d3b6e4f084ed1961264e4c984ed17b5304e60984e909da276276cc99f09da305276bc4ed1c092f7611d848117b92a164ab84f115093b466808e009d9f13b42798c6c9d9b46dc4ea84f318e935ee31686d11c021d4c30386370c72153c5ca459d9a2e3d646bd861b07f21672765c129026d3b267d28b3305a62d225b9c66f0cd62dca762c4f313c13ade33f868104c9353612e8d4c98d7057475b9366936b26d42798c6a9d733ae486c494b9d8a252c4a34ec789d226ca4a5c4eb12953b1627984ed14753b0e0708b4c9d8318e496e4eb99d7225dc2788b4e9d733afc2668d3d022e244475c88ee9d7f2e8427889829d7b12e464d4ebba5ba334275cc4f1194713b465149c789d213c44e34eb782be04140ae4eb589ea0df6266849d099a0df43494eb38d923eac5b74ea99f4232f2752c625242632a24c2c7fd17c125f64be85cb130915762ae8baa9d472b042778adc9d17224c58b4e6d98160cbc5e74e479c8e13c42798b8891f323e451e84f1128d39a67348a870b922a22734c5cd0bae2e9a179c2f31ffe308a725c5cd19a1391e4be84ef130127568db89d49c8713cc88c4e3f865639b2717c117252538b67168aa70b962ac2716c5cd0bb230ea70fc5710a5538760b38314936b271c27589b498d713b46354abb957613bc56b4bc997ba13bc5e44c278b8e174c558455d984e33445728be7047708ec47842218aba088270dc66f0cd62a521d4c3a925cd017e02d805f0349073e092812d039d374e1d58dd29b9313d46e44df98aca189424d4dd98cd629921ebc3d70ac9374e29f83bd12c53726349929285f30ec47ac4221892a18aa0e9c6270c320be40e982209b873c945f34db787462ca26d9c3291ea105660aa8159094213349824c45988a313a04fc9e115ca027c63f4da780ba06926cec93f09e21a726cdc16715d9365e2778b5492c713d465b440d8766104c02984a287af258c20642f587ae0bd26c9c2f513920be2058c0b1089d225e1bf88969b23362c24e849b074e1a4a6c5c49109ea1a4c1dc84a28a8b151c2a24d7b8c4a15ec24e45458c4a1514349849c8a6b14d424e4d77836203626b9c10702fd) (q (ReplayFast.packedGroup 6 0x12f488540ff820212d400c882903ba1fdc07f801902020b2c19785130c7219343ec872d114e045c41481dd05521f8c3a187d70e6a1f6c335862d11ae171c70289a50a7a12ec2478ceb032209b229ec5dd096a128c1de88d7093a18e44d284bb136e1a0498091c91e022f52197c6390c9a1f6439688a7022e0cbc2b782d4865f18e432687db0fb219ac31685cb25ca33b470284ef13890b5616a84bd0976318216acc33097230da165c82903ba040425a80190fee03fc08080190dde12d433585b7223a066c70286390c9a1f6439688a71052012c15487d70e6a1cec335862d1a2e12145eb8d610db20cbc18990df05aa14f479780fd059516de25a86390c9a1f6441481dd0bba1f8c3a1832b23921cb4453811705521f5c39a866b1a2e128c6d683bd1e022f5c54c455d8c9216c2218ce971d3e16f474042d78b9623aa136c6390c9a1f5c39a82a905b21f8c3a187df0d4e1f6438d8d2f0b7507de14a8bb904d9040600c8649020207dc26486ef05ae176c1db84a317ee0c141bccb17089d0b5e31c828f8c9a0a3c3ec42af92de13ac4b9428f8c5a25ec9728b3a83ef040400c863901fe07dc8b892dc83ef07dc1db85db0c7219343f187430fb21cec38d81290912077422788950136066c3fe82930b8e0d4412c832f14d507de2e386390cd645fc700416d8b6246fa080c0190c7203fc32687e30e861f5c39a87d90e761cb433586490c5a0aa441488a703ba045c24481010a261324377929311ae2674251918d08620ef40fb8f9d134a08ec97284ed032220540b68bc519d63c0455b423b88f626ea0fbc5b7060a427a080c01902023b0431c864d0fb21cb445381171052077424490bc820318e407f864d0fb21cb44538117003220a40ee84890a9219240c181011d8208ec0fb8671033609562ee868d220908ee07f86390c9a1f6439688a7022e20a40ee84890a92060c0808ec10cea0be439d866b0476066c12a91c3130909565238bc6847718e432687d90e5a229c08b882903ba12242a4818302023b0432485dd17ae1a3444c41f7978613bc5e94101905218e432687d90e5a229c02582a90fae1cd439d823b065e0c4c4788f2f05ae04040e481f70dfe047a00cc6390c9a1f6c335862d04aa0a3c1bc8019055e39544bb86d109da2d22157c6390c9a1f64396866b114e045c54c89b50fea2efc25d89bf09da322a00cc0ff04aa0a3c1bc8513096a18e432687d90f6a1e943eb866b0c5a17246bf8d0300320bcc1c982a7055e126c25184910aba0b4c70285e509da29cc8108a068bcb18e432687e30e861f7c3538955100a16ee67585e50c9d15764b48ed716090de625a86390c9204a43c084a3177e0e4c25d8d7f19350a3e25a86390c9a1f6439687db0cd618b414788ef132a34f408b88a71caa45c4368428f896a18e432687d90f4a19ac09484a3072635fc4cc83ad0b8e200470042558cd60de44e8918b1c0a3b6c1bc89d123160a3c264863901fe19343ef86a70fb21cb438d866b0aba09544ce8b5c84ab04a419281a515ca026c327828d0b7609524e8c379051e192425786390a9b3b6c96e44af82521e043f24379851e132431c80ff0c9a1f6439687a50fae19ac324862d0b9214cc894929f05e626741c982a70936128c248812914520b4c7028305053e24fc83584ed051a29ca169c129064635e41bc8692851f18e407f864d0fc61d0c33584af2316381414782d30a9a29dc3728cea8a9b3ae45df86390c9a1f8c3a187d90e5a229c24089d11a362b5a169c28f0cd603fc257918b1c0a066c1698fa5177e2f742408ad6851f12bc515819b051d12be31c864d0fb619ac316854d153639545a78b41157612bc4bb4abb8c7219343ec87931d92305254dc6390c9a1f6439688a7022e15343358a9b1e261fd45df85c70c723e742408ab59946274254dc6390c9a1f64396866b1a56171c84c8f9c8a9b18e432687d90e5a19ac894854d153645c47914a9b8c724a7c0ee866b0c9a1f6439691290a9a0e4c3d2891d1eb22efc2408f26945719ac31c85c9253e3674702428f8cd617241478e04945319ac70286390c9a1f643d287d70c5a0bcc68e82af12d213b4582499d914e2ad4673496d986a25b24cac999003245c44ca49999332310c64849998976315a477c6390c9a1f64477801920b62652477c62d11de2ccc7108c730972318a4cac66b0b923812169cbc904762aea147c6390c9a1f643168533225234741c99187090a0a3c58384e9160903fe07f899d05a619241828b0f099219ac31c862d0c9a1f643ed872d132a26642e38e01145212ec5154a29853e41ac51485db076e113c92f8d869453171c5148b15051613b454d4999961e132431c864d0fb226545fb8bf109762c4c4cc8e2117fd2fde97992df1b1639d25f8c6390c9a1f6c3ec862d0b8e3b0458a92e509da300258ac99719da266a587c56f022e19ac31c864d0fb21cb42e38b151c012c0e20e8442932b1cb458789951f5638840ee87f717e1267e71a840a90cb0c8c1bc40ff933a0b4c07f42f38cd614cc2a78d250d4103fe1798639099203fc08b84a3072635fc6078bf71db212ec96e40ff8c7219343ec872d0cd618b407f88a70b9225ac58186dc85e718e432687d90e5a1324335862d133e045c43282f30dba2c56453896b160713b458a499f8c9a1f643fa84a3072635fc58c899f1c42) (ReplayFast.packedGroup 6 0x13243358eed1c0218dc34d8af880eb066403a8019091a0c540cc80750cd6006432887d90e5a19d43168353091e13ee27d84f109d225fa291d2f3091224b4091812b1951123e094819b0912077424784e915fa1b245b6448f95f60d563648b6a86a74bcc1db87d90e5a1f6c96f829106261a4c08b8541125a07741618f06862b066403a8019091a0d4c0cc80190cd619443ec87d70fb62a140cd835503060c521aac67509d22e6c98590f6862b1cec396848f15fe2a1c5b78f5d062a242c07e8355023d123e53f8afa86a7066403a801906a61236246848f09f726042768b98891f13a4278897f091b3e945be43538cea467475f43338516094a0ccc01900ea0664335807116fa0b040d18a988627123c9514291876e22520ccc0190cd606641488ba10b922e4c7004291897225742e48b94833300643358eed06bd01d600c80750332391c17c829117120c2623d8b7e852313bc139c48116f501c633580708333006433581991e223b420ccc019033209cc5c484b9170909ce33585cb1da10666123801900ea0c24335835f0ca2172c4be87d90fc21f8c5bb8b891116222457b86f10e821d0c0db8523228a0d5c22b8a1104e60a4428589e325fe1ae40cc811b037e17ec5c381670679066632887d90de2167c0528198861319ac17c8b7d00e101d600c807505b338dc8f142518dee3cd203ac01900ea19ac31686d10fb619341af8e5f096a1a6a0c6c64d0c6e3b1c72f40758b92172c5c5401985b2006431c8b630c9a0aa46f487d9022e1cb47d581dd091200640c686390c9a1f6c03a82d90c5a1bbc76785e4831b063403a82d90c921324165418d831a44748f28e0480eb094400c818d16c618e432687d90e5a1f8c3a187d70e6a1cec03a8aa123c228ca128c019031a2d8c31c864d0fb21cb47d581dd055237a408b82d9033609442448ecc84a300640c682d916c618e432682a91bd2045c3ec872d1f5607740cd830906260ccc2ec8251091248fc39c89b88667171424485bb1e3a38b2189c639003219343ec872d16c6063416c82a91bd2045c7d581dd1c0a0c4c8f0866d14a10c4e56c8489157a15bc2db4309983e1224603856f08f22fea16cc6390612063400c8b63055220a46f4811705b20c4c19989dd0992128c9398cad072613b48c58d7a86670aa431c8de9022e19343ec862d258a2594264929309462b4493c8485072613b436c854b1af50c4e18986390c9a1f6439687db14be18b496280a9157a2b4463d8cec85b300640c6830916c60c4c15486391bd2045c32687e30e860b640cd833313ba2b841a98cbc86674b1456c87f509022ac2189c6390c9a1f64396873b0fae1cd43f1874300e90b6600c818d16c60c2463d831303360b62189cc7b105218e432687e30e861f6439d872d1dde2b6455e8e1b1e110c2600c83091845084e32687d90fb61e9410943098032063455092c516c5095604a8dca831b0ccc00c8b63031a0aa431c8bf7096a37a42f38892831b006412a8333091a18e432687d70e6a1f6439d87a516c60aa46f481170fb620a40ee86490c5a1fd42e6857509924a4c251848507260ee430086d90b8235940c684fb0a9632645f184bb06110636276818d06262f622e0c629064635e4780457596c60aa431c864d0fb21cec6f486490aea3594799830909022f7a2bac63916c6465c2ba85cf0b8232f22bace0506d23ccc2ba8481197915d641481dd06364c0415486390c9a1f5c39a87d90f4a1f6c2ef82130aea0e4c0588f008b9b18e432687d90e5a277479b8950891b2d8c61186390c9a1f643968f3714650cce1998639091a19343ec872d00322d8c45381171052077415482550fae1cd439d87db0c5a132494984a3072617341de85e51d9e180470288d90ba23c0463687d11795180633691a311ee3c022f2c9b91ada272a2e6c6390c9a1f643d287db0c5a17347678e2509f713ec6bd45cd9372277441c89ca86670ccc246801904aa18e42e889b918ea17063008738866700645b1882903ba18e432687d90e5a229c08b83330bba16ec2e08c75090230ea2e0c01916c620a40ee86390c9a1f6439688a7022e0ccc2ee85bb04aa279c2798e050b6e331a2ddc4cd076229142b345b788f20da227dc21324e50cce12a8019091a389416cc6390c9a1f843a082d9137231d463281b7097234c463642d985b213cc4ea42d98c7219343ed862d19da2d8c4e586390c9a1f6439692db1c0a1f6c3168ced114e20a402587d70e6a0aa416c87e30e861f843a087a5191a490c65688f509724514291821303c20ccc27d839510d1123612a80191342301c27985d10c72305c7004255803218e432687d90e5a09546958b6284ab095437785b704ab123400c85bb0bba18e432687e30e861f6c1958b63105207748e48c850ba219243168ced194e09522ddc019190a006431c864d0fb618b41088ced1971123600c848d183e1bbc00c848d183e16de32484ae891b006423e848d180d14f624483b725be123e0fd801a891b00647d2848117f50de614a8e78865f3c3c6eb428f8b9a0d7a136c4f309d6266a07fc41d01fd040624680ff9a06170467e827b0d2d006631c86490032040425a80ff051e09b4165c5db17ee1bbc1db830506f2128a136c66b04da34647d2917115310a3e07f8101003218e416586ef051d0b2e335826d1a320be482d87a084db))) (q (ReplayFast.packedGroup 6 0xb641b8401d86521a2c1b18ddb003a0b6c17282e10b62158c0ed85650c4a073c25041db8cf60ef42ad81da91a71a14456c5dd064e099239ac47b19011a162c6911d031a217485e87348ac7158c30f86848e6b468c8ab914e83a7074c2b1441b8b6e2672184c4bb19290b6617e818c847708ec4d6418d8612106c0c686ef235e01d431682d90dba38043ec81a300ce22b234cc5dd065219c439a441b831a0c2403a841b03362dcc16c835f096a1a643d881171a4e2df234ccafd05f21a62456cb7d0ca11cd6882930113760eac1de826506b630b20c6c18d083618e4316864d0fb2257439a4879965200e424c8e3e8e6b234c6ec86dc8c17171c4ab4479936613bc2748ab6831b18e41848479031a106c45688790bba182c884864d0fae1cd44c68077260226ec1d889a10c7247944e24879896a18e488e89b910f2349a4dcc6390c5a19343ec87db0e5a47844d984b9097a2aa2456c41b0c724794456847d137227168b28e00915b0c2423c818d083622b42ee91090c72192c3eb87350c16263403b93011cae26ee0698125254522b631c864b0fb622b4316911d0336386c4d989bb156e13a470049bb89de38024dcc5c7190926ce5678ced1571263630f816301a640041968bb7246a090c91e928f0949255e2e88bca929b0ec44b044798c72106c59d8d971299106e377830880eb171c03a430986120ec400c841b135e0c241d8847912c246bc723911d0346380223cc63908f20c241d88957096a26bc32687d90e5a26344dc86390c9a1f6439691e1223a152c93c8e00931b18e482d894d96c6396454c447992ae12d418483b112c226bc50c864d0fb211e44c689b30e5a0ec44a689b981a61894959495786120ec400c895708370c9c2ee80d30c4a106a038c07116c526ce50889411c42286a20dc41b1029263623e8a0292af26bc4ab86390c961f644a6872d223a26e44dd854b24f20d7a4b0c5a5166d255e88e862d0ca21f64396898d12c226cc4dd8a8912ae388454049b394d2259c5fa8b62931b27b450a894117ea286a4bac4cd16b12586396862d12ea26ec56c89611c422ae24bac97516624b945b1494d8c72447447c8dd91c0111e6504894d138e28f2184c9af04e62df413989af0c5a18e432687d90612268423c84bd06d226a436e44798c7219343ec862d100a26ca184c9af0ba216dc31c847b06d23802139c9af061211e41398b8888f30c244d7898d08f2272c24089c4939712042e38c3a88f318e418489af18ea42f496e4309935e272c23c8308939717444c689af08f627161b489a923a9263690d89c488f3174423c898c938b26bc4e28b30938f388452b48ad8c7222b48f049c588f6486c59349bb83c64784723858e937329e482d8e5906bd26be2c68018934f0a2c50749a3965611ec59d49a18b8e174461d84bd18e9267e72f8e00933b173425d89a49337269c25d89bc932f1f6c3ec862d19da4b9462484bb1919201692988050db910e621c8e42932b18b492986dc911317442e98889154d263e4c784bd1645263e59f84bb164d26361b489a906bd110e27984429317078c41445658b621592381c98f0e0526162e985d1152125f64be89a284c7171c79c41db83b618aa063c095018e098a0edc1db09e9260621f84371de925f6149897c92ff016c6a6495d92ba4a224bec28b15451f1e31687c692ef174c2e789f492e7045c2ba4965a3d63fbc31e495f9c6a10224aec4e909de28ea4adc28d13dd235e27a929291a34a4c46b862511a1242e145833a91ef271c55a47a18ba6496234bc7a10d2d23d62e38e6691e749fc36847998c5e1e62478c6370c6a325a477c6071001222e4cf8446911312f455c4869a25a082442fc317035244b2412cd7d10910e2e1c5912124d9207e0d280b9019645a23f0c7e11985205697082648e83435c3a048138d0e198a402c4ed09e231a2400c62f1ed91ff695f8cb08fcb178c66647e1996a13e464e47d1999232ec27c8ca08d3719ec0b18de50d3510c6218881e8f430fc41f590788f031e041f783f31d4d1e0685f83f11d5d1d0661e847d18a112ce2598e788e7314fc6af867b0ac11bfe24d92f309e91bc684a843f1e1912ce1f59032886312cc11684308967414425990708db331ac1b5469b889e11da001c03f007a000a34bce8707c63a2227fc0e50381136626c83e309fd17ee2fd885e8c03434c2ff90808bf720946e745e7813211222f2d2f3076e3a922e6cc5f09da26ba2bac5750911172e6cc85c18ae2149a16ac2d50b6f13bc86542d58cea0b544d88f2509da31a22bad2f3076e176c8c6844f00b6006c96f80b5019a136c89c42af855e13cc597454b8a9613cc275895e8a97256c2768ab6895f12bc27984eb131912be5e284ed1315123e31b916109da13ac4d7426d84da30042768996891b25ec2768b4c86a704a43f24315902613b447942cb89da13ac4d9425193a613b46524199929a13b452740758ba22e3200cc01900ea2eba0c6c18d0dde01d400c818d0c9212bc5d38b62831b01d400c818d171a2e8c7d284811701063600c807508fa2e8a03ac18d003201d4377864909920b2c76e8d01153906360c680191755063600c8199031a1f643d282511bad06666808019033201d42648649095e19d4316864d1afe1f643eb83930f4a128c24d82f30c521244169899305562c020ccc01900ea) (q (ReplayFast.packedGroup 6 0x173c14d8b3a819f033c27584f3139d033e06781650baa0c1c31692c513e614a410981f3072a479470087e90c6e1c5c4e188e9193e323c08c80fe82cb17540b242b38c9a35fc29982b2819f033c16a84f3095e0e5c4f386f31afd033e2ea8b0d055e033a247c21307263c841af439787260e5c85e82ab134a123c4378cfe85ab175496091a305a9033e33780ce8ab7084c2948d4906bd084e31682130c0e18146e845478f9a1f622a0cd0123ca3802294c7b10c0a18346f4441b876e1bfa0e9c54703a50b2e27482ca86d7239c4904363899a16720cbc4ed032d016602c88c085df18c439542e589ee22c211ec80919c63352108c1a5020e452a0fbca95047a2b9a0f6c4b914e1063614582ee813f07b400e809f031a07dc521876f190907de10881f708fa296a0fbc1eb03ee14cc87c863708fa32520fbc47d198d063663f9273198242641088ac4813f027c00e81f703190ace3ec87d707260ae20c6c2b303da00740c642d5917a38020c6c5cf2582290c6ec895314ca13cc3e087b106be0e4c08b8cff03190ace04f801d03ee007463f821124e626d47758e0085374b0452141f7905e0d4a0f6cb3b03da11f45aa41ed803a2d7459d868b16c639ec6bf864d072e1f645958793168a36d427b8ec2833b23ec5a241659cb2033e73d8e00813f007404f80cf18f64b140b2418d896a127424884a3077e015c2944165a58227ea067c01d013e31ec5078b3b03da16345aa84ef017705944778e00813f033c00e8c7b16ba298c57281e3013e163484c858f096a0a6a04fc01d15ca2d7453181e318f626d404f8cc11d7a163a04fc01d019e027c5728b5d14c6078c05d82fd1de502ee15980ba819f0074067801d0b1a063463d81ed033a07dc962824388fa2cea0fbd2c516a906760b28ea3049a29f20c6c0cf16ba2eac4c58ae4819f27ec53192c5141d03160a684a2803b19240c6801d02da033c29f80d30bba1e2c06382d5221240042b582e5065607dc184868d00ee058c1218515232a03140ce43098252358a172c01d031a05b406780c70a7e39bc06985dd102a19f417242d58a7e034c33882e4819f05b44a6911d019e0d8c16a836b03b612d41848129136e1a046ad436b896a106c184812906d6128a20dc19b08350dae25a8309064a11e2184c99d091e0c2432642d58c5a1b44700913b0c1218dc5268acd1ace2d12067c16d223a14fc32887d90fb61cb416a91a3019e159c33f89b706d5033e0c6816d0a7e447416a91a30ca21f6439687db077a0eac1b584c9019e19e429640cf8992074c4b180cf01a2144429342d5831a00740b6853f223a19443f187430c8a19c41588d5f23ca0d7c2a085670cfe26dc0cd82d48a8319c477184950a820c9423c819a8a830a7c4d2826d0a960abc1468ceb08f63cec807819103c6251a23cc5cb034910e60668cb30ff10f66149895a84771744560416d82da0be411d436b8c5a0d7c5eb917f08f2378c4ae416d8c92007411d836b0d1a05b42ee832b0b62158a0b6c64906d6007411d91570c9a1f640b691a30c5a44741c5d1650db905b60b6819a86d708ec324836a82db21644dd83bd075605b443c436b82521324251836b0b961774468436ba2f614b2093c1271b4d0d8e3358c0886bb19b43358f5b24850c2631687db132e33b44cd423b8c5a08ec1ae91570c9a1f641b191e51c0216dc1844363803a171488e836b07620e2a1aec23b096a0d8c1d8835c86c708ec1ec915708720d8c335899d1c0110e68ab864d0fbe1c943ec862d181219ac9728e01134a270c29c89e487b317141b583b119e2218a1b5c5d10b8e0d8e63284bb187508ee32887d906c608ec1b583d9217a26521ecc3b1003a171488e838b8ace031c31285430a8225d21b5c3630ca21f643da91570ba20dac335843906bd0dae76691e5229d0d8e11d83b1098a0d7643186250b36159a11dc6510fbe1c9411d8c8518ce320429c8c3e847719443ec862d25424b9411d433f9e663112184c80513610bee3358c9e85b7171c2e88c64859b121c407429d86524702017c21d05f5007600e82f9005d073e67084a0824b189409284a0805f00744a6801d031a00bc19f858d05fa073c2ee9157053a20420e7c4cd22de0ec42dd85670256048c31386190a86073c1c581410815073e312861f059900be00e818d039e12d41d88df912c20bf4017867f0d060daa017c02f0acd0a768d1862d217a0a720e7c01d076225842c6818d05fa13346fc885d05b642f40e742db8bba00bc069429da23a1b7200ec01d03b61a2c00e84b50a590a6e17e81291b663e1c0af41dba35a0c24629401d83b600740c68649053a177414d869919de4c1417e81291d9617b40aa429d83b616340c6819b06520bf4094819f034a17b414e42d982c60d7412141db803a0b6429f81db0536034c67985dd0b710b6600e86490d0a1774193829b19de33cc13541cfa34644748a78635222611f4661402f9bea00ba00ec2db0652073c00e419d894a10bc28a841f0866024c2298b66803b0b6c194864905b20074677867f06e100760c6801d05b60ca4094819d034a3e1c29f91b30d560b960e98dd285b722b40ed42b38d16387a0edc18d10ba468c2c6911d217a0d7a0e9c2b307b100764698329003a073e2ee8264803b0b644698649031a00740cd85b1039e19fc0e983290bda450a0e7c8d30652) (ReplayFast.packedGroup 6 0x19d43e187cb01571c6c396874304b2359c1619251055a22e2016c74b25550096320865e8017187c2ee800b0ac20ebc01282950415009633e820b260e09a2005c61f1ce219f433882910bba091c005826b1aba0c2c0168bb902c6242423a8515085e108419684e1043207242298e2707be16f413d806b05d5002e2ee855f089e19f414887bb0bba04ec055824700160db42af8447226210540d9821f23f609bc01284a484df188c30b8671052a0bd416085a9003217cc73e8e26804b0e8423a839108420094219830d08aa4a4210fcd5100ca1a8a0d9c7bb124e157c22391311c9e07a42ff85e1094a37cc6c78def0ada0194037837507c645446dd876b0719002e2af844722621eec72781e916a21a940058e0923a637cc6c78def1b7615cc076857e827717742af80d7027600d426d8446827717742af844d03f2187c73882910cfa08a449087bb02760db41a08eb5043d04ee2af87bb06e6035c065844d1c9e07a43388447082a0e1c26c85070366272409d83a108ea12941c885b5083e0d3c5da413b8abe10d42a48295028201941f082c10b5204ec00c868e8367393c3dd85070ce218840d98345058a09bc8e6829484df393c0f48025074211d425285b507be115c210826f24c913660658671086a144c296852b0b2206bc9068025094a0e4472e84d9083e108422a80eb0f3524862af85dd089d23ee1968c2c91e702cc41348f181ca1ea240fce7d039e4c723d1c5c70ba230ea34dc7a3176505fe40f817e8b7f061c786423b8c9a1f6c3168e01061e08ea22fc45f2199168602f81fc825b04b427a43c193ae0f0222fc3c1218e275c53d43c194c2431c57142679c962b9210fc26700461a6c3388035006e087c22f85f30b7e498c2c183c102c5117e10f826700461a6c01a803708be1684484445f80461a6c10f84330d4609fc0368267094a23c428a845f08ea4aec91181cb0b7a45cc12382ea91e3008c01a80370b41087e01b821e8b4344c41e0cb2d09b1099e011869b006e087c338826724c649546598b5102c5099e219861f0c2e1a8c711856b0b420f041c380251212129413384748d3719c414a808b019a457434d48ef8c82453217fc67720363802089c68905fe044a330c6410cc123a629f85a30c822ba46a142538512094a471c25f11c5239e1458252867307ac164871d22761d4c6b386111c79094e0f182530672378a468c4a709623e6a001c3eb0005159e2b388d091a7173c98e402f8c52186c01748d194620a2c54f48c196561b245e0422983f607e401c4003800601fa10ac0e5010902860e380a1045208522a3c547256a2c640f18a9e917b1a0433f91f88af715ec25044279122109a3fec7fd193522c625c8f64915b173c479484d9c5e446a418c5db1ce5079e0f38a1c8ff718c43fd4827825220dc0d2481382523b92408c4c51a79203e2c18d84900b0774400c92d00391fe60ee831f00391f3621e839e8f63114c21b877488c304848dd84b108c24c446ef47a3909a310224fc4f5093d1e2632188128edf1ee484b416d82da15a61db85688e57368416146ff9c5624aa330c5a30cc1159e149828d13e905662a186f310c504e62a181290625029e2d891bf0ace177490b86f30072048c09c80a702b10eae24d83ab0d251a3e28385f303ea1f4468990c31eae3f04831904f009a03f403681cb0d1d159e19385dd03f633bc02e826a877b17740fd83bd19dd150e2ee854303f2159a379c6251cde13d2360c4c91b9213d41d5849a8d5704a41db8ee48d2f3b9c34b459b8c86166a34cc4ed195d0ea61d4854325790ea61d48693104d1a16291801c8c4f18dc5a046198ba636a492e45bb8b5a404a2dcc29f0b7108f67d28837047916e62d990128b6f497c445459d9f4a31ba2cdc68721cd165e33f868306e115e641b8dac8ac718bc3d1455b83e202be31780ae8a8f15244f84511852a113a23cc1ab0a210e5e4af82c6814f04a405342b39b6e31f211ec4c51eb204a423c41f79f4a0d4a0e7c01b003102be36888311001006e0678397233a163406783970152033c1cb83290c92152415987d90f4a006c2a3856510120e4c7d29187039e186c31086250c52035c92a822f0b2d006e1cb82b30fb21e940678ddb065207dc0ee8547015e08f41c9801b09420894499423d8a92462c11e45478252033a159c6510c9a18e415941f79bae2d8c96281f6872f027c0ee83970a8e156c2e786c121f1156e2ea8d0121f1151e303861124410e5e1cb84b5013e077406785cf1cbe19343ec87a50f12155a1cbc09f03ba4b3c1cb4541806e3a821cbc09f03ba0e5c328448d83fe027a159cba509722e5a111d0b10ae6410a0b9c4cd1b160df2067c019019e05cc24685c90cd6304c2ad40cf819e05cc2e4866b0d16150418d82230b9219ac2ad8993056618e48b084ed130d088e72f82228a83158c246c1731cbe17243358223891a38020b9c0cf0aca177c4f381730446331c2e784f10a8105ce8d88bed02e6331c32684f10a8d05ce41e817302ce32e22b2c54916c6462c96292c113ed158e2b18ff51051158e9628a8c833306642789158819f033c07f81dd259d033e0678af70c7203fc0ee864d072f1f643d282d59bae2d8a07fc01d05aa03fc63f439591e2380216ac0ff003a3b1400e80ff0ba2326c31b92731c010a6e1d984a282cb17a42bc40ff819e))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe402b8247049e0a848124057800e3cc4022813301c6015c023808b08063f2c81b852117d1038e083816b014739e40038f31000603ec7b580fd1f5a04cc04d876d07c212cc1bf83db224a355c32281d123e22dc419581a48007001c7988045000640dc051803101c639e41b785f082d7091c02382a1020d038e0998047265604cc0019037014600c40038f31008a40cc0718435023e1b5c3848c932072129c28b84be81c7038c0038f31008a21ca018c3e9006240ca051c0e3000e3cc40229035087621ca001c0e3000e3cc402280a31cf2000c81a87911add000e0518e790266038c0038f31008a026c085903306de000a051c0e3000e3cc47e581491ed6061c81a80a3008a1e3a051c09901c6144c28d903908d214347d6847d000e3cc40228047014605ac6bb902e830f10ec45c4133800e3cc4022903113221f7473c86bd0da6061c1f790370266047a0c3d031000e039c7984133800e3cc407d81be81cf1f7435e86d301c635ac00a80e682170fd435d41079cf23fe48128b61054504160038f31031e146c1ef40f18bde496c6b540dd9ed6029607d8dde80c3129c25881bf206d00d6965922f0f61001e13b8187006a40cc0038f6b0a4e06bc8b34007825e00d48198007030e09dc6e080611cf2126c30d86290a4e11b411783ff207501860c3807902b900d60039031030e40dc09482770a260f9424d810b006a3dac2558fbf0f0e0484230902304de40e201ac277000e061c818903707ca04a428980471dc23f2c7d681411cf2010c072807f0d5e1acc37386e9120e15f421a8390800f001c0c38129008e037401a8381198a40d46798ef7087601840528e7881bb40cc0c3903707d204a413b8513008e029473c80e901ba1df491d875105ea17c482584c31dee3fe432481d70abe0eb42d940dd81d2061c81b83e908aa09dc289842f09063bdc21a80f0814b40cc0c3903707d209d4042cc47080a40ea003c187206e0dfc0038e7907f205047b5838d0682311a003c0071dee04140528061830e40dc1f985f10d6e1c1435986e901ba04a413b85130906115c81c8e5307da3eb2003c187206e04a402381d7088a10d481a845300c239e407483f3085e1df43bd923b0e4e412c03f80851ff2001c3dd8425189a009c218406180c2011c1fc808a820b0dfc0c39037008e03e40828f6b020e3bdc211838d02661b8c382842f260a39e2217c129008e075c0c3903704ee144c07483f30511041e1bf810708470fdc81d442188da0362083c1051ed6041c7d680f9030e40dc13b8513071a04cc8f486f907db15f47e54289886a1114144848287bf03742f886b30dd206ea1e4c3f90fd50ebe2f880dd11c10a1637a828503810e868dd812107920054099400181da1df43bf800124761ba42f88085209613fc77b82851ff21eec81242f59cf248ec2f880851dee0bd4626439183ae3bda17ad2a9261d09de0c382f504ee05721c6c4a90fce40e213bc277008e1fca1a0c04707de0fcc8188e7900c2022a17ac187206e0bd41f981411cf10bd60c3903704ee3f2c2908c5284ef061c81b903b05ea40c413b9033081609d41a0427787fe39e496586b70e0a09dc3d890351c6a10ac2c18435207a11643ba4341830e0bd4818903b07c240dc1c6903307fe39e496583410d650e3617a903107c2061c81b85f90ece0d063758277097d0bd681d83e1030e40dc02383ad092e0e8c20283f71cf240cc0788ef721da075a078c5f10d6e1c1407884a720723f2c3e4843b1f4e40d2078c5f10d661bac07884bf206a145c7d3903884ef14847e54187899a09dc21a818684ef12648188277029e39e402192cb0d5e1b9c483839920660ddc35d903484ef0fc40a78e78830f126481881872066053c35d8e79206a08561f88043259610dc1bb88e4830f1264818804707c60dd4094814f03ae39e477b8043259610fc47240f38fa2073c3fe40f187da38a42f840eb8bd640f2073c43f04ed011e0758ef701e239e407990250ae240e47e5804701b6407c034851b08ae039c43086e924760704149821481d715c481c8fcb0a36115c02380db01d6120c3bf86e903760bd47988fcb0196061a075c43f01d640c217ac57120723f2c28d8457008e036c022818f05ea40c4075927701450bd621f92770fb9092625582488513114c81a4275895605047b5421f890610d444f400180d21df43bc923b001e000403f40a5886a10ec2159034808f03341f08047206e0fbc1f490310f7240ca023d03b008e0f844078047019a40f40528cf7206108660c788bf21f902961f88e7901ea17fc812404787c2036c259903301ea03c4037845507c6409477b8fcb206240ec04680a52432011c81e827525a106fe0a48f6a81d7033421a843b113e40d2052c05701d610ec81a8381014a087a075c8c9029e3cc2023c05701e23bdc0468fcb01ea409422a806f01b6011c81a8381029e05247988f6b031e03ec05286bd0d721afc8f480eb0dd205f46ef902f03720b142119038814b08646cf855f1ff1011e22a806f01e23bdc21d8fcb01ea409406d82891ff2011c052824f0d7e06fc37492672072146c14381c08513157c26785b2830f060c0c382091f5909be7298fac8497092c80f421f89323cc210cc3bf093210d44648f30836718bc69d40ab8512078c33a87d901561f8a0b1c1ff053e404a09dc1e30512) (ReplayFast.packedGroup 6 0x3cc407d804d2062000c28d80ed050e40ec0e080270df240cc8f48dde809b00c40828ef70006146c0009035006a0de2018c0030a3603b4000903508ba001c79883e1006240c40268377086e348a018c031084640ca018c3e1020a3bdc001851b01da000481a804706f601448188031206e129c064876723fa1ba43be80770fa50146000903506f6000c28d80ed08ba10dc01a84831cf21df400f91fd019100c61f081051dee000c28d80ed008e100c20082f50df21df403b81ba803f01840014009829240da001c001206a114c0019039003e00c48178001206a024c0038f31001239e401f80e50d3e0212004c031205e03b4004869f00a1002681c8001206a01ac004806f1ed640cc1e49031086e018a028d03900a240f42388003206e001c7988047020a3bdc04a80a3030a3eb40d580d88147000481a80930e8e1bd43e9405180a2041477b408580d20212028c0032072007c018902f0502000481a8093000e3cc40288e7900d200fc0728085a3ae1ad2028c051206200c48178281000640dc81c83c9206601bc00090350126011c076852122a21ea4382807783060a246794063800240d41bb80071e6201341cc875b0206047c02bc183030a3b847d640518006001c8804031800640dc81c8001206a001c7988047020a03b42908ef7012a1aa481e80311cf200fc01a83f30d6a40c435686b70bfe01743888705204a0a2405c897f048e407c7fc81c90f9d00c60828ef7000640dc81c8001206a001c79880312066014481884370266015a028d03b080a014202bc4370981014608280508063011c04a81b10841007e81b83e107de0fa481887eb2065000e81c8003003e00c408284b300a30a5477b4031800e3cc481c80311cf200fc072807f0d5a06040908001206a000c819845b00de024c0828ef700ae3dac07d81310e8e01440d581b11f5a40bc19a836680af40e40828ef7000640cc0038f31006239e401f80e500fe1ab40d78051812a000481a845b06f646ec1e5806f0126011c3a380d908e203aa018c031003e011c98240318a0e40c40009035000640cc22d80071e62144c0768437006a120c73c877b0efe486437488c91dee4be430a401f8a0e007c8188001206a144c01a8e79080e40ea00fc4012075000e00183fb2075000e23691250712001c72284a08003001c7988fcb0002038c77b400180c6015c0c1801f1f96018c81c851b08ae000c81980ed086a00c402886bb09060ff40008e7880c7000c051903280af3f2c076903900c6146c0dd4003800e3cc47e580851f5a061407e808f00ae01dc00f8435000640c404c80471b7a36fc05380d903621a7c81740a787c611541ba806f01da01343a392010ee61ea4367875523fa147c08e839b01de0784456408580ee11e402bc01f000640c41f184551f9603b421a903900c6146c0dd848303061df400091fd00ae39e203bc01f000640c41f184551f9603b421a80071e6211a481c80630a3606ec2418183030a1de47d684611dc23daa00fcfcb000e3cc402380ed00ee035c234903900c6146c0dd8183030a02dc7d6801f02f501de9308fcb01da011c81c851b00c606ec0c180b7004610b2031c003206200c437c923b259639e403181ad2065018e00190310df248ec9658e7923fa40e402bc0610bf10146001903107c20f8c35d90328007001c79880511dee000c0c78fca80a300c42668047088a366402e80b71b820e041b08077000e3cc40288e79007e060c018810b206602641f580e900fe1ab435791bb2306047c07c801501f603f401c87651ed63eb48df856b034e04fc32b8365014e1a32028c05d008e00c4201808a8063041c77b803100a240c4222842a80a301440c180631f5a001c79880fd206e085c7e54051820e3bdc0b580568063041c77b805700a202fc81c9037000e3cc40239033094e00c405b8435088a40c42fc92cd098100c605f9039206e40cc2538057000e3cc40318fad01fa060c07890310062021202bc0bf2072105402b40bf800e041c77b91851a52001c24e4063820e3bdc03190391f9611a44519031206e02fc21a911707de001c798804d06e60e1c1cc903302671d643be87c8817f018c930903880c7041c77b9037082a001c798851702663f2c05f80ed03761be48f4875110ae3dac0d381872062111401880630859061e076851703761be43a88099082a011c1f7806301b105ae003918519bd04ce0838ef7082a015c02890370a2e115c04c80071e62011c0c18cdf086a1114818804d07de04cc241877d23fa1d643a885ef07320e7c261903306e6033c2338887056a364a099c0ed1f95015e73c80e900ad02fe28c837307020e1c818903307ca129c05f41079f9604160038f3101c7063c00140a388da0e1c26d4057a06e40d40038f311cf200fc1f9851708ae01fc35686b30d6e46ec3758705090610d40318057206217bc215903280c7145c81a84672066129c25f4057a06e145c73c83f308ae001c798803f00fe1adc382821e808b1ecc46b4003808a40940718e790266015c0038f31000603f47d680fb1ed6018c125876c80c739e403180971b820f8425983f306fe40dc1ed8d57092a1a42022c0e30266028c123804507c212cc1bf81d1224901160718e790266001c7988045075e10d421d903507023e9c81c81051f95038e0998057008e1b1481d4057808e)) (q (ReplayFast.packedGroup 6 0x4f4816400d87c201040a184a50ad6003472d89591d12162c1ea8e770a42116413f869d1a7e303423c8e62801b050c1f0856b0d6a04f435686af24760484373800d009a011c2c58db91ed2409c09a87cd0bfa336a026c463263222ec7bc40478d6a1abc37386ad024241e47bd890502610036090856b07c204f40348143096a0fdc02390291ef60b8409a8131191200343ff4047824246ec2f0856b1f324c647be80990702205c3494041894a15ac25a81ff200a05740af8e830082039435a813d0d5a00048dd85850b1641c48338d1108c60f2c7cc84a711760dcc834906d20ca02640958825092e1a42018c4b503fe0b1431c83050c9a40140af8e830fc6151c08b80690082039435a87430f7a48ec1a88a0b14ee21c42e987ff121500be01385b307c216b42b5856703fe0a7c20283ff005e40148329067009e2e4407783751dfe1d8c3d68f86805f009c2d98405003e12d40624027803e159c00781ff053e404c8378dff0a8e0c14162802f008e009c0268f8100a205340188f3c80a307fc837804d1f02404c0f284b51d1a35c40ab821d00a204a407f83151b21014607282c51bfe12d41f9807f0d5a048409a86cd0c6e3ee470080971b2231ea026c2e7028e35c2018c1e50ad612d47a1812f01f605f40ab86db0dc201e48c19191009a014432680310fbe29dc38681df209208cc13e821a80a315ac31b80510ba62b1a028c677220e1f1c387845901da08ac1194027858a37fc83781ff202612d44fa8a0b12ee07bc0138e8d029a051c79e8f8101f605f436d9183149218dc700804d8322047a013c2c520de01e4072802700fa055c7c086ad022e048409a81310c6e0ab46f44047853e159c7ea402f83fe404c01783570e9a1f6c326863515be49ec5ab402f858a37fc837802f1d1a05340a38f3d1f0205f48f486f9008e29744bb86351c0206443e9404783fe404c0238adf03c62d5a023d06f1d1a053479e81471f0205f436d918301f607fc8098dff0c6a00c46748f03052a1fd47c340318ba62a3c0c88e00805f41bc0ff9013096a01e4034804101ca009c0ab8f81022e00bc10382e120ee416404882790062011c53b8b570ba618d419d85e907e60212023c1c903c62b7c31a8797005237a43ef82eb0c221c940b2403194ba25dc8ee86350bd20cea017c0791ae240ac52e88cb0c6a4122013c2c505ce0b8c81591ed20ed007e2b3800f053e19443f18743003e151c7038357004e16b48378dff21020c140a8814b02a60b1479e8f811d1a05f407286db23d2161c90786f90d6600bc43e85c70ba629dc0ef88cf20b1009e2b3829f004e41bc83584cd0b65009e2b3800f0ca21f8c3a1801f0a8e0d5c14f8305058a009c2d98dff210205440a581531e7a3e04746817d01ca47a437c918b005f0d7c0c8851f0375009e2b586510fc61d0c1ab87df0d4e009c3398dff1bee180c20083fb02a611640768ded1be222ec67d402787c219443f1874306ae381c19687df0d4e1c343ec871b099a009c1af86030a3e116414080311a5e00bc036886d1c3220b2017c0ed005d00c6076885110a600be6d787a90e0a23ac2414027922a31ec3fa8d91075a126c0a1802e803f159c0ff829f0b721334807400f853e07fc4be845f0b7216ec40d8f43001e009c4be829f1b4a00c4023801f049a283200fc51307c236941268b1d10ee21ec00f404794f60a644fc403195de25f414f9005060a0b141f0856b006228d458e825f008e1c2c8e282350d5a03a49658a37105500c653384d3201e144c16283e10ad600c427684c30f1a46445a5804784be0ce43858875046100c6289804704be0ce43858235012201a40184047847a25e2018c25f11c60ce4385874b04f608d467580e908b21ea2013c97d03fe117c14f85b9001e144c1f0881b1e862b8c530891b122e309400f8699047a277a00fcda50cee43cc82686190e861c3c390827908b233ac11a825901d223c404e8084801f0a7c0ff897d08be16e41f08da510363d0c0188677003e009c3a1870f0e421ccc5718b5b14c232fc675823504b20b0c23e81b7001d00c62ce89cc804f0a7c0ff897d08be369440d8f430cee447c126801f0e861c3c3908a0d14f62d4c675823504b206dc4c8401f946a2c7439b8c24801f00fc1d74009996e2272003c2e5018648b2001d2fd057500067e580071e62011c001810501da146c77b804d2062000421a8cf3030606ec37c91e9001e40cc00480dc801f000c28d80ed020a3bdc0269031008e000421a8cf30306017405c8031012a001c798837f077e04dc0078f6b0f1e00fc1bc400f8bda04345558879045247ca000c1051dee00c4000806906f10006001851b01da000481a845d0126001c7988027118a003c90087a90dea47a40c18185032207047d68051206600242598f6b003e36aa028c1051dee0134818804700ba02d400180071e6236f46df837f1dc23dac42b8051206e40f467b85ff0bfa035c81291072342098447d4027809a40c401880271ed6015c004889700c240f2004d03300c612cc1f4800880c7000481a837b247647f407680071e62032400f8a371cf1015e001851b01da001c79886f900ae06ea013c0030a3603b40238027204a018481e805123d21be44424051800e3cc407d804d206200c4028800280c309ec80f40278bfe009c81e40519bbe225c8194027800e) (q (ReplayFast.packedGroup 6 0xe4c1ae804102b2026c0238c7b1a7a0cfc55787c1097a049a023ccdb091e011c5a08a4903c62b1a04dc159096a128c1c9835d008218b46a3832b034a026c0b286d519b6123c3918c9919162c0c63141658082059425c80be82cb05940b5cc990baa31920b2c7c121a9056625a8d1709460d74020813105f20edc0ee898f01d62224195886b02b1049e02082d1024e32420acc493092208a409841279d52336a086c5dd0762095424f40cf821a04c2023c0eb0c4e3802022c4a3022e14a45a2404182b2010406784eb008a049c409839318ce18dc6bf804725c628fa093c045096a056402080a98a9220dc1a1812903ee067c0548e4d0a4d01160ac8041008a16ac3558164808b01040ac84b502d6204c41388370af20d0c094812709ea011409881f90b9505ae02082f9019e13ac63f40cf819e0564020916110260e4c6bf804725c62942067c4b502b201040678813104e15e41a18491092632c409882290b95033e02081590b561aac62b84bb1915010602080cf0a92056425a86490c5a05ac31b84bb0c9a1f643eb87a502fa279c6bf81031bae0e4c15381dd01fe26b424d84930c42186c25180b9058e2074898889100b2102440b85ac82fb13b465c84ed0c6e19343ec87a51bae077407f84b51afe0e4c25184bb02fa02e44928b2482fb12d431b8d7f0726128c32687d90f4a126c248862d0fae040c153853305a62d3497182b9144505ae02084b502d614cc0be84f309da317c8b08cc51afe19341c987d90fae126c2518629167a4b1415c8ac305a62f420bec04112e24b8c4a4404182b205f40c089bd137e13ac02085cc830313cc2768c5f0082322a0bec159096a12ec31b817d01fe26944da81dd1a4e045c39582ae82fb010476d416b938213b4646416598ae12ec64d415f8cea27ca0acc159182505768878c5682b3076c7d291648297304c8f28d09051e49c20a1c6770f321ccc969413f8d922f8209ed047030a49f209ac62f0f3904ce2988f3703d6211a006c5c7001903960728e6082631fdc00e412f8f4a07ac44741218c8644da08ec1dd022e122400e410d83ba03aa017c63b005d042e1d88158820f4bcc29e4105a5e60ea203ece4f0cf619f433c8fb30b4209748aa81a9243e080c03e91aa8207172417940fd906e0c2207dc5d31a2903e62a1831281e30014409882709921aac2e540ed85fa4292075c62d05fd03962d188e922e6177490b400b8cf2002a071c2910039037600582ce81b318c418781e31da903268b88070818718ec73f40bf8b9e3aa205dc0bb0bae07c414682590c6202fc161818f032a49ba05fc7330e5a19dc3a5819319d502ee0f885d70c621c74390833722761d3c16182bd19d618340c8867681730eb426284dd0caa17048cf40a78516078c4278d6681470774342409d83d60a4c11a80730e15017602e8a8a813314cc3cc40978ce20c9478d819a804b168c01240958b9e18bc368408989620862042cfbd0b7e3f7203ec25b001622a203bc4f30bb21b42037c6f713fa27b40f88a1680d722845318ae503c62d72031c69d036e151a030c45f203101760f38ba880af0bc4705405188fa2e3a026d2bd076e4bcc09240479afe2d8a020c575076e176c264812b198a2fdc01fc44f016a3d8c22340318c6e22c420a9138805f0f1c29d8576804f3a7c1169070803f3a5474f40158c620222007c5cf03d60a643068dd4801b178c1498712800b0a7c0ff8027005e003c00692c50062401418282c50b720f8480985bb0b9e3fb400a8557201236043e287ab07ee101431b84590e1e402c7358a05079a03a411887690ed609fc8c886b70009005696280310b9e005429b90f90aa218dc3d5870f0e42281411881cb059100568028305058a404c2e7801f0c0e18dc2a887ab0f4a1c3c3e192d7002a00fa00fd005060a0b1480985cf0c9a0cec3ef801f002a1c3401fc235140900c6146828b140100be013800d0b9e003c0ff829f005e00fc01890050b76404c18282c50082183c80786070a6e054c6c0833b002a39aa020c5cf258207b453a40318b9e00c201fc1ff001e00342e78027005e4b3c53682930b7208f44aa8a7309da02ea018c29313e629b2017c9f313d5009e450800c803f19343ec87a5200a404c2ab90f9060a14dc16280151cd6054c1ff8147201e005e80584ab1ecd00562b5845901d222ec965900b0d5a162c8e284ad1fed00360ff829f0ace00347e18f43001e009c2d9800d0ace151c1ab874b0e9a1f6c32686050c1218dc00b80150d3a099c1ab874b0dba08f476d40178e5a045c15f8b40802b1fd463d907b0db9003601385b307c216b42b5801f0ace003c0ff829f005e00c40208305001a39ac01f86b50d5a1abc8dd91c50dce00547b382e702860b8c7fb8f2d200e09f410d801715ea40241fb8765201500561f086b50d5e1b9c356812102624c6400a900b07ee0e74804403f808600fc8048f2d07ee050c80582491ecd003600681e513ea07bc505400d87c201042b584b5001a055c17382e3009a1ad435986e9096a07fc023404d896a07fc73b8e85038e09f410d87070dd2011e3e981831a7a03fa006c0ed07c201040a1856b001a011c0268e5b1d1e3a242c29319095639dc37086e3038e46443b58e31043501362b586b5027a1ab4090804d0b0a41f498c8f82809b3da498c9028808f15ac2c1858b1d1e) (ReplayFast.packedGroup 6 0x32d45cf885d18360a4c0468a53004a32ec02986510fbe1c34118820d046a01ec3ec872d0d9218d43eb87850e4a23f476f90490c22184c19e92ff191e142c0618465229101265cf856b004a32ec05180490d09028e60d8b4d14a60a4c0128cbb00a619443f187430fbe1c343ec872d250a028c044c2310d92073413e833d046e086a024c1dd004a32ec02986510fb21cb45a686c910ba2f6a012c4cf0112294c0238c1b0526036c5cf80a70d0e00946588b4d009207ac3ea847b17b60c6c63840dba1d2029e2408caa814b0c9478d408994a632d42408cab09aa43a40238b9f0112306a042c01d07761794400405380a632ec25d8c8e80a712d452980851962011c60d80531699021652984b5008e306c0428b9f191e12dc6558687004a32d4044c00d197102168748cab096e323a029c3f3013901265a682c50092133c154834d0a922b540f88a53053e07fc51680a707e6403a024c1cf1975008e2e7882280230a5401180cb019a03d40088053029e20347ee90a50a423c34024818304120212024cbe900921ee484a405380463f7407a82951e1a360c7a2880d0402339435e86d300a62a4c7c440539e1a3d1467286bf0dd205243e990a48023426c01184551fba03d483780db052a014c852852107d228e404481411f1212ac00883a1050902267ee852120de3c347a2880d0402339435f86e9052606f2029c0231fba03d483780db052a3c340a4814f1f123d1402990a9101a03ec674834d069e0b14728908c80a7146c0444023852a3c340458501260a014c80c90951e8a039c85480232136029435e86f91fba080406f8d9f19ca06e497b906e8047022c0298f45260a008c14a8201023a4492073c2950116014c07382011e89039e045802302e2039c892909a82e311b4073909a814b47f48f485ef214a05240528f8881cf4c1484a808b00a63d1414a8f0d07c6039a08ec451212a3c34233846f21421bc41bb87dd0d721d14715842481f70a540a78f0d1b0637f47a240e390620072049c643249902460599214811f18a415382bf022e140c0b88aaa811b06543ec819d1262023c04687b70fb6064a046c66b011e04743168093011a02442e3891f0b86181c308883b0c9a1f643f1871b0e5a1d0c07d885b10fe0afc46686dd057a06440ee80e3103105be3358bf2823b023c08e864d011e18dc476411d9186065c08e87d912620c9c047801b0f6a024c048866b0b8e170c303891f02de1a2c486847d11ba0a446a9881882df05bc454411d811e006c3ec811d123e1ed404880930b8e170c297808f100a1cb438d81ab0352210a0d5c08d0122095a08ec08f00361f64396871b011a024444d891310aa174c5b188a7023a095a0d4cfab107d065e0cb88c2833b173c3da8d03011e2d8c9608832832f1f6439d887f1a0a217445a4195811e064e0208650811f24e404783cf1219023e0ca88190326023c049808d1202230c0db8197090e23b20cac93903260f3c0ce819b033a023404888c310b622d40ca887e833b02340ce80910a0e3bec476890d09f224020cec90d016611f446e416f83d2081404980911aaa377411c816f1bc10656682873d066e03ea0c9c1871271063e2658046830f133c02341858bae4b145aa818509d22d320c2cb4d0cda06720c0c5d314ed05f6867843b1e2d05d6161877682d72aac18e4165a1820fc4758415d91ea4a2c14891a682b31a5465041318fce11b43f785a7222904ae0ba8b08821b122c8ba8780808f0c0c023409b88fa290a023c09b008e1a243338bb9228e165c11391b922ba2eda04dc689228e31ac42486d9044e0c9c97640478d1238e2022c5d3002901060238041096a026c17d80450262077409382db0219049e5fb86ab007d011602285c71e31011602084b5193e326c3e083930089026e020809b23ca336a04dc4bb008e12d404d8c55017f1e8c5fb8c26813716ac71288d902164472023c047039e02fc25c8127197a19ac31b809b00823802093c4b50262077402380bf0972033e5d2882916a900fe6628575076e176c095803e817f026c0238041096a02fc1ae80cf133d02fe04d8047039e01045ca85891931026e04d84bd0972311c05f85c702b22d8a05fc7f505b5026e02381cf096a2d545d287bd1052045c0ee813113321fd405f4047808212d402381170252049c5b1852902b212e431b809b1bd2077415382ab026203fc5f08cbd198a0b4c2eb8ad882b3010408b85290ce612d42e78c9905b6292c5fb80d91591049e0238117008219ac09385c91c0214a473d4127824e19ac02381170082171c70085290c4d049e3358047022e010425a813103ba026c2e3810d81d62d1204dc4b90c6e1cac5aa4047896a01040b2804701360774093833f02ba44043e0409b808e05945aa84b506ba010407580bf1a7a0cfc7b9815c808f05945aa84b5008e21741ae8041026205640ee809b01d648fc0fd81f9064604340ed4165897a12e4623856f097212f462387f506ba010409381dd02d5049e3fa8047096a0d7402080ff0336128c978839307660acc0b281d3091e0e52023c35d0082011c09384bd0972311c3fa80ff03ba15bc0b5c17d01d605ac7b990d482fb2d8c7b98b40824f011c1ae804116aa2f8404d80ff03ba03ac36487330fc6193431b82da8137010425a8d3d094615d419f83930f820572023c4b50946)))) (q (q (ReplayFast.packedGroup 6 0xa441de801d11aa311c02081dd03f218dc403859f0de62eec08b80b480e331740888c57032e26a42ba8117008201c42cf418f8222315c0cb8c5d03261f643ed872d033a06a44d4818f0aea045c0c282c2835319d4316819b03564bcc1db81a9024a01ec496880317c106ae00e8803177506a697983b7024a24b40ee86c9177906760cb8cf516a9065e62e81970c5a0da46138150832f044462b8c5d0c5a0da40c987d90e5a1b743d18107022e01c40ba411198ba0da40c987d9026a065c62e811103261f643d28c5318b613c419789ac832f31740c987d90a9218b41b48c39071506569718a38831f0b74556418583c628e2026c5b1009906060fc881482fb1cd462c41778dba19cc078c66b02122d8a029c7d90e5a1f6c31680f11ada014a0b8c7770d92182a030c1ff00c105b633688fe82b718b40a8d2990325052612e809e827f0ca41088fde827300242d840fd8ba20422078cfab0d922da200acb97002a2d12071c69b193a088c85a40db8e5a19bc36485f4819304fc5aa404380862802038c1dd0a4500b612f802d00e102d6250918d10f102ae15486391052077400e886f091101ee33688aa80e307c403d405b8ba6078c1f3404396362bca003c0411fe23d54003817d03863c5a01cc0db01ed00ae2e78180801300e4021824710ba192400485db016a064c3ec872d005614fc40081dd0586045c2ba8009801200e429f880103ba010c123885d0056064c02d80e30335016e2e98109134a252c136847b0155010e01c86710a7e1914158862b00b64bc402186f280b700e429f880103ba00ac42e805b00e2038c88e80c881c7192407840c98a960422038c05b007200ac29f880103ba01c40cd90bc80b7002401c86710a7e1914158862b1002176c1db885d0c92016a05ac89901e21a3202dc6710c8a113c02d81fd043a10e405a80f1033501c688e8108808707e40e9400b80164bd201cc02b0a7e064c3ec872d1002077401c80430586045c2ba81930fb21cb40ee86c9130a01c2021c02b03261f64396853f10020774364803900864bcc89e88b3114a202c02082d6808714fc40081f90072077401581930fb21cb437980c90cd2002c0c987d90e5a1b24257860b01d500e60048039052214fc400802b03261f6439681dd0d92010a06ec2950416157c09c40c98a7e19146e980770c55010e07e804280730324979802b03261f64396853f1002077406483b722e633e403b83bb0072390410e83b70c8a14fc2508621084e44e2064c041001200ac0c987d90e5a14fc40081dd0d9226142c780fd17ad01de31482a7108a1282004c02b0a7e064c3ec872d05824a742e2800905f2038c0ee86c900e312bc0844009a53a1a0c29f83b10012169432282b124961ce4896859905f24954361402b81920b04033911d00822d8c335802b14de23ac17c8954805714fc06480670b4a2004160802b00820ec40c9807100ee0bf4004407796c619ac16081930fb618b4588807705f225aa038cb630fbe1a9c32785e100e22cec21e88b6819314fc40080dd0192268c2ed83b70a22052414f8b2b01ce1a5a0a4c53f1cde07e4264841a8193064c5aa87db0c5a487406485d31cb2120467a86d081bb0524345815101ba268a0a8c53f100207740c987d90e362d8c42e8a0f14fa0ccc586414996aa486c5aa853f0bb60edc28881491cde4b7c083841b02a2484428390931d360fc4595414996aa064c3ec862d10ba04743f685d30dba13a42408b2481932d544c780c9023b29c40188a7281930a44064404983261f6431686dd0cda0122088c1851565042607586050c1a4882046c08d11e103ee046913481ab02349684043948e2f82015c42b0ebe11ac8b9842c8013253429f85a5001247bc032840e801335a402185a50c8a1d7c01583d3058210ac06a83f507f2002206ac5a521420b0429f8561212a19fc21b8e2b0cc2320a004c53f0b4a166470b911108260ed437f8009074a0444084815a8087010c29f85a523de0ec41eb40438b4a03ec2f0853f05820f541e98595000201041f08549058a42941fa83fd0ac2425474e85c5085a010c8508377086e19441cd87df0eba1c0435391910d6e035430140fb8a7e038c2d282c107c2152432290ab0b321d7c03283d507a63a7422c8041214a0fd484a842d008638ac3b890a081cf4744552829313f5037e0f58a3881b705442fd40c38e6e07ac91c40a78de60eac24e40a38b5a063c2d7407b8bae0932029cfab06a9009690581768047294c0118cbb004a312c1b58cb1169a01245cf82a903d6164c65c4049969a008c65d80251896012465a8053196214c42658a53001e0b7c08b92e9173a4592029c023197600941b58c4a809300946258023085232ea011cb4d00a62b5401192c51961008e01189cf00a62b540128c4b0762012408b8cff099a1fd46558c13191e45843428c711f6212e448c823a809301ec16187330fc6012203dc053249e2b52011c0231962009417c8c4a80a7008c65880251896240c0858cab00a611f46384053804a312c48183b10a861bcc7954049a2c21932012c05314a6009465d86510fb21e940248cb1169a07ac6eb8cb88093009465d80530ca21f64396804900f607747d58b4c80f700943428cba8093009465d83e1009201ec2d8816c80f7294c0128cbb00a619443ec872d169a07743648bdb0092) (q (ReplayFast.packedGroup 6 0x121408b80230782025c75584e2812f01943e8405f9f4a017a045c3ad089a05cc2a184cd093612143fa811700ca3e9402c80230cda004404581cf1a02010447b8bab229e24443bb408b9e86008c3368159139a336447a8cd30a6643ec040cb6505562fba032cfa5075a131440880650102150c04b4081875a01642628fa50a2600441f0882f012e0d1405283050ad6207c84290890032130c3c386eb23761acc07792cb210e3a441ff908c80b33e941d68081098a204404b8863103a219424980588103008c3368011010217142ed808b0123073c02088f706bd022e4e680110102176c2e280230cda0eb4266849b1e8612143688cd316ca328466c8bb10a661602040c0230cda0eb42268081139a1f4402f84cd0fea05cc24d8865090a111c20a84e30e5e206c7a186de8103004468081cf0c5a0eb422680230cda010432587db00be23dc3fa817310ca462c368405f899a00fa008c4cd075a3d6401f801103fe1fd402f81d300cb3314091869300b2179a02fc011099a0eb47ac803f00aa19fc26b80050b5a0bf4030804101d9015626683ad1eb216dc2274011899a0eb47ac803f093633143fa85df0022111c44584db029a050406b810f0fea0eb42668397198a126c31482d301460d1a008c3ad099a177c2268d91093618a431286210c3608742138446800f01944d780b901021ac402a805f003600641a6829503fa022c1938881019a44ac008814d02a615d424f84770abe001a008c05509ea00442af80a7029e1282032c9af0172020403286b100aa017c0ee801b006600dc0ea81f90116032c066801923ca136c0bd9139069642f488e82270212051c3198e00807f2fdc01f40818036020402f857500730edc01691390d7600e2040c04100be09ca03ac6510fb21cb44498091235e391c03a8e0080bf006c05c805f0082033c00c8649017634040fc83bd065207740948db31bb6463469c80f90452037406089290442191c040921d100e291a02fc0190652033c05c801b0dde04a40cd805f033e33e40bf40cf803602e40ee802d0d56120406740b98036007418f855d0ad102463048639057a2c0200dc019003602440c28bab00d620a2048c0b9003600b404884bd1756278431c84f11d750246048801b198102e6048919d013e006c3248541064e00b46d9805f0a0e1ff414a85b3077e0592048c0b90d16061400d802d175618e432687d90e5a11ec63f831b1b86024205cc68b064e061400d8bab055218e44148de903ba045c05c80fe830b006c5ae41358bf600b2088c1eb022104862eb8840822711ec01640fd89e603f2072c323115101ce0f5807281bf148c07f40bb83f607e42ee883d1bd61b0205cd0ef252502962d68396812f02e4408409387de00b2044c5e319a101c63f28cca805b022462c8097005a01c407280711656025c51c80930d0e00b41b48c571706131c0238bfd0f7e35640528d0d135a02ec5594097812e024c2cd8070812f01c40498687012e1974296409780e20484049cb2b0112024c03880df030e2fe2049c09700e2024c33c84d68127024c06f8bfc8127314c0388a390126315c04b802d06d21a2408991030e6e13c44c486fb1355024e0388093012d037e0448c59012e01c406f80938b46133c04940df81be28e4629836918ae044603987370e9627fa06fc02d00e2077473080de812f01c40c3809717f902fe05f88cc812f2cac5c182a918a60da408889ad026a025c7fd813b89d2008a04bcc53165604444d68135012e037e06f8c56812f2e0c1548c53012e00b403883691cc2168c29f81dd1ff613bc95e8c3e826b173c2e88c2718ae0a4461f41118222171c62d41118c620da496c874b031228e204bcc5901132cac62d85c7012e2e0c04483691a6a1c9431e8a38812f316c04b80890ad600b40388369165618c451c8e230b8e05bc33b87c30e66180c141829317fa0c9c089826503ba230205fc1350e95025e04b8ab3051a0d34044856b06d217cc7118a390c320a7c701409797fa061c0384089812e01c4023802300e213a40444097812e008c27584ed09d230fc4d688f318a5025e5fe80bf17822cac51c8ab3005a01c404b8c5b134a1d8421a813a817f2acc5958a3904a6316a052c671014900b6595811117fa1a0c33d802d18ae19fc4548ab3030a02fc0168c570bb630fc3188fab227606366b68022817f1a0c33d802d18ae19fc4548ab3051a176c61f8c5b0c6217141b48b831472078c05f818d05620654309802309d643d457687fb0dda35d2016c18f156604445fe807106d200b41e78c52832b1a0c6a78d4a831f177c1b48c3f14721cdc0a8c4eb0045044662d81110bb601c40238c3f08fa0222088ca390222315c59588211705044651c81110bba315c2ef8151031e30ec23e8c4e831f01c40898bc10df62caa0a8c3cf00e1044651c8071022602fe62d8b2b1782239c5594089898e314a038cc5d0c5a0da4044815118ba01c4044811118ae132405f411186d202d60c981350fb102265958c5d0112065462b4089816a3174595867518b6044400c8bfd058a064c3ec87df0fc628e4396870d0d4e1d0c14992850c0600a404487f91c4504460558b83032628e43ec872d022207740f1801d05222aca088c85d118102d64d684ed004501c60888c57032e063c038896d05222c82038c11118ae063c0cb8c5d00e2) (ReplayFast.packedGroup 6 0x1c1d88011003a077402f805300a2010432388830fb21cb403a806d00ee000c2a181250de618aa029c01b000e004400e805f03ba00bc005805503360104328805300a1015602f81a30036001c008801d03ba00bc85e911d00a9017e00d8007005e019c2d2804100be052c28384cd21a1017e00d82f9000d01465aa8b6308fa2cd44b2805080ab03c4700402990ba0066324802f0032006c346802900be01a402a85dd003a07740c987d90c5a036c0bb8d0d0e0501a62ee86490d1a064c3ec872d0fb618b41488023003a077444c807b0191017e02f85c7185d017e01785c7198e064c3f187430016233400d802900be06dc365405f8ba2171c1488c84809b00740ee8170805300bc00c801b0016039c02a838f03261f64316801d03ba05dc00e81dd071e0064751917f00be00a2017c02f0099017e0c987d90e3611040844029803a07740048028809b26bc00d8023003a077400581930fb21ed40048029009a2d8c9238b5e809b008c2e891e509d603aa014c1930fb21cb46428b3b19021b240148bcf05262174605404980d20232017c01b00220154003401b803601040178c9b0c6e1534668401b809a00bc668858d0092006c5d591eb0fb21e4c008802f00be31fa024c02f0b1a330401184e919a2171c024405f8116326a026c649000a01cc0c987d90e5a00bc5ae804d17ce351c2ef81170586077402f407383261f6c017862d031a31fa005c073005a1204005407394ca002c3168011008219443ec8a4309de05ba005c00b015201cc02ac0110c920152039c1930fb618b40118d6d1485002e00c800b00e6296c37780a280e7002c00c8a0f014601cc00880a5013d01ce04b80b88017006403980a9001602ec04f40a9805e298a051c0a3003502960ee80a5015603f44a040a5940602ac5084073805e2d540398a54812f07744148a1e80e702ac50a402f8c5a00bc0c987db1072008a017c02f03261f643d28097013e07746eb8c84805f00bc039404f822e4c0a017c0971676064c3ec87a510120e4c299802f012e2f3c0c987d90fae025c56982b8805f029404b819300e61f643d28dd703ba20241c980a90fbe1c943eb8023009e14cc33580970c5a319c46d8b3b2226320424381e10d4214e42f182ad005e03ea054c0ff00324bc415886710c8a02a42bd862a8153074c07f92f1064604b427a80ad034901ce04b81930fb22d8c0398a3e812f064c3ec80a9012e0e4c09780c70a92098c1094097814a025c2ef81cf089e02cc05a40c7812e029419180a90cea27cc0ee830b018e02a40e7867513e60774052809703261f8c3a187d90f4a0a0c48e80b507260e9c1dc854f19c614bc158832325e219c442e831d1a1e217c19686c306a232dc61440b5856202d2032c895074e0192063c1cf03261f6433a80a5015227cc0ee87a510120e4c48e80970562029405ac32310d20c7442f86c30941025e04b91a30169025e05481930fb21cb406386c903d6029402680230fae13b4065809703261f64054872d014a01344e140cb804613b42998950818f02a406581eb014a064c3ec80c72346033c51285c902b5033e01184ed1285032e05480412346057c79140c78bbe0cac059844f072609ac0ee92d48183177c1c984451f3e154a057cdc5018d02a60c987d90f4a0b540ee8b63014a247431685c912f605b401140a583261f643d285651142375a051c0110919025e31b82cc80fb132440988270152172a036c3290cf601b41328ecb065201b43a480b30c42163403e90ed052901f61029257012e05542da830302921f42036c32900fa19e4338858d0652060c1a6829d06da4894574813f0f4e02cc23b80a3083e129421985b50a2a488c8da806d1b1a1412051c671065219e41b6829d06e20534935819e80fb097403e81a0812f498416c40918c621fa2045c0230ffa0382032c3b910f1017e19192b680bb177419181f910ba4ada02cc0f7081600b202ac1390209013678786c880570134008c5ab00560eb48fa802b0996011c41a84910c521214974836b00220eb402c8e3b05ee0174169805480bb0194011866d022e35cc02e82ed0ffa1f8431881b30a6222b477c81eb143d017603285070046017c045822500b9022e1a285070116289c845408b868a422c80b81eb26390196011866d09f613a48b888f703320bbc128405f83ba0d14336805f2116234c3fd405f9c6601761a2908b1f76000437e8a2702ce04aa02cc02b25d2132c1d6814d082600ac974814d0996011c08b836b00220eb42d38c131116141c011866d0b8a177c0ff803105da2d8c0358f730dca3f22018c7fb0e2a01ba015c0651f4a01640118011099a1fd408b802b0b8a176c2ef8031139a3d0c33686df0fd21cbc913805f012202bc2ad808b00ba18fc565409196aa25e458584e51685022e36887530fd202bc2ad805d15d60aa4081405f999e2d6c4ef8be51c3a2b8a018c0230cda0242015c7f5022e019402c801100be00ac0188af1172637a2018c02b0022019402f81cf075a1fd4223841500b2133424d8485022e008c274803101e6138c3ca913b1eb900c602f802309d200ac3fa808b022e19b400880ab00622a0c06c8a128057017c0328b551f4a45c431683ad0116111c20a84cd0936121401182ed118e00ac2e9811c80bf2d9402f8fa500ca27341d687f50116111c20a84cd0936))) (q (ReplayFast.packedGroup 6 0x44c724929c802719b4048913f005203840334005803a000c00885db076e02ac14f851101dd000e0158067023a004c026801d01be000c01580670baa022c022862f000a006c02e80ad00be006404087e90dba446c1f3802f00a2046c08c913f0e96078424280230662012c0538508800b091c0024013804601f402d802b0026014c0408019015a000c03385d509d6446c08b8cff07261f04014401380fa018402f8045066202b4001862f0056019c2ea84ef0fd244fc02a808b00b643b401180ed0032004c20b847f01a9018603e80ad008a000c317805f0056019c2ea84ef0fd244fc33b873f0a260154046808b00b643b401180ed021a006404080ff01c2105c0e28179070a0c44064878280b700ac08980668057025400c805b00fa02b4001805f0102014c01480cb0056006a02dc07d000a04a41a1813706a6393460640518cee1cfc368913b027a0e12022c01d00d100be155884c805704ec0904005800a00762c6802b0022008c00e802f005201d407f80ad003218c43f48067227e10748c48054805703e4029401d80ca037c00e8125008a00ac0ee9139058e000c04b8393013101160608065003a049400880a30052006412380df060e105435d804506e6124466285030046045c0a7814501fe3974028831f03ba171c3fd4051805218c4001809700a21fa446381f30e2e0402022c415003a04942ef9231014600641908671008a136c01180ff00b630b41ad830a80b7019406f81dd025a448427a8051024634b2028c0290c62000c04b85330da2457c46340458bbe0ee4058404188fa019a00ec06501be010400c801b003a01c405180448083217403080730bba00642ed802900b6014402084ef16aa2f84473806c80e7018403b80110bbe07fc0394077817201c400c8003015a1cda020c0eb008101ce17e80ba80c3018406980a505fa02d4042802301fe141c03a84cd21463f6c290807300ee2f82086c4cd092213d4349829a81a70184060929d016901860088061076e3b9c28882fd0269018600885b301a60bf403040d38032467406f80d300050306060858d021a0044092410d8b62041405a410381b2157c02c40c78922126a060c0c7000614c400c80711c7a040c2e787ab0e661b2402f885d0181016e00d807100b6017a025c297036a0d5a009d183241e13bc6d883e700961334155866f0306345c17c811f090a000c009816921d604841208c18814f13ac186841909cd00ae015858d00b900ae00c805d10ba18c401580df00a60074053810d000617743c580f8821b00ac06f80d381461cdc03840a7805205bc3d7810d018d017602e802b012b028c00180950ea600a429980191c7a01c202ec0190052171c051802b009a01a404685dd01be18c40698677056201743798271014e014a069c02b003218c406f804d003a0aa402a802901461b5436881331a661c8c08b81dd020e019c011812f090e10742978aed01a6062c1c98442812b037c04a41338e2a007204cc02901460262096c033056e44cc42f817a825728847fb931f1d59036e14f856701b63fda05dc0bb0b664062076c485004613e427488c6810b03b45aa407782060f9a028c085008201dc4738050824f13ac03340cf851a1d0c2aa40c98bae00640f880ce80fb01f403240c1803a04cc038407d800600ac03e4065833600ae01481270b1a01a4096802300aa121c032802b000614cc19681610c5e0c9457680670bbe02cc2ac844b0506113c81f80c080cb008c09581270b1a04b4011816110b200ac0018325062e482c15382b101920194014866d0c5e14cc3ab879521d6019a097c66d019204ac3ab412d824e0d0c314831c824f4674092402b805219ac01182910056019c27580190c621b7c397812702c243ac095c48700a9049e0158023052200a4093806709d619ac00c86310cee1d0c0348071250a0cb4676913b124604dc893801c824f1634148812580ce047623e8052821f0cac1348fe32415043631e8070821318bc0a14103800607ac00c40ff80a613e402a407589d213ac03a407f87c201fa044c3e1011100b61f4802c81fb0fac01640fb87e200b207cc481005903de1f9802c81e70f1401640f1896e00b202bc057044903be34b802c81db11f403b40eb89de01ca06fc02309da013206ec8d11f2a12a486440db9306253c10789da81b3043401640cf9ff60062065c5c9123a014c0ee813b07cd029e19185dd0992049c05385350301000e0018cd28103000c040406180060182064c00302b1031e0018cd68177000c22f40b9800631ba05ac0030e8102b600188de8157000c4be40a9800607d2052c003115d028e0019244813f000c8d34097800623d2046c0031275022e00189348113000c261408580062afa03bc003167101d60018c7680e7000c52c40718006299a036c00315b501a60018c3080cf000c643405f80062fba02ac0031941014e0018cc880a3000c5e6404d800627a2020c003148100be001928a8057000c0ae40298006336200ec0031761006e0018aee8033000c5b2400b811201c2004c29316f1001e14a86b104d1000e00d80030012008c00d8007010a0774017800b0c9200ac0c987d90e5a03243ed862d02e201ea003c00b23ca00bc60981930fb21cb400d80df00820d7c0ee8006801700a40014007809a25cc0ba4003803200bc00d800b0c92) (q (ReplayFast.packedGroup 6 0x2e289804b0046141c042806109f2039c030907f01e201940ff80bf2021000e80880cf1e2a000c00b400180960002004c3230169001e340867f15d2017a000c05b0012002c05d808501da0384080800100fa02b430d809f011a0894287801d007214d41c1803701ed0006003800900b603b4070800b008e020c000850f001e2d7c0398ccd1986044428b8e12801f016c000800700120a0c0238027001e2d540088242804f000402d808300ad003e0f585cf1a8a1eac38f87a50e861c3c3e18231046a180c10680350bd2003c02088cd0a3a0122000c05b0106002c02380a501b601dc112861b000200b41078b01175607ac02782e8800f016c85280830016011c00380db004e00b66668bad19aa20845af40278012016c005800701b6089405d90a701da03ec433401f814a014a004c0090156021c02a4009808e0024039801f004e0a4c835802d20ce34dc071829500ce11240be4027803e00245af8073008e020c66682931bce04440028cc2803f00240398b5f008e02b466180550526379c088806519990026004803b044a365404f807d01ce4014035808300a900260238001041e007c03e809f001241ba00fc0470002083c00f807900aa020c01380db000e0ffc01a829320ce15cc83880710fe22d5428b906c80e3011c04e8057998211f40088c7e806b01c423e8011012d009e5808bab013a01d200fc5f3008e22345b08c4d0002009c00f85ff1d06038c04183f70a824194122846d08ce41b483485170069007e0008027003e15cc683403b844a365404f8eb700ed002e04380aa800f001c68f800b0156021c04d807701da00ec358829501fd00ee07e876f0125001e00580ab010e160c84b8007011e03d407e4007801602ac2c28001013601dc340867f010e037c2b5906b000e223402340079c1e383414a80071e16028480a400b8016428c89587f1011e347a005c7e10be6042c84b8867214e4294079800b0cfe01dc04f8224801700ec02390a71c22043403b861b0c3a027c02b8e332112343c005901503d6022a079c08301e6041a086c6810076365402f410ba14a043404f80770cfe1a0408583dd048a020c2a0805f0075043685390a5044a03ec085c0ed1a3d03ee1ee824501060ffc2a08d0b03b103de02680dc812703ec04980f71d2503ee84880fb1d3103f601680fd1d31041e2f18c9e81bb024406e40e381ee3a0a045c7190115037607180c901a603746e6410382062e3a04ac00d0129031e236801d848a1e7c0634009803a0022082c01d145d02be00e80ae820700747364101803a371a001c1310005039e00e80e680c7007403140ff803a22f2077c01d02c503b600e91f081d7007451340e1803a4aba06fc8ef0005036e3c4800281b3007412a40d5803a3d1a069c01d2611033e51080028197007498e40c9803a2faa061c01d152d030600e83c2817f00742a340bb803a385205cd281000502d600e83188167007487240b18d8e000a056d12f000502ae88880028153197c00140a78cb2000a052c6870005028e3298002813f190c001409b8c82000a04cc4cb0005025e00e8c0a812b00744b54091803a0d12047c01d0549023600e83488117007458f40878b4e000a042c01d053d020e2d4800281031974001407d8cca000a03bc663000501d600e8b7880e700746154071803a3082036c65b000501a6180800280cf2edc06687b880cb0dac0014061803a304202fc01d256d001e00381fe80bb1494001405b80960156002805381f200aa028c037009b2aac687404b899e000a023c02f14b6026c0178a5b008b004407c4043803a07fc03580e7053e369201dc01d03fe01ac073829f201d00ae5aa802b2486010c08a8cc1008a00ec63c804702a20932023c0431982020c5aa403b87260e9c1dc803b03ba07c448e8adc80770074610890f0aae08fc96a87ab17c21d2c3998325011e2d1c01d80cf15ba02cc0874045800647d401540438056021c01fd1f5000500ae00e800318422d54267802b008601142d1803f0e52148c1db85db0a22040a022c1050e51010e00e8c2116aa27646608a5b00831d3c39880c3119a07ac0c882c2807f45d477e402b807e00ac52d403f8006133c089803f18f100ae38f8115198202740f5802a801b000c0068041099e03e40028b548083000c00884d104862d5201cc10d06f90036001803916ba0dac00680f916a90036001801d16be003458f4039800600745af8b1f007206dc5aa800da1d22c04507800d16c500e600e8b1f004619b427680bf141d00be1e78002805703ec2ab402985560aa45ba401d830e000a00dc1ff0052006c00e40298856016200dc003008e07fc14f866d003600a48068e6b042a4022014c00303fe31ec33680470ace00a41268b548053000c02381b7049a010c58889811ff9006e00181ff053e006a00ecfc51cca08547e3401b81b604ac49e89450e6e25aa00cd3211b12407426f8fa88027000c32f864101b100165ce80038026014c001801b01be001400e805d009a017c00c84c917ee019c2e8801d000a01740568631005e12140118d9b0051006e009800500060a44033808d00a6000c002810b0225004e00980110081004e00180050bba11f403383b7020e144401c4005808a008c04f80050036049c00980190c6219b405487a08027006400280550006004c27b80ff00ce) (ReplayFast.packedGroup 5 0xe002c000809b0019000600780030096000424e40038006002c003804b0025000e007800b000a001c04c80a9093614d424e809f074611cc06880d701aa0094104800b0132001c054809f01ae187400280090005003e00580070c36003602580a88017002c007805a8017005c006800b000a016c00180af007200840198037056e01440b5930d26ce05ec0948156801b0014338800701ca000a002c00b000a13f4011866d00b6004400380b100ca0014048800d01a6032c0648103090e18ec2ea808b01d607ac0148562801b02647694005800a00bc64a4005805e2d540178be10cde2bc40118487000e00ac5d28065016200448018cc1198631e40028358800f000c00f80150036003400380c10821001e00c801f0cfe1a0406c80390042002c00380150022006c052800d04d24b2405b8ecb0172141c2088d570c520d8c2f980dd261a212a00cc01f0cfe1a0406c8039006e0084008800b001a033406b80d501da01341348d411d9602da00ac01f0022002c340801b0cfe003400c801d01a2033406b80d501da0f442068003007200540198269009a009c67991691d950066340867f0032036400140198006007c1ea800b003600640068545000e17dc2cc4027803e006c006841280030534000401b814e000200cc0a30001005e0408000801b01b4000400b80d20002002c4e909d631e2001c02f001a0004002800b009601a40328011010e003c00183f700460894063803f09460174961869d0596006a007c0010096101406240038002002c0178105010a012c03281ff0d3a403c04486eb0d66402c7358011000a029c034805901d20e8c66e807f094e00f40018ef121da02f2002c04b000a003c032800b0d3a041407740158002012c1fc80c4801f00bc006c02b00170114005806501f1002e007800b010a31ec02180010a26012c034800d0c62005c08b8023094613a403d83930dba44ec3a5801500de24fc03180bf125e0f641ab401582123aca006c00103fe01a404a800d12ce25544d3905b12d224fc6d18936801f002c02280f900ca31ec00781170032005c23e8014803303e40328042802f00042898069006202cc86c811111f10056006896e801f011407c80650016012c251800f01ae227c00a804b004607fc0ab81a7035e01ac00c40158a26002c07c800f0096128c03281ff010a1014283806b24aa4c84300400f8002012c24e84930c52186c2518069070605ec0ab840501521a0405a400b8a26066c00085130016012c283806901860244769400b8002174c025802309d219b42898069010a141c005828d008e0054274866d09f241fc6fd8521239d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40371 : (runProg 6 (evenMask 217) (s40371,get4 s40371 0) p40371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h15 h28 h30 h40 h52 h56 h63 h64 h76 h80 h84 h85 h87 h90 h106 h107 h109 h110 h117 h120 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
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
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s40371 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4052 u84 84),(R Z7499 u52 52),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R (R Z5075 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1858,(R Z5600 u109 109),Z1858,Z1858⟩,⟨(R u56 (R u40 Z2894 40) 56),(R Z6528 u52 52),(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨Z164,Z4316,(R Z7728 u52 52),Z164⟩,⟨(R u7 Z1149 7),Z5211,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R (R Z5746 u63 63) u127 127),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u126 Z3203 126),(R (R Z6819 u28 28) u85 85),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1430 76),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2425 u15 15) u63 63),Z5996,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3498,Z6985,Z3498,Z3498⟩⟩,⟨⟨(R Z651 u109 109),Z4959,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1692 65),(R Z5450 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2644,Z6280,Z2644,Z2644⟩,⟨Z3696,(R Z7246 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4136 u84 84),(R (R Z7576 u52 52) u85 85),(R u65 Z22 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5106 u84 84) u107 107),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1888,(R (R Z5637 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u121 Z2959 121),Z6588,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z268,(R (R Z4366 u63 63) u127 127),(R (R Z7757 u28 28) u52 52),Z268⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5243 u117 117),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3327,Z6852,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z467 76),(R Z4696 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1530 126),(R Z5352 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u40 Z2472 40),Z6060,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3534,(R Z7056 u85 85),Z3534,Z3534⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4987 u117 117),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1739,Z5488,Z1739,Z1739⟩,⟨Z2665,(R Z6356 u85 85),Z2665,Z2665⟩,⟨Z3763,(R Z7298 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4192 u90 90),Z7601,(R u1 Z38 1)⟩,⟨Z1046,(R Z5146 u84 84),Z1046,Z1046⟩,⟨(R u40 Z1939 40),(R Z5673 u107 107),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u121 Z3046 121),(R Z6704 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4466 u63 63) u127 127),(R Z7815 u52 52),(R u7 Z309 7)⟩,⟨(R Z1312 u28 28),(R (R Z5267 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z5842 u63 63) u127 127),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3380,(R Z6891 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z574 76),(R Z4906 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1585,(R (R Z5384 u90 90) u107 107),Z1585,Z1585⟩,⟨(R u121 Z2541 121),Z6136,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3609,(R Z7129 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R Z5025 u107 107) u117 117),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1765,(R (R Z5531 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2740,(R Z6412 u28 28),Z2740,Z2740⟩,⟨Z3826,Z7396,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4256 u90 90),(R Z7684 u85 85),(R u65 Z70 65)⟩,⟨Z1116,(R Z5181 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1995 7),(R Z5718 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3119 u122 122),Z6766,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4595 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,(R Z5299 u117 117),Z1372,Z1372⟩,⟨Z2313,(R Z5906 u85 85),Z2313,Z2313⟩,⟨Z3428,Z6921,Z3428,Z3428⟩⟩,⟨⟨Z599,Z4930,Z599,Z599⟩,⟨Z1641,(R (R Z5413 u90 90) u117 117),Z1641,Z1641⟩,⟨(R Z2607 u122 122),Z6212,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3642,(R Z7195 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z873,(R (R Z5046 u63 63) u127 127),Z873,Z873⟩,⟨Z1818,(R (R Z5571 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2825,(R Z6484 u85 85),Z2825,Z2825⟩,⟨Z3863,(R Z7458 u80 80),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4064,Z7514,(R u1 Z9 1)⟩,⟨Z919,(R (R Z5081 u84 84) u90 90),Z919,Z919⟩,⟨(R Z1865 u104 104),Z5606,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2941 57),(R Z6544 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z185 76),Z4325,(R Z7737 u28 28),(R u76 Z185 76)⟩,⟨Z1193,(R Z5218 u117 117),Z1193,Z1193⟩,⟨(R u57 Z2097 57),(R (R Z5789 u107 107) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3303 126),Z6832,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4666,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1458,(R Z5335 u90 90),Z1458,Z1458⟩,⟨(R (R Z2449 u107 107) u109 109),Z6020,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3505,(R Z6994 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z656,Z4967,Z656,Z656⟩,⟨(R u65 Z1700 65),Z5457,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2648,(R Z6296 u80 80),Z2648,Z2648⟩,⟨Z3727,(R (R Z7255 u28 28) u52 52),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4160 u84 84) u109 109),Z7581,(R u65 Z26 65)⟩,⟨Z971,(R Z5116 u84 84),Z971,Z971⟩,⟨Z1897,(R Z5643 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2963 121),Z6604,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z288,(R Z4392 u109 109),(R (R Z7766 u28 28) u52 52),Z288⟩,⟨(R u57 Z1239 57),(R Z5249 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R Z5821 u109 109),Z2196,Z2196⟩,⟨Z3339,Z6865,Z3339,Z3339⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z4708 u63 63) u127 127),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u126 Z1542 126),(R Z5361 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6080,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3550,(R Z7075 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),Z4995,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,Z5497,Z1744,Z1744⟩,⟨Z2706,(R Z6364 u28 28),Z2706,Z2706⟩,⟨Z3780,Z7316,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4212,Z7615,(R u1 Z42 1)⟩,⟨Z1077,(R (R Z5159 u84 84) u107 107),Z1077,Z1077⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5683 u109 109) u117 117),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3071,Z6731,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z319 71),Z4486,(R Z7828 u52 52),(R u71 Z319 71)⟩,⟨Z1353,(R (R Z5281 u107 107) u117 117),Z1353,Z1353⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z5852 u63 63) u127 127),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3386,Z6895,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4912 u84 84) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5391 u90 90) u109 109),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2560,Z6160,Z2560,Z2560⟩,⟨Z3614,Z7145,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z817 1),(R Z5031 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,Z5536,Z1787,Z1787⟩,⟨(R u62 Z2777 62),Z6428,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,(R Z7408 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4278 u90 90) u107 107),(R Z7691 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u85 85),(R Z5193 u90 90),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u71 Z2018 71),(R Z5725 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3124,(R Z6789 u80 80),Z3124,Z3124⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z4617 u63 63) u107 107) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1376,(R (R Z5306 u63 63) u127 127),Z1376,Z1376⟩,⟨(R u62 Z2351 62),Z5950,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3445,(R Z6937 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z618,(R Z4938 u90 90),Z618,Z618⟩,⟨Z1654,Z5420,Z1654,Z1654⟩,⟨(R Z2612 u122 122),Z6232,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3649,Z7216,Z3649,Z3649⟩⟩,⟨⟨Z878,(R (R Z5056 u63 63) u127 127),Z878,Z878⟩,⟨(R u40 Z1823 40),(R Z5577 u117 117),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u56 Z2831 56),(R Z6496 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3873,(R Z7470 u80 80),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4096,Z7519,(R u1 Z14 1)⟩,⟨Z935,(R Z5091 u84 84),Z935,Z935⟩,⟨(R Z1869 u104 104),(R (R (R Z5624 u63 63) u107 107) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2946 57),(R Z6556 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4340 u109 109),(R Z7744 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1199,Z5224,Z1199,Z1199⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5796 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3318,(R Z6839 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z428 65),Z4674,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),(R Z5341 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6031,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3517,Z7018,Z3517,Z3517⟩⟩,⟨⟨Z665,(R Z4975 u117 117),Z665,Z665⟩,⟨Z1706,(R (R Z5473 u107 107) u109 109),Z1706,Z1706⟩,⟨Z2656,(R (R Z6312 u28 28) u80 80),Z2656,Z2656⟩,⟨Z3733,Z7271,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4172 u84 84),(R Z7589 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5121 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5652 u63 63) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6644,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z292,(R Z4405 u117 117),(R Z7780 u52 52),Z292⟩,⟨(R u121 Z1274 121),(R Z5254 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2207,Z2207⟩,⟨Z3353,(R Z6881 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1555,(R Z5366 u90 90),Z1555,Z1555⟩,⟨(R u57 Z2509 57),Z6104,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,(R Z7097 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),(R Z5004 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1752 106),(R (R Z5508 u63 63) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6380,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3789,(R Z7330 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4229,(R (R Z7633 u28 28) u85 85),(R u65 Z62 65)⟩,⟨Z1089,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1089,Z1089⟩,⟨Z1977,Z5691,Z1977,Z1977⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6741,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4506,(R Z7849 u52 52),(R u71 Z326 71)⟩,⟨Z1360,(R (R Z5288 u109 109) u117 117),Z1360,Z1360⟩,⟨Z2285,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2285,Z2285⟩,⟨Z3413,Z6900,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4917 u84 84) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5399 u90 90) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2582 u52 52),Z6180,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3619,(R Z7156 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z830 1),Z5036,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1792,(R (R Z5551 u107 107) u109 109),Z1792,Z1792⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6448,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3837,(R Z7436 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4291 u90 90),(R Z7696 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5199 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6799,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4624 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1385,(R Z5313 u90 90),Z1385,Z1385⟩,⟨(R u62 Z2364 62),Z5968,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,Z6948,Z3452,Z3452⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4943 u90 90) u107 107),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1658 u80 80),Z5426,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2630,(R Z6245 u85 85),Z2630,Z2630⟩,⟨Z3665,Z7223,Z3665,Z3665⟩⟩,⟨⟨Z882,(R Z5060 u84 84),Z882,Z882⟩,⟨(R u40 Z1831 40),Z5587,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6507,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3877,(R (R Z7484 u52 52) u80 80),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4119 u63 63) u127 127),(R (R Z7529 u28 28) u52 52),(R u1 Z18 1)⟩,⟨Z942,(R Z5097 u84 84),Z942,Z942⟩,⟨Z1876,(R Z5630 u109 109),Z1876,Z1876⟩,⟨(R u121 Z2955 121),(R Z6568 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4352,(R Z7751 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,(R Z5238 u107 107),Z1203,Z1203⟩,⟨(R u106 Z2177 106),(R (R Z5803 u107 107) u117 117),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3322,(R Z6844 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z446,Z4686,Z446,Z446⟩,⟨Z1496,(R Z5346 u90 90),Z1496,Z1496⟩,⟨Z2461,(R Z6044 u80 80),Z2461,Z2461⟩,⟨Z3524,Z7037,Z3524,Z3524⟩⟩,⟨⟨(R Z678 u30 30),(R Z4982 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1734 u42 42),(R Z5481 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2661,(R Z6336 u80 80),Z2661,Z2661⟩,⟨Z3742,Z7287,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7594 u28 28),(R u65 Z34 65)⟩,⟨Z1027,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1027,Z1027⟩,⟨(R u40 Z1926 40),Z5657,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u57 Z3022 57),Z6664,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z296,Z4422,Z7802,Z296⟩,⟨(R u121 Z1280 121),Z5261,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2248,Z2248⟩,⟨Z3372,Z6887,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4731 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1577 u15 15) u63 63),(R Z5371 u90 90),(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,⟨(R u57 Z2518 57),Z6120,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z7121,Z3589,Z3589⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z5008 u117 117),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R u106 Z1756 106),(R (R Z5520 u63 63) u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2729,Z6407,Z2729,Z2729⟩,⟨Z3806,(R Z7351 u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4250 u63 63) u127 127),(R (R Z7641 u52 52) u85 85),(R u65 Z66 65)⟩,⟨(R Z1102 u30 30),(R Z5176 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5701 u63 63) u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3115,Z6751,Z3115,Z3115⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4540 u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1365 u28 28),(R Z5294 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2299,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2299,Z2299⟩,⟨Z3422,Z6916,Z3422,Z3422⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4925,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1633,(R (R Z5404 u90 90) u117 117),Z1633,Z1633⟩,⟨Z2590,(R Z6196 u28 28),Z2590,Z2590⟩,⟨Z3635,(R Z7173 u80 80),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5041 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R (R Z5562 u109 109) u117 117),Z1814,Z1814⟩,⟨(R u62 Z2792 62),(R Z6464 u85 85),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3859,(R (R Z7449 u28 28) u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z141,(R Z4306 u90 90),Z7705,Z141⟩,⟨(R u7 Z1143 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2041 40),(R (R Z5737 u63 63) u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z3195 126),(R Z6808 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z387,(R Z4642 u109 109),Z387,Z387⟩,⟨Z1391,(R (R Z5318 u90 90) u107 107),Z1391,Z1391⟩,⟨Z2402,(R Z5984 u85 85),Z2402,Z2402⟩,⟨Z3471,(R Z6971 u85 85),Z3471,Z3471⟩⟩,⟨⟨Z646,(R Z4950 u90 90),Z646,Z646⟩,⟨(R u1 Z1668 1),(R (R Z5442 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2635 u52 52),Z6260,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3689,Z7240,Z3689,Z3689⟩⟩,⟨⟨Z897,(R Z5071 u84 84),Z897,Z897⟩,⟨Z1848,Z5593,Z1848,Z1848⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6520,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3923,(R Z7491 u28 28),Z3923,Z3923⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,(R Z7503 u85 85),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1859,Z5601,Z1859,Z1859⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6529,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z165 u12 12),Z4318,Z7729,(R Z165 u12 12)⟩,⟨Z1182,(R Z5213 u107 107),Z1182,Z1182⟩,⟨(R u40 Z2052 40),(R Z5748 u117 117),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z3208 126),(R Z6829 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u76 Z1439 76),(R Z5327 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2426 u15 15) u63 63),Z6000,(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,⟨Z3500,(R Z6990 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z652,Z4960,Z652,Z652⟩,⟨(R u65 Z1694 65),(R (R Z5453 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z6284,Z2645,Z2645⟩,⟨Z3703,Z7247,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4142 u84 84),(R Z7577 u85 85),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R (R Z5107 u84 84) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,(R Z5639 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2960 121),Z6592,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z269,(R (R Z4368 u63 63) u127 127),(R Z7763 u28 28),Z269⟩,⟨(R (R Z1232 u87 87) u120 120),Z5245,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5817 u109 109),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3328,Z6856,Z3328,Z3328⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4704,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u126 Z1535 126),(R (R Z5354 u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2477 u64 64),(R Z6064 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3545,Z7059,Z3545,Z3545⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4990 u63 63) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 Z1740 106),(R Z5490 u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2694,Z6357,Z2694,Z2694⟩,⟨Z3775,Z7307,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4195,(R Z7603 u52 52),(R u1 Z39 1)⟩,⟨Z1047,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1047,Z1047⟩,⟨Z1949,(R Z5674 u107 107),Z1949,Z1949⟩,⟨(R u121 Z3048 121),Z6708,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4467 u63 63) u127 127),Z7816,(R u7 Z316 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5277 u107 107) u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z5846 u63 63) u127 127),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3382,Z6892,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z575 76),(R Z4907 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1600 u87 87),(R (R Z5388 u90 90) u107 107),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u121 Z2542 121),Z6144,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,(R Z7130 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1770,(R Z5533 u107 107),Z1770,Z1770⟩,⟨Z2744,Z6416,Z2744,Z2744⟩,⟨Z3827,(R Z7400 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4260 u90 90),(R Z7686 u85 85),(R u65 Z71 65)⟩,⟨(R Z1123 u85 85),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u7 Z1996 7),(R Z5719 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3120 u122 122),Z6768,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4598 u107 107),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1373,Z5301,Z1373,Z1373⟩,⟨Z2316,Z5910,Z2316,Z2316⟩,⟨Z3430,Z6923,Z3430,Z3430⟩⟩,⟨⟨Z605,Z4931,Z605,Z605⟩,⟨Z1643,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1643,Z1643⟩,⟨(R Z2608 u122 122),Z6220,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3644,Z7202,Z3644,Z3644⟩⟩,⟨⟨Z875,(R Z5047 u117 117),Z875,Z875⟩,⟨(R u40 Z1819 40),(R Z5573 u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u56 Z2826 56),(R (R Z6488 u52 52) u85 85),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3864,(R Z7464 u80 80),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4068,Z7515,(R u1 Z11 1)⟩,⟨Z922,(R (R Z5082 u84 84) u90 90),Z922,Z922⟩,⟨(R Z1866 u104 104),(R (R Z5607 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2942 57),(R Z6548 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z190 u84 84),Z4327,(R Z7738 u28 28),(R Z190 u84 84)⟩,⟨(R u56 Z1195 56),Z5220,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u57 Z2099 57),(R (R Z5790 u107 107) u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3306 126),Z6835,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4670 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1459,(R Z5338 u90 90),Z1459,Z1459⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6024 u52 52),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3509,(R Z6997 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z657,Z4968,Z657,Z657⟩,⟨(R u65 Z1701 65),Z5458,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,(R Z6300 u80 80),Z2649,Z2649⟩,⟨Z3729,Z7258,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4162 u84 84),(R Z7586 u52 52),(R u65 Z27 65)⟩,⟨Z973,(R (R Z5118 u84 84) u107 107),Z973,Z973⟩,⟨(R Z1919 u109 109),(R (R Z5646 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6620,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z289,Z4393,(R (R Z7768 u28 28) u52 52),Z289⟩,⟨(R u57 Z1242 57),(R Z5250 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2198,Z2198⟩,⟨Z3341,(R Z6867 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4716 u117 117),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u126 Z1546 126),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z6087,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3563,(R Z7076 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z746 71),(R Z4998 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1746 106),(R (R Z5498 u63 63) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2713 u120 120),Z6368,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3783,Z7321,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4221 u109 109),Z7627,(R u1 Z43 1)⟩,⟨Z1079,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1079,Z1079⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R (R Z5686 u63 63) u109 109) u127 127),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6733 u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4490,(R Z7830 u52 52),(R u71 Z320 71)⟩,⟨Z1355,(R Z5283 u107 107),Z1355,Z1355⟩,⟨(R u106 Z2282 106),(R Z5853 u117 117),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3388,Z6897,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4913 u84 84) u109 109),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5395 u90 90) u109 109),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2567,Z6168,Z2567,Z2567⟩,⟨Z3615,Z7148,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5032 u109 109) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z5538 u117 117),Z1788,Z1788⟩,⟨(R u62 Z2780 62),Z6436,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3832,(R (R Z7413 u28 28) u80 80),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4284 u90 90) u109 109),(R Z7693 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u85 85),(R Z5194 u90 90),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u71 Z2019 71),(R Z5726 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6795,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1377,(R Z5308 u117 117),Z1377,Z1377⟩,⟨(R u62 Z2356 62),Z5956,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,(R Z6940 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R Z620 u15 15),(R Z4939 u90 90),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1655 u80 80),(R Z5423 u109 109),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2613,(R Z6236 u80 80),Z2613,Z2613⟩,⟨Z3651,(R Z7217 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z879,(R (R Z5057 u84 84) u90 90),Z879,Z879⟩,⟨(R u40 Z1825 40),(R (R Z5580 u63 63) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u56 Z2832 56),Z6500,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3874,(R Z7473 u80 80),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4100,(R Z7520 u52 52),(R u1 Z15 1)⟩,⟨Z938,(R (R Z5093 u84 84) u107 107),Z938,Z938⟩,⟨(R Z1870 u104 104),(R Z5625 u109 109),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2947 57),(R Z6559 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4342,(R Z7745 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1200 56),(R Z5227 u109 109),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5798 u107 107) u117 117),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3319,(R Z6840 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),(R Z4679 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R (R Z5343 u90 90) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,Z6032,Z2454,Z2454⟩,⟨Z3519,Z7021,Z3519,Z3519⟩⟩,⟨⟨Z667,(R (R Z4978 u63 63) u127 127),Z667,Z667⟩,⟨Z1712,(R Z5474 u107 107),Z1712,Z1712⟩,⟨Z2657,(R Z6316 u80 80),Z2657,Z2657⟩,⟨Z3735,Z7274,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4175 u84 84) u117 117),(R Z7590 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5123 u84 84) u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5654 u107 107),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3018,(R Z6648 u52 52),Z3018,Z3018⟩⟩,⟨⟨Z293,(R Z4408 u117 117),Z7791,Z293⟩,⟨(R u121 Z1276 121),(R (R Z5257 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R (R Z5828 u109 109) u117 117),Z2210,Z2210⟩,⟨Z3355,Z6884,Z3355,Z3355⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R (R Z4720 u63 63) u117 117) u127 127),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1558,(R Z5367 u90 90),Z1558,Z1558⟩,⟨(R u57 Z2512 57),Z6108,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z7100,Z3570,Z3570⟩⟩,⟨⟨(R Z754 u80 80),Z5005,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u106 Z1753 106),(R Z5513 u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6392,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3801,(R Z7332 u85 85),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4231,(R Z7634 u85 85),(R u65 Z63 65)⟩,⟨(R Z1098 u30 30),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5692 u63 63) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3104,Z6744,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4510 u63 63) u127 127),(R Z7851 u52 52),(R u71 Z327 71)⟩,⟨Z1361,(R Z5290 u109 109),Z1361,Z1361⟩,⟨(R u76 Z2286 76),(R (R Z5862 u63 63) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3415,Z6901,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5401 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u52 52),Z6184,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3620,Z7157,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),Z5037,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R Z5552 u107 107),Z1794,Z1794⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6452 u85 85),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3839,(R Z7437 u80 80),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4294 u90 90),Z7698,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5200 u90 90) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2024 u104 104),Z5732,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 Z3181 62),Z6802,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4628 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1387,(R Z5314 u90 90),Z1387,Z1387⟩,⟨(R u62 Z2368 62),(R Z5972 u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3458,(R Z6949 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z626,(R (R Z4944 u90 90) u109 109),Z626,Z626⟩,⟨Z1659,(R Z5427 u117 117),Z1659,Z1659⟩,⟨Z2632,(R Z6248 u85 85),Z2632,Z2632⟩,⟨Z3666,Z7224,Z3666,Z3666⟩⟩,⟨⟨Z884,(R Z5066 u84 84),Z884,Z884⟩,⟨(R u40 Z1836 40),(R Z5589 u107 107),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6508,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3878,(R (R Z7486 u52 52) u80 80),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4120 u63 63) u127 127),Z7548,(R u65 Z19 65)⟩,⟨Z943,(R (R Z5098 u84 84) u117 117),Z943,Z943⟩,⟨Z1877,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1877,Z1877⟩,⟨(R u121 Z2956 121),Z6572,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,(R Z4355 u117 117),(R (R Z7752 u28 28) u52 52),Z247⟩,⟨Z1222,(R Z5239 u109 109),Z1222,Z1222⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3323,(R Z6845 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z457,Z4687,Z457,Z457⟩,⟨(R Z1497 u85 85),(R Z5347 u90 90),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u40 Z2463 40),Z6048,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3528,(R Z7038 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z683,(R Z4983 u109 109),Z683,Z683⟩,⟨Z1735,(R Z5482 u109 109),Z1735,Z1735⟩,⟨Z2662,(R Z6340 u80 80),Z2662,Z2662⟩,⟨Z3754,(R Z7288 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z7595 u28 28) u52 52),Z35⟩,⟨Z1032,(R (R Z5140 u84 84) u109 109),Z1032,Z1032⟩,⟨(R u40 Z1928 40),(R Z5659 u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z3032 57),(R Z6668 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z297,(R Z4434 u107 107),(R Z7806 u52 52),Z297⟩,⟨(R Z1282 u90 90),Z5262,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2250,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2250,Z2250⟩,⟨Z3373,Z6888,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4732 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1578 u15 15) u63 63),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨(R u57 Z2521 57),(R Z6124 u85 85),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3591,Z7124,Z3591,Z3591⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R Z5011 u63 63) u127 127),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1757,Z5521,Z1757,Z1757⟩,⟨Z2732,Z6408,Z2732,Z2732⟩,⟨Z3820,(R Z7359 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4251 u63 63) u127 127),(R (R (R Z7650 u28 28) u52 52) u85 85),(R u65 Z67 65)⟩,⟨Z1113,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1113,Z1113⟩,⟨(R u7 Z1990 7),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3116,Z6753,Z3116,Z3116⟩⟩,⟨⟨Z334,(R (R Z4549 u63 63) u127 127),Z334,Z334⟩,⟨Z1368,Z5296,Z1368,Z1368⟩,⟨Z2304,Z5890,Z2304,Z2304⟩,⟨Z3424,Z6918,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z596 76),Z4926,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1634,(R Z5406 u90 90),Z1634,Z1634⟩,⟨Z2592,Z6200,Z2592,Z2592⟩,⟨Z3637,Z7174,Z3637,Z3637⟩⟩,⟨⟨(R Z859 u85 85),Z5042,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1815 u107 107),(R (R (R Z5565 u63 63) u109 109) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2815 126),(R Z6468 u85 85),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3860,(R (R Z7450 u28 28) u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z160,(R Z4307 u90 90),Z7714,Z160⟩,⟨(R u7 Z1145 7),(R Z5206 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5739 u117 117),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u126 Z3197 126),Z6811,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4644 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,(R (R Z5319 u90 90) u109 109),Z1393,Z1393⟩,⟨Z2406,Z5987,Z2406,Z2406⟩,⟨Z3472,(R Z6979 u85 85),Z3472,Z3472⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1672 1),Z5443,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,Z6264,Z2640,Z2640⟩,⟨Z3690,Z7241,Z3690,Z3690⟩⟩,⟨⟨Z909,(R (R (R Z5072 u63 63) u84 84) u127 127),Z909,Z909⟩,⟨Z1852,(R Z5594 u117 117),Z1852,Z1852⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6521,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z3939 u107 107),Z7492,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4057 u90 90),(R Z7512 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1860,Z5602,Z1860,Z1860⟩,⟨(R u57 Z2938 57),Z6532,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z166 u12 12),Z4319,(R Z7733 u28 28),(R Z166 u12 12)⟩,⟨Z1187,Z5215,Z1187,Z1187⟩,⟨Z2083,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2083,Z2083⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6830,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4650,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5332 u90 90) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2427 u15 15) u63 63),Z6004,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3501,Z6991,Z3501,Z3501⟩⟩,⟨⟨Z653,(R Z4962 u117 117),Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z5455 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,(R Z6288 u52 52),Z2646,Z2646⟩,⟨Z3716,(R Z7250 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4146 u84 84),(R Z7578 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5111 u84 84) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1894,Z5641,Z1894,Z1894⟩,⟨(R u121 Z2961 121),(R Z6596 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z270,Z4380,(R (R Z7764 u28 28) u52 52),Z270⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5246 u63 63) u127 127),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2193,(R Z5818 u109 109),Z2193,Z2193⟩,⟨Z3333,Z6859,Z3333,Z3333⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4706 u63 63) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u126 Z1536 126),(R (R Z5355 u90 90) u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6068,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3547,(R (R Z7070 u80 80) u85 85),Z3547,Z3547⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z4991,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1741,(R (R Z5493 u63 63) u127 127),Z1741,Z1741⟩,⟨Z2695,Z6359,Z2695,Z2695⟩,⟨Z3776,(R Z7308 u85 85),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4196,Z7604,(R u1 Z40 1)⟩,⟨Z1049,(R (R (R Z5157 u84 84) u107 107) u109 109),Z1049,Z1049⟩,⟨Z1957,(R (R Z5676 u107 107) u117 117),Z1957,Z1957⟩,⟨(R u121 Z3059 121),(R Z6712 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4469,(R Z7817 u52 52),(R (R u7 Z317 7) u15 15)⟩,⟨Z1341,(R Z5278 u107 107),Z1341,Z1341⟩,⟨(R u106 Z2279 106),(R Z5848 u117 117),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3384,Z6893,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z576 76),(R Z4908 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u121 Z2547 121),Z6148,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R (R Z7135 u28 28) u52 52),Z3611,Z3611⟩⟩,⟨⟨Z811,(R Z5029 u109 109),Z811,Z811⟩,⟨Z1773,(R Z5534 u109 109),Z1773,Z1773⟩,⟨Z2772,Z6420,Z2772,Z2772⟩,⟨Z3828,(R Z7403 u80 80),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z87,(R Z4264 u90 90),(R Z7689 u28 28),Z87⟩,⟨(R Z1124 u85 85),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u7 Z1997 7),(R (R Z5721 u107 107) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3121 u122 122),(R Z6779 u80 80),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4602 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1374,(R (R Z5302 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2318,Z5918,Z2318,Z2318⟩,⟨Z3441,(R (R Z6934 u80 80) u85 85),Z3441,Z3441⟩⟩,⟨⟨Z606,(R Z4933 u117 117),Z606,Z606⟩,⟨Z1650,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1650,Z1650⟩,⟨(R Z2610 u122 122),Z6224,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3645,(R Z7203 u85 85),Z3645,Z3645⟩⟩,⟨⟨Z876,(R (R Z5050 u63 63) u127 127),Z876,Z876⟩,⟨Z1820,Z5575,Z1820,Z1820⟩,⟨(R u56 Z2828 56),(R Z6492 u85 85),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3866,(R Z7465 u80 80),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4080,Z7516,(R u1 Z12 1)⟩,⟨Z924,(R (R Z5086 u84 84) u90 90),Z924,Z924⟩,⟨(R Z1867 u104 104),(R Z5618 u107 107),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2944 57),(R Z6553 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4328,(R (R Z7739 u28 28) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 Z1197 56),(R (R Z5221 u63 63) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2102 57),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6837 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4671 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1461,Z1461⟩,⟨(R (R Z2451 u109 109) u127 127),Z6028,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3512,(R (R Z6999 u28 28) u52 52),Z3512,Z3512⟩⟩,⟨⟨Z659,(R Z4971 u109 109),Z659,Z659⟩,⟨(R u65 Z1703 65),(R Z5460 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R (R Z6304 u80 80) u85 85),Z2651,Z2651⟩,⟨Z3730,Z7261,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4165 u84 84),Z7587,(R u65 Z28 65)⟩,⟨Z976,(R (R Z5119 u84 84) u109 109),Z976,Z976⟩,⟨(R Z1920 u117 117),(R Z5648 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6628,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z290,Z4396,Z7778,Z290⟩,⟨(R u57 Z1245 57),Z5251,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2200,(R (R Z5824 u109 109) u117 117),Z2200,Z2200⟩,⟨Z3351,Z6878,Z3351,Z3351⟩⟩,⟨⟨(R u106 Z484 106),(R (R (R Z4717 u63 63) u117 117) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1553,(R (R Z5364 u90 90) u107 107),Z1553,Z1553⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z6092,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨Z3564,Z7084,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5001 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1749 106),(R (R Z5502 u63 63) u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6372,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3784,(R Z7322 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4224 u109 109),(R Z7630 u52 52),(R u1 Z44 1)⟩,⟨Z1082,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z1082,Z1082⟩,⟨(R Z1975 u110 110),Z5687,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6738 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4494,Z7837,(R u71 Z322 71)⟩,⟨Z1358,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1358,Z1358⟩,⟨(R u106 (R u76 Z2283 76) 106),(R (R Z5856 u63 63) u127 127),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3390,Z6898,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z586 76),(R Z4914 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1606,(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),Z1606,Z1606⟩,⟨Z2570,Z6172,Z2570,Z2570⟩,⟨Z3616,Z7152,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z825 1),(R Z5034 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1790,Z5540,Z1790,Z1790⟩,⟨(R u62 Z2781 62),Z6440,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,(R (R Z7423 u80 80) u85 85),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4289 u90 90),(R Z7694 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,(R Z5195 u90 90),Z1128,Z1128⟩,⟨(R u71 Z2021 71),(R (R Z5728 u109 109) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1381,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1381,Z1381⟩,⟨(R u62 Z2358 62),Z5960,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3447,(R Z6943 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R Z621 u15 15),(R Z4940 u90 90),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1656 u80 80),Z5424,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2625,Z6240,Z2625,Z2625⟩,⟨Z3661,Z7218,Z3661,Z3661⟩⟩,⟨⟨Z880,(R Z5058 u84 84),Z880,Z880⟩,⟨Z1827,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1827,Z1827⟩,⟨Z2837,Z6503,Z2837,Z2837⟩,⟨Z3875,(R Z7475 u80 80),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4108 u117 117),(R Z7527 u28 28),(R u1 Z16 1)⟩,⟨Z940,(R Z5095 u84 84),Z940,Z940⟩,⟨Z1871,(R Z5626 u109 109),Z1871,Z1871⟩,⟨(R u57 Z2948 57),(R Z6560 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4346,(R (R Z7746 u28 28) u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1201 56),(R Z5231 u117 117),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u106 Z2164 106),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3320,(R Z6841 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z431 65),(R Z4680 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R (R Z5344 u90 90) u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u40 Z2456 40),Z6036,(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3521,Z7031,Z3521,Z3521⟩⟩,⟨⟨Z670,Z4979,Z670,Z670⟩,⟨Z1718,(R Z5475 u107 107),Z1718,Z1718⟩,⟨Z2658,(R Z6324 u80 80),Z2658,Z2658⟩,⟨Z3737,(R Z7276 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4176 u84 84) u117 117),(R Z7591 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5125 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1924,(R Z5655 u109 109),Z1924,Z1924⟩,⟨(R u57 Z3020 57),Z6652,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,(R (R Z4419 u63 63) u127 127),(R Z7796 u52 52),Z294⟩,⟨(R u121 Z1277 121),(R Z5259 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2242,Z2242⟩,⟨Z3357,Z6885,Z3357,Z3357⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R Z4729 u63 63) u127 127),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1564,(R Z5368 u90 90),Z1564,Z1564⟩,⟨(R u57 Z2515 57),(R Z6112 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3572,(R Z7107 u85 85),Z3572,Z3572⟩⟩,⟨⟨Z772,Z5006,Z772,Z772⟩,⟨Z1754,Z5514,Z1754,Z1754⟩,⟨Z2723,Z6400,Z2723,Z2723⟩,⟨Z3803,(R (R Z7333 u28 28) u85 85),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4239 u117 117),(R Z7636 u85 85),(R u65 Z64 65)⟩,⟨(R Z1100 u30 30),(R Z5172 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5694 u117 117),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3105,Z6745,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z329 71),(R Z4524 u109 109),(R Z7852 u52 52),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2287 76),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3417,(R Z6902 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4921 u90 90),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2585,(R Z6188 u85 85),Z2585,Z2585⟩,⟨Z3632,(R Z7168 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z845 65),(R Z5038 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1797,Z1797⟩,⟨(R u62 Z2789 62),(R (R Z6456 u28 28) u85 85),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3854,(R (R Z7442 u52 52) u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4296 u90 90),Z7701,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5201 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2035 40),(R Z5734 u117 117),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u62 Z3191 62),(R Z6804 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4635 u109 109) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,(R Z5315 u90 90),Z1389,Z1389⟩,⟨(R Z2370 u42 42),Z5976,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3469,Z6953,Z3469,Z3469⟩⟩,⟨⟨Z628,(R Z4945 u90 90),Z628,Z628⟩,⟨(R u1 Z1663 1),(R (R Z5430 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2633,Z6252,Z2633,Z2633⟩,⟨Z3670,(R Z7227 u85 85),Z3670,Z3670⟩⟩,⟨⟨Z885,(R Z5067 u84 84),Z885,Z885⟩,⟨Z1846,Z5591,Z1846,Z1846⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6512,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3879,(R Z7489 u85 85),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4124 u84 84),Z7561,(R u65 Z20 65)⟩,⟨Z958,(R Z5100 u84 84),Z958,Z958⟩,⟨Z1879,Z5632,Z1879,Z1879⟩,⟨(R u121 Z2957 121),Z6576,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z264,(R Z4356 u117 117),(R Z7753 u28 28),Z264⟩,⟨(R (R Z1229 u84 84) u87 87),Z5240,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3324,(R (R Z6846 u28 28) u52 52),Z3324,Z3324⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4690 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1498 u85 85),(R Z5350 u90 90),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u40 Z2465 40),Z6052,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3530,Z7042,Z3530,Z3530⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4984,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1736 u42 42),(R (R Z5484 u109 109) u117 117),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2663,(R Z6348 u80 80),Z2663,Z2663⟩,⟨Z3756,(R Z7294 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7596 u28 28),(R u1 Z36 1)⟩,⟨Z1038,(R Z5141 u84 84),Z1038,Z1038⟩,⟨(R u40 Z1935 40),Z5661,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u57 Z3033 57),Z6672,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z298,Z4450,Z7812,Z298⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5264 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2259,(R Z5839 u117 117),Z2259,Z2259⟩,⟨Z3375,(R Z6889 u85 85),Z3375,Z3375⟩⟩,⟨⟨Z531,(R Z4904 u84 84),Z531,Z531⟩,⟨(R (R Z1579 u15 15) u63 63),(R (R (R Z5382 u90 90) u107 107) u109 109),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨(R u57 Z2524 57),Z6128,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3594,(R Z7126 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R (R Z781 u12 12) u15 15),(R (R Z5021 u107 107) u109 109),(R (R Z781 u12 12) u15 15),(R (R Z781 u12 12) u15 15)⟩,⟨(R u106 Z1758 106),(R Z5524 u109 109),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2735,(R Z6409 u28 28),Z2735,Z2735⟩,⟨Z3823,(R (R Z7360 u28 28) u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4252 u63 63) u127 127),(R (R Z7665 u52 52) u85 85),(R u65 Z68 65)⟩,⟨Z1114,(R Z5178 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R (R Z5707 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3117,Z6757,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4551 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,(R (R Z5297 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2308,(R Z5894 u80 80),Z2308,Z2308⟩,⟨Z3425,Z6919,Z3425,Z3425⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4928 u107 107),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1637,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1637,Z1637⟩,⟨Z2596,Z6204,Z2596,Z2596⟩,⟨Z3639,Z7175,Z3639,Z3639⟩⟩,⟨⟨Z864,(R Z5043 u117 117),Z864,Z864⟩,⟨(R Z1816 u107 107),Z5566,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2816 126),(R Z6472 u85 85),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3861,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4310 u63 63) u90 90) u127 127),Z7717,(R Z162 u12 12)⟩,⟨(R u7 Z1146 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5741,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u126 Z3199 126),Z6814,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1426 76),(R Z5320 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2412,Z5988,Z2412,Z2412⟩,⟨Z3489,(R Z6981 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R Z649 u109 109),Z4955,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u1 Z1675 1),(R Z5445 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2642,Z6268,Z2642,Z2642⟩,⟨Z3691,Z7242,Z3691,Z3691⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5073 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1853,(R (R Z5597 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u56 (R u40 Z2881 40) 56),Z6524,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,⟨Z3947,Z7493,Z3947,Z3947⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4060 u90 90),Z7513,(R u1 Z7 1)⟩,⟨Z917,(R (R (R Z5080 u84 84) u90 90) u109 109),Z917,Z917⟩,⟨Z1864,(R Z5604 u117 117),Z1864,Z1864⟩,⟨(R u57 Z2939 57),(R Z6536 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z182 76),Z4322,(R Z7734 u28 28),(R u76 Z182 76)⟩,⟨(R u56 Z1191 56),Z5216,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2095 57),(R (R Z5752 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3302 126),Z6831,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4654,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z5333 u90 90),Z1447,Z1447⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6008,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3503,(R Z6993 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z654,(R (R Z4965 u63 63) u127 127),Z654,Z654⟩,⟨(R u65 Z1698 65),(R Z5456 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,Z6292,Z2647,Z2647⟩,⟨Z3725,(R Z7254 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4154 u84 84) u107 107),Z7580,(R u65 Z25 65)⟩,⟨(R Z969 u87 87),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1895,(R (R Z5642 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u121 Z2962 121),Z6600,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,(R Z4388 u107 107),(R Z7765 u28 28),Z287⟩,⟨Z1235,Z5247,Z1235,Z1235⟩,⟨Z2194,(R (R Z5819 u109 109) u117 117),Z2194,Z2194⟩,⟨Z3335,(R Z6861 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4707 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1541 126),(R Z5356 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),Z6076,(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z3548,(R Z7073 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z742 71),(R Z4994 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1743 106),(R Z5495 u117 117),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2700,Z6360,Z2700,Z2700⟩,⟨Z3778,Z7309,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4200,Z7614,(R u1 Z41 1)⟩,⟨Z1076,(R (R Z5158 u84 84) u107 107),Z1076,Z1076⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z5679 u63 63) u107 107) u127 127),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6713,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4478 u107 107),Z7827,(R u71 Z318 71)⟩,⟨Z1352,(R Z5279 u107 107),Z1352,Z1352⟩,⟨(R u106 Z2280 106),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3385,Z6894,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z580 76),(R Z4910 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5390 u90 90) u109 109),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u121 Z2548 121),Z6156,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,Z7138,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),(R Z5030 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,Z5535,Z1779,Z1779⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6424,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3829,(R Z7405 u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z88,(R Z4266 u90 90),(R Z7690 u28 28),Z88⟩,⟨(R Z1125 u85 85),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u71 Z2016 71),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3123 u122 122),(R Z6786 u80 80),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4608 u107 107) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,(R Z5303 u117 117),Z1375,Z1375⟩,⟨Z2320,Z5930,Z2320,Z2320⟩,⟨Z3443,(R Z6935 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z609,(R Z4937 u90 90),Z609,Z609⟩,⟨(R Z1653 u80 80),Z5419,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2611 u122 122),(R Z6228 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3647,Z7204,Z3647,Z3647⟩⟩,⟨⟨Z877,(R (R (R Z5053 u63 63) u117 117) u127 127),Z877,Z877⟩,⟨Z1822,(R (R Z5576 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u56 Z2829 56),(R Z6495 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3868,(R Z7467 u80 80),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4092 u109 109),Z7518,(R u1 Z13 1)⟩,⟨Z926,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z926,Z926⟩,⟨Z1868,(R Z5619 u107 107),Z1868,Z1868⟩,⟨(R u57 Z2945 57),(R Z6555 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4334 u107 107),(R Z7741 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1198 56),Z5222,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2105 u42 42),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3317,Z6838,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4672 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,(R Z5340 u90 90),Z1464,Z1464⟩,⟨(R (R Z2452 u107 107) u127 127),Z6029,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3515,Z7012,Z3515,Z3515⟩⟩,⟨⟨Z663,Z4972,Z663,Z663⟩,⟨(R u65 Z1704 65),(R (R Z5463 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z6308 u80 80),Z2652,Z2652⟩,⟨Z3732,Z7262,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4166 u84 84),(R Z7588 u28 28),(R u65 Z29 65)⟩,⟨Z982,(R Z5120 u84 84),Z982,Z982⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6632,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z291,Z4400,Z7779,Z291⟩,⟨(R u57 Z1248 57),Z5252,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2206,(R Z5826 u109 109),Z2206,Z2206⟩,⟨Z3352,(R Z6879 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z493,(R (R (R Z4718 u63 63) u117 117) u127 127),Z493,Z493⟩,⟨Z1554,(R (R Z5365 u90 90) u109 109),Z1554,Z1554⟩,⟨Z2507,Z6100,Z2507,Z2507⟩,⟨Z3566,Z7088,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),(R Z5003 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1750,Z1750⟩,⟨(R (R Z2715 u84 84) u120 120),Z6376,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3786,Z7325,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4228,Z7631,(R u1 Z45 1)⟩,⟨Z1088,(R (R Z5165 u84 84) u109 109),Z1088,Z1088⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5689 u117 117),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6740,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4500 u117 117),(R Z7838 u52 52),(R u71 Z324 71)⟩,⟨Z1359,(R Z5285 u109 109),Z1359,Z1359⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z5858 u117 117),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3412,(R Z6899 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z587 76),(R Z4915 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1614,(R Z5397 u90 90),Z1614,Z1614⟩,⟨(R Z2581 u52 52),(R Z6176 u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3617,Z7154,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1791,(R (R Z5541 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6445,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3835,(R (R Z7433 u80 80) u85 85),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4290 u90 90),(R (R Z7695 u28 28) u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5197 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z5730 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6797,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1384,(R (R Z5312 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u62 Z2362 62),Z5964,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3451,(R Z6945 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z623 u15 15),(R Z4941 u90 90),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1657 u80 80),Z5425,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2629,Z6244,Z2629,Z2629⟩,⟨Z3663,Z7220,Z3663,Z3663⟩⟩,⟨⟨Z881,(R Z5059 u84 84),Z881,Z881⟩,⟨(R u40 Z1829 40),(R (R Z5586 u63 63) u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2851 u63 63),Z6504,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3876,(R Z7476 u80 80),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4118 u63 63) u127 127),(R Z7528 u28 28),(R u1 Z17 1)⟩,⟨Z941,(R Z5096 u84 84),Z941,Z941⟩,⟨Z1873,(R (R Z5628 u109 109) u117 117),Z1873,Z1873⟩,⟨(R u121 Z2954 121),(R (R Z6564 u28 28) u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4348,(R Z7750 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 Z1202 56),(R (R Z5234 u63 63) u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u106 Z2171 106),(R Z5802 u107 107),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3321,(R Z6842 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z440,Z4685,Z440,Z440⟩,⟨(R Z1495 u85 85),(R Z5345 u90 90),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u40 Z2459 40),Z6040,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3522,(R Z7032 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R Z676 u30 30),Z4980,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1724,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1724,Z1724⟩,⟨Z2660,(R Z6328 u80 80),Z2660,Z2660⟩,⟨Z3739,Z7277,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4184 u84 84),(R Z7593 u28 28),(R u65 Z33 65)⟩,⟨Z1025,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1025,Z1025⟩,⟨(R u40 Z1925 40),Z5656,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z3021 57),Z6660,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z295,(R (R Z4420 u63 63) u127 127),Z7799,Z295⟩,⟨(R u121 Z1279 121),(R Z5260 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2247,(R (R Z5833 u109 109) u117 117),Z2247,Z2247⟩,⟨Z3359,(R Z6886 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4730 u63 63) u127 127),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1574 u15 15),(R (R Z5369 u90 90) u117 117),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u57 Z2516 57),Z6116,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3579,(R Z7117 u85 85),Z3579,Z3579⟩⟩,⟨⟨Z774,Z5007,Z774,Z774⟩,⟨(R u106 Z1755 106),(R Z5517 u117 117),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2725,(R Z6404 u85 85),Z2725,Z2725⟩,⟨Z3805,(R Z7342 u85 85),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4240 u117 117),(R Z7639 u85 85),(R u65 Z65 65)⟩,⟨(R Z1101 u30 30),(R (R Z5174 u84 84) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5697 u63 63) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3114,Z6748,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z331 71),Z4528,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),Z5292,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2288 76),(R (R Z5868 u63 63) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3420,Z6906,Z3420,Z3420⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4922,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5403 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u52 52),Z6192,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3633,Z7171,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),Z5040,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),(R Z5559 u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2790 62),(R Z6460 u85 85),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3858,(R Z7443 u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4305 u90 90),(R Z7703 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5202 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z5736,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6807,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4636 u109 109) u117 117),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1390,(R Z5316 u90 90),Z1390,Z1390⟩,⟨Z2401,Z5980,Z2401,Z2401⟩,⟨Z3470,(R Z6961 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z631,(R Z4946 u90 90),Z631,Z631⟩,⟨(R u1 Z1666 1),Z5432,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),(R Z6256 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3675,(R Z7237 u85 85),Z3675,Z3675⟩⟩,⟨⟨Z887,(R (R Z5069 u84 84) u117 117),Z887,Z887⟩,⟨Z1847,Z5592,Z1847,Z1847⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6519,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3881,Z7490,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4128 u84 84) u90 90),(R (R Z7568 u28 28) u85 85),(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1885,(R Z5634 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2958 121),Z6580,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z267,Z4364,(R Z7755 u28 28),Z267⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5241,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3326,(R Z6847 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4691 u63 63) u127 127),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R Z1499 u85 85),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u40 Z2469 40),(R Z6056 u85 85),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3531,Z7055,Z3531,Z3531⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4985,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1738 u42 42),(R (R (R Z5487 u63 63) u109 109) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2664,Z6352,Z2664,Z2664⟩,⟨Z3762,(R (R Z7295 u80 80) u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4191 u90 90),Z7598,(R u1 Z37 1)⟩,⟨Z1044,(R (R Z5144 u84 84) u117 117),Z1044,Z1044⟩,⟨(R u40 Z1937 40),(R (R Z5662 u63 63) u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3034 57),Z6700,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4453 u117 117),(R Z7813 u52 52),(R u7 Z306 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5266,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2264 u12 12) u42 42),Z5841,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3376,Z6890,Z3376,Z3376⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4905 u84 84) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1580,(R (R Z5383 u90 90) u107 107),Z1580,Z1580⟩,⟨(R u121 Z2535 121),(R Z6132 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,Z7127,Z3596,Z3596⟩⟩,⟨⟨(R Z782 u15 15),(R Z5023 u107 107),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1761,Z5525,Z1761,Z1761⟩,⟨Z2738,(R Z6411 u28 28),Z2738,Z2738⟩,⟨Z3824,Z7392,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4254 u90 90),(R Z7672 u85 85),(R u65 Z69 65)⟩,⟨Z1115,(R (R Z5179 u84 84) u117 117),Z1115,Z1115⟩,⟨(R u7 Z1993 7),(R (R Z5717 u107 107) u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3118 u122 122),Z6760,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4594 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1370,Z5298,Z1370,Z1370⟩,⟨Z2310,Z5902,Z2310,Z2310⟩,⟨Z3427,(R Z6920 u85 85),Z3427,Z3427⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4929 u109 109),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1639,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1639,Z1639⟩,⟨Z2602,Z6208,Z2602,Z2602⟩,⟨Z3641,(R Z7191 u80 80),Z3641,Z3641⟩⟩,⟨⟨Z866,Z5045,Z866,Z866⟩,⟨(R Z1817 u107 107),(R Z5568 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2818 126),(R Z6480 u85 85),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3862,(R Z7457 u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7727,(R Z163 u12 12)⟩,⟨(R u7 Z1148 7),Z5208,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2045 40),(R (R Z5742 u63 63) u127 127),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u126 Z3201 126),(R Z6816 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1427,(R Z5321 u90 90),Z1427,Z1427⟩,⟨(R Z2423 u15 15),(R Z5992 u28 28),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3493,(R Z6982 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R Z650 u109 109),(R Z4958 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1689 65),Z5447,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2643,Z6272,Z2643,Z2643⟩,⟨Z3692,Z7244,Z3692,Z3692⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5074 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1854,(R Z5599 u107 107),Z1854,Z1854⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6527 u52 52),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,⟨(R (R Z3971 u63 63) u127 127),Z7494,(R (R Z3971 u63 63) u127 127),(R (R Z3971 u63 63) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40371 ok40371)
