import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s25851 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918820090991050763) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 102260219002934) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 15571026024) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 206716307161192) (lf 8191264204709729747014) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 90119) (lf 102263910203450) (lf 90119) (lf 90119)) (node (lf 106114751783085) (lf 9371981919621785370682) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765696389844702937114) (lf 8191210129628363997196) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3514795)) (node (node (lf 153933775577108) (lf 1138774) (lf 153933775577108) (lf 153933775577108)) (node (lf 140200686117039) (lf 16442900502) (lf 140200686117039) (lf 140200686117039)) (node (lf 9445746396616225063072) (lf 8560036930209727168534) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3408193)) (node (node (lf 12819095707) (lf 13690830872) (lf 12819095707) (lf 12819095707)) (node (lf 113812943986883) (lf 107762877497376) (lf 113812943986883) (lf 113812943986883)) (node (lf 7315497005) (lf 8560081973902582349860) (lf 7315497005) (lf 7315497005)) (lf 3539321))) (node (node (node (lf 1335443) (lf 837764092583575563) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 13422362678) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040730831) (lf 8191029985643268849676) (lf 16040730831) (lf 16040730831)) (lf 9445854497302812229816)) (node (node (lf 3288604689) (lf 105558888153099) (lf 3288604689) (lf 3288604689)) (node (lf 20669825044) (lf 918844280784126024) (lf 20669825044) (lf 20669825044)) (node (lf 15101305037) (lf 5682272796012252938260) (lf 15101305037) (lf 15101305037)) (lf 3375385)) (node (node (lf 8043492070650799079562) (lf 15033171979) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691421857) (lf 101166881923120) (lf 106115691421857) (lf 106115691421857)) (node (lf 108203214782563847118798886) (lf 7453223280784909303834) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440973)) (node (node (lf 106113677910173) (lf 16643981336) (lf 106113677910173) (lf 106113677910173)) (node (lf 119310502125765) (lf 96768163708966) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976913) (lf 972881984257245222) (lf 7449976913) (lf 7449976913)) (lf 9059893259))) (node (node (node (lf 1105927) (lf 1144008871808172043) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 139646433148982) (lf 103915460010125) (lf 103915460010125)) (node (lf 123159329751244) (lf 828750301761896460) (lf 123159329751244) (lf 123159329751244)) (lf 1810621)) (node (node (lf 14161207443) (lf 112155958018059) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 123158993305676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862863) (lf 828750302298767380) (lf 140202833862863) (lf 140202833862863)) (lf 3277089)) (node (node (lf 103914386186389) (lf 837755296490422296) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602263833815416992) (lf 104463537258516) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1908841) (lf 999900282681540634) (lf 1908841) (lf 1908841)) (lf 3473755)) (node (node (lf 12013838499) (lf 10469670940) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 130853695766576) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007667) (lf 972891880533131312) (lf 1007667) (lf 1007667)) (lf 109960223064088))) (node (node (node (lf 1155085) (lf 119852807667723) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 9371846811632964010042) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 8191120057635816423436) (lf 47834326425623) (lf 47834326425623)) (lf 1153061708313116862)) (node (node (lf 85771907383428) (lf 1106004) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559213) (lf 1144037459110920278) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212121) (lf 972885281584218132) (lf 123710025212121) (lf 123710025212121)) (lf 3506485)) (node (node (lf 8117414157133615890572) (lf 126450682740760) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734412161093) (lf 108861718052886) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040960227) (lf 891813892027105312) (lf 16040960227) (lf 16040960227)) (lf 3375473)) (node (node (lf 94569074278532) (lf 9150449846254446313516) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082829) (lf 14497120324) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023543) (lf 1044943977549987910) (lf 2023543) (lf 2023543)) (lf 1105944)))) (node (node (node (node (lf 1106053) (lf 85770967367708) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 12482723894) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 6051198665889813790732) (lf 5436465223) (lf 5436465223)) (node (lf 141303956300009) (lf 8781650087062056714310) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302667) (lf 981886982408585274) (lf 1302667) (lf 1302667)) (node (lf 12886352046) (lf 112163071557696) (lf 12886352046) (lf 12886352046)) (node (lf 121510733373595) (lf 8560181039900245147660) (lf 121510733373595) (lf 121510733373595)) (lf 3195149)) (node (node (lf 85232590831888008332066826) (lf 139646433148939) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299262110) (lf 16443326538) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1594330349826490402) (lf 936849887629803542) (lf 1594330349826490402) (lf 1594330349826490402)) (lf 3522881)) (node (node (lf 14966841503) (lf 688152) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 122056528871456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 1071957877390688292) (lf 1957999) (lf 1957999)) (lf 3391869))) (node (node (node (lf 1089541) (lf 94567328809004) (lf 1089541) (lf 1089541)) (node (lf 11068532857727317475340) (lf 1008918473160097846) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972615) (lf 6493947545257412608012) (lf 14966972615) (lf 14966972615)) (lf 1007675)) (node (node (lf 1543675923) (lf 12885426187) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 119860189937736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 6272568606372032331796) (lf 53332690034775) (lf 53332690034775)) (lf 3195163)) (node (node (lf 18143888236565) (lf 1144037459983581280) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 82472767504396) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726957799) (lf 828755800259641370) (lf 135805726957799) (lf 135805726957799)) (lf 3375445)) (node (node (lf 105563922088092) (lf 8043555121041219354652) (lf 105563922088092) (lf 105563922088092)) (node (lf 128107132035269) (lf 114360350015526) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449747505) (lf 8781587019075087368230) (lf 7449747505) (lf 7449747505)) (lf 85770966892568))) (node (node (node (lf 1237127) (lf 105562176487478) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 1035951066443415606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 6272640659568023879692) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902529118)) (node (node (lf 1220629) (lf 1008918473160097803) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 704596) (lf 103916399648923) (lf 103916399648923)) (node (lf 1144037465621479630) (lf 6125057704176870785044) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3244331)) (node (node (lf 88521223348365) (lf 1144000075715018776) (lf 88521223348365) (lf 88521223348365)) (node (lf 5570617411) (lf 114359142055956) (lf 5570617411) (lf 5570617411)) (node (lf 8121032807) (lf 8781559990880253329434) (lf 8121032807) (lf 8121032807)) (lf 3318163)) (node (node (lf 15235080355) (lf 119857237147676) (lf 15235080355) (lf 15235080355)) (node (lf 14698537163) (lf 13557497930) (lf 14698537163) (lf 14698537163)) (node (lf 2023669) (lf 882809992917844030) (lf 2023669) (lf 2023669)) (lf 9060384792))) (node (node (node (lf 81000834017453136398098442) (lf 1105974) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 8486421110491804434490) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672278) (lf 7674638245168773726220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249067201)) (node (node (lf 47832447049751) (lf 136348502523988) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 1144040757645852758) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 8560181044298291658772) (lf 123710025179297) (lf 123710025179297)) (lf 3424567)) (node (node (lf 4228128799) (lf 1008908577555300376) (lf 4228128799) (lf 4228128799)) (node (lf 112163609419970) (lf 122055857782806) (lf 112163609419970) (lf 112163609419970)) (node (lf 16040878283) (lf 7453340377673756033056) (lf 16040878283) (lf 16040878283)) (lf 3482023)) (node (node (lf 88859811120685952352403462) (lf 94563772039212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871693) (lf 114362497499206) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147447) (lf 999913478834339920) (lf 8121147447) (lf 8121147447)) (lf 136348502523928)))) (node (node (node (node (lf 1597573) (lf 981870486713761803) (lf 1597573) (lf 1597573)) (node (lf 11745452195) (lf 900825483422728246) (lf 11745452195) (lf 11745452195)) (node (lf 6375989323) (lf 7453151215494289850380) (lf 6375989323) (lf 6375989323)) (node (lf 136905775456441) (lf 8781695128555888640080) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433735) (lf 12483354682) (lf 1433735) (lf 1433735)) (node (lf 483379) (lf 119859653066816) (lf 483379) (lf 483379)) (node (lf 120410684874907) (lf 8781559983183671934988) (lf 120410684874907) (lf 120410684874907)) (lf 3244303)) (node (node (lf 102815008792731) (lf 14630871130) (lf 102815008792731) (lf 102815008792731)) (node (lf 1144019871287591070) (lf 675621316220600340) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1892455) (lf 1071957876451164182) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 53328528777241) (lf 704536) (lf 53328528777241) (lf 53328528777241)) (node (lf 1646665) (lf 12349374500) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 1071975469576732708) (lf 16040911055) (lf 16040911055)) (lf 3506557))) (node (node (node (lf 2483200005) (lf 981879286095626284) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059301) (lf 5772050486) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448841) (lf 7674539165976971395084) (lf 5436448841) (lf 5436448841)) (lf 2105581)) (node (node (lf 5570224147) (lf 109960223162440) (lf 5570224147) (lf 5570224147)) (node (lf 16644571321) (lf 139651399532616) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701911) (lf 972859992816402452) (lf 69825498701911) (lf 69825498701911)) (lf 3375389)) (node (node (lf 10477894764999764770828) (lf 16643981323) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115288670369) (lf 14496661516) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608413863) (lf 7674611231267590848538) (lf 128108608413863) (lf 128108608413863)) (lf 3490133)) (node (node (lf 123158188531868) (lf 10469425180) (lf 123158188531868) (lf 123158188531868)) (node (lf 1044949476249747652) (lf 130853024677926) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1657385143260479536) (lf 7453277332776530870314) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 94567328481304))) (node (node (node (lf 106507) (lf 112155286749195) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 17046683702) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 8191102043237306908684) (lf 14698569923) (lf 14698569923)) (lf 141304358887615)) (node (node (lf 5704458261) (lf 1144026463994478603) (lf 5704458261) (lf 5704458261)) (node (lf 855787295844221098) (lf 15033172052) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1144037465621381278) (lf 972867689397911572) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3391789)) (node (node (lf 121506840682637) (lf 1144008871808172056) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161584323) (lf 130851816718356) (lf 14161584323) (lf 14161584323)) (node (lf 860233) (lf 8781587012478017601562) (lf 860233) (lf 860233)) (lf 3490145)) (node (node (lf 1351717) (lf 139648446742556) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 15570763880) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 999903583229689918) (lf 2023651) (lf 2023651)) (lf 5771558923))) (node (node (node (lf 112711552966797) (lf 136348502523958) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 12482953274) (lf 12819226791) (lf 12819226791)) (node (lf 15034163400) (lf 8781442889593360089100) (lf 15034163400) (lf 15034163400)) (lf 1157564758855778496)) (node (node (lf 86871553228934) (lf 119855827861590) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956087) (lf 139652607492186) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709890896033) (lf 8560289130689348747284) (lf 123709890896033) (lf 123709890896033)) (lf 3440955)) (node (node (lf 4228112407) (lf 1008911876090232856) (lf 4228112407) (lf 4228112407)) (node (lf 112163609419908) (lf 108861986488346) (lf 112163609419908) (lf 112163609419908)) (node (lf 130857723248842) (lf 8781587015776552484896) (lf 130857723248842) (lf 130857723248842)) (lf 3424627)) (node (node (lf 126455515504774) (lf 1035922479141011500) (lf 126455515504774) (lf 126455515504774)) (node (lf 121510062301325) (lf 114362765934666) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798679) (lf 127557845844072) (lf 7986798679) (lf 7986798679)) (lf 774704900767711243)))) (node (node (node (node (lf 1597575) (lf 10470121500) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 12885426230) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7010438364923710062604) (lf 7449862223) (lf 7449862223)) (lf 141303956054201)) (node (node (lf 1695919) (lf 1144016568389681163) (lf 1695919) (lf 1695919)) (node (lf 102266595197074) (lf 136352327729216) (lf 102266595197074) (lf 102266595197074)) (node (lf 990912328639266970) (lf 1071975467966119948) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211543)) (node (node (lf 120409073885339) (lf 1144034161180262490) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028272) (lf 765696607303057434) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273252903) (lf 6272613645666841002010) (lf 57731273252903) (lf 57731273252903)) (lf 3457353)) (node (node (lf 53330676293649) (lf 15033171992) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729796874309) (lf 14496858148) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452495) (lf 909828290939273254) (lf 140203773452495) (lf 140203773452495)) (lf 3408255))) (node (node (node (lf 13221601413) (lf 11543085067) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 119852807929910) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 8781343810401557757964) (lf 123709085573325) (lf 123709085573325)) (lf 2007261)) (node (node (lf 12013707411) (lf 1117002667811340360) (lf 12013707411) (lf 12013707411)) (node (lf 16644571321) (lf 1008918473160179788) (lf 16644571321) (lf 16644571321)) (node (lf 105784551419033653416149022) (lf 828747003763834900) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490077)) (node (node (lf 88521223397517) (lf 1117019160485757030) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595545776) (lf 90169885884436) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8781695141208057757862) (lf 7453277323980437848090) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490135)) (node (node (lf 6644097059) (lf 8043645193033766928412) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 108863462883376) (lf 1663051) (lf 1663051)) (node (lf 1007735) (lf 118759605272624) (lf 1007735) (lf 1007735)) (lf 102258473893899))) (node (node (node (lf 1155211) (lf 9060401206) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 105565599039546) (lf 3154468903) (lf 3154468903)) (node (lf 186922681647124) (lf 7010528436916257636364) (lf 186922681647124) (lf 186922681647124)) (lf 140203773386943)) (node (node (lf 85771907383428) (lf 119855827861588) (lf 85771907383428) (lf 85771907383428)) (node (lf 855786745484361882) (lf 1144040757645852756) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556818512) (lf 972868788909555732) (lf 193520556818512) (lf 193520556818512)) (lf 3375413)) (node (node (lf 8117288054694580748428) (lf 5637586968) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235342531) (lf 91269531746326) (lf 15235342531) (lf 15235342531)) (node (lf 16644907238) (lf 972874287273082912) (lf 16644907238) (lf 16644907238)) (lf 3424615)) (node (node (lf 94569074278532) (lf 102266124582956) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388872717) (lf 14497071166) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 936856486981271620) (lf 1859763) (lf 1859763)) (lf 119856096296984))) (node (node (node (lf 918828892453707914) (lf 918836587625283642) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362477613) (lf 123157785346106) (lf 4362477613) (lf 4362477613)) (node (lf 1794139) (lf 1044936278015803404) (lf 1794139) (lf 1794139)) (lf 3293443)) (node (node (lf 86871553228934) (lf 123151745466379) (lf 86871553228934) (lf 86871553228934)) (node (lf 96114251522628260181950494) (lf 136354877866086) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8302034753247350751392) (lf 828753600967917590) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211583)) (node (node (lf 10805829783) (lf 918844280247222296) (lf 10805829783) (lf 10805829783)) (node (lf 56630687883331) (lf 91270202834976) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857051963562) (lf 8781695102167609573408) (lf 130857051963562) (lf 130857051963562)) (lf 3424633)) (node (node (lf 7046832167) (lf 139649520484396) (lf 7046832167) (lf 7046832167)) (node (lf 8707854109071898132676) (lf 130855440597066) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712130791) (lf 1071984267011932264) (lf 16712130791) (lf 16712130791)) (lf 837755296490422283))))) (node (node (node (node (node (lf 286739) (lf 85770967351324) (lf 286739) (lf 286739)) (node (lf 10994466657705893576714) (lf 102260353220662) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898083468) (lf 127558247841886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 206716307161192) (lf 8781560015069509140550) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 253963) (lf 102263641784378) (lf 253963) (lf 253963)) (node (lf 105564995961004) (lf 9372062984415078187066) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765696388194831515674) (lf 8191237151226128269324) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3547567)) (node (node (lf 1269787) (lf 126452897726550) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 10067337238) (lf 140200686117023) (lf 140200686117023)) (node (lf 1859683) (lf 855785094336987158) (lf 1859683) (lf 1859683)) (lf 3440961)) (node (node (lf 14966579355) (lf 1035940071326973976) (lf 14966579355) (lf 14966579355)) (node (lf 127007083520195) (lf 108862389141536) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941709) (lf 855785095276511268) (lf 1941709) (lf 1941709)) (lf 3187075))) (node (node (node (lf 1597587) (lf 864785690750451723) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 1144024264971190326) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893198023) (lf 8781325796003048243212) (lf 13893198023) (lf 13893198023)) (lf 9445854496202495295672)) (node (node (lf 5436088337) (lf 981890277923356683) (lf 5436088337) (lf 5436088337)) (node (lf 30239992635415) (lf 112163608428616) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101304989) (lf 5903633724897170210836) (lf 15101304989) (lf 15101304989)) (lf 3408153)) (node (node (lf 8043618172539944263818) (lf 1117015860944044043) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691389105) (lf 134705745166440) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777123) (lf 6272640667264605274138) (lf 131407277777123) (lf 131407277777123)) (lf 3457357)) (node (node (lf 123705863954589) (lf 17046683672) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107132035271) (lf 12349390886) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976881) (lf 972886382303821862) (lf 7449976881) (lf 7449976881)) (lf 85770966892555))) (node (node (node (lf 188423) (lf 102263641554998) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 1008926169741606966) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329751240) (lf 7010483400919983849484) (lf 123159329751240) (lf 123159329751240)) (lf 1153055660864929980)) (node (node (lf 12013756563) (lf 112159514869836) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 126457528238156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202833862815) (lf 7010483405318030360596) (lf 140202833862815) (lf 140202833862815)) (lf 3309863)) (node (node (lf 121506572230805) (lf 864776894657298456) (lf 121506572230805) (lf 121506572230805)) (node (lf 4765294659) (lf 107762072190996) (lf 4765294659) (lf 4765294659)) (node (lf 8121032807) (lf 7674701303260138422298) (lf 8121032807) (lf 8121032807)) (lf 3490139)) (node (node (lf 15235063971) (lf 1035913683047972892) (lf 15235063971) (lf 15235063971)) (node (lf 13758980291) (lf 12752191550) (lf 13758980291) (lf 13758980291)) (node (lf 811059) (lf 999917876343980080) (lf 811059) (lf 811059)) (lf 112159246352408))) (node (node (node (lf 42334217805837) (lf 119856096297014) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 918836584202731578) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 8560054939110678544396) (lf 52232641372183) (lf 52232641372183)) (lf 1148553160883421374)) (node (node (lf 10470203524) (lf 688139) (lf 10470203524) (lf 10470203524)) (node (lf 12953559197) (lf 15435874390) (lf 12953559197) (lf 12953559197)) (node (lf 123710025212113) (lf 7674737328758622568468) (lf 123710025212113) (lf 123710025212113)) (lf 3522869)) (node (node (lf 1302559) (lf 139646432886808) (lf 1302559) (lf 1302559)) (node (lf 11953832472922519257092) (lf 111060741341206) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040960203) (lf 936849888300892192) (lf 16040960203) (lf 16040960203)) (lf 3408241)) (node (node (lf 11544076420) (lf 109962706092076) (lf 11544076420) (lf 11544076420)) (node (lf 121509793849541) (lf 122058944790596) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523817079) (lf 1071965575314260038) (lf 8523817079) (lf 8523817079)) (lf 196619)))) (node (node (node (node (lf 1138821) (lf 85767678558219) (lf 1138821) (lf 1138821)) (node (lf 102815948431523) (lf 1035930175722176566) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 6124985642184786214924) (lf 6376005711) (lf 6376005711)) (node (lf 141303956299993) (lf 1044953874765250640) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1433739) (lf 981886979388424203) (lf 1433739) (lf 1433739)) (node (lf 12886352044) (lf 12885590080) (lf 12886352044) (lf 12886352044)) (node (lf 122610245066955) (lf 8781541968785162420236) (lf 122610245066955) (lf 122610245066955)) (lf 3293453)) (node (node (lf 85232590957989897477251082) (lf 1008926169741606923) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1144019871287689390) (lf 13556998218) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1892579) (lf 118759605059606) (lf 1892579) (lf 1892579)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 126450682986520) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035937878814244998) (lf 127554087092256) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735143) (lf 972881984123027492) (lf 8523735143) (lf 8523735143)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 94563771711499) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786243596) (lf 13690830902) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714439) (lf 828747003226963980) (lf 16040714439) (lf 16040714439)) (lf 1007725)) (node (node (lf 1812111379) (lf 1116998269764829248) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 123158724870216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034767) (lf 828744804740546580) (lf 53332690034767) (lf 53332690034767)) (lf 3244315)) (node (node (lf 18143888236557) (lf 15436144742) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744801) (lf 84671790792716) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777095) (lf 7010528444612839030810) (lf 131407277777095) (lf 131407277777095)) (lf 3391829)) (node (node (lf 123156108132508) (lf 94568469331996) (lf 123156108132508) (lf 123156108132508)) (node (lf 128107668906181) (lf 14496874534) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315726417) (lf 1044953871946678310) (lf 7315726417) (lf 7315726417)) (lf 85763786211339))) (node (node (node (lf 1368199) (lf 105557411676171) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 1144037459110920246) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 828753600296828940) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902529086)) (node (node (lf 5704425491) (lf 1008918476045942860) (lf 5704425491) (lf 5704425491)) (node (lf 105015911276699) (lf 126450683002964) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708908190) (lf 828752501322055700) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260715)) (node (node (lf 103914654638229) (lf 94563637493784) (lf 103914654638229) (lf 103914654638229)) (node (lf 6644359235) (lf 14496727060) (lf 6644359235) (lf 6644359235)) (node (lf 7047274569) (lf 972891879056736282) (lf 7047274569) (lf 7047274569)) (lf 3375457)) (node (node (lf 12013887651) (lf 123155772080156) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 13960151120) (lf 14698504387) (lf 14698504387)) (node (lf 2007267) (lf 891817192172601406) (lf 2007267) (lf 2007267)) (lf 5637341195))) (node (node (node (lf 95118293049477) (lf 442379) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 102260353433658) (lf 11745452199) (lf 11745452199)) (node (lf 12618104419007622332438) (lf 972874285930905612) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17249018081)) (node (node (lf 84022336846697872777953286) (lf 136347495596043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 123159932829786) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025113761) (lf 972891878654083092) (lf 123710025113761) (lf 123710025113761)) (lf 3522871)) (node (node (lf 6375612447) (lf 12482723864) (lf 6375612447) (lf 6375612447)) (node (lf 918844288368394372) (lf 127553416003606) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040878251) (lf 7674701306558673305632) (lf 16040878251) (lf 16040878251)) (lf 3506545)) (node (node (lf 95668720124038) (lf 981879282807242796) (lf 95668720124038) (lf 95668720124038)) (node (lf 121510062301381) (lf 14497136710) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800679) (lf 1044949475108126800) (lf 8523800679) (lf 8523800679)) (lf 136347495104523)))) (node (node (node (node (lf 1138823) (lf 1008892084880637963) (lf 1138823) (lf 1138823)) (node (lf 12550791339) (lf 918839882200645686) (lf 12550791339) (lf 12550791339)) (node (lf 7449731147) (lf 5682272791614206427148) (lf 7449731147) (lf 7449731147)) (node (lf 136905775325369) (lf 1044957173837004894) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695879) (lf 12482723851) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 123158187999296) (lf 3959873587) (lf 3959873587)) (node (lf 999920078253867210) (lf 972891878117212172) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260687)) (node (node (lf 120407194837147) (lf 1035947770123173978) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019321196232862) (lf 720657312494387220) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731273482311) (lf 7674728322658879438870) (lf 57731273482311) (lf 57731273482311)) (lf 3211591)) (node (node (lf 53330676293661) (lf 126450683002904) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453701) (lf 107763145932836) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911023) (lf 828759099599880230) (lf 16040911023) (lf 16040911023)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 1008900880973791243) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 688182) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 972862191302819852) (lf 6510223437) (lf 6510223437)) (lf 2105565)) (node (node (lf 5570256915) (lf 109960223178824) (lf 5570256915) (lf 5570256915)) (node (lf 16644571321) (lf 13690896460) (lf 16644571321) (lf 16644571321)) (node (lf 52232909938767) (lf 8559964871516177481748) (lf 52232909938767) (lf 52232909938767)) (lf 3391773)) (node (node (lf 1279039888305635340) (lf 16644137080) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197695665) (lf 82473304375316) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143297191) (lf 972870988335497242) (lf 131407143297191) (lf 131407143297191)) (lf 3539285)) (node (node (lf 2885984291) (lf 837755298235498524) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874296258756) (lf 111062083518506) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1657385143260282928) (lf 7453340383171314171946) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 9060139032))) (node (node (node (lf 221195) (lf 9060384822) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1144040757645852726) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 8560036924712169029644) (lf 14698569875) (lf 14698569875)) (lf 140204310388959)) (node (node (lf 5704491029) (lf 9060401236) (lf 5704491029) (lf 5704491029)) (node (lf 855787295844221082) (lf 15435874388) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144036915530023070) (lf 8560027921910960783380) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3457325)) (node (node (lf 103914386137229) (lf 102258474139672) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235326147) (lf 84672461881366) (lf 15235326147) (lf 15235326147)) (node (lf 8121032777) (lf 8781650062872800903194) (lf 8121032777) (lf 8121032777)) (lf 3514795)) (node (node (lf 303139) (lf 837764092583657516) (lf 303139) (lf 303139)) (node (lf 44535388921869) (lf 15973417070) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 1044939579503476798) (lf 2023635) (lf 2023635)) (lf 9328836632))) (node (node (node (lf 774704907278172292) (lf 139647037456438) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452263) (lf 1144016568389910586) (lf 16040452263) (lf 16040452263)) (node (lf 16644833497) (lf 882806691430170636) (lf 16644833497) (lf 16644833497)) (lf 3162371)) (node (node (lf 86871553228934) (lf 119852807929867) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823216705591) (lf 126458870415456) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345441489) (lf 5903651740395191353366) (lf 141302345441489) (lf 141302345441489)) (lf 3473723)) (node (node (lf 6375596055) (lf 12885426200) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 111061009776666) (lf 1630279) (lf 1630279)) (node (lf 130857723248810) (lf 999917875270238240) (lf 130857723248810) (lf 130857723248810)) (lf 3252619)) (node (node (lf 1035923583015338118) (lf 119858310889516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 14497169482) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798647) (lf 130856380727406) (lf 7986798647) (lf 7986798647)) (lf 774704907143184412)))) (node (node (node (node (lf 1204363) (lf 1116978478555529244) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 1035933474257109046) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 7231799293808627335180) (lf 14027448523) (lf 14027448523)) (lf 136904835801273)) (node (node (lf 927837191354269830) (lf 918839882200645643) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 3422855189) (lf 139650862661696) (lf 3422855189) (lf 3422855189)) (node (lf 15101305051) (lf 8560289126291302236172) (lf 15101305051) (lf 15101305051)) (lf 3227927)) (node (node (lf 120407194820755) (lf 1144034160575987723) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926223028256) (lf 909811795379175450) (lf 175926223028256) (lf 175926223028256)) (node (lf 56631493189671) (lf 828750302701420570) (lf 56631493189671) (lf 56631493189671)) (lf 3260747)) (node (node (lf 87045020344130017658339344) (lf 1035951066443415576) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12101532530700077023300) (lf 122056797306916) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 140203773452463) (lf 999900283486847014) (lf 140203773452463) (lf 140203773452463)) (lf 3441023))) (node (node (node (lf 11074183301) (lf 11543863340) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 123151745466422) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573321) (lf 6125039685380314759180) (lf 123709085573321) (lf 123709085573321)) (lf 2007229)) (node (node (lf 14161191059) (lf 1144024265575612488) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 13690912844) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 7010456383720266088468) (lf 123710025195727) (lf 123710025195727)) (lf 3522845)) (node (node (lf 103914654638235) (lf 1144040758250029158) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602264933595545760) (lf 91269397528596) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076843046387410583718) (lf 7674638252865355120666) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359067)) (node (node (lf 3422904355) (lf 105563585773596) (lf 3422904355) (lf 3422904355)) (node (lf 99739700883462732043010058) (lf 111062486171696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 1044936280431722544) (lf 974931) (lf 974931)) (lf 102263909990424))) (node (node (node (lf 1269899) (lf 5771804683) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 8486367067296275890234) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 7305676342096147333132) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1153061708850118878)) (node (node (lf 85771907383428) (lf 119852807913483) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559227) (lf 1008926169741606998) (lf 12953559227) (lf 12953559227)) (node (lf 193520556818464) (lf 8560036929110215540756) (lf 193520556818464) (lf 193520556818464)) (lf 3391797)) (node (node (lf 8117414157133615939732) (lf 5771804696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161633475) (lf 96767089967126) (lf 14161633475) (lf 14161633475)) (node (lf 15638249672) (lf 8560081971703559094304) (lf 15638249672) (lf 15638249672)) (lf 3211631)) (node (node (lf 11544076450) (lf 864785692227010604) (lf 11544076450) (lf 11544076450)) (node (lf 12249124497688531386380) (lf 108864805060676) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1728691) (lf 999906881764573252) (lf 1728691) (lf 1728691)) (lf 123154362794008))) (node (node (node (lf 139275) (lf 918836583665713163) (lf 139275) (lf 139275)) (node (lf 401453) (lf 126456320278586) (lf 401453) (lf 401453)) (node (lf 52232909840411) (lf 1071957875780075532) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 18143619768341) (lf 123154631229526) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405487) (lf 139653412798566) (lf 106115691405487) (lf 106115691405487)) (node (lf 9445746397716005191840) (lf 7305658333195195957270) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3277119)) (node (node (lf 12819112095) (lf 1008916274136809496) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 96767761055776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 828753601907441700) (lf 1941613) (lf 1941613)) (lf 3449251)) (node (node (lf 7046832165) (lf 864793387331960886) (lf 7046832165) (lf 7046832165)) (node (lf 8117504253868195217548) (lf 14497218640) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114783975) (lf 972886383914434622) (lf 17114783975) (lf 17114783975)) (lf 864776894657298443))))) (node (node (node (node (node (lf 548883) (lf 85767544340491) (lf 548883) (lf 548883)) (node (lf 10994520702000933650442) (lf 981886979388424246) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695823) (lf 130857453863016) (lf 1695823) (lf 1695823)) (node (lf 25233924214) (lf 8781587036667273412678) (lf 25233924214) (lf 25233924214))) (node (node (lf 385035) (lf 102260353220619) (lf 385035) (lf 385035)) (node (lf 11879694508) (lf 109964048269376) (lf 11879694508) (lf 11879694508)) (node (lf 122610379350219) (lf 7453376395475658784780) (lf 122610379350219) (lf 122610379350219)) (lf 3383707)) (node (node (lf 50031738724379) (lf 136348502523990) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866543) (lf 2007224) (lf 140200551866543) (lf 140200551866543)) (node (lf 6913024067) (lf 891813891356016662) (lf 6913024067) (lf 6913024067)) (lf 3473729)) (node (node (lf 12819095703) (lf 1144026463994478616) (lf 12819095703) (lf 12819095703)) (node (lf 127007486189767) (lf 111061412429856) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941677) (lf 999900283352629284) (lf 1941677) (lf 1941677)) (lf 3219847))) (node (node (node (lf 1597603) (lf 918828887084204043) (lf 1597603) (lf 1597603)) (node (lf 11068262641749675245580) (lf 112155823800374) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 6125012663782550487052) (lf 14966972619) (lf 14966972619)) (lf 1040507)) (node (node (lf 5436219409) (lf 1008911876090232843) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 13422461000) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 6051207677487115059220) (lf 14832738461) (lf 14832738461)) (lf 3424537)) (node (node (lf 8043618172539877081226) (lf 1144037459715145824) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389089) (lf 127557845344360) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608643271) (lf 7453232287984164061210) (lf 128108608643271) (lf 128108608643271)) (lf 3490125)) (node (node (lf 123708011454623) (lf 1144040757645852696) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107668906183) (lf 108862791794726) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944145) (lf 8191246172719034187814) (lf 7449944145) (lf 7449944145)) (lf 102263641554955))) (node (node (node (lf 319495) (lf 102258474139659) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 14630469686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123159329734856) (lf 7453205258689818394636) (lf 123159329734856) (lf 123159329734856)) (lf 2089087)) (node (node (lf 14161240211) (lf 981896874993221643) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 136353133035596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699612367) (lf 7453205263087864905748) (lf 140202699612367) (lf 140202699612367)) (lf 3457321)) (node (node (lf 103914386186381) (lf 10469212184) (lf 103914386186381) (lf 103914386186381)) (node (lf 6644342851) (lf 108861583835156) (lf 6644342851) (lf 6644342851)) (node (lf 7047274569) (lf 7453376403172240179226) (lf 7047274569) (lf 7047274569)) (lf 3539291)) (node (node (lf 11476983971) (lf 1144000075715477532) (lf 11476983971) (lf 11476983971)) (node (lf 14698520779) (lf 13154844740) (lf 14698520779) (lf 14698520779)) (node (lf 679987) (lf 1044953872617766960) (lf 679987) (lf 679987)) (lf 112155286503435))) (node (node (node (lf 80999653353768227677749252) (lf 123154362794038) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 918836584336949306) (lf 11879702695) (lf 11879702695)) (node (lf 65426780905495) (lf 8781415867995595816972) (lf 65426780905495) (lf 65426780905495)) (lf 17249067257)) (node (node (lf 30238650343447) (lf 1138772) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 16643981398) (lf 12684992669) (lf 12684992669)) (node (lf 123710025212065) (lf 972886381095862292) (lf 123710025212065) (lf 123710025212065)) (lf 3359031)) (node (node (lf 2214846491) (lf 864793387331960856) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342723) (lf 114359276273686) (lf 112713432342723) (lf 112713432342723)) (node (lf 16040960171) (lf 999900283084193824) (lf 16040960171) (lf 16040960171)) (lf 3441009)) (node (node (lf 1368103) (lf 8265060173910305767468) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 127556503011396) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147495) (lf 936859785516154954) (lf 8121147495) (lf 8121147495)) (lf 1138712)))) (node (node (node (node (lf 1204357) (lf 85771235803164) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 1116994970222805046) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 6272559594774731063308) (lf 7449747535) (lf 7449747535)) (node (lf 141303956299961) (lf 1071975472529522768) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1695883) (lf 1008908580172857402) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 12885606464) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 8191264172823892541452) (lf 122610245066907) (lf 122610245066907)) (lf 3162383)) (node (node (lf 85232590957989897410068490) (lf 1008926172627337306) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019871287689374) (lf 909804098797781004) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1859779) (lf 999900282413105174) (lf 1859779) (lf 1859779)) (lf 3178821)) (node (node (lf 1318945) (lf 139646433132568) (lf 1318945) (lf 1318945)) (node (lf 1035941177416278150) (lf 91270471270436) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13503584176538181550126) (lf 972891879727824932) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3441021))) (node (node (node (lf 2483134469) (lf 94567328825388) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 1035940071326974006) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 7010456379322219577356) (lf 16040845519) (lf 16040845519)) (lf 25502367852)) (node (node (lf 1812127763) (lf 1144019867529101376) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 126457259802696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 7305586274501646270484) (lf 69825498701915) (lf 69825498701915)) (lf 3277083)) (node (node (lf 15944730714125) (lf 15435874315) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 87970325725196) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777063) (lf 7305676349792728727578) (lf 131407277777063) (lf 131407277777063)) (lf 3424597)) (node (node (lf 1008911880453079196) (lf 837755296490635292) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128107668971721) (lf 122056931524646) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047094321) (lf 8560289140584953397286) (lf 7047094321) (lf 7047094321)) (lf 85771235328024))) (node (node (node (lf 1630343) (lf 109960223064118) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 15435874358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933443) (lf 7305658327697637818380) (lf 5704933443) (lf 5704933443)) (lf 14093884496544902398014)) (node (node (lf 1946361877) (lf 13690830855) (lf 1946361877) (lf 1946361877)) (node (lf 105015911211163) (lf 139646433149012) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621479582) (lf 7010501419716539875348) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3309867)) (node (node (lf 121506840682645) (lf 94563771711512) (lf 121506840682645) (lf 121506840682645)) (node (lf 13356277955) (lf 122055723565076) (lf 13356277955) (lf 13356277955)) (node (lf 8121032777) (lf 8191291202118238208026) (lf 8121032777) (lf 8121032777)) (lf 3408225)) (node (node (lf 15235113123) (lf 126454307012636) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 1769656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007251) (lf 936853188446388286) (lf 2007251) (lf 2007251)) (lf 9328820248))) (node (node (node (lf 112710479093893) (lf 1138742) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226795) (lf 12482936890) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930377) (lf 8191147079233580695564) (lf 136904298930377) (lf 136904298930377)) (lf 17249018049)) (node (node (lf 84023517438318590189256710) (lf 139647037456468) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244527) (lf 126458467762266) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709890961617) (lf 999917874464931860) (lf 123709890961617) (lf 123709890961617)) (lf 3359035)) (node (node (lf 2080595991) (lf 1144016568389681176) (lf 2080595991) (lf 2080595991)) (node (lf 109964384813188) (lf 87971265249306) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040681643) (lf 972891879459389472) (lf 16040681643) (lf 16040681643)) (lf 3359091)) (node (node (lf 1035923583015338118) (lf 11543412780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323589) (lf 122059079008326) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523800663) (lf 1071971072872398928) (lf 8523800663) (lf 8523800663)) (lf 139646432641031)))) (node (node (node (node (lf 1204359) (lf 10470088732) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 981890277923356726) (lf 12550758563) (lf 12550758563)) (node (lf 6375989319) (lf 6272568601973985820684) (lf 6375989319) (lf 6375989319)) (node (lf 141303956185305) (lf 1071984269159415912) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1433759) (lf 12483387450) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 8486511185782886891584) (lf 12550824099) (lf 12550824099)) (node (lf 999920078253867162) (lf 8191291194421656813580) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293455)) (node (node (lf 102814874558611) (lf 1117012563415990362) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 747680009770287126) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 972891878788300822) (lf 61029942616135) (lf 61029942616135)) (lf 3227975)) (node (node (lf 35736342700049) (lf 139646433148952) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729259987013) (lf 111061680865316) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718415) (lf 7453277330577507614758) (lf 17114718415) (lf 17114718415)) (lf 3359103))) (node (node (node (lf 10000375941) (lf 11543085063) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 126450682986550) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223433) (lf 8191048000041778364428) (lf 6510223433) (lf 6510223433)) (lf 2105533)) (node (node (lf 10134659219) (lf 13422362635) (lf 10134659219) (lf 10134659219)) (node (lf 2031801) (lf 1035940071327039564) (lf 2031801) (lf 2031801)) (node (lf 69825364451415) (lf 6125012668180596998164) (lf 69825364451415) (lf 69825364451415)) (lf 3440925)) (node (node (lf 1279038238836817932) (lf 17046757502) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197695649) (lf 84672327663636) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266394310) (lf 8191120065332397817882) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359063)) (node (node (lf 2886000675) (lf 102265050841116) (lf 2886000675) (lf 2886000675)) (node (lf 1044953874766045382) (lf 14496907306) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1657385142991847472) (lf 8191210146121038413866) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 9328574488))) (node (node (node (lf 352267) (lf 5637586955) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 1144050653250650166) (lf 4228259887) (lf 4228259887)) (node (lf 119860928987282) (lf 8781397853597086302220) (lf 119860928987282) (lf 119860928987282)) (lf 140204310388927)) (node (node (lf 5704425477) (lf 5772050443) (lf 5704425477) (lf 5704425477)) (node (lf 855787295844155546) (lf 16643981396) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1843297) (lf 6494001592850987663380) (lf 1843297) (lf 1843297)) (lf 3506477)) (node (node (lf 121506572181645) (lf 105557411676184) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624729795) (lf 87970996813846) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915977) (lf 7453277327278972731424) (lf 136904835915977) (lf 136904835915977)) (lf 3195235)) (node (node (lf 368677) (lf 94563771793452) (lf 368677) (lf 368677)) (node (lf 42336231399437) (lf 108864402407486) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 1071961177267748926) (lf 2023603) (lf 2023603)) (lf 119855827861528))) (node (node (node (lf 918820095354028164) (lf 139646432886795) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16040583343) (lf 119859250413626) (lf 16040583343) (lf 16040583343)) (node (lf 16644776136) (lf 909828289194442764) (lf 16644776136) (lf 16644776136)) (lf 3195139)) (node (node (lf 10134634630) (lf 119856096297046) (lf 10134634630) (lf 10134634630)) (node (lf 96111964126363120197550110) (lf 136354475212896) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709622460577) (lf 828750302432985110) (lf 123709622460577) (lf 123709622460577)) (lf 3506491)) (node (node (lf 6375858207) (lf 1035933474257109016) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 14496776218) (lf 47834058006599) (lf 47834058006599)) (node (lf 130857723052202) (lf 1044953871544025120) (lf 130857723052202) (lf 130857723052202)) (lf 3375481)) (node (node (lf 3288653861) (lf 123156845821996) (lf 3288653861) (lf 3288653861)) (node (lf 121509793800333) (lf 122059347443786) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986667575) (lf 1044957171689521246) (lf 7986667575) (lf 7986667575)) (lf 85770967105564)))) (node (node (node (node (lf 1335435) (lf 1144000075715018763) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 1116998268757737526) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 7453160222693544607756) (lf 14027448519) (lf 14027448519)) (lf 9445854497302812360920)) (node (node (lf 2214731789) (lf 105558753935371) (lf 2214731789) (lf 2214731789)) (node (lf 20669939748) (lf 9371981922920320254016) (lf 20669939748) (lf 20669939748)) (node (lf 14832853197) (lf 8781650055176219508748) (lf 14832853197) (lf 14832853197)) (lf 3277079)) (node (node (lf 120409073901723) (lf 1144034161448697946) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926222913568) (lf 1044925281758674980) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 7010483408616565243930) (lf 61029808136231) (lf 61029808136231)) (lf 3375437)) (node (node (lf 87046200935750735069642768) (lf 1144037459110920216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1477237857751474246) (lf 127554355527716) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1144045712428351662) (lf 1044936279760633894) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3506559))) (node (node (node (lf 13221666949) (lf 1116987274648551468) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511117) (lf 704566) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085556937) (lf 6272613637970259607564) (lf 123709085556937) (lf 123709085556937)) (lf 1941725)) (node (node (lf 10403111059) (lf 112155823800331) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 1035940071327055948) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862875) (lf 6125039689778361270292) (lf 140202833862875) (lf 140202833862875)) (lf 3178785)) (node (node (lf 121506840682651) (lf 1144050653854679160) (lf 121506840682651) (lf 121506840682651)) (node (lf 9445602264933595480224) (lf 96766955749396) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266164902) (lf 8191147086930162090010) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391835)) (node (node (lf 11208532131) (lf 109961632350236) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 14496956464) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 7453340386469849055280) (lf 974899) (lf 974899)) (lf 105562176487448))) (node (node (node (lf 1400971) (lf 9328836662) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 9150449853951027707962) (lf 4228243495) (lf 4228243495)) (node (lf 186922681532436) (lf 7453250294686092181516) (lf 186922681532436) (lf 186922681532436)) (lf 1153061708850118846)) (node (node (lf 10470203538) (lf 119856096297044) (lf 10470203538) (lf 10470203538)) (node (lf 12685107373) (lf 14630469718) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457250336) (lf 7453277320681902964756) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424565)) (node (node (lf 8117414157133615939724) (lf 123151745204248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235375299) (lf 12349259798) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093896) (lf 8781442900588476366880) (lf 136355080093896) (lf 136355080093896)) (lf 3285391)) (node (node (lf 94569074278532) (lf 8265006130714777223212) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082885) (lf 111063828348996) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108019663920054450) (lf 1071964475802632260) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 123151744958475))) (node (node (node (lf 253969) (lf 102263641767994) (lf 253969) (lf 253969)) (node (lf 4362477613) (lf 136351925076026) (lf 4362477613) (lf 4362477613)) (node (lf 12765696389844703002698) (lf 7305766414088694906892) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3449251)) (node (node (lf 1261025489527685140) (lf 1106006) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115691405471) (lf 139654620758136) (lf 106115691405471) (lf 106115691405471)) (node (lf 9445746397716005126304) (lf 7674593214670058078230) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3309887)) (node (node (lf 14966595743) (lf 13422362648) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 12349341728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893005) (lf 828759099465662500) (lf 893005) (lf 893005)) (lf 3473785)) (node (node (lf 1333122667527847972) (lf 900822184887795766) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 8707800064226900869260) (lf 127557308317776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654621749478) (lf 999917877283504190) (lf 139654621749478) (lf 139654621749478)) (lf 900805696441352220))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 85771235786780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 1008908577555300406) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 5534689831825006821388) (lf 5436465227) (lf 5436465227)) (node (lf 25233924200) (lf 8560289158177139441734) (lf 25233924200) (lf 25233924200))) (node (node (lf 81605370723245044590002182) (lf 102263910219834) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995961004) (lf 9371846814931498893376) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610379350171) (lf 8191246158425383026700) (lf 122610379350171) (lf 122610379350171)) (lf 3178765)) (node (node (lf 85231410240267290920763402) (lf 139647037456470) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866527) (lf 16443293766) (lf 140200551866527) (lf 140200551866527)) (node (lf 6913024035) (lf 909828289865531414) (lf 6913024035) (lf 6913024035)) (lf 3506497)) (node (node (lf 14966579351) (lf 5772050456) (lf 14966579351) (lf 14966579351)) (node (lf 927851487757353094) (lf 14496825376) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906480301) (lf 1044936279626416164) (lf 15906480301) (lf 15906480301)) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 94563637493771) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292748) (lf 112155958018102) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714443) (lf 6272586616372495335436) (lf 16040714443) (lf 16040714443)) (lf 1007707)) (node (node (lf 1204243) (lf 12886007872) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 13422477384) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 6124994653782087483412) (lf 1826911) (lf 1826911)) (lf 3490073)) (node (node (lf 1286173) (lf 1144037459110920203) (lf 1286173) (lf 1286173)) (node (lf 141300197744825) (lf 81373255860236) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108608643239) (lf 6494019610548032061466) (lf 128108608643239) (lf 128108608643239)) (lf 3539277)) (node (node (lf 123708011454621) (lf 774704903452196892) (lf 123708011454621) (lf 123708011454621)) (node (lf 119311039013061) (lf 111061815083046) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449944113) (lf 972891879862042662) (lf 7449944113) (lf 7449944113)) (lf 9060401163))) (node (node (node (lf 581639) (lf 102263909990454) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 15033172022) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 8781370831999322030092) (lf 1728595) (lf 1728595)) (lf 69826438225983)) (node (node (lf 7748434236364146507923) (lf 981896878281670732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124557991190806554) (lf 139651667968076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699612319) (lf 972865490374623252) (lf 140202699612319) (lf 140202699612319)) (lf 3195179)) (node (node (lf 121506572230797) (lf 1035913683047514136) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033746499) (lf 111060607123476) (lf 5033746499) (lf 5033746499)) (node (lf 860263) (lf 7674755346455666966554) (lf 860263) (lf 860263)) (lf 3244383)) (node (node (lf 12013854883) (lf 10469687324) (lf 12013854883) (lf 12013854883)) (node (lf 13893198019) (lf 13289062470) (lf 13893198019) (lf 13893198019)) (node (lf 13651140118577370775602) (lf 1071975470382039088) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 112159514787864))) (node (node (node (lf 81000834017446539126980612) (lf 123151745204235) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 112162668904506) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672326) (lf 7453277316283856453644) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17249067233)) (node (node (lf 47832447000599) (lf 126452897726548) (lf 47832447000599) (lf 47832447000599)) (node (lf 864795044787617948) (lf 17046683734) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025179345) (lf 8191246162823429537812) (lf 123710025179345) (lf 123710025179345)) (lf 3408183)) (node (node (lf 2214846487) (lf 102260219002904) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342661) (lf 14496743446) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906463915) (lf 1044936279357980704) (lf 15906463915) (lf 15906463915)) (lf 3457393)) (node (node (lf 6912663591) (lf 112161729380396) (lf 6912663591) (lf 6912663591)) (node (lf 112713566560397) (lf 111063962566726) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 118761215950928) (lf 8121147479) (lf 8121147479)) (lf 126452897726488)))) (node (node (node (node (lf 1335429) (lf 981870489734168604) (lf 1335429) (lf 1335429)) (node (lf 12550774955) (lf 1144016568389681206) (lf 12550774955) (lf 12550774955)) (node (lf 5302214727) (lf 7010429357724455305228) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456473) (lf 8781650092559614853200) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1302663) (lf 12482723847) (lf 1302663) (lf 1302663)) (node (lf 450611) (lf 8265123235300205346880) (lf 450611) (lf 450611)) (node (lf 122610245001371) (lf 8560199054298754662412) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 87421711769747) (lf 14630469643) (lf 87421711769747) (lf 87421711769747)) (node (lf 9371810785588751483038) (lf 1071933685383413772) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1859747) (lf 1044936278686892054) (lf 1859747) (lf 1859747)) (lf 3195205)) (node (node (lf 35736342732825) (lf 123151745466392) (lf 35736342732825) (lf 35736342732825)) (node (lf 1035941177349128326) (lf 96768029491236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718439) (lf 999917875538673700) (lf 17114718439) (lf 17114718439)) (lf 3473789))) (node (node (node (lf 4630618117) (lf 981879282806915083) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 1144026463994478646) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 7453178237092054122508) (lf 1712209) (lf 1712209)) (lf 2105589)) (node (node (lf 3422740499) (lf 1144019866924613643) (lf 3422740499) (lf 3422740499)) (node (lf 1573049) (lf 136352864600136) (lf 1573049) (lf 1573049)) (node (lf 53332690001999) (lf 7453160227091591118868) (lf 53332690001999) (lf 53332690001999)) (lf 3293467)) (node (node (lf 18143888187405) (lf 16644104312) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171361) (lf 111060070252556) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805324288167) (lf 7453250302382673575962) (lf 135805324288167) (lf 135805324288167)) (lf 3473749)) (node (node (lf 123158188531870) (lf 981870486713974812) (lf 123158188531870) (lf 123158188531870)) (node (lf 972891882211819716) (lf 127554489745446) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1657385143260479568) (lf 8781650069469870669862) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 94560952975371))) (node (node (node (lf 1138699) (lf 112159246352438) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 16643981366) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 7453232280287582666764) (lf 6107619411) (lf 6107619411)) (lf 141304358887647)) (node (node (lf 46731190542357) (lf 13690830859) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 14630469716) (lf 102816351084699) (lf 102816351084699)) (node (lf 9371954918371161129118) (lf 7453223277486374420500) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3375405)) (node (node (lf 103914654638221) (lf 11543085080) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624713411) (lf 127553281785876) (lf 13624713411) (lf 13624713411)) (node (lf 991337) (lf 8560226083593100328986) (lf 991337) (lf 991337)) (lf 3440993)) (node (node (lf 8338730055520019054755) (lf 136349911810076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 14899675230) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 118760007991358) (lf 2007219) (lf 2007219)) (lf 9060401176))) (node (node (node (lf 112711552835717) (lf 126452897726518) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 1144016568389894202) (lf 16040452267) (lf 16040452267)) (node (lf 136354476007624) (lf 8560081960708442816524) (lf 136354476007624) (lf 136354476007624)) (lf 17248821441)) (node (node (lf 84023517546408279781031942) (lf 139646433132555) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956091) (lf 136354072559706) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709890961569) (lf 1044953870738718740) (lf 123709890961569) (lf 123709890961569)) (lf 3391803)) (node (node (lf 4228112411) (lf 105558753935384) (lf 4228112411) (lf 4228112411)) (node (lf 112163408068740) (lf 107762474844186) (lf 112163408068740) (lf 112163408068740)) (node (lf 15235375275) (lf 8560226086891635212320) (lf 15235375275) (lf 15235375275)) (lf 3391859)) (node (node (lf 126455045701766) (lf 11543429164) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724033677) (lf 127556637229126) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800631) (lf 122060287705182) (lf 8523800631) (lf 8523800631)) (lf 139647037456408)))) (node (node (node (node (lf 1335431) (lf 10469212171) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 1008911876090232886) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 828744804203675660) (lf 7449731143) (lf 7449731143)) (node (lf 141303956185273) (lf 8781695136252470034526) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695903) (lf 1035930177937129530) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 126456722931776) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253801626) (lf 8781587004781436207116) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227925)) (node (node (lf 120407060603027) (lf 1117012562409111563) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 134702523662358) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 6125039693076896153626) (lf 61029942616103) (lf 61029942616103)) (lf 3408201)) (node (node (lf 53330676293657) (lf 14630469656) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874311) (lf 114360215797796) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718383) (lf 891813892429758502) (lf 17114718383) (lf 17114718383)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 11543830572) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 139646433132598) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858317001) (lf 8559982881516640485388) (lf 114912858317001) (lf 114912858317001)) (lf 2007277)) (node (node (lf 10403094675) (lf 13422911560) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 1144026463994544204) (lf 16644571321) (lf 16644571321)) (node (lf 69825364451407) (lf 6272586620770541846548) (lf 69825364451407) (lf 69825364451407)) (lf 3473693)) (node (node (lf 1279039888305586188) (lf 17046683659) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 7121298999747529801888) (lf 87970862596116) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266394278) (lf 8781415875692177211418) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424599)) (node (node (lf 3422871587) (lf 864776895999770652) (lf 3422871587) (lf 3422871587)) (node (lf 1044953874766045380) (lf 12349472816) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1657384043480219696) (lf 7674755355251759988778) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 102263641554968))) (node (node (node (lf 614411) (lf 9328820278) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 7379562422871689527354) (lf 7449485359) (lf 7449485359)) (node (lf 186922681647172) (lf 6494019602851450667020) (lf 186922681647172) (lf 186922681647172)) (lf 140204310257855)) (node (node (lf 83418980732527781374738436) (lf 9328836692) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 846779546229620890) (lf 17046683732) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332689952801) (lf 828753600833699860) (lf 53332689952801) (lf 53332689952801)) (lf 3522861)) (node (node (lf 6936696433977169445004) (lf 112155286749208) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161600707) (lf 90170020102166) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093896) (lf 7674638256163890004000) (lf 136355080093896) (lf 136355080093896)) (lf 3309923)) (node (node (lf 303109) (lf 11543167020) (lf 303109) (lf 303109)) (node (lf 59928820162629) (lf 111063425695806) (lf 59928820162629) (lf 59928820162629)) (node (lf 1859795) (lf 909834889216999492) (lf 1859795) (lf 1859795)) (lf 119852807421963))) (node (node (node (lf 918828891447050372) (lf 864793387331960843) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 8486484160886587736122) (lf 1450033) (lf 1450033)) (node (lf 136354476007624) (lf 936849886958714892) (lf 136354476007624) (lf 136354476007624)) (lf 3227907)) (node (node (lf 10604437638) (lf 123154362794070) (lf 10604437638) (lf 10604437638)) (node (lf 96114251527134608856825886) (lf 139653010145376) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9445746397716005191888) (lf 972865490508840982) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522875)) (node (node (lf 10805829787) (lf 1144019866924613656) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 90170691190816) (lf 56630687899719) (lf 56630687899719)) (node (lf 129757540335786) (lf 1071975469308297248) (lf 129757540335786) (lf 129757540335786)) (lf 3408249)) (node (node (lf 7046750245) (lf 136350985551916) (lf 7046750245) (lf 7046750245)) (node (lf 130305886822541) (lf 127556905664586) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114800375) (lf 1071978769453793374) (lf 17114800375) (lf 17114800375)) (lf 85765531074571)))) (node (node (node (node (lf 1597579) (lf 94561624227851) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 1144019866924613686) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 7674521151578461880332) (lf 14966989007) (lf 14966989007)) (lf 9445854497302812360888)) (node (node (lf 5435957261) (lf 105562176667712) (lf 5435957261) (lf 5435957261)) (node (lf 20669939732) (lf 9372062987713613070400) (lf 20669939732) (lf 20669939732)) (node (lf 14832853149) (lf 8781695091172493295628) (lf 14832853149) (lf 14832853149)) (lf 3293463)) (node (node (lf 6862900449933387776138) (lf 15033491552) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691421881) (lf 909820591472197674) (lf 106115691421881) (lf 106115691421881)) (node (lf 65427854647335) (lf 7453205266386399789082) (lf 65427854647335) (lf 65427854647335)) (lf 3391821)) (node (node (lf 87046201075363972919787536) (lf 15435874328) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 114912455614661) (lf 130852890460196) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976937) (lf 1071957877524906022) (lf 7449976937) (lf 7449976937)) (lf 3539327))) (node (node (node (lf 13221798021) (lf 1116987273641295883) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 136347495612470) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912791199944) (lf 6493974566855176880140) (lf 114912791199944) (lf 114912791199944)) (lf 1941693)) (node (node (lf 12013723795) (lf 112159514853452) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 119860458373196) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025195679) (lf 6272613642368306118676) (lf 123710025195679) (lf 123710025195679)) (lf 3211553)) (node (node (lf 86322065875085) (lf 774704900767711256) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933327044768) (lf 12349243412) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870067985174806694) (lf 936849887898239002) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440987)) (node (node (lf 11476967587) (lf 112160655638556) (lf 11476967587) (lf 11476967587)) (node (lf 13893214411) (lf 127555160834096) (lf 13893214411) (lf 13893214411)) (node (lf 1007699) (lf 972881984928333872) (lf 1007699) (lf 1007699)) (lf 105557411430411))) (node (node (node (lf 1663115) (lf 119855827861558) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 109963645616186) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470535) (lf 7674611223571009454092) (lf 52232641470535) (lf 52232641470535)) (lf 1153061708849987774)) (node (node (lf 10000416900) (lf 123154362794068) (lf 10000416900) (lf 10000416900)) (node (lf 12685107357) (lf 15033172054) (lf 12685107357) (lf 12685107357)) (node (lf 193520556703776) (lf 972881983049285652) (lf 193520556703776) (lf 193520556703776)) (lf 3473717)) (node (node (lf 8117414155484147122316) (lf 442392) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 107762206408726) (lf 1613893) (lf 1613893)) (node (lf 16644907208) (lf 882806692772347936) (lf 16644907208) (lf 16644907208)) (lf 3309935)) (node (node (lf 11074289796) (lf 105564659515436) (lf 11074289796) (lf 11074289796)) (node (lf 130306155323595) (lf 114362363281476) (lf 130306155323595) (lf 130306155323595)) (node (lf 2040053) (lf 999907981276201030) (lf 2040053) (lf 2040053)) (lf 123154631229464))) (node (node (node (lf 385041) (lf 102260219002891) (lf 385041) (lf 385041)) (node (lf 532529) (lf 139650460008506) (lf 532529) (lf 532529)) (node (lf 12765696389844703002650) (lf 7674701295563557027852) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3482023)) (node (node (lf 153933305790484) (lf 704523) (lf 153933305790484) (lf 153933305790484)) (node (lf 140200686117051) (lf 9933119508) (lf 140200686117051) (lf 140200686117051)) (node (lf 9445746397715736690848) (lf 972868789043773462) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3375425)) (node (node (lf 10671579287) (lf 1008918473160097816) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 104464342564896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 892973) (lf 972874287541518372) (lf 892973) (lf 892973)) (lf 3506553)) (node (node (lf 162734700625956) (lf 918836583665713206) (lf 162734700625956) (lf 162734700625956)) (node (lf 8707854109071898132620) (lf 14899937374) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2039929) (lf 1044953873557291070) (lf 2039929) (lf 2039929)) (lf 918820094950866972))))))
set_option maxRecDepth 524288 in
private def p25851 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5bc15e825d036a081436687490d5e029c66ecd5501e23c1c66e40f180a602ac0948106814f01240bc80f1001a029c7964f059e0a2eca7abc50d004d3cfe1f7843e9e4b1b7c369c7690da53c162598f25174e2dcc0248f3f1e0a2d1a79fc255036a02ac3548f3b82522e12796c0590d52049c03a8073035606a42c3866f09420b8432185cb0aed3c962598cc582f203de02480f6988b0124796415980a6029c05a8107025a33720abc1590c82055a37ec587048d1b1e05380b50d521b1c095812918211b1e622812d1989000602a82bd040a1b343a4868b0d52000403246a980aa05bc15e8f57020d000e02a86c10d7e1d743c286cb0d52000a34fc16f008a0a9479244b389662f5a086c053021912ce3638ba6867f12cc77080ef096e1a7c19f82f8896712d42598f3b05f11b1e37e8b7304ba014c0b78bb3057a06d410286c70f0a1be479f8bc9062a0aba1c7c04d071d04360868f578d5a081278cc4e902fa13426ccc2dd05a91ab678c86ac8dfb0a945b1433f8e921bf219bc33f0c6a0cda683cd99054a341a075c0a901f603aa7aac02306dd3d4e02d81831e9d1d9e02587669ea305e404d4ee59dca0812349c4290a7d021e34980869e73011479c4f4f883e026a76bced700cd3d3613482889da3049c0d440ed810e3b440764f4b81320a127a4c41f09a5000e1028003020d3d1e2548a729e7b3cf417b41f1809607c27a2c21905093d0e04a82848d1b1a340434f3b9e76021a3b7c78b0ede171a7a0c0e714e53cfe15e82f49e7b0c541444f3b8d261bee3ae86fa8d87021c361819e9dd7099c7754f39815a05b402a82bd054a041c792869b0d553b2e00380871d9619d279bc7490d9903e605a804901f13cd602480b51e593cce0df824a9e6302d47744f2f809203d2796c17901e53cae19182889e5317fc15a4ed79dae021a793c037046606fc0ec468f8d1e021a792c0ad01d53c8e22784a908fd3c060258f009e4302541444f1f84f20c7278ec2ef06313c6e3cc86ef8f161bba78cc75d0d953c5e30d82b89e2b00ec06f4f138d9a1d243454f1184720a0a787c26505113c363bc870283d709940f546038c063c2e31687770f161e22784c6df0d8b1da43624f0780923c1605a80f49e07112c75f46818d021cc2780c2650ecd39de73b84da9dff178c3014efd8472058277dc7990e7b1e2c39e4ef98d361b2277bc27f06311de63bd87788d2b1a540434ef58e721d4c3ce472b8f161caa756c291053d1bb618c8ead0dd919362f684b10c993bce148829c9de30a4c17982c08f2b1e5c3ca8eb89ddf0a4416086ed0f2e1dd43014eed8842026a775c18106253ba6024818501e13b9e1018ee5810e3b2c3634ee3812e02641894ee18086021c76880ee9dbf1e5c37646898f0a1a2276ec6850c993b6e3c286c69db3069c1a04ed78d1a1e0c34346918d22021a38ac7730e293b5602f8ed38836026a34ec69d010d1a6e3b9869a9da31a6c3b986908d3b1a4c34e80ea9d9f09c4766c04b03d51c463ae86ac8d7b1af43c187109d971e14347471b8d5a1d7438d4ec98142066c04386c39d921af2091c05b024519ee33d86c283c7099c14241db83b6003c0f1412580b602f40924ec98f061a323b3c1bd03d519fe33f87669d8f389c3004ec5809a0d341c54e7b8c961a163ca86850f0f1e1c3164e2980b60492186c5e31c510c2e186809506151bae21a854d1cf51a0e34186ea9d373a6c3764ec3838e07242ee4ec183ce33fa75fc4591d7b1cc430286818d021dfa75dc19109b53ae62f18e9c9d1f3a3c3764eb78eee1b6e3c586da8cfb1de433e870306313ad613b83189d67112422c4eb181321342757c1c3004d3ab634286fe9d571cb422c4ea98bde1932753c19706353a9637f86e58f2e1b92751c27f1c813a8626c8e9f8e561e2c3a64e9d8c4a193274dc7970db1397e14f86dd8c5a397c36e4e99893a190a74bc0e705553a5614781e705511dc63b885c68e5b1dec3964e938bee1972353c6810d4d3a463a187530de91cee3cb873a9d1f1e5c3ba4e8d834e1402745c67d0dd20aaa744c7290e6b1e5c39a4e878d6a3a163bd86dc9d0717d407384689c73172c71c4e8185c6190a73fc26d042d39f62c1849d078a0fe23b0c6250c9216bc3ca87970ec139ee3008e7989b239de3bc877b0e9d39d6332861e9ce717bc17882a89ce3112422b4e6f85fe0b4a721c3551c8539b65fd839717d539ae06c802103bd39a616e82d69ccf10a40c384ca9ccb19a4731c2e10c850e1e02683868d3b1d7434e40f9830e03e2730c08d0126009a72fc77b0f19070e0e081c30bb939760268423070d396e2fb84c89cb3013430e85f9071d395e0bc81a89cab10b404d4e5381761152728c4a107fd393e25084029c9b023c0d646238bbe188a725c5df0bee1882724c41f0885391e2af855b0bf217722abc5f70bf6155a722c2690b39390e02f8423079913360be81a9035619bc27286428993133404b84c89c8318b418c87890f161c0271fc5870b9a38f625282e50c8538ee2e68e3985c638de25286429c6b11f4719c62d0e761e5c3c34e31838a085a717c62d0da61da43c74e2d817603140ad4e2b8876026a714c6030c96389e3ba8e258f2e1e52711c5e70c09388606281209c3f17a43024e1d8afe09f42db4e1b8c520a4c17582be83e7071413581f29c33189c254844f08f9) (q (ReplayFast.packedGroup 6 0x2d1c15d80ab020d05be7828bc8816702cc347410b830a099c191830881670a0c76d82190405000e5b98ba704b206d402a8045005205bc11e8d690f222c2c5eb8b85057a1aa40008003040a02cc111819d0d963b6c388868f0f0e36c4085479182562e1211ec1b5047a2f5c3c88f39168e3cd45b1496984d20a0a255c269050908f60308259036a049c5eb8d55057a081436486cb0d361bec34f8d071cae2d8a0b7cba704b206d402a8045005205bc11e8d6917ae2cbc5c282bd1e720164001820516c606743658edb00921354388868f0216101423c84ab17ea061c733809b17ce09a420b8bf8847b05bc5d38259036a00a45eb8b2f057a1aa479c820501562d8c3658b4702f21bec0a48d07035105be0148ba704b206d402a8045024e3d6c0b78d6916122f5c5978b85057a01647af8129040a08f411f8b470d921b2c76d82d5006a1a6c37d868f00ea1a7c2028b630092026c0c38bf5081610645f88bf907e2392c32186450cce0bdc0c9896882df3d6c5d38259036a01540228bd7165e0af40b78059040a1b2476d869b0d1e1a7c2028b6300923d427adc127005209a47ad8b2f1eba3d7a6b4c16f02ca35a27afc12700e62e1401a8129168d3d6e0148f5b012a06a27aec23f0ae93d6e1988bc89eb305ec0d44d07862a0cc417a8f351a0d3cde133832905113cb60c483089e0b0c8c777c267051139d617e809a9cab099c0c48f4e8d1706243454e4b8b3a33762858576991f0d0c1bd4bbb8b0a093207ac185009203d235fc6890d7d1e5e1a8836c843b10b410e46ad88520e3a345c2751ca90e9e214838c86a7142c29d402980522f2210fc429070d087632c8f12805300a45dd40a78042037a052c21f19b900a605280a7174e0d4c0148b7280d30a4415f402997661e5c3568c8f0d5a00a40da816500a60284129804501f62cbc5a38bf3043a04ac017820317ba3b6c79b868f0d16037c034801b00460f3c1b583a71c962fc2356c1b504a61ab23cbc1b504a61ab4647804504a606d43cb46ad8d5a2cba647cb2f16c600ac7988b4697ef321428c8c8e8f2f02b402980a1165e08740958f0504051ab6050812b043a1e5a052c0a517750c9e20e838684a30a7436d8701063102965d980a7174e01140da80a503ea07e45ca8b0917ee00dc1a982510d5a1db45f981530c360ae41938e748483090c12086428d5b05541f8807484a32d1c777825116e62d1c09480ab0142015478286ac9dbb0c9c32140a5974e06d4022825100aa01640538b7317e20d4c0b280a51c963b72791c61b08e93c4e13a859c9c9710142058409081a2fd45f38bf9031201347254f0582ca1b2c76d87110d821a3c084819d080a11e425584d517ea3bc60c484ca9ddf03ec7188b629d533aa41844353814e2e141a98bc8869b0d341c74edd8d2a3cdc3564ed7802e0762356c27b0405041e08386ad040939d673a86429d5309d432d4e7f883a0e3a73ac2431cd70fcc03b42498b0a091a122c2490c7e091272ec5830c85396632c82750621392e13a809a9c63061407b4e21804203826d8c73b095611f21f7c3ef00ed36562c2824a99bb00b40d9879780ca3c4c1014353864a0aba1a8c35306a21772328c2750ca20c423c9c6651c951a1634286488f2304b43c2478f8f121e363a484d88f171c943c446f9840a3b6c37c478581561aa219fc175067d000612d80008f07014476b477b8c4a3b723b9c5e91ddd1aa612d86a88ee3177c72c476d807639aa075c16701d51da63148ef08ebf00ec0ec430d8c4a0c323acc6251d511206313848088fb189c23e410780a6041a033c05100cd080e02a82028213014c084437d808e0df2032c05100c90dee023837a86ff011c1bf410b80a6042a0f4c04503d103be02180ee8777015c1dd406980a201a2102c055040919263128648857f18a415f44838c4e120a23fc62708fd0b1e31482c6858b18a416242c38c520b0a160c6290581192e312864a8ea71dec3b847518ef61d6239bc77b0e6d1ba63bd86e88d4b1dec352471f8f161db2385c78b0e3d1b463c586d08d671e2c35946778ee619da34bc7730d2d1a363c1868c8ce71e0c33947098e161c2237bc70b0ded1b8e38586e28daf1c2c36b46bb8e161aea3a4c7530ea11d0e3a987428e731d4c39c47318ea61cc2392c7530e491ae63a986b88e471da439147198ed21c622e3c7970b8d14263a485088ebb1d243af46c18eba1b0233cc7850cf119d63c286748e1f1e14387462d8f2618b23c4c7910c591db63c4862c8eaf1e3c31647558f1a18b22e3c76d0b8d14263ab85088cf31d5428440078cf2001a33bc677000d19d633a80068ce719cc00342f5857a05bc12d82f481e3059407841eb809607aa622c6271e451936312864c8d9b017473f46c78bbe39d21e6c05f079901de02c807683df012c0f741ed809607b210bc05d042d1abe02e8e308c3b177c30e4389809a0e2203ac05900e901ce02c807280f3016403c40f3809203ca30fc5df0c3d18862ef86208967016c710412180b6048208fc05b023d0e2e026838a871b01341c6425586aa39720f9c04b03e50566333864281eb09d477640a797ae12cc05380f51a7236546d88c6700a605bc12e82bd036a081436687490d5e05646228cdc81eb33145b98ba71766095402481b50d8e03d26aacb47025a2cba053c4b31e0a34e46ca8db100a6) (ReplayFast.packedGroup 6 0x32d476f82a50581111e02f805b0fa6126422382931f8523ee370873108b11f4e149849b0fa60a7c37087311d6623ea3e9c293053e1b8435387311d661f4c0c881009f8f1b843988eb29f8b17d407380cf08d23a2422c4fc388b23f0614f8fbf8dc61cca7ddc0590036002c02d80df02ad33ce7dd82a5194233cc0978c129f7b022400d80f28a47148c2ee4fbb80b2016c68b8cb5025e30927dcc7570cfe16ba7dbc2e100b2002c02e801d1f57077c1264cb780b2017402d8c271a3204bc65b4e8b801600740ef4cc39f6a180265dc7570cfe16ca607c6290e3d142602c805b181e32ea003c509000d310e2f48fb6981f303c661812d18853476745879a997732ec68e4d1b8dc63eaa65cc05900b6346c615812f19713ede15586051f6b1a0c3c04fb38522397a7d8c4ad08fd3ebe33f87569d573aac3aa4f359e6a115a7d6c64106813eae3c08600997732ec0978c2c981f04a40958c0e9f5300e403b462f8c5e3e9e0e581cd0bb93e9603b82e500e93e8e2f5864a9f4305ec04d4f9f89420f943214f9d82fa026a7cdc42b07193e6613182849f2f107421f4f95837e085a7c9c17b04ce0ca418447958f2a1dd27c8cf7f0136016c16b4f8f84fa39027c6c67f0ef93e2e77d847e9f1315e42c183cc9f0f0abc3104f858a6607b27c1c26706113e063a487889eff0174136809a9efb390c7bdc5830ae513961f98440835b13940a881ac9ef3030c71440ed808603b27bbc03f03bd3dd6333865a9ee705fc7b8c0bd01e50e2621183889edf0604166826d06113db611f80769ed73a143814f6982a209027b3c2f31c3e389c74e4f65894a01c40b04f619ec20d027b1ce250c91102e174840a9ec339542804f5f8c9a3d7626d8f5b8e921e72071c66d0c850376071800d01b93d5e177862d0dee0b0a7a8c20f184d3d1602880551e7b15fc13e8e2f044d3cee2be84330f160f6a1c4c35507110dc62c2864286d30da400883709e731d5c33f85b69e6b1cc43c44ef9895a136a777c4490e56115a772c2ef05853b6e028805516113b462be84fe9ccf0a3c17882aa9caf1bc47428eac9b63083c7344d69834e0cea3c2c49d0f09341e24f8d069aab1d3426c4d0782321252648c5a50c912fe6256848097eb1dfc3024bf180a6015c17c844b1d561cfa5ebc5c505892f262f18604976709b41874ba7832e137a5cac4330afa0f6a5c2c42f09b12dce2be87888453014402a8228965f0b743214b0b9e1a0c6a0d1c1a301352c2613e82268f23034c09a4785878a124a3a9cedf0d611c4610785728df71ad435d87790df318b42dc86048453075411446cb8c521e1c1488edf05891b2610782d08d7f1c8c3a046a985220b1227fc05700a213fa34dcf0b0c0913fe21983da89f3195c16944b380a601440c981328817063419d433f8ef21812163c29305e60b1a17cc44b09050bde00681d885eb127424c42b983361afc032425b807201d2111c03b03bd08163448712832b05f47a7416f8a1615c20b2c4a302c10536648851d1909052e02d84c1097a026c00a8120821b161c2004107891a12ca077c4ff0c6613e205ac0650d7e0672033c09f005e0f6403340a5823e048c0628492800300045d9407d850a026421f4029806a037a001c17d014900065b980ef00022e9c0018029021a041c5e4807d04b206d45c2809d032a2cbc01a869f02962d8c79880b517ae0af410286cb0df60bdc32280f3012a025c0c38bf50c8e392c5fc414b82960532083c259036a041a086c0ef000204345c240ef97922dcc0778f3500522e9c0da80ef0446049c718878481df000403e8ba700520cc45b18eef015a06d45eb80ef0d5205f4768410d81462fc2077c259036a2f5c5fa82bd054a081408686c90d961a6c37d80ef096a0be207cc50f1ead02ce20f84d0814b09a404d4001974e09640da8003005202cc5b98b85020e2f245b9814d01f209640528165036a011415e816f029608145b186cb016a1bec0bc825b165e04ac7a2800084b7096405a81790092101402c869f0136061c5fa841917f2392c3228f3c82f3025407940f997922fc407c814d9e0a2f5a052c03500762cbc0528b9481f305940da804502de102c5fa814b01f22d8a0a5c1b504b20af410286cb0df602b415286a9031e0bd2083cb8502ca2d1c38880fb020e1e12052c12b014902ce5d38259036a00a4059814d16e62c2437c814b04b206d4022805502c605ec0bc817d17ae2d8c5fa82bd015a0a9419f810c829b06d45b9825b024e1e14194817b029a06ba12dcbc9066206c40a6c4f517e502ce0148ba704b206d402280b316e62c245f8825b0df2052e0d481af024e05240a6814b165e02945ca8bc9057219ac321823b05151be61948bd7057a1be468340b380522e9c5e48b7306622fc412c81b5008a015412d81a9035e049c3c282671c622d8c0b68bf309d22fd420580b284b7058c0bd817d17ae096c5fa435986b20d5c2ee425b881605be02a825b057a3b92001cbb316e600a40b780028d3f08fc735407f8ea61cfc23e40038f222e9c001807f1e0e1a7a3c8cba7036a000c03f80290f221e165eb8785168d1e4638881271792088c34fc1b517ae2d8c15e869f1df20812388cf3b168d1a3e225847c8007000c5d9423d865a190a111c179066206a2101c5830aed042e7528318800700a40b78002820f2d8c5e48f310216))) (q (q (ReplayFast.packedGroup 6 0x1e343ce4fd385e21d647e8c3191f9f1c243cf4fcd83ea2efa7b2c2e51ec93d5624f811902b53a664328197109139fe36d829e9a27344c741474f9d0a1d3a66dc8f7032e227a66ac009002e33740ef8e9891bf079c3f348039cfe186c401483781220a22401cf55055e21f441b88df0cca06344018cc985fe32be16d833c91bf005400480df009223dc46f88650fb603440738b32900732bc26c874d0db633244018ef3108632e44414cc99de61eda657c0150012037c66a81d1009633240fb8b4e91bb205446e487d8cca17dc049808f195e0c8c265865e9007063433287c911a6214c43e81910bea039c1498ef310061b6417186e50e6a0aac74182e9089e0cf465788d8906f3d5415780150012037c41b8cd59f9a238241bc6650bee177c049808f0012005c59b8325065e06ac32f84cb093e190c220858703be2ce40ea88369993336c66481fb19a93f3606887e09f9321f406887b69f7b127c3214fab9f7e3ab2744c4691d12115a7aacd411d332ff45cb804b03ee2ea273fc5f70d8e11c41d68bca9cc708ec7324e37809a2f1a6a0c009002e077a689c7350e9533ce6f48cdd8126110a65cc44919523a247414caf8cda177c0498091050a110417085871d3132a60688eb2994718ec7d54ca18ada15bc29a41cf8bae176c0e74c1b8a1615e2609c3e718130d3c1e6448d891a38a2603cec31d992eee16f8e3686bb0d742ee4929807a0dba486c2e502ba059405b8e2891eb23d44a280d1138123d606680d3131123763d480d30f91205647080cf1029231e16d8642918717ec32d48958bca1802436c66f1cc520ee1d98e7f076d20c62ad861c8b7716ec2de8fc2905b128c27e482982f63dfa40cc63f0c7a05740ad803500ed1fce1e284008fbf12b423e47d985ca161c038824a8f9b00347aa47c780be017466e47b1867209dc2d844ef83ce367215ec5f903bb19b430f40db80020b8402c805d1d162eea000c0011129006e394873508d100062238fbd10da077433787b5121a000441687c70fe6017c02c801b0016016c06d88290f62112406780e71f8a32846578ca3094e11ec2778497106100063da8819088e19bc41d87b51f7a0af423c810500021f1e3e686208003016c02c8c2b00c6006c005846d01b632e427784f509d200046a047bb80be016400f800b19e50006005805f003e017402d87bb00020db446187c701ce1f7a15ec4470cde20ec3da805f00ba016c00087cd0c4211b47de8059003e002c1b682bd0942126c27688f5118e1f640738c1a857b1eec15e47cd811a022c02f805d0ba217e42fb8c12857b3ef402c801b0016036c15e88f511ba231c3ec8063019e039c60342bd9f7a022c044805f00b61f3424b831309d20af248ec0cf1d652436604893291970ba432e41dd981224cc0ee89008fbf016402d8c1b118e11ec5a941dd888e19b441d886d1f7a017c02c805d00b6077448e84a7183e24343ef85f701ce187c3108471075a0eac0008c1b1252232a60fc05f00b6127c24b4c1b9952307c1e88c1a9197232c25488c699530f4c1ea8d12923b0774223886d1f7a0234044891d09963f2c3f24929894a3f2248ec2e300b2006c005805b093e32a2486c929121a12c448e4929895212d449447df8fb212a43ef4fcb81ce343241dc08b003a3b320eec4471076006c005801d03ba036c3d681d519953f2602f80591f920eb41d583fa9f93023402f8059003e002c2218cf386da0fea667c5d70aed33367c084da997f12843ddc05f00b2007c00585830f7532de02c801b0016016c654c0df02bd329625283fe987b1c7c3bb8e1e982716742bc4c09907618a443685e90c0a1ddc2bf871e90c7126c3e647bb88020ffc21e836c8a13215c14f42bd8f76142415e886291af016402e8e8b048922fe14780cd053d221e147829e8f6b0b8c02c805b0f691d763ae86949103304c61282a51859218e02c805b19e6142236ec6dd1de521763bb86db1de5215e37187810c091f3602f805b097a125a3ddc05d196e1eec095812d197d1eee65b805900ba30340948c3c8f6b128c0d3815c888f3ef4045801d1d9a111c17187b505c63eec192833100b2006c005805d003a016c06f815f0c7a129424f824b03b21eec46e87d9106203440ea8ca519920a9466647bb851e1f343dd8881108f034414f87d39f7e201a3e6c28f0f9a1f4a406c0d1100d1f4e756829d0fa603440ea87b08fa7075441447cd8c4e1b8c3e6880d01a222fc3e98828901b1b8c31387c70f621f4e2c0862c8f9b1b84398805f00b21f4c3e687c70f62112c0ea845b199e0f5460447d38dc21cc436c86e500ba016c3e988d7100f112c22c47b580b2006c005805b108e1ed41488807053e1b8439880df10ae057c24f84590896218a403c0d110ad1f4e14987d2888f1eb4223884710ae0a4414f86e10e623acc42e47ad8f5a033406987cc8f5b1eb40688806888f111c00d800b01b23ef402e805b0f9a2204149829f0db21b9446b87d38bea039c65482aa888f006c00580d91f7a111c3d68b3301ce2032223c447051e0a7c37087311d66221a223c01b00160364045801d1d9a3ef422387d299473284603812b19451f4e3e9829300ba016c14f86d91f9232a407382a511ea041465a4ca999520af46504fc985261b9476f82c1020a23d474bc5f51d2d1f4e149805b0fb20a7c08286d91942) (ReplayFast.packedGroup 6 0x23c18f83090d2a0b7441e42a38722024c221804d178e2fac1c8801900120a8c30d836d17b50a8e02682a317d52f6e0268b45872e2f6c5f4839917dd0e5e1cb8be507262ff2002c04d000a21945a24b4381262d0a5efc3f3087d0016002804910ca2ccc23188fc975f01245af839316c90e5e1cb8bde968f0e440248b5f072a3c8c5b54b438b0610fa59ac4f519b92bfe23187ce82e701240b5817316a908f6199823c906f0c8c41b492f85be0482424c6011d6e0a7a3d3c091011e19bc3338310865f19bc321832f09f50d2604983488d2b09f4455467b8f2a3bfa28fc019001212841b5446585ba047a1f6c5f70c390dfe2c7865c86930fb421f42a781220a12002c86500090a8e1c8846e83d316f414f41b78eee1b6c4434005800a01340db8ce3168606e61c88dd0836f01340028ce70162139c67240b187223372002cb4d175e0e44002823708ee2d2a002c04b167601245998b3f012601046d68b3702ce2d2c2738b491686212420483970146186c002837708c211940db81b90162014402b8053164e2d1c59a848f182506e60258b3b012209741298b411e562cf2058c167010e1a54360867b016106de5a58b3f0c362bfc0258b3b015e1dd4300892e8163059c0f480e7056e0c540cf40af837206dc2e3400595fe012c59d8049166601043d3890505460a9c12e82a50d223b8438a8005015e02c41bf851f0a363962153ccdb16a10a8e28e825f0d221c541bf800506960d2477082a70546396630085c70ee936b62748b4a99b72d041868659120d2ebe26a8bae97bf0e545ef4baf846e10d41c88093088611dc5fd4b899f9a2eba40dc81b032622aa29ec6db054114e629e85d10a712dfe2f1864896db0f142b84b2d8b0e01c42014b2b8eee1b6c14e487d90fa2cdc593812b166921f643e8b2d025a2db243ec12f02522caa1a9c08f035e33ca11bc3531b5a08dc30d887d1c6e0e445bdc01900120e4c5c4487d9b5a21f411b8b7b0f82186c048804b0aaa1ef414488df04fe364a5bdcdad046e186c43e808f002a00240d788f781be33ca424c04d169e0e5c5a24237811e21f43f081af012602440258049002a00244248b6b16d22d6426580df166607e40fb881516b62d5c24f8283046e3c440b048499cc6023c43e87e1035e0d4c217804d0096212407388b3113e23dc66d83b11ec62e2c5bc8b8306be200c28c82a5054e3a2472c8b7e9093023c43e81af1d320244144884916f53a6643e87e10122012c00a800901f6037c5a78b3b03f20a2459e4e63811e21f43f081af06a6398c66d8efd01ce3a6277ec04d00922dac1cb8b609cc701345c5839717051b1e2fb86c69ba30064004836c977f0b7c7aa487d90fa1f825c4c36d17892d0e0268b4507262d0a43ecb89177e36b4238855510f92efe6d68b890c36012c5d14b898cda0d4c217804d1fba0ec41af8dd11712012c00a800901be012400b8baf16762d6407d8b7906622e840fd81df17192e267ee866d009a0d4c21783b106be37442ef8bbf03f207dc00a800901be005c5c481df16712e2677e8009002e03ec40a8b8903be2e3a5c4c093011e002400b833117122ddc26884cb03b2127c7314efd802a002406f8093011e012400b8b3316d22d6c5ab881509960cb419881d9093e3bf25dfc04916d62efc0258bae977f005400480df002e077c5a78b9d01f607d45c58331177d374630f85e10bf2200c6e88daf1d1214646fa4e8990de239c481844901ce3a227efc55117dd3f762388dac9f97155446f4dad8122012c004801717fe2eac6d68fcb00962eac0248b670012005c0ef8b9903ea2ef41918bd9054a21a27e5c1df173207d47e54251851e09427edc701125709fc18e484984fe212243ec86903ce24aa1a9c35310fa3f560488009002e0a240ef8fd51fb32e640fa8bbc9fab012c5d54e599cb214f27e5c289177921f61a9804b10fa2eaa707c8e703ce214a401c093011e200a43ece0f1f960d4c049808f0012005c5fd84d110fa2ef40fa81df17313f2e1a98bfe91bf237c3d94f63811e065c0d78b889c2f15546ef4e0f86a636b46f74ddf9206079c42c4dad8126023c6d6866509a136b6049808f0c42200e2fb84d086a7024c047880309a20d4a679cb7d167e012466ac0fb16b9219600a800901bd0d4e1a988650c363352432c35319e5137604781af05c606aa1a9c4dd011e200c04984d11bbe01246d6886506a621bc7e5890290cb200c047809309a201245b486131006023c04984d109ba377c6d680150012219406f80e7169a381e06888d29b5f012c5d64dad81260244026804b0a2216746d2ce071b5a369428a8dae9c0f383c70385171c11383e28c851d1c2d377e30d83ad1bd1137640180930122023c26e8ddf0a223d8c1d6859d09a21fbc2c58e0e9ec71374401808f0126134430d8cf29bbf137430d88030126023c3f38555088613446f44865809a012c432885910e621bc2f6853d09b216247b1874a86a7013402585f906a537460268dde89bb200c049808f0fb61fbc7ea87b31fb219b40ee85d50f9e134426e82e90f1a1d6226ec7db011e374417987b705b60b4c19d8103031a06ac26e81190e9a1f5439e8c449fb31ecc40187ef0126024404787bd06220bc42688dd09faf162c3244fd590061fbc3ed86130f6617bc7ea878d0c913f56026804b0b1214f42c587e68f1b)) (q (ReplayFast.packedGroup 6 0x1e2c09984810e3218f4318857b00ae014427f83db124210bc36081a7116a1402360cb010e3112062bd88a9090218b436b86ce890315ec38c88a90902161439386250c4e1b0449b472789fe1c9c35d86d709663b6c3f84481915215ec24086cf9db620f2240c4a70e3215ec02980570d9e1b5436b86d30e761c943168b47090213fc31289210df6243c3d0c4bd0232226237dc05300ae015458d856716310a1e312875682672c1c099828711521c842c286fa8e431c8c5a146fb8e3218f4318857b00ae014427f83db124210bc27b87e310fe209c5a386d31db504ce38c863d0c6215ec029805700a22bfc39083db085e10c427e84f7031a1f8c3d0880511d61bec09947218b0a18c42bd805700aa1c8439387230ef21b5c454875716a63b6c41b865b0ac6159458f4aff8b0a1c641e786310af6014402a8921086613fc39087270e461de436b8b5316be2cd432d42878c7e18f41438119092a125c38dc5db0ace0b5a143c719079e15ec02b805116aa24841438b5b0eae2bfc38d4b5b8c4a189c48d4aff924218f4318842f15fe13da143c63d0c62014c02b805100aa2d6c21784fd050e158c2b28c5d027234ba143c63116b6161431f805100aa196c33085d50ba20c141438b6505ae2d8c63285a918ad2d960298057059a159c6a485a91a712d6e2c2863100a6015c0288b5b0cb6230c33085d50ba224b41828b65059a159c0f98c2f1a4a351c6a4851d00ee35140048819083a20a25b2c92d0c7e014402a857905ae3df45b18c5f18ca316c20d851d1f12312401281ec96c715e42c2863d0c6204e427e841b00ee00447c44b5b8b0a013c029805700a201542b185650b2e165462e8d2f00ee0444004809a96ab1c641e786310af6135421984ff0e421c9c39187790dae2d545ad865b16bf159402b80550ac616542208db696b715ec02880550b0a2cd641b822704fa22a2583c7190af62c1c49084ff0e462cd25aac57b16a71d5c3128936968f18a43ab4b438af61d5c3148892966b18fc318857b0eae18943148893126e0bfc330865f0aca2ca62ea82d0960f1c6431e863115fe13ec0d38b0191c60f3c06e858500f22c0406880d30f552c0602b805100aa30342b38c1095ff1c642bd88b58fc6238a340c6811c451f8e02b80510fc622d4218836107b61c843968e7111fd1f8e23689310fc623fc41fc5e71d7a32a241ec585107120de2f085fb0bee24b441f85430c011f6e3bc86008f4f069c41646c18d8224823d0c46d11691c6e39183da8e33160c46746c1897a243a34ec26503e11a56010800d03bd19d60de81ee8b873e242b9451f8b6e3e3430344eb8cce197a267c72b08b112362a18a7a88cb2a9406989bc877715442a78aae872f031424643498bc63b1c32442b986260c4416d82d6854703142488e2884a706047b841b9884a123c26741858b0614341e1857082e707544d5416d830a0c42084c20f048d02d62c5864b0f361ba43a882a90b861482056c03900e5021e02980ad02da3b2a002c005010e02c60248b66805712940b04005810e01240028b43072202c45b28f231df900160dc84e709ea01240438b43054600141c88b0116aa2da40b98253029602d40158b28816b10540248009160e3e942328b5f079e0f845a9834316c602ac094847b07761c6c084402b8092021c0dc8b0105462d0c129814b09ea139c5b4817316aa13b426a80050056027409782b904320b9440a80b48573021c024804b16b22c045a180910d2a2d5c0fa867516b5094e1c88349168d06e61c882a3010e37445d740878372021c0028b430546094c07d883d0722186c1cb842f166a0ae41ca8b8084a7021c151839109d6094c23b44eb8372021c5a182a309d61fa430d83970f9e139c2318be3072a300a275c087072217fc23a43758896115a15ccbfd166a2e2a129caff046d06d63248e270c09067e7c084de833b123c090414b89da13cc32140ed813a0ae2054c74909bd028606988d2810f0a8c38c808706ea1f3a043c719000a13ac3d08b8700962eac5a182a3072206d41528bd9010e0a8c1c88bfb072610d45f087db0a3e1e9c280408782ce012c5d580a9012601047828bbd04a6028404380ed0d82118c5ff84430122023c26a819f033a0c5409381290622052c5ba41b58f42059c0258bab01520e44048804101d61a6441b869d014602740508bfb16622ef45838be1068600cc0da8bb5045e0a1241bc04b1756094c12e8bbd106e2f62275c2a309d62fec1c981b917c113ae38c82a30722024c275844296f71d2438344eb89d62bfc5ff4719854600141c8808f01f62e1c0dc8be107262fec38c81af09d62ffc2318e068e331c6466e4b43979a06e400280c9168633cc1518391178a0e4c59a8bca96870e445a18bcb16f60a8a5d2c2a510b12d0e1c88093088601245ae82a30f9e2f3423184e7179d2c1e0498f3e907b0e4423a4719834e23720a7c14f0c851aae24e83fe8d2f179c233873917e91a26344806488cb023c00a8009028a1194039469580123b5a33ac23d050506d602a81b50ce90a8e02682a317d5035e06b86970d550a8e02682a3178e0e4423a861b073b37445ed42a3854601347ef42a3809a0a8c5f58541009a10bc5e38391073a1c643be8607009a186c2798093087e12840248b6100962e945838871054a2f547828bb90d2a2d0c32146958122) (ReplayFast.packedGroup 6 0x2caa386ca4f01921c3283dc11905a541e62f680e70e4e3bd677a8468a0971ddc3ba877f0e561cd43a4904a8f2b178c3ca433f8c9a0cfc3cd4a398bce17a451c50778da21c0283ac27b03fd41ce2568fb11df61d627efc5f501ce3f7c23f50718bda113c25a8f8b1d3941be3328b2d20ce132a763c28f1d8d3d767ae8e9c833f10cc0cf506d81a236b63aa8e5f0e5a36b2382c70506313ff613e8f8f0e3e0ba43b18ffd0e3102a60cb80a8a0d73a9c7b5829ea0d31b6c351452183ce1482833c6650e3210b459640a7801e029a7efcfdf08d1419621284caa0c710dc04d506181a21c3280ac1192029417e2198f38a0bb3a147ff50138bee404a82dc4a909b541661ac838e8b6b09ec2da4fc181a23f0282bc15b0052057282ac28f108d006e224801a9c4f1814713864a8e0b19fc3825053885a132a828c0c11e5d344e68984d8a09f17ec32e504d9fbe38627c6cf8d0b6d412e759846901f6136a824c27b0b61147e219854f04f6147a65dc27d1975411e39d847ea08b1cfc3968374954310d45505043896233aa3b5c7490ed5410625382e91e053a0e22784a91d053cd61b08f3488ab008401284549f8b03447e2503f84f216c24eec27b04fe277281ec2791fa540ee2198e78a0730d84738470d851e397a339c6730e1a0d8a81bc4a70cbd40d614787551d0a4012819c19706393af61b08ebd06e939e673c8604a0631be4371829d0b8216f434d4fb188963ec2817c5ef0c9502d62f780b4a05b079414785e9055140ae13c8318a05300143e0401380b6004c80f4d759c1635d426b8e12a04f40641685025896232e2811c425084e3e92810c04d012611041d8501585be4054169817b02b5407e16982d500ba406280ec05b00ba0b5280dc4d71b81406614a8297004d3d8e7b19008a02f0bfc19d5015835e056a37cc7810df1404e3328f86a02309bc32e500f8c621972806c2d1201715ac2ee50098cd20bfc32f500789621e345bf4fd19fa2192a802c1d50539400e2c585430b5d400608184829fff07547d14fe78c4e3f9a35dc6bb026d3ff62c485b09ff712c475d4fdf8e6e1cfa7d2c6651f492cd616d8b350cd23f7a35dc6b50d763a1431685c1053d3fe6227847c9e1712b47854ff785e219327fac28f0a112ba62f285e715d1317e0c98c5e9fe717641684ff19cee1812240c28f019a120409a4fef84aa14e27f6c2f11c8119f633e86009fd739e477f425185e209427dfc2771f7d3fa606884589fcf112c79a4fe5896a2b7a7f1c0d11ba13f862548ae69fbf0bfc5944fdd8962192275ac28f0be6171a671c2e91d691ce63a487390e6217b422484b119c523ee22488fb110d1a9638186a502013f5e24885dc9f9b3f343c44b2b9656387a7e6c73119513f167e08ca89f7f063418e4fa58bee196a7d1c28f05391b5e24f82df0dad0d761ad835c9f130b6c0714f858b9a190a7c0c0d31ba13df601b80749ecf0a3c7b34f7184ee091a6e8c5bb1ba114f606985bb0a793d9e0e8829c9ec717543904b7581a62dd2666c4b119992ca6594865e9ebf0b440c0812096570a3c5954f5580de092a638cc9718e216b464f4f3f8836110a795cead053e0a3c5044f238326063c4cc453d8a7a1812788c625033d2d4e5a989ba9e1b025c1884f0b89622b7219fc5e3067d3c1617080e29e0719945964efd800a22ea45cc00511713b861788b0a9db709b40c0830e96f72dec18e4d558e7a355276bc1030d513b2e011801101bd3b1e068829e9d7f177c33586429d6f03447814e998bde0bc43254e9382220572744c6690cb539be74d80689cdb18a47d94e639d5a3adc77f4e339c660be272cc5fb0a7d22562a188949ba318146dbc7770db61cac58d4dad8b8a116259ac2ff166907a638f87550eee3a140f486009a932d1c22c4d458c362df2675c5eb1fad339e2fc85349293034c06889488a7b14f43bb4ce588961f7a651c0d31945338e22b84670726136266dce6d1801250e06980d11285328e0c988871ed60c7262fc31d1e1a18025eac44917a9315e00881de982717243214b358cd22cd2071c5df01c530463548e9b1de51e563ca8604981b0bbc53e4bf589620bbc0c98f5e97d3034c7594be58a7e14dc2aa838697ab034c5ea4bdb8aaa14da5eac5e71d7d2ee601f8402976b0d9c20141b7836e387a5d7c73316eb1b8c4434b0b9616387a5b4c58b1f452d96742888696c7189438f87771dfd2d7e31285e30d352d56131828896a706444b9445d81a611723fec0050ff9117622e8b479f7e0a825a1c00511612cd62b68660965b17dc32f4b1f998e33ac26b8cec963711642e2829e96333c2c3034b0d89620d22583c5e70d352436251890c960317bc7b34aff807e0dba3b9c6290ee518de31b8ca289df152427748b5883e1102084c58502111eee25087ba8fe712743f941ad82fa06b241bc2671f411fc62248fc48df7127c37d47e3838e07ba0dcc183037106760c1819c8f431294596478b84e63e12393c2f10eb103ae02180ea8e430b6c737439783060e5a1f6c66507d9041e0c181068e33199474946af84d61aba37dc119092d1b5e08c84950bb60b5a367c05300aa1aa2360c42d09ff09bc04d44819d0e0a7a1edc43309b104ce1ed8627121e04cc1ed86fb0c5218942c28719079e015c028848f090201e458644818e3215ec08c87a10e4213fc49043db8af6)))) (q (q (ReplayFast.packedGroup 6 0x2bc17082e300e6021c42c885f10861fd41a3c1051889021e2f086050efe1d2426d808f002a38a43ba8735051e142404382e904b2203c404844f08d20a946d7425980960124094812f1101021e2f085fb0c0a1dd4372877f0e921ddc44684d90146021a057c5e10bf618143bf87490eea1b943bb888905d2195426c84db01462234043873d0dde174442c88431c3201a41dc82010af1021e31387350dca1cf437786db00820a3c15482ab03ce240c44b844f1c3231147568ef300d2119c0578347081e00c412c8086911b217c74a8912911319a42f086050efe1d242ff84db031a117e15a833a869719a405080190bc2247c16d82ff1652198417f82db0cd218143bf874909b6063419e820f0955028648f80190696117c05047a581a6221a3d1cb3509251c4e3d186cf1a0e1e9222fc4a70bc218143bb86db0e56117c3898889111a239e3d987f511d2430a446c8dd110d222642c87cf10121dce14790c28e2717842ea808f002a0484390871305221dcc3e790c310111dce254877310bd117e2f086050eee1bbc33484a705c6117c44488590952217a444c4a70cd2178430287770dde0b8c22f87730f9e23c475b88d28ee712a407387d48e27220c254888888bf17ec2e485d3093e341c84e84950c86040c2b1866105d2117c33c87b701ce210a33cc2910581117e48188591106150c3b940a1923e00642f0845f120e0284446829121ba381c28440a1923e117c48c84a7003217842e98d071012434c14780a10a11117e33c891e8697247c1a5845f0cf312c449a45139c461ddc3958ca911d911ae3148b0688bf00641a58859120e246425385e10ba60a3c3028c430eee0bcc36d888d1a0e20240508886869700642f085fb06962164481828f1bbe152466182ac869717ec48f80190bc212bc22f886f051e388c3ba86e5055a0d2c22488e68697144c39a800508d602bc2e3834b06fa19e4389451380922c0a22fc91f0952006425385e108be18143ba86e50a260a3c0f382ac8a27178430287750e6a11ac1bb87770e56012c024885f109a23a458a851319fd2c562f08be88a27012c0248b150b8e144c68083ad075639f467e884f8866213a5f4c0490a362c0c2e348e98ba60a444218d070fea2fa4429445f8bf6013402580490892117c7078cfa90070a4c15443e58892119a00cc01907bf21c448288e90092005400487e901be11cc07380d119610e7648f90d70126023c26888e9002a00243f480df08e6034467640198ba6247c0478019002a002411b85f71006436c307861312320e7406f90dd19e613740d5849f213a038c1ef83e506dd0f7e02683b107be40821cec91f21b233741ce4919923e246425884ad11e143763f784b10f9d436e2fb90d30bf2012c00a80091d82234c6ef80df0f9e034466c4ec18096012425890db1d8224ea86dc04d009612c4231893b03ce368a86cc8b3096222ea86bc93d0962241286ac08f002a231c32182e3023d434e42c84b110e5366e026804b1b2e118c6cd50d181f62e2a599c0491665433e14982eb0551425e0738d008d930b743644ff38e22083c7f947118b0a1c4280bc669202d0436038810c9be7127c6f947a78cde1e9a084c2dd02111fce2c187f29f2f0e8c7cb4b2d8cca2cb21fec49f212d0fee1fe863d07f54336140809aa17f199c24d90be9f8332a41488fc0965b17dc32d82751659432e2fd859b0cb93e367c68604a193034c75650c7898613f2862c65d04de404416a80c30241430e0668508a1830c0c180809aa17f12f427e501785b6405a85ec19309b542ee25687589b23016c02f849880270b7c044808b0622004a0b2c2e3034e05924a9c2ef12a5363e0c4830e9b17362c6c78d90a1732ecc0bd818102b92a7e0b0815d016e3c5252aca55153d41160bd815699cb41146724cd596fa335459f50b7852242c285ac21b063137760ec89249b07191c6c14ddb80b6017416b4dc99b92376c3238ddc9ccf017c73350b383120b4a858c2ef0581363e3238d8ea15f02cc24b5097822e425a856c26304d215ca80dc263042d356680d8d58a157060471442f780420bda733c34f004d389e5a58b6701f62e1a1adc35b079937f613881ec950717bc7334a5595060bac52a4dc385de0c6a6b9cd731bfa0c5c6e14c0d8226125250ecc0d143927f617789fc982307546084925924a2e420fec1d503f937366e68de887df00e41f74925924a2eda709ce151bfe191c7094a5d8bc6389a0dac5e30369287652e82f3143937b61778e9d1e360b0a6e6cded0c8e3732492c1f51745246649289190952241a854c0711949429e17782be92db0bac4b650a5895226521a8c29906a1428e01e80de8dd31ba43cd40bb89463afa05cc0b901761772850c2af0c3d427e04b81aea12b42545db410d894a043284ec49f0925223644684b111053f4e13f8fd2a1370bbc5b450998afa18b284bc45309292ba63008eff15d142560fc8ba2a12715f434d507385e241ca73ac2fb1ce9424608882d4a11f1614251886ca11b09a432e508b88520ed26f9c119093136e66dc8de70b5237ca844c4f70a0213040d1508784ce0c42823d0470f0d3bd62f68ef50c9128fe2f685ef147d42162fc90849fbf113c7ef50858cd611b4841c5550c393e2e2f684b5089e3e2c324508185be0c1c08882d2a0230c1480882d0a0ff10e404d507d83aa) (q (ReplayFast.packedGroup 6 0x60416680a48f531094604473999e2118c67447219f4e1b3238bc5ff0abd1c4e20d843e8d1b097434646bd8afe278a354c097087d0b0614982c08d23060c08f4187830e03da33bc05500a6309a1a8c02500460d42135c2e50b0a02ea0e2c66b0a0105e60e2826b1d99030611b81f1018205e22fec42306aa0e3a206c419081a13622e3c043008a0ab2289c49b097a1252139c27303e114260688e7e89f310941e644e58b06038a26ec2e90ec61ec2257ca7905e6291a20bc3cb09250f7e16d82d5067a05dc776439d807e399a1bec3e108810d4e3a687991922136205ec049203e02f4013434b8a3a145c6f043438af615c219ac58317750bb60bb805b1da5053e0a8814e854f161c14542379d8607ba058c38f004a07ba049c217039a15c2043c0870e01023e3958716803323f404988690032023c1f68237000a013402580b101ce118c3e08fcb1b45023e434808f01ce1f82047c01900920ad4685401990d2024c23987e101ce199400c8237094e197c174891f095217d414782ab0dce1b6c377872b1952219446c88870032199411b84a70cb6197c0478815054e3f2480481af177d0a9e24f82e90122023c15d86790612040c17184970ac6038a0d5cfc71d59066e17490368333037c71340e98a161c42049c199012617fc239409390ca066c3e7819b1c0e066c48289070032247c0258005116603a40498cd71c2e0772049c19b120e241411b89190c4a024a074c859051e227c074906a81272164147808f055e024c26e81ab093e038c2bd8e5e812708dc48f8093166e135c0c88b491012127c17180e309ca05820cdc8650336066400c891f009a012c02482a70bea0a3c07382ed046e12c4476844901a232a46558b11195a329c394861b0b8e140c28d853b12750bb60cd82a701ce024c04784d1123e012486b82b51a190a9e1ce891f21a608da0d9c5ed1a3a19320cdc19b123d06660cc8bcc83371fa486e8236833306644328093011e1344024819b11a61f3c0688cb11c4e023c02587cf035e03441928cdf174a33620cdc91f09622ffa0ccc8650032241c04780490fde389c0d783350332144c49e4199800a22ec483891f046e187486985551d81038608c85db05a503660ef8289124901062ea85d30232341c16f84f88033010400c823707bd006600c804101b2247c048808f009a012c07089050bee17e418890d31206241c17881991b9e37ec6d086110a3237fa0ccc5f70032247c04780150012184c06f81af19e64372070c0e10082247c86b80190bf624e42e982b110e2247c2548915094e0244047804d009601240cc8d051b2e0a9415383091a0e206c7268d608333012c024846303ce33e2070c0190082036448f84b10bee21cc0478049035e43740cb80e719ea184c67b40d9923e22ac11b85f7115a12c444f40418032229c02080d9123e03843ea84a90f9d038648f85ff0032023c0cb81af05662df2020c5ff0032012400a80090082127c0708e4d033211cc71341998f523e043e440418bc2247c30287770dde036425385d3092a040c1a5816b0332064c020819b06fa0bac33c419b803203642e984a7092a040c1a5816b123e065c0cc8193008217fc048808f05661ea468383090f6e0bac1534041923e174c25385e10c0a1ddc35986ef06861b6c0208859095e12c43fa83531a0e210c429819b0c520a4433c8ef305da1aa422480cb01aa1a440d9876f0a0a19da1bec8091a0e220a1a9c8730bf621ba1a5c5e10c0a1e04384892a868712cc38942a7809a012468184631b95066e30287770e563acc284828f10a503a644f82f110b1036600c80d90c8a023c2ff809309a203a206cc5ff00320364159819b06a61f3a0cdc0d90bc203247fa885881b3066c00c808f035e17fc48f80930566036445684d10fde065c6b240d98bc2247c2ff80190c0a1dfc3a487750dca0acc04781af0baa01342fd80d90f7a1f9c3d98bcf217a0a3c32986570f52142406482a70f6e0bac8678dd50a3a372a153c49f202903662f085ff0c0a1ddc36d82b30baa012400a800919e6032406c8bcf1d5a195c12c884302320b7c169425981ce2d720cdc019011e17fc04984cb01d30acc5e740af877215c2050c0051165021e37786788033021c050891f003203a447088fd0bfe17f428883150bc2181422487770eea1dfc825872b1c4a1cd43a487391d6639c475c8b7f08ce136426d80d3068605a420b80ae81d317fc18a85e1120e23b422485fd1dfa21cc2888391197218147f887770eea1dfc39587350e923acc738846908ce1364069834301d21024057c0a303361af41be4087814200642e4891f0126023c33480870996195c05782a7069617842e98259081f0f1417a42598c0a1dfc3a4800900ea136426d884f051e142412c84330ffd0d2e24390d4854f18fc33480870cae247c2f080190c0a1dfc3a480a109b6063419e8585054d02be2e482e30cd2127c32186530bc218143bf87490eee1b6c2e885d50ba602bc6f9834b081e161c1ed8878881f024400b83e9842e15e21a5c57b181d02be24f82e30012123c39088911d5a03240af83e90b0a01da043c5e10032247c30287770dde19a405085c90ba60d2c04380af093e427424a90d50206158c33082e90cf22242057c0870bc218143bb872b015e239c42c40af851e237428440878bc218143bb873d0012) (ReplayFast.packedGroup 6 0x18943c3877b1dbe16f48584d578c522c624d9c9b31aae169c6b849b38b5a16946ae4967848a07cc023494192ce26cc068894092cf034c066896696cb2d9435a502b94da1e944da50218e9e3ab280fc56f0bb9370e0948dc299e32b5c7c089d094b329646785015889e12d4233464d85e619327eec2f30eb13e662bf903e9d53142c7cc4cff8bda3f72348c3c10d21067616e819c923f19bc48f4bad89422eb2204c40919fd224628588908c73022431c437d88360df2009c01f002519de3338ea882ff014433b412582fe0492805c305218932ee2bf8cba97cb17e45f2451f8afe147a009c00b002513fe2b88577085613fa7fac1db03be06fc4394e07891e381a757c03b1d5d3fc613881f09faf10bc1dc8cdc977709fc5bd46738b0e2eea283c5070ce53f2e13b8dca9d1f19a47474f558b0e0b3c7aa90189cef039c7e543b79cee388a1a6c3b7069a0ed27e7c55505793f2e1798293036516be2be85ae9e3b17b41778f1d1f9e3a727b0c66f09460b8c7b08d689f9312840ac4fc7820a411a746c4a31d19247e251891e9f53161c5974fa78afe1d52585c2eb058204a45854fa1884225b27cece2f0136131c40d4e2f898a1654744406380c638bc1154f998b1e05bc2bc85850d5d3e3e2bb857104de1672773c0551dcd00f601e836c9ee309fc3808f1c9ed7079c7b1c0e705592ec60738bb09e6b0bfc2c787189e5b09fc6dd4f258c2a190a747ce8f0cbd3bf675282a88ecb17a4301475185fe3a3c80445218eca1d442904eed9baa175c2074ed390ba2f22760c2ef0c993ae61d68444936f033406889b69d5714b41394ea98bf613042cc865a9d1f19a419d8339000619725c9c03d1d960db2017c02d005e2e4a73fc359070d38860078e209cd309c47964797807a1e5a4a3c94701a603344c54e5580721e5a463c66f118d393e754865e950f0bac1798a869c9b025c2204d1d82ba00d40ad4cad807600dc0af4c038b0a3c125d8c0cd01fa41a444344bf897e30325b6c58316d92eb62e48d1c97530b341cb4b9b8b0a083c16e824c8b5f10cc2d74b978afa2d8a5bccc05195a2ec25bbcc0316f22ddc5cd84d7172d2de65bc81f7175a135c5d44c0397fa2e2c26b8c028e0b0b940ad45b18e0a16c2725c57d1e6924be49782d09c83033c7554e3d80be10947ce4e198c6218fc19c4e17887a393a707c2db0675381e0c190649bff060c7144d698cde0b8c6b44dfb95022faa6efc587087d08961128f250539376e2c2820f0aed37561e282029ba7161c854496d84ea3e824b2c0dd19a9254e4a9896d05e20bcc4b24dcb85c60cf26d7c1812089368e01c8e669b43167421385769b3308bc7cc4d93877e35ee2c1816e87cf0f9c7d44d0b887e342c2218d1d8b0e21b267dc26319f5342e21f84a10885341e32a900a9a07196c2e885709a0309a47764cff8726323a67ec50b0ada14da67dc22d050919e672b86788a4714a42914cf7a0563dac8024a8197c20e4c5fd485990b22a041758a5299e3294454d82eb14fd29666788a1905e62962678c2f105de2822674c85905e20bbc505496d92a625b44bb495392a6258a52aca1d14a9337e70f8a5093870b744e149a78c52397a4a5c949131924fe49f80cd01a2269a49fc94b01a624fa606c49f1819337625283f88f1710ac3c58533004a0e3a66bc00f00e9330e215838e997b2f445d181f71721270e734818105a1251e4a380d1138532d684a8bd092a7254c4aa4cad83ee2e7a5d0cb7716f307dc5bc4b8f83a20422503c2ef05e2281a5c6c0c3023d011e0238ba1171a2e845c749fd85e227f25d0c04703f607dc5d04b8d83f22e325bdc19716f6136a653c2e301b923a617788e88d77018c35d4c918866137a621c05f00ba016c16a82d90c82176c24c4c3b81a6397a612ce1f1d1e386a60dc4a302b1302e2c287c697d3161c71e4ba580be017460d4b898afe3e3a5bece4b0ae911fe227847e825b04b461d4b61811602240008308962b017402d8b029623017402d8d9896070b6c16a48d98bf6142c46c4a5b804a008c14c46918046114417a8691092524f616e822f04ce0b5c0c0809a9277083c16e8075049918ee1df85708c6f173c31d801d00ba002c02c8ddb0c6e000249cc5e91a363e8a49ac1d513e91c4e0ea89ec87c30f84389491f834e13ea48cc57d157524562578af68c7318e42e6808d1b22132a489c585120f142c2b945218be61482481cd9d1a1e0a946e941fd9e1207f247ec17d02ee3d8a478c50b0b1e15ca476c2eb1c360c641008f7091d318a472048e788623ce2465c3190b12232a470c5890b5d23662c78534917709c460348ad8c4e1d52001c42d000522ae2c78fa4914f0f1437d489f885a10940b74897830642ca448c5fb0b1e14da401c1e71005011e5c48b9c8087010c0238b60911b18f431f815c9113009400e8017001e0b7c81348839f4a395438c4881895a2dfa43cc49b09460482439c63d0c82092a437c03700ed21a67eb82d6833b161410782d505a21764061819d0aed217e02e826f1dd904be09781291849216654e8a5b05e6286a427c5f303ce433a376ce1b05d61bb2421c8431b0e36ec0fa8d9c9087210c0fd81f71b25210e6be81f91af5206e33490c10cbd04ae6058cb5025632f2407c54f101d20560ea89d6901f151c57c47ff8afe3ce23eac2e302b91ef67d382168f63))) (q (q (ReplayFast.packedGroup 6 0x148694751800a1d4227bc00509ed3abe0028eae800700140014f4f800a41aa27fc00509fd3c5e0028f609db300147ce4e8f800a3a3a76ac0051ea938f60028e3c9ceb001476a4da3800a368a1cec005073934060028d0092db00144b6493d800a24f240dc0051035220e002888290bf001442f4e67800a409a71dc005219938de00290c087bf00141ef4e35800a399a715c0051ce9383e002907e9b8f00148314d41800a4062414c005105133e60028f7e99e700147c84837800a20da0d1c0050345065600281948d1700143454cb3800a3d4a651c0051e9d026e002809a991f00147154027800a009a46fcaa5150a237c64788b10f862aac4de8465032632cc35a8755026e1af403082d904ee328c5104cb38e5a3acc5534b47968e32a2647c8df138619942ef88b108ca323c2bd857d0d7a2cbc2508aa2991f1f0c3aa8e85110e288246fc9c30ffa177c4588665066a1f0c5558aa30afa1e2438f87490ec6237a3fec9c311620b7c05d857b0ff92e8607c8710833f15f40cf4b439e3e38740c6904696670014333908893872abc7f1897c923b034c0d5490584aa14fa39cc739196523de219857d0f1d0296052849691bf09fc7d042ed8b0e3992086c00500e23d943d0810d05da057a46ec319040209dc3ec48d98b0e3c12469c6e71d2d22e61728071021a057c1dc900091632a944588a5e91670b8c25284e4916325f47e08aa690e3160c203486585d22e22429c58700e20932426c0051b8d202646c88911c863aa23fec97d0f86418451047f58ab61b1a3f7c5951f491fa6285858f0af11f9e2fd858f201e101a328c2dd0ca1038616f80e11be51f868568282843b0874166840e843b160c1e28dd50aea142c10e47b18f0a229c2eb87b089a310b426847cf85be3ef23e1c7c315491f2638c856505a91f0e2e08aa71f8a25f23d8c49d078a37543d88496882f00148698417004d1f0624d84bd0bae174424985690ed51ede2b286608f67177407cc00501f11e8e2c780e88ed712f47ba45b184fe16c23a3c49d1cb9148618285970cb90dfe33485fb06fd047e80485d309361e8a06cc58f1185028629085ae809b1dac2d7404b893a0f142c18785092e38ec229811e809312f433384fa8033156c1f640178c4e38d200ac46300cd0026002858505b2083c6ed85750bb2270c68040058fc2002400b801501be001400c8d410092389c3a381a711ba012a002c005009a005400480d90f8222c4050884d01be03440738b328e8f005c0248bcd0662389a0ccc66f05c63b62026c04d11721d1c0268b43000a005c23a88b31c461ddc395891d0ffa06640d380188333012400a800903311d1e02690288e2b0f6c2d784a70b123a22353c5ef05e63d7205ac1e70a8e02d225cc5850ae5013602680188097012c22dcb39167607d459e404d809a116c3fa8017034e0ad43d9886519e5116e02688711f02214a1bdc6270c0503961078699012317646ed404d856a01245e6804d01ca024412c890481cb005400484e911ed024670f8391009209643bf86a70eee1cac02488d306f603940488e3681cb0394686816b01f90dee00b80490192033c66a81a71011024626a8bcf082a0dea026c04b00921fa43e78e1f0eee024402688df19f10136395804d0fde18943e787c90892005c22d87a711ba116222dc43d21aa1f0a048cbcd0fd2153c00b866f094e13a4048804d0fde19ec58082e91c1e1eda048c7e900961f9c2ac84ee802f005c0488f171fa911365d08b8a8123012c048904e86f7201c25c87470e2a323c1bd844d08b542d61478fc4a0e30bac85a8e1aa09f35041448046a07f0a3c81f4e5f851e189c72f4e7185ca01c42c3824e9b37199c82746818d0239c267ccd9b19f13ed62fc862081b311b400c40178122012c004801701b10136026804b0a16163c72c450796da175c3c245058a0a141a3dec21505ad19462c2820f1b620b542e785d90312190c3288710859f177416787bc8ea30b6c17f901d0ea1371e8608e8e9ad715c42bb826f0f79200e0c38e311e0516b617588031f6a2252189c5a50b5a371a0b8c3091d120c4a0b3c16702e235aa617c05100ae30ba1adc48b084a0d6a102c2051c513cb62a78f2c8e1f0414838469985ba0b421b1c6990e1e0d8a86ac57d160d434e2298451004d385e2c38e169f4315f421985b30b123e9425383da89ef199c27584fb1f4213da862c3f504b5430e6ed84270e212e3e01b81de925f09dc5c744098b0a143c106857285b30b741078d94840b24bc16c40678812081403346c180ba1b025c6c18105962e32685c4ab0842342c7a650bd812e110a7f2cfe515ed217642e8600a1670b6c16850a99bf20d2c6ce50958a1a0f2c2bc4dc19c1a169c6e0506b811a0f2424b84990d16175c2bc40038cba000c32f4c5b80aa014462d4f099e1207fa834c5d50bb214da825c3ff015a0fe21cdcac50b0227da047ce71011e0e6a823c42f217d41162be87869dfb0f146bd40878206021a427cefd0635042e175810b109d3a467488bf8a07f17a44244ea7886616da530c9fd14c1101e2c7816e83371d3438081971d4e066c26d409f813e101a043c087063540de21383cc9f5705ec72749c584ea0c3a4a5c57d158d25264a4894b019a2712500c57d14cd26b651c88488f0726b40698a00880f0f4c20387829ae33eac4034d5d85de) (ReplayFast.packedGroup 6 0x38c40c3865e8247048c0c081830cbd30362638c0c878f0f1c883c5950ae125e67da8978a20b194c27c85709be311cc6f8500fa16e017407c900f004d440e23e8ff908962b22880c543149943fe2bf89f4a1f317ec87c47b78f6e0b4287ec57f13bd43ee25385890a0d12fe25f809aa1f3142c7bd86af0a6d0c46168831105af0b440c082d6a1ef15fc4fb50f5805e2cc24bdc97b169d39862878e60a1e715fc4a750f18166412a79fcf3f0801398607c8e6100ba42da228c119093e11441e584989e1b02647864e6181f215ac2b0808b1cc143be35180fe8d0b1894342438186aa0e047c750ed93da160455950eb8eca2942874c583040609bc2b850e78afa2b12872c57d1301438e2a68b188a5b14b42b950e18c4e18a453a4e7b8b1639ea730c50d216e39842ce50478786080a785c62914fd279e2bf857d13cd0bd68238f0b05e9437e56883611581398e1b48e62a1bb13ec20f843ea1a3008c1b6439997c22fec1cc8c0092f743445b5497992f210cc4bd4fb5886a10c44bf4d9f8cda3ed21eccbe116620f645fd4d979b2e145c28c8de29b2f365c28a8d9e9b4336842b9426f84de085a86dd0b71c8a36842868e60a16f15cc2ba805f01f1398e5a28e628257079c09541eb83d63b3c19e4fd99fb22eaa299c5331f351b0e04e86c29c2b107c27d4e0b95ca2bbc25a8afc9b8b2f1c85b8bca86270c4c70a8dc50b52382a86cc4631bc5435e1d38f9b1f494356718818709d542de1c98bc4811f0d840474d459a8a2e1a764c5e70c05370e85b8dc31d5916de4d885af9f0228ca206c2f316d1012624d804884af10cc2be85af19220f6c2db840d04ae05ac7644375900e0dd406488b8a0f7017402c824ca0d30bac77b4eb5889e3ad280ac9811fe6265a805c99b0866260a4edc27b13b526de7388b550ff925be559843315a1250e4a189b712dd3e663d08e351ba53c8e21a8ac096a73e647918b5315253f866218fe09f230bfc7c845ad8bca16b276ac5ed20292e362ea8b8c9d1b19bc7464691893a1a42617c053185d0f7e58a83de85930b2476a4fc78cd6428249ec05912793eae04a900a8ee717a43b9493b8b0a24ea05ed01d01791b7631486dc9ccf40747334f99937625140cb89ca9b830d8481c837515b92e362ed8b8d0a25232e3c087090efa19fc13e88cb1f3133ce183830519e535967d584ea86270c4c6e04d63834e128c0b280b70fa922e61af88b89ac318c431a82469abf08e403b4d17889e12d47e34cf58a862732674c41f084205c2620c5e70bd228f200acd651ac631046af8d61002a33d2603c5db0baa301c83448978bd2179452648599de63e8c504412f823a04bc24b85db112d04be08e8498825b33a442c412b825604bc0968d16a0d703444b14fe185be350483d4f53870a132a770d06b048d0c362ff830c971b12f45c684ea85eb3f84578411b9ea6046c17a4a83910e2a0c07d8ee0a1a7130404d50cd99861ab432d508983e64222860c62717113a06251866f1d0142260f68265048d41fe13282849dbb0264220431f863e3b72537c62914dd0fee2fe83fa938b06044e2506b9efa092a831c49b0c85415e0068076a0a72b8c7598ad2a09f3e044f650479fca2baa816cd1d00ee1f52049c0930ae940a62eb8492a04f09dc5c74eef9dde1e625c7c247171e092a72ac3f91caa0ffa80cc41d1cfd401e1fe9056a0070d941fc40638b02018a7f9c57d11593f5625d83c90925166e216809a8b33166c2cc809a86a712c4759872b06a5167e25883530b3e1c7a2d5c6251cf5167e2d5859f200d2ac625881b4955b15fc5af4a2385ba3fca2d1c3230211119615a8df0861b0eec5108a871cc60c3400c8a230eee1b6c2328fff13c5119600c8a230eee1b6c510828f053a07442f1884908ca083c2d187fd18e9168e45b820f0b462ab407485910b2638ac04d81111605168e3ba8e250efa19fc6759003094e10bc36b87a71faa2aa2086c4a502190c365438a21150a0bc43e18ab105e217a418687650b4619f2807c3cb0ae140361728071094a05720d9c0e70365400609487689fab12b45554a61820a298278bc66f034e372a731caaf154a297c5438a2105e6398c3e18ab09cc7398c068897c956330f42cf8a5c950f00645584a618f0e3b7c3b44a57834e1ed478b891e9173129445c4a238c023bfc2f48a22942316442c9809a93fb27f450889fd150e295a4feca6105d627f45114905920a05ba5d8c19117613efe2198d089bcb0ba48164dd981ce343a470c42f11c11aa63548e4e9baf17ec2c7866298ef025c0d44c758afa2a8a639c1111c752f4e0f1833a87ab16a45e940038cd20ca400143d387aa0f4663a83d307a231ca63acdd707b231d21eacc771bca0f546ec4f9d97a616a45db4f9196c238da7bfd0ab1c52130c2754f35856a0d024e1ce290fa9237e26084c311630c0404d48539f46221c0e880c910a513de2fb84f71f4921c61e2887090a73d947df8e708ffb0b9442947c98512091a083ca5b1cfd006655281071162237c4e184711e6a0062083c8b111be0bfc4e18f030e3217dc2ef82db023e130c3fe81070b1e1f2400c84e101c5270e4e18aa49eeb0bfc334900920a61972720c4491c813d86002865c820f041c090829720193d5617f8b33856a35a2360c91f0d82130c651411f897a047a360c4a31665001600286c09ea7)) (q (ReplayFast.packedGroup 6 0x1e944dc46918a1605ac37c83c50d2235ec6ea820d004e022450847db8b1e142c7a947b18b1e43e22d7c587094232fc43685cf0b9616ba37cc06f06ce1fca360c881205a1f7a0b5c3c51bb603942eb816a8b5f1b24235d0c31c550c4610780e90b260c4220bc4b107b507a61dc87de824304848a289be824307a43d88121082e2f542d78ad11c3e064c8a044178afa04843d881e9160e26c436086f90d06272c711877f0e921df433f84170a8233d41ed85fb1122163c2538de50cc5105e31489b513963a9c13e8277021226aa0f4c9c71f022b22090c54f0f6211ac3ed81e90afa2f5451987650c4e2b3c3d8857d08d61f6c0f48bd51466105c3b2862909762e3462086010efa19fc3bb86db172e04845a1913883d300b4573866703d2150c57185c301b2355c4f784bd05d2430456e41e98afa07a40698ac88fb715f45af446b8f6226c44e38c41005a15f45af89d10cce11ac4da87db19ea170c06c8d57135612f417490c113911f6e3b286010976189c3be89c90cfe2e340908b4313551ec601687a9937628643aec77312e50cfe51e833f148d1d6e5b190ea8e07189478546c196be274220bcb63082e2b5a25dc7010e061f6c38f4121973624ec6d886c9021224f40068181024221e486184bb079240a2344c6c919c604222e1c7a3221d167e0fa8e728b1b18943aa425b84b60eba28fcdd11465105e06981e983d216e42e08848880b03445a343c78cce431a044c00d01110436172810c870b14341e3434b8a1a411a164c5ed0b3d097e3148a6080ff189c03f411b85c22132044c089023508763da86c0833344cc20b416b843a1ec2051c05b059100b6558838505fe00b4181806381b64492016cab103320e142e18669005a0c0c46185851816227c71d402d956219a42a7806303320e1417f851f0b863e4c19183010606049c2ff85591fe2036c6c38d9d1ace38ec2028df904be0864322858502d6109465184290aea37ac1a5822f0146163463c875b005a1a220b5c4051bf2097c02286451bea340c0b58e4308360d2c6f5892d0b1a028c3ae45c3870a2ac42a780630b86066232bc161016e42aa2e1c2e30bfe235c3348585049e38dc32b84250ae2172c2e146578b0a0b8c2ff86691d1217242e1c14f1e69147e5588385060206642a78063093e16147328fb70b923b6222fc5d321390e160cc85ff1562153c031866905c6450c1c280db224a068422f43858b0a19a480a865d0cc217242e885fb20ae15c42ac8e430f52109422083b11cc50666558854f00c606642ff858f0b2e0e1415a8656870b17fc2cb8669050a44da0ccc1991562153c03186690bfe147c18082ff0b860ad44e18809070a157a4e1c5ff0caf3fc42ac82851085170e17f8303138601dc6b1800d2155147e1718669226e19743308f431e9617242658f551386170c60d419995623bc418082ff16c2066432b8ed883333bc455886691c6217fc15a854f00c6066424f80d91d1215647f885d31b0e36746fc8d0f1bea124c49a85fd1bc20d2c2318abd0a3e27c2778c5ff1562153c0318669226e197433085fb0ab21a7415a81871b0e240c40a4199834e12f485f8ef100fa066280ac0db20f9018e5588063202a310430087770db643246078b96a0fb0b8433486610982130c71d9134a02b0b843348e7985fe366e107819d1651018e6cd85b90bd228ac4d889d7102a09ec0314d9b93ce181489787770db644e26abc58f1b352e5e4da85bb14d92ac62a78ab120fa252c5cb914319e12e5e6ab8a7e956340542f1862522922e5c5b18abb0bc612c455885a11cf145266cc869aa28704245cd805900d631cc71590c30bb203e408a8db0a02b450c77f877920fa423c2e6914905023f545b190150afa452e7f18ab29fab1ed42518fd5097d45262ff8198a28f376c86183cca28b3e045595143972e26fc2dd8ab2a19315f44df8a6721922aca8a0c77f0e923242639c20f01ca2c0c511842718e5066615a8198a27f0ba42c48a22a0fb153c83e513d930226fc7fd8abaa27709ec753507da276294483e89f8845709ec115513b93ce2d8a89cc9ed13561e944eb513785c644d615a8338a267016c02f8496a0af0b8c7de4e159c2a1402816c589015d36de82b89c29ac7069c25182e32059270e0d384a31ac6270a2ddc0d30b7636dc30051318afa3a9a897c6010eee1b6c80285c10c0527962be857f13c944b61e28b6d093a376c7c7842d012e0292895c4c301351f6e2dc87daa0970f145b68f8f0842412a831c66f20c53b0e22a8ec2a253108420f8660920b142c48249e184fe2782893c5fd198615d2892c5970b2a026a891c69d1b9544863a687630e293bc633487a708763e4478b86610b2e0a126afc0371abd0e162fd858f01b219741c28ef09b3315f456045c38982174432b8f171b323db400885c29ea717ec461865d0a6a06247a950cb8cd20c0486549e184f6278288fc1e714ed44762be8a889cb319a42fd85850b1e101c06c865d084a0c0c26543858b1e142c1c284251d52396288dc2810662323c280464f878a127420784970bae193c5b651198e521b9415651178cd238dc19e404d809a3242887c6670b1e244c06c8d9b0412443a88ac5410c3d422e845834c9e470d844c0443188623c8a889cae51d662b52888c4270cb5443e2618308a21b05ec32f510b8ae615d428683cca213) (ReplayFast.packedGroup 6 0x24e23b7c57f20690d2e24f834a868b3dcc0c390510929074e0ea894e800f305c6d4828b000e15641588dba800f14446c08c171b52278414582b11642181c3bb8713163215fc0eb8835107227bc6518dd103a6179c224829b01961dbc1a280069b03305c0ed828b1b01381625084a3024136a62a789e1851627840ed8e691b030ac46be4ca393ee1a044f74c05897a1dac13a84ea97a719a41428e3721192f060238d811249296e6618a5b20b12e7e5e08c0503f62e7a094c63f0c622f4c65140f19b52146470240d787e6377c03b40ab815604a406b80f09e17150c4d049f19d1627c2080c6a302011b5e2ef86650669103e1e2858716da15d42eb82090dae103a76bc15f04023b5a1a5c119041e0d2a770c5cb16d9371e17580869b03186c7ec4453822e114c2074bb58b0a0b94127824900d62ed2659c1db0516360246ec5f908e91b5e2528dd31966124a328c5bf0b823f0a1a5c6510dad021e04380c91d5a1b6436d8edf0e0223740344087894a01c41728f6502be063404340eb8afe03aa072c2e50491028e17086c9041e288c072819d0696175416a8427103639140514b3585c216141078a2301ca067459a84271c8a3b825a1c5871b8e2d0c7cc4ef98b0a1b2410785d91b41373e0c88aa2826f033445f8191026d08ae2bf8fff03aa1b7c369822a9a2318947f64bef9bee4364688477393821dcc51949fd8f8e28423c6c9fd1b9d13de23684f689f312c43c68cfe891f123c27c40c78bae17640634b6b81ce2dac30d8beb07220e2c0118f2f16cd2dae1c88bef0716008c7978b6a9deb064426f4ef188f21322777c66f0c820c8427e4e6f9a0210b427e4685a1ee1a12734c1d513ed1d4e3a987909c9715fc82446e99cde3ab203fc44f096a01fa154c4b1154d09e62f782a90dd21d62128c27903aa09420fecfff04f207f20cdc0d10336322636d872b1911370e2a3827b03ce07f47ff4c89853e17147f44c4b927a451a482c585122605e44824c1784fe09ec4ef4b838e121b8c37b8dc29703305c1528c4a91a7142446949f583aa277a4dcceab1cd1229e4d589f50326277a3cdcb81072a2e0a327c2dd0cd20bfc4e58d9a80030ad40004467893a160c896904a812302446d843798f3e3b02097c2df093e0f144dc88a7025e175c32743638892392a075c1d50db900ce22485eb096233fc6448ef50f321e6c3ce872b0e6e1d24759846709b600cc075837906c5041e08383868d831ddc3ba873d1c4a1b02767c52b1f353b261658f789d5f11540e14ea7958e28ac1788a889d4305ec0be8f0286b30d648664e999e061c6426191249ab739fc80c8d5a93b709fc4ed4e698e3239a47d24e7d851639f41444e8781320a22600cf21035d2ef66008bab03f22ef273ec0991bbd09160bc869d048939ee00690d086bb0d741e64e73a13e110a731c2670e3138fe7f882730e3138e61d38f9b0cb538d62108fa49c4710842ce4d798c663eb2349c42d0d2535be4a4858b128d356e21484fc936726cc6b78d790b52356a70bcafd14aa1c3c53e4b55849a2d541274b0d895a3a8440345a18c4a3b2458685a11fd537ce24e88d895472a8c77c4deb8322265a3b0c4a70ec12a8e74f8806886310c42198aa296c7177c6f547a196c61e826f5c66517d12c9659286029bcb189c25488f68917122c265435f8896189c7f3878f002e0d7c7eb4de18afe3ebc8244db78962367626c8f5b19d5359e312862715e1358e2bf893e8a5b142c357852c95532a1c2568aa887ff38d41ff4d03a15a436a09bce87026d33ce3a683da99cb1e846e9835f07723392666ceb31d3e3fea3bdc4b10bda1894666840b0ef5338e79f8444997f18946664ca38c6218fc1a047f386ce01b43f94a6f8c4a29ba644ceef19fd31e63c28b6d1baa103c0c1800498e7131404d4c57878a1fcc874800f00e502ce2c183c51cfa10dc7c785d7081e1e140c180b298a728447bd4bb9a16e15dc213896c976b08340cc420b84162222037c06f06ce385a5cbc6251cf52e36252806d17712d8e03882e5094a3d945a3815c968712940368bb490533b3c492464f8b0615c400282028c770f0c013453f8a7e0b7c4dc85d709a114fe2c184a505be14fc7c289b88a7f04643274199893e0ff40cc43838a7e0e9429b400185c612942c18669182600043a8800303420e0c2c182e31c7220a419c43838b06129417186691c72304c31d884c8003405c000858305c619a419d8e3916850e061c18380956338f4888459b894a161c7db82e30cd2304c17685cf0b3638e471f80711eca1f5405b8b6315620cf25b1d0ab16da19643c2459b8cd20b8c17f9081202240242cd865c96c317fc17186691e692d1e05b90a296870c0c31d8f909563304c32f865d030609a46518e29091e0ffa530c559164527c649e8eae939731cc16c49c38312060480349b9878a37ca268c4a5078a2db4453812f09a1237e25283c50226125a10ec8df0502087249ec02518ad237e3da891f11be3c5a12bc77f0e921df433f87770e163b4412b493b9ac636dc71448c383b600b231dc583224a18ea44fc1051f6120a6771896d10523dea448cc530a3a32221dfc8f102f2224216bc58305ba083c5cd806f069601646a08e6705ae33cc89283bf0ae9220616e820f02122e6c1a5805900de35047338f0d127921260e886888e4f3a6487d87268fbf))))) (q (q (q (ReplayFast.packedGroup 6 0x191426a849d078a02cc23383670bae10c43c2808921e237cc54b422797ea0b2427c85550bf216842c187c70a16049c15d8373078a1a4477e8dd50d5e315c2c482010a760e841cf8cff0c3a1aac3cc866d00c21b4487e89df182e089a1b9c2c909f215542fc850b0a5a04141a38f8b0e7e162439b853506e63b52296c4b10bda29141798deb1eb913e616485cd113e17e42d085910a16160c15d8293086a13e42c481851ef615c45f2838719422414296489f8f3a2bb41498ad3086a227a342c79d0e7a0d1c57645cd8592177c2d08583024e191426a849d078a173423385d70bb217443c28e491ca917361e2849d0bbe160c28585910bf231e42ed84431ca90b262d085830f3a0b2457c850b0d0a234c24e83c51dfa31e42c485cd0ba6176c72a842f09f1234e16484b111a51a162d0879d05922be409384b10bda1a14469c8d30f323f7452748d385921cf41a38aee8d0b160c3e38efd0d221624342479d8b16410c3e987990f3a1bbc39587491ff6234c4c445a1824e12c45158fdd0f3a1d2489e42c98962189416485a091a712c4224803308b2400426d478f8afa16fc3c748b78bf2420a448c2e506e116e6219905f0b723e32431c2f3205d1f4e21a8db68f371e6c5c547c38c622d523e0c7d3110d092e172824a8f6f033c6e742458cea091227bc09709ed1dae0248f7e8eb302fc797408980420222382c1811d9116462c88d928df70ccc88d46c380a21b0a1a9c5ed06a51af631f87b68d27174488240a18a8e0282324c6271a2d15762be913a8a2715fc58443818a1a0e0227bc09919d110c62858e60836706cc2e29078855315fc871429394420a4c552828f12fa234c5534293954a10c4253830d155e0a4c542828f150e22dc3e182e905e6191c52f84f7187626f41548aab1ad23c5c289891f0f4e41fc7a181db0c3634045bc42a985522a1a27bc293150a0b6c218830d155e1af463a84f71be62aa45554431851e2a1c2f787c3086226f455287a518761b6435e8e251fba1d64324913f14bd10c62188aab05262a14171830d155e1f0c552897d09ee4182289c293150a0c3455785df211d10c6543843114be3f743cc86db0dde3cac7d180c903a2303c35e8dbb18e910c626a8293150a0c34557866d0bbe0cd463a84310f861e3a149c2931556288454382a91fa50a4e1868aaf150e288417882930f862e244f182dd1d4613de2bd8b2118e90a4e52f8a2105262a1c1778aa5154e2884469897c8147028c59a44bd8e561cf41ba44b78c4e3e9a255c2b10a3d10161e28efd11c2374a0ddc6270c5a1bdc6ae90b11dca12dc0dd8ee6868b15fc3c443379c7a3aa434942b39e123bca0d2c27b03aa3c24802418b9f8a17047e6417181a22b4208fc40515a1012625e866701b20122052cb6f072a2dc2024c049014a0aba024c11f02e2012423687f4828315144e6411f828209cc08f414182e242fc0248141075a15720a0c0a50566047c0b88141097a126c19b8345031619540c08b3f11ea1c140d2418b8316044c21cc8f5167d0cde08f8171217e218c68080a5056632d213ac891193d05060a080dc823f12f405287c10cce3e943b586610ba6144c7b7811e828309d42e985c90bee144c0a080a50cce126c1b8800684eb12f4333865f014a09d40c081191c9d09d66028171217e126c25e84971cea199c32f89c305ca06963b580a502e242fc2108863097a126c46f843f09ee001a0b8c863097a199c0b884eb0cc2174c2898177224905c60bd80a510c612f40b8896d04ea109c18486fb035105c6052876b0ba617442898f6f097212f40528fa5000d047e25c8006814b218c25e8667014a047c0d28e370136165c330411f814a360425e8667023e3e44330411f897a36040528f911e06047c15a8336823f360425540a59b0212f408f86670936026404b8d83217e106c21c9129084205c40524d83812e12f408f849b034e0f240524d818936199c43182e106e217246028ed88d77064435d4ba1a24a2e826aac2e106e133268268e82882f26644c88981082e268a65bc669199123a613f88e88ec33a3448f842f0ec1227e44f84ad1aa907163168f390e1210bc18e818d038932be33385f708da3e1a651d0ad05112dae6628e310679104e00e800b11ae0762208c4130822106470144139c02104c704445d86ee2daa1b0c36108b92f4e6c18d8485fb0bf46574a119b2e42a24fcc1d513f124ee7348d8685a3190c2e782d091730694865867701351dce50880e88de3324474f8ca88037006c65442fb82ba347406b417182e224ec2e98fd4840f0b6c10382fb05a9147e0f38ba288af3d2c5e9437588960dd214ecda91dae115c14e86f11b01115e76b8da908ae360428f80c911ea1dcc3fec9a31fc62b5a3b9ced3179207443bb86ef1b75115e76b8da908ae1ff43b989888ffb36a476b820f0ffa07445958a3288af3f8c6e889a3019223d40b58bc9132e1ddc225872b0e7a22e422b46f185ae0744595895f1fc628ca14ec51f01920a7447a451f836e147a14ecda91dae0a4437881d1053a1b8c3c0854f0c0d1bc67b2818d094a0b9465b8dbb1ce21bc437782770ef21c0418e8605194617840014ed78afe43cc7f189ec9b77129417280711dae1ff26d4c57d229643926c0c96b1fc629b2651ca8b1fc625ca125c06b04952c862508ebe93c3161488348358a86) (q (ReplayFast.packedGroup 6 0x112c71081ee84bb19b4102804306de24a401c8366813f097404f43f196f21a745cf43eb802219b40b185010066421401281ef127a3f642ef823d0d3e3b2c1f1c66d040a0d9e713816507f50d6e336816309f600cc26186fb08ad08de59d81f71671058e0d3803306620c9484280430bbe0fac1b383e307e205e433a8e3f03de09cc00781c900ea09140e984370c2208dc2bc835b02c510de842836f10750fee33685df013e0fd66aa81d287e300cc1988fd91806076a1f1c025127a0f8a1f5c1a700660cc48428e210eda0f8e0f78fd8816307c404c80b086cf300c0d3866d0142081447a868c865f1f4c40a40438086128446c8043006612842ef83670b060cba1b3c043006622cc0ed80a10942129c06e825d19a224fc13d8d7f065a139212ec17303a620543f88712840b33140c384fa82c733446c589488087010c45988310142076c0b1820502e6074c40a8bb1126908166688d7f03af09ec49f4163906222cc02181db00660cc47a180f71c4e074c04fc8f519a1010e3368043013e18742fc8675177a19b430e85f90ba20fb42c38281045a368204fcdf302c6156c72c809e82c720c42c380431be60b8445980330bbe058c30885551d5e3a2c34a867503be3cbc7bb803703ae0ebc21b809f103613342658e27030602ca04fcdf3106222cc04f41d787460fea0b1c8311806010c6f988b3006619b430e893d0baa17e433a883b1d161a541fa836707d63cbc0138ff5069a06fc1988323012e081471380b2813f23d4264889e80870b842c38c031be608644598831006619b42ef88d3030e132472d83ed099a24047ec832307e241bc38c82931c923b3c0b18bd900862e646fd8bab03ae0fd41f1825d16622fcc04f8bfa87e337cc41888b30b0e300c46984c907da15542ef866d00660b8472d84cd1202061c713832320de1c648338183033a296c05990c507e1240676181ea91c305e434e824691a700cc4698f031cb20c8c71f8fd891a723d444fc2f519d91dc621486ad0aaa1dc2418c8b301b90bde06e8f1517d20bda3e9c0e716cd1e4e3138eb48ec32ec485a8ad08d1b076c6588cd101ce205226fc4351de9028626f80a11322271c0668b4a8d0f18442ee409d813a389a1f8c3f1075d02761988fd880cb3cbc0068074808b02740328cd90d0e01143464699967a2d442d48b488d0b07cc3f18ff1216519ce0f987e31fe21a622a5c303191d01ce01b8f7d00e60fc478244df81420372267c0dd1695111e0ed8e27088d0bf67a182fc888f11141498fb503a636321b9c43309be44c40c68fca81430dcc0508447014219b430e85f915c5111e2aa8ae286e722cc33683730946069c70a844686e71114553836906e6437c5f04373886a2fea050c51101422a9c1b9855b0cda177c5f484cf088a128c0d390dc899f336c762839886e70284288866d06e6174c418437381422a9c01983730a9619cc34284cf01a2370c5184685954e152c28885df13aa27a40f380d119de336430882368ce70284553854b019227bc267c1d505421b7c362907488973fc48914447887e3a32050c0a113de370c51e437392b6370c4a640b5a03a111a050ca3d00661a142a0861108961914288866d0bbe02d405082e905e624042818a710ce609ac44f8ef91bb6272c14a82971dba0dca050c58b0bd619b42ef80b505e629c4339891915761d84050444b85c619b42ef858520ae26445738add16c6306c55d8ac915be4484068844b099d02860508ade8d0b161433685df0c3a0fb428882e30066415c05d8e5b0d0a0cc4191869d05021f4c2a388d30f2628ea469c5111aea388c70947d39482151c3c9c1e71b551a1633682e30bbe038c5f4851116d61a144b38737927a2bfc41d468582aa054471389908c4700cc19283231fb21a5478a8ee91c4d188657f83ae89bb1a5478a40338f261cdc528866d0c4618842e885d50ba6177c72387d30b16189439b866d0c46150401982e111a500ce39b866d0fa628f41c8858b0d0a188c2a0862109ba0a8436f867f1c9600cc4eb44dd8cda1cdc3e98a3d0722188440a803380661f4c2c5866d0c46150431085e109b900ce2c5857d14562eb45198033148d234e6f089d689bb18942d5871f09b91cde39b87d39b3e1f4c526489fa1861c4478986c88fa71a146cf8baf20a51a163428d9f128e22cc3428d9f0fa62ad406889828fa71a146cf894714ae1f4c3c988d3134a266c805889e91a7034456c8ad10866227e2588de7116a37ba3e9c6851b3e2b2c6cf868501a2264a3e3c51f0f3b3fc434e83388d0b1a1439bc66d0c46367c0f38ba31d5607cc7f881ef0d3a003c0108e19216d1a1634285cd8b9a28ca342ca3314ae1e7439b80d112b61a144ae479d9b3e28d406889608e6f1e4c8358a368d0b12c42c587d31b3a10cc01945cd81a626c229dc66d0bbe168434285cd17d214ea342ccb913ae15fc0c545cd830e0b8426a85df1be6161c2648b63099a037447a8cc71962064407389b08b4332a465c872b19e628aa29dc0dd11ea33b229acb6717fe118c5f5452d95ca385c57744f983aa27ba233c5432202039c57143a19e16267a1cfc667098644341e343738bfa368c1d742c98a56087c7d2422784d2398a095d109212d02ce4cf89450256257a044c4b10c4a23dc3ce85a1024e12c416484f9044e2fd404486850f323f7452640898b06) (ReplayFast.packedGroup 6 0x3f7c3ee4131826a24c4098866d0bbe04dc09990570f5504de3e5805300a2034c3c886b50e5a3acc3e841318cda177c0c3813320ae0724098881d101640943fb413180a601440c880cf02621ad43968eb3026e216a0e4c05300a2219c2408812830f2b4433685df00a22154099813720ae20120bac92d00a201540ba8187189231342b6851518a905d6496817500a20154631856d04e9061e02885170a32322c2b68c5a82eb015c0288bf7189d05a63928b72826b24c4099813482cf209436b8820826b177c3349057026a1fdc40287ab02ce1fe47638e9b0d9d059e2fb9009094e32e4405413580a601440b4813502ce1ad20b4c0cd01a61f2a0b3c72d1d0a221c14f85c508b221520b1c1331f790546313869a829317fc003411b977e063464840ef976a08242638c7281db083c2c282df02122e6c344907b04ee01ac14b867d17420ba48484065894a160c66e840300da0192060c49d05d902ce756896a8117017402f808b011a2df2058c30b0f19028603c81de813f11142c38ce280eb002c03a409d856a046a047cf33049d01e6012804480eb007403940458b0a143c106804480e718f40ef907a80cb017c31d40458ae640dc2bb40438342372a01ac1511af100ce059866d0bf2187401985310086023c45b844500c900ce05980430cda17e42ef803303b60b8401a82431abe3c9c5c78eaf20ae3df201ac66d016622dc021808f088a00d44bc8bfa806b028433680b300661a5479788b7018100ce33680b3116e17e430e85df178200cc828875901ee148c4828f42806700cc04780b317820c8c198866d116e0114021836921ea00d42228315013a111c4bc807904322d9c5c38c93024e059c0764045806a19b405985f90c3a1504021808f116e11141b480a100662f0419180451e5e02740394045811e02cc5e080430cda22dc22283690bf218742ef800d004601d47b680b120ae132417a8bfe806b19b40218ca701ba1374022814902aa00a401a80e300423db40f58fd8808b00cc33680b309ba22dc0508f070bf218742a08043011e11141b48045178203bc1918073852625e45ec8b6715022eac1528072808b19b405988b7011e010c2228369013e0112077c66d016622dc0508f070183010c047844506d21f4c1ec8a2a816b17d41478f6a8167058c0508043011e03bc05a80b312be26040f384331b6e369c71f89a28167058c01980a10086023c05980ef016a18442ef816914662acc07381e7086634540608da682d302840478ca90e561d34397867f0066010c059854101de14ec2588fc10c2205a453f871514cd05a6050808f19521cac3a6872f0cfe00cc02180b30a8203bc29d84b1094e184433686852012188c5288ac706e61d844e8416380660284021808f016603bc3088ad3133e16847e084a7096229ec8048afa81df2b4457985f11332291c654828f01ce079c88c40b58142010c0478e4d01ee02cc2ad83a30882107c29a40b3811e010c050866d0c3a0fb42e9816302d21cdc02380b301de0a0405a88b50882388c20d841d07e20ecc3e690a317fe081417a909d1add02d633680330086023c0b181690e6e011c0598323065a02d430e85d1076a0d342fe80970b0a13fa0b4c369088a0e6414941638d3a09cc0f88edd062502ce7a580b281df023c02180f7012e02ce220834c816300641648dfa813f02c42fc85310c39023e017808f094619b40d38e151d1a010c21f408f91ea133a03cc36901ba0a4c47a89891e463382039c957011e2562032c369008b37ec149402f80f24214021866d005e17dc022825d127a3a2c57f8f03165a43342a583ae808b00cc01780a100f2128c06e90851c7e19047ec8323016a3c0c83384a7098638ec04f402f806601e425180dd0936190431e9085008619b42ef81c9005e061c2718e2721161844480804504b60ebc3e680b3030621e2022c3810d5900be0e4807300f2126c2518641210a135401980ef087600bc1918ff11fb100be06e80430cda0c5419e869d1c8a00bc7cb838f089a0fc401180111ade3cbc03a8b41169a389c593864704c205a420c87ed0d8500be336833d1c8a1a7406e8043014200bc1f88163076635bc10287cd1e5d00be336833d1c8a00cc34e80dd0c220ea447a866d067a010c05085df16822d340ba82051ee61d6407b806510fa0d747a18b27185e08640178b37008a1054208420597d6118c65841c980e601e424d84a3210a00cc2ef84f1040a07bc3f180b10392115434383b4840b00cc19880dd11ea116a039c03300f2128c842804300e60cc427880dd127a2bfc1d78cc311ea1a62039c66d008601e412e864100e6081419e425d89c624f457f8771075d081624d863d210a03bc21d8cfb1c8a442a0b1c0dd1b4a251c5a640738066074403c84a301ba18f402182e9064638c42098e2702c603bc21d80731c5625ac77982910db23b7c15f820110e6076a0b1c49b09c606242698429127a188203cc66d0bbe01e46aa81da80f319b40b184fb1c2a00cc102908500f209747ec832d064602d41f182b31c76060c3ea80dc85672e64050832f03a50976336836707c501e63368163210a010c03c844b19ae07ba03cc0590066097430885410cda058c27d8501040a010c2ef8fd904ee08f41ad869f047e00d47a180791c4e3d241fa8bbf056625aa12ec3eb02c6421412e883a86cf))) (q (q (ReplayFast.packedGroup 6 0xae022805100ae005c03d809f05ea323200bc09f001201ec02285df00a2005c04c80972046109c211830f007600ac0928f79054615bc2ee85f9037224b40f9820b0565005e04f800900f601142ef801702fe00ec08785f716c63c0c382835c821f0b940bf810f00a201544e28c5902d20a243ec416980aa01440bf8125182a31847218c5b08c6045a087c2691b2900ee04f80091f4a0c2c028804500aa319404f8fa518c2002403d814d18b1005e04f800900f60114028856d1f4a005c2fc830b125a17f40f9802b056604940b44017813e002403d856d1f4a177c00b8bb300563de4151901e8057027c7d2800900f601140298051186a30e40a68c2c802f027c004856d1f4a0114172805300a2005c25290b9005630d461c815f185a191c064818680570b940c28409008a013c0bb810f0056009c01d89b682d3082c0dc4017813e3e94004807b008a01447218c09079a008c0d78125215606e408b820b1842321c6418461002e05a4452401780ae06ec3a584d90386234448d83d7002d082e08b8051029a322c2318c22837301446408c7d1832118c47c8909095a23ca0d7c09f1f4a002403d804500a6014461a8c39029a0c2c616414d8c8e045c49384a91235027e03d804500a6014402a809f030606246178c270ada1c64264409f80f6002402290651cb6177c6178e291ef20e5c01085dd0996014402b8099085a10a4285814d12590026022800900a6014402a81111ea10026022805300a201547a881af0dae002416690870fb1002610581af0012084c3ec82691445002608a8045035e0b942ef83350b0600247cc8b8d0f85002602781151686002425283dd013d00262c1804f001232920d7c07b008a177c0dc81af0bee408c1ae820f04460b2c0bf41af835e01141198daf210e0b62119c04500f606e4111cb9b144615a462541b9808a014402b8055041e31720a6c14d03da313a0d7c07b008a2e6c0ccc079044501ee1a5807a830f061c44c407b80f601140cc81130b0e015c0288055078a103c652885f18b906661e28c2e80f70b942ef807b02c719940b1407b893e0114172805300a20154164819900f6309c85c8c2d065e30bc029805108660f242208c308333014c02a832c82d3281c493411791422424177888480f7045c089849f008a0b940d781611e2a16145aa404585ca177c03d866502c6011402980571126243c36786f50e8602c617c88e2810b05a476840839b62083c14b82d5060e2e82040c723050d01ee038821900f60204041808500a606640588045038622940dc88c88387014c02b805100aa06ec38e8b950386226a058c92701622342022c2e5008a01ac490804f00a601546d885850122083c2ec829706fa42dc69882d517721a2c68c84d71a6906660228071093e0664189807100a601541a582c9046a0d346988d43046608bc1368d8f17690d3602980550866234443d8ee50dee1e7c76088c0846b01c411a8433065f2344177887a846b0b942ef805300ae01546a38d31046a08bc2b68fbd1a7635442d38d3f0c2e353a189c37d1c9a42ba164c05300aa226c43b857d0d95066603888c90afa0d2c4938625114a014c02a8f5714f1011616486310cca01141898113022e01ac21885710aee08340028198838721ec4628e911dc906ee02980551dbe06ec451891b1dca222a0ddcedf0e76014c02b805517f2120c5eb88988373242c53c857d037502c6029805700a2246c4848b950d7e3112022c04504660b2433281b906fa18c409c806b0bbe248418983fd0232044c2488199079642dc0e189fd0c121834305892d224e35d42a283b501610c4e49082c90cca22a449b805310d6238c839890e808b0b24332863100e2013c029805506260114452832d924e366453c86251ead0c4e03580710696044408a820f02121dcc03c84311a05011602782c90cca06e4318806b00e20c4c022866506fa18c41c0834f076218541d74313859219940dc837d0c6204e41728313004a008c28683cb06aa38a4196856d065e42242ad8b76865f339c30b861517990cb67908d608627013c1648665037218c40358071008b0c4c6b0804503323a1c1e6404580e201142048113079227f472243138272051c03582e50bbe0834117856f004e38b406185dd0c1217e430681f310850b260a385df11210afe099864283e309ac0f842b398a2327428e8c8683e304c40f842a58c8e210413e88ae84eb014402a85128487207c2f78dec840b21dc422903d113107c610282df048607c402880550f7e1ebc3dc82618d9e0976379825b8da6144a121c05300aa209c608887e83e303440c388928393144c83b8f1e826304c4498805300a207243e58243100a120442a41c9839207c412187aa83e307240f887330dc63b1c3fb824385c6081609980ba83e3034475988fe839304dc35a8e850e5a034c58d413780a601443c84135a11e173c3644131826204d409b87eb026a04c409b891711d603445f84137826e07243e581c900ae2354664885483bf11c401941c980ae014c17c87450dee1d04391873f0e5a2fc433685df00a2203406986cf0f721eac19a8b950f8904de09b88f2830f395c36741378fae236c65487330dc63b1c43041358262248c48588f9089e014c02b84830e8a1bdc3678a79026e219c2fb9009094e04d209bc92710ce23e402984b5026b) (ReplayFast.packedGroup 6 0xee01d8892808b1e44568403b80a6015477286ef1ee100ae004813100a601543fc8ee50ff5005e24d81331d7d0026498813103e200ec022802b0bee1994004890b11b6066c3eb4009802e00ac36b800900a6015c3138065103e214403d885480cb005c01580090dae189c0328827117a160481a40658c4e0aec029805705f21cfc3a18e850f123ffc2be8166805700ec004802b124e20cc12888668057002401d804500ca2d6c015407b8b0238ca032c82f10c201941478cf68057014402a802b00f63cf4420402b80a6015c43a802b103d01ee178805300ae2fe477d90ba80cb2184178891a808b005c16f85df02c6005c004812f00760114493883310ce279413e8d10808b011442088250c4a0212022c05700a20154022857f0a261b543928b95050e2342022c05100aa096a01dc009002e177c41188a50076228c097889b0b0204cc3e78665115e0204768403b90960024411805300ae227417c905d0e7d00ae1a2874317f1005e01580170012015c02a830b007601144108899108a0bc46d9827d012636f2022c009002e00ec029805100aa0114420887505d6097416040458012005c01d805300aa3b9437b879f008a219c760885a808b014c02a8ee50dee1e7c37986d304ea20cc7fb882a8077014c43b88af114a212c3b486f70f3e1934450402b80a600ac253803b008a21dc42587691e363f72022c0090056129c01d8045002e01ec102404580a6015412188208077002400b80448057005c004804500aa00ec015801700ca21dc185884505e236d2032c009002e00ac02a806500a6304203dc2ef013d019602980551046208412188408057005c004807b00ca00ac41984b1105500ae004801700f601940158a7909622212015c017001200ac004801700f60194256805300aa0b0c3798723013e228c1e28ed11135027e029805505861bcc36980510a250196029805100aa22bc4208065113101ee00b8009022e01ec258802a80f7210444c805300aa3042032c25d058501160288055115e210413088988077005c01d80090ada1abc2b7804500f6027c03280c301e224b42fe8da481873fbc49683891b4901960a285670bbe051c321856f0fc204e476d86150c12185c062809504220f9c15185dd018601946b982c8818b1abc7ca8924813f00242b6804500f6014464e8c950b520a2c636407b808a15bc2b3856d08360df40288c9d00121abc3f08c6d0b4e326c221805101e20e8c159892c808b15bc2b380090ada1abc01d8017008a01ec04f810f0fc20312087c017217a03c4496858b126d03c62fc8bda818b106c2b7856d0d5e03142fc85370aaa110a062c56f1db615b40628b6d024a05342fe81b8818b24b4151856f1db61abc2ef80511dba085c167802101e617f42c58175115e210443a8eb90c2209f45c08dbe813f01ec0228567001200ec1458009002e00ac76d85df00a2027c06284d70b52169461f8c6f027a04ec79240c580a2027c2d48c6a813f014463482a518fd01ee022856f0ace00242b6803b002e177c0a28147027e04e41be864300561f8403d8139013e18544d9409f9ada16a46ac407b8ace15bc2b687e10d5e135c7b9809f1ab22c7c68a80fb00f5027e30a86190c1633f449685fd142101ee3d7827d0f7d011601d80510012005c01585670ada0114587807b085e027c258882b1976228204fc8af1976210203dc56d0bbe014464b84d71932311c09e813b02ee190c15186150c1618bc80d8c70808b002400b802b0ade159c2b686af0bbe05140a3813906fa190c3f0804509ae383430a860b1c2233f449685fd01e101164d986151aed00ee01d856d0076002402980510ace15bc0228c351aa60df46a687e10b5234f2022c03b0012011403d809384c60a0a03dc07b06fa014c0288c39186e169c614407b80a601441be8c3300a6014430d8c2a808b00ec2b785670012014c0228d510fc234ec2d38d4f00a6352c30d8d3e808b00ec2b78009002e00ac26b843300f60114457889b095a2db4451407b904a21045b684ad105d01160288055039100ee029805502fe34d41be8d31008a00ec6994045802e00242ef802b02fe014c02a84d71a3204cc0a7403b80a6015430c8d288057014c0288055114a249c53c883304ba3b9200bc009009e014c02a8017204600ac01d8f031f4a15a42b68d3512da34640bf805300aa158c1be87e11a62349c26b88a504fa20ca01dc02b002e002433285df0076011438c805500a634ac0bf85630ad2053c3f08d191a4e0c5c4118c1110ed011600b8009005600ec32c805500a634dc02281330ae5011602980550a16143c49685fd1a5a14746fe8d228077408c2fb85df0ada1c640c4848b0e4100ae00b8e071e062cb40c08308802f199400485df002e00ac01d800900a6015c02a8d2f04da01140998092808b015c02980551a5e002401d86cd037e34840e686af1a4a15943f0804480770024029805700aa1c6401d8d2f0d5e09bc2b2856b1a4a06fc3f08d21008b07d469c403b8012005c33285df005705140a382be802f17dc2ef805700a2015462e8c2f002e3c0c38c83970aca15ac6b540178cca17dc028805700aa317461785df0d9a1c840e58ba9191a22ac1ac8253190a0a2c60e846313b6319a004c5df00ae014402a804500f6002404f801718ba30bc0158f031f4a42ac38280c51a0d)) (q (ReplayFast.packedGroup 6 0x2f20c2c2f1051e1c2437186830632167c7d1417f888a2ff20bec58f0bf6198c6ab84a70dd62b420bbc5f501ce1b9439a8e97208211a20bac4a91a2505a61ca8be282cf15fc4e94009801214120b1c4f3029609047354035845e00d20a7cee10e8d01562be843300a9053633a88e0828b07b40f981c7057104fe4838af88277154421a827b0ffd04e625684b5147504de0c081831e0504d630d8dc4826734044414131932e2b3c0688add148a0a3c073850921dd04962e1855a81db00cc80940b591fa32da051c5f7214100be56789c901a626b200dcaf1005e006c0518019026228e454880b50c5643843d18a4515da150c49c84bb03a20b5c0768120816b04cc0928a7515222b3c56e891d016a2722099c9110cce0b7409985871f9210f42e785c9159e404456e8bd513921e846e98ab1034504ce55f857d0b86291457685430ec904c60518a9115d604c40998abf0afa1e8c5228aed0a8616e44978938826704c416b87a3148a074441a8aec8263438453a8acf1f02272405a8125957e15f461e8a44816b371c52240a380a229d42a780a303a229142f4903f0c0203243bb86ef005a36ec5678f811391028e0928ef280a30bfc58882ff00a21e8c051401b95e2006c577402f95e2006c57789f30a9e075449c8a448037006400d8acf132e0c5433285f7033632bc575401b8032265c00d846d005e2a4200dc5f7016a2a3c5688adb1f82290c53c85f501ce4024253801a816b2b7456786650bee32a47e087290e561b943a68a9102621f6c05a90091eea0bfc16d84a7030605f419e8cb91d762c0c17e822d228626ba05aca05016a29da098c0330bee155430d8e3f0ea22e8c88f8a04825f38fc28f41259472346a05dc2df017502a621a903301521c1a08bc0d11911043e0688ad481e3154414940c58f3a32f2061c0d106a50306060828105c219b415e879d03ba17443638cbd19f608ec6d040c185c219b415e879d196902c62fd85f715f21744158851f02f209cc25c409f8bf6014a049c0d303563acc5068b750e6502262ea86c8810b02142e480c1005a07442fb85fb0bc2175440786c9206221745004085810a19a42e487471185021602485f70cd217ec2e487470736076c734880f0ab22c743ab8af513ee2b1433f855c8103020433485fb0f3a0cec2fb8559101e33144814081810201242fd85f70ab2293c52685491be1020633485fb0f3a0cec2fb85e1198a203c2ac8903149e257c5228eb7146501ee57981e7148d019617f86611a0232da02bcafd00922bd202ac6dd181e3ee43b181fb0b65014e6e18af880a30bfc1718669041e2ca451182d503064492022c20f0a161dcc2359090807715f4474402b897a33943a68b84802f18fc1fb888d168e0582004c017001200ec3bb854f1c3e3bfc43a40178056002401d8777112a24b4022805100aa1e8c13f8e1f0c0a207c2de8016808b00ec3bb8009008a387c422404580761ddc37380090056015402285e9219e1bb40fc8600808b00ec3bb800900a6011430040538a9e0022027c2d7110100ee471804f00ca1cf4029805705f201ec487816b0dde00ea03dc05700a61cf417c86ef0d6600ac18a8051118a1b3c3c8887b06962002032c6d10056014402a8064809f1b44015805100aa013c032c5131071013e02b80530e7a238c17c83cf0dde01940e8804e80cb00ac18a80090242243c1a5803a809f1b6c7d1886a805700240158605001217a4022c5e710b500ee367889280571ddc37788a9007600ac3348219107a0b8402786cf11260bfc327820f1b362c0c0a382d080571ddc01d80090eea389438586ef009e015c028886b126e17a40328893041e00ac02282e9139604d40388921172a233a022c64b16d20112032c05300aa0b1a015c8170eee1acc01540458b12244c496403b907215fc3bb86d10451002601d8131109600244118051045500ee01d8009107100ee0ea827d00a2015411285c11e89005e0ea82248013014c02b803b0d6a1ac4742873b0162005c004881111b6034c44388608077002440b802b826e238a00bc13100a60144032807b002e22743c880d316c9005e032802b026624c400b866500f600ec2ef813100a6015c25981930d6a1ae474287071f461e9418e831b03a209dc1748f0310fe0b74597824f090e12140d68d1e8057005c024807b00ca014c028802b0dc21ae4022402b80921e94568401780f601940158131115e020400b8926810312cc35a8e850f4a23ba03dc02b00f604c44578065002e249c25986b511de1cb40698eb31211005e01d802b11320b7400b893080f7012443380650262212c42a84b301a61ad43968eb310b5019609880090ff600ac40e8049102624c433285f7100a066c3d5403b8076002440b403b8076014c0288065009201ec56840658056014c028807b11dd00ee01d84b30d623b7c367403b801204c4029805100ca1fea015c009026200ec01587fb010205ac43b808911410206015813100761894042889a80f71d4c367402b80a6015401d802b09661ac476f8ee51c4a1adc391805700a22e54467816b0e4e2112015c03b0c4a002402b8051005605ac79d88008057002401d87f90056202c37b83788077161449885df001204c4029805100761fec452866b09362cbc43b80658d9e1bd435c8791113900ee2c2893100760b74490849b1d7d) (ReplayFast.packedGroup 6 0x124322854d003501060008148806301243228c4102e63104186854d053a0dec01886670092000400486451472006c2a686010eee1b6c0208065119616ec4d440658fbe2852020c0490c8a006c2a680310cce00040048a8b119627aa018c0010bfe170c2db880f0092225c147802f0c4e06fa004c00900ca01242f0803100ea43840dd40318b9200240208065000200c433380490bc2020456e89ef147a2a34313828f010e271c14e8c3a810f0cd4538869b1656088461240818b9200240248667006201940208f810102189c870833513910206032829d160d010603280090cce17842e4808100ea010409081d110ae2162040c0650062002402485e10c0a1ddc395877913ce19143aa8627157e370400d40658bee293c01880650bee42d44d040658bee2b92018c5f700622b52020c4a3112100c60048667009217842e480310c0a1ddc3bc86db14662b3c7d188ad03a243b47028891024100c60008a33151617843028b2b036e1ddc3c086ef0e1200c453680750e2500c658582eb20e2270404389ec801317ec2f08065000200245688a8b0c0a1ddc3ba877f0db61cf437287350e9228cc5698ac9110e3e8c018804101022b3c2548e8320b631143c9844f0d2e02ac28d90ce8083019400080090bc22a2c2fd8ad30c0a1ddc36d8a331f46074409081271566221c064877f0e921de4568854312de15f47f98ba7181e0354567400980ca17842fd86050eee1b6c3bc8093001215f460780cb15e6291c53c85430f4a3fcc04e80410111032e0328093001215f42f0815100ca3e042f086050eee024c004857d181e032c56e8a710082271a065c0651f0217843028777012600242be8c0f0e56191441f8eb32072032400d80cb01aa282402089b081ab1dd4372828f0b8e02c2065c5fb091a010467a40b18efe1d24648818d07b6129c219877d0cfe1ddc36d825722623e8c04e8e1d04ee07445df8bb513b1002600085e10bf618143c087090eea1ddc36d8a2b15862b044668abb15121e9406a88870d0202740658009157e01048348a6680131e4c25486eb001102760908f671361024e03280810bf617843028779053a22b45768543011301942fb85e10c8a006c1c8846f0aae2c92040c5d10ba62db4329878480eb17442ea86c90caa1c42032c5f715aa01942fb85fb15f2293c6e189f701620bfc04440658bee17ec57c8a4f15ca2bd40498a7d139e019456286290c8a151c6e188f721ce0d8c6f2905f13ee129c36e801b04ee07445da40658bee29f452785fb15f217242528dc313ee0bb46e38a9880c70da4021c135168900766078a668007000c2fd86690b1e1974192832105fe2e9406c850b21960cdc4264003803a010c031880f00063fc40008af90a3e293a001c09d000219a419c8b23010201946aa80750005027600082e10103076c49d4063803a1562021c2b5003b19a42fb8ea1003a0bfc58a91250cb9007600e8ea100c5007638c8fa501b60c047c98325032a2edc1ea8bca800319a40a782e3000206841818f290675000600e814f05c617fc3348043094a397431b80008087230c00ec0430b0a007418080810ba2195473a857081031614021801d05fe13dc2ff8fb70139019619880808087010c00e404b8cbe10b432e401d829e012c334858500ca00746e5859b1c7616541c2865d0d261982032c5ff056a053c2c282e30cd20ce414081c3005a41ec25281630135010e02185ff05fe01947c9832511ae44942398db880cb053c334801d00ca05740b1c891224a17242e581d482bb053c0b1806b00e20074032804b0c7a05740cc41d58cb610944f0419980f207520b1c14f05fe012c03984a502c6055c0cc802c83ab0e140134163829e012c17f8073094a42ac0aec695005901ce17186570fa90076171805b003a002c02c807302b9019671d8b61029d010e0a782e30bfe19a43da81a70086075403287a7098238ec458833c80cb17fc0a7804303aa08740d387b50cd2139c03281630cbe13dc40d4163829e1ed4021821d09ce17fc0ea804b0cd2069c032890d00d601c425182e30b92058c01641d586062cca021c14f0f6a230c02181d50602383c86987a683ab17fc599814e808719a41818f430085053e0258645029e0e440e6c01b0397189c0e4cc41037505ce1c8801b0c4e06ea0a7c66902e60b8473c804b21c2053c44b81ba838f0a7458c41c385c20ca41988e8b0102000a05ac66905fe0f7c05a885e837f0a743014173829e225c00c86050ef2154c0b9804b148a12dc4eb4173927205cc7c08712810b021471d414f8e2e053c2c283be829f012c1bf82ff0e2e1ec440440858986206a025c14f035e02140258c4103860b8426384c50cd212742c38fb7182638ec30287770db606fc0e886fd1c6e3d820e1c14f010a310430287770db606fc40a81730f4a1c4a0dfcef3165628220ddc29d0d35053e24f82e30096131c262814f0cd216147db8c13224a38dc32e414f8096053c46141b99c0e056c0648f2a829f127c17184c7098a0124334814f1cba165c31c809a8097012c0dc8c1f0cd238dc40d86610ba6303489241b98792117c717404b8cd202140dc865f0606012c0d741b98ba61e140d7c12103a206b681881ab965615f4515408585fe310c16d85ff056a021474741898bfe119206ac0d5036d061e0bd908682db12c47e940bd82da)))) (q (q (ReplayFast.packedGroup 6 0x19655e898301ce28b2000c001000a044c3ba86e50eee1b6c03281011fc628cc5418a8a8203044c3c0895f030a25ca032c0050ff9000608080010ffa18942f1806521e61a6a032c00102261ddc5af811700c9044e5e48cde82232b9c085cb0114e1040608085ff0776157c23b818882030404082c087211d0406043866f05c20004149858506e2418c2508e050262074408085e3020a270475e89be820b021c33782e106e238140e885ff0a7a28cc1dd89388203274456b8361158d023e047802681ff371414940ef85be068474940db8b12162c09f40d980121d4206ac1170201032e3129092815702ac3ae89ba8163143c0108215052a00c46ea8f5e8157153c002903f1292153c2f48601030a1e02054c52d139d028e20d84210ae1027620e8093927a0e1a044c2b519a9021e2ef82b51609020e2c58a508103127c2c3807107820d942004075819e3332015c4ad005501b60cb81171fb501a628887c680bf15fc7fe402f97a6362200dc61b167d006600d800515aa00bc4f6805f003242145698dc31465017e01789ed0afe09ec0ed8713003601245678627000a2b542a880690946017c545828b196635f430d81c480bf154401781db0e26001456a80331466017c5ce40698aa200bc0ed8713003601240028ad500d22a2c01980dd11ea332c30d8cd280d315444f6857f04f6076c389831500d20a2c659861b1af900be519801b000a2b54004802f151609fc0368019210a2b4c03a810b05d229b4135819d09d501b600d800515aa00240178fc707220492034cacf0c4e239c0e284a11565017e00d800515aa002430d8ac921aa09644c4402f851e006c0248acf000a2b544728009006611b44c48ac90032039c227855102ee02043508677219603fc04288f51e2e0c0c04d401b800a2b5433285df15a228cc147806900360e4421a855113120abc0368033034a270430d89ed17d205fa00dc0191466006c56981e7000a2b5471f80690cca00242a38989055e00cc30d812b1591006e5198ad1000a2b5433285df001215540518ac900362704017876f13da2fa4559857d00be29b402a8c0f0106169c890405f800a2b5433285550146002480484a700bd020e2be8b730eae1d2433f8fa080d3001456a86c7010601a42aa801880d326245688009072201a45368751151609fc05440839466001456a812f15a50206519801913122b4c0028ad50cca00245648e3921aa0ddc073845d1a0901d62f98ef71d4a3a52034cad1003218a4034813b13d901a64c48629086a001456a86650bbe01a42538fa50b1228cc03689c117d20154559406d917e1d3c26f40698c52001456a84d911ee1d3455986db16c623d4756405f800a2b54568898900be29b431488f7156603ac4f68b63138223d48108eba80bf2b244c4800515aa19942ef8ad10036270419a8a3312de2acc3c78d12805f00bc31385df0cda16fc2fb9009094e0b6c5688989159e28cc3a38ac912de344a017c62914d9006e4c487611465001601780050036000402f8ad11516270456985490bca09fc62f405f800217fc002802f05623e044d889cd137616b40f3854903fa147c4da8673135500be00285b700d20004002801b00be00642f48b2b051e18140e8877702421b6c438807500da153401786270552229a03aca8b0f4a26ea036c00500be00642f486050f021c243bb86db00d20c6c174817d1e3e1e944d54069800a163c285805f003216143d184b9080e08041dc854d0c0e1ddc36d86ef0e7a216479581d105360484438802f00da01a416282e9020a375c253868f138101b6815878280bf00140d783910c8a21c40e6405d80ba017c1014041995a0782018c2950f7900160028041000217fc3d185590a9e0ac45e8401d85be01640358083022a04445d0400580820b942c28075003a0ff424f9133000a0004004806d0796020404381ad03a20934018806b224a009c6068f0f039d021e2c283fd0cc615cc85b85d7049630347c140818b0a0ff424f856d04120834331900f061206040bd8d1c80db161424f9133092e427408985d7224a15c200ec01b00ea3104302877f0e92129c00287770102136c0c686db098a131c24f8009003a163c0368cf90cba1f9c31a81b880db163c47889130fd242542478818803b006c03a8c410c0a1dfc3a484a7000a1ddc04084db031a1314263849f024e0074036912500b6016402f8d91111a333a00ec05d003a026a040ca791b32303a036c01b00ea3104302877f0e921ddc36d84a7093e136c0c6804105ca16140dc8574803b310430287770db608244f38f2b003a303c0648a09091a29e4536888f1d8e02c2002c01b00ea00242c183c508a6020426280050ae215d42eb85d90b9601743d9806d0fe6110c3554005898a131c2cb809b000a016c7764081893e44cc28388df224901d602090e100ea150414e87870f121a6c39d87310bd2225c5198a4506ea202203ac04121c200042c28b190c0e1ddc3c0870900ea021c0408a450afa12f45154087952212f488e40818dde1b6c1728853035607444768a0080eb1b6c5458a330afa214c55940658afe27b2018c2e501de092200dc0090062006c03286670946224400085c30bfe0adc53040658cce128c44880010b8617fc15b83a12212119c58b401b809200240e5801b13e600040248a390c02199c4658a908037) (q (ReplayFast.packedGroup 6 0xa418a8007007200f61788a4e8073189477b8709213205ac5624029862a29f450e8029062a287477b40298c521bfc3848e2521362be42858029078a439c316402995ca17b43258589068618b2012c645057602a200fc10f13410076322801d13ee007c54c80250262012429f845100ae2b1452780290e021c1c36d8749110e032408d402984fa127c08c82df1e3e0c640c682e91a3a3f82012c01d13ee007c54c8ae505be189c01286330cce15fc57a862d0f1212a438487310e8611fc78f8103031a056c0649112803b24cc3d1801d0c9e2be412284ab149d0096313801f1532219400f8a9915ca069456285810c4e0b7c822871f0e761c0478f8025031a070c2518029094e11fc081870d02b500a627585d50d7900965728de515e9007e527809f0cd2293c17f865d0b1e014a00dc5870942057200bc5270a5e04ea005c0ed08da0a4c01480170086007c076801b08da002c10f802500220d5c01c85f703b2011c299817d0e3100e6076801b08da087c0088025074e007c005861b0a62377200fc017003600a4076846d0526010c01c801f043d00e6113804a802f03b400b846d06d1005e076801b09d21304014846d00161eec02d8227002e00e4056803d1ca218fc88b82af007d00f601c801700b603b4014846d0f76002c2fb866b02a2148474c830105cd00e6076802908da006c27082930b0600e41fc401781da00a423687bb0036138400b82048073095402140178bee03b400d846d09c213a400b80bb007a00e40bf836c807b03b400d84e909c2005c05d802908da012401e405b81da00a423687bb0097006c260912a807b32941a7803d03f100fe06e8438803703b42fb802908da19ac01f8b9306d2128427e804b1f8e359400d8059834a23d2025c0290cd600fc076846d06d2128427e87bb0bee13ac45c83250fe900fe0768fa5005211b4149803f0c363b3c6e2403f81da3e942fb802908da0a4c7e39009008610ac08340298052012401f80ed1d96394c06e84e71f4a10842fb84eb09da13d423682df01760bec3828561027500a6024803f01da3b2c729846d09ce3e942fb866b009617640c980dd0842139c27684f5005202dc2b480590c7e0bea02cc4ed0296054c200843e8053037427580490ed600a4446856900e61004354404b817204ec06f800f053100fe025803f01da139c7d28421165a17dc27584f508da0a4c00580490262018c02d805907de0f841f98e0f01ea02ec09b8107129e335430d808d12f5012e07680850bee139c7d28421007e012c15786c70a820124098862700bd0236046809308f60292049c16917d902365ee839517cd02162fb80ed09ce3e94210803f00962cb427584f500c6016c02c80f5055e335202dc1571b5e016c7074063841603b2025c7b5103500fe2fb80ed09ce13ac27a846d052600fc7188063009615444bd404b81da17dc2738fa50842162421780490262189c02587ad1976206c4a1404b81da002c2fb84e709d63e940258b2d011a0214059408d81da139c7d28589085e11b414986df0cfe15442da40638016018a042c0b51f8d018e4a789ef003242d44eb403f81da139c7d2846d0016186c01f404b88423e444b4403f83562edc0eb8b3e801703b401f846d09ce3e94210843f007e139c00584f509da19ac0a780630bee11b4024809d0095018e1728a9e809706740918140807f002c236803f21ae19dc049403f801611b4149866b007e053c2508062807f002c02485f703aa11b4149804306d200fc73d84a10b0e0ffa005c199044e002c01982888017066400584e10fde18f4320907b044e17dc40d8f210135002e00585f70cd6023404b84c1009604cc0d484fd1dde0b9463b400b88da0a4c11380850016007c1c381fd06d610fc02141fd835a0a22042c2270bee026c0428f2082830374401846d10fa22ac0a081fd0c3610e20a0c141052506a65968fa50bee13ac335813f08da06a404d896d1bbe0f1a0d4cfa50bee13ac33580971e6e39ba0ccc0ed03521284276819908da0a4c2fb866b1c72018a0ccc1a909da11b425184a1009219ac33b819883fb0374024813112f625ac47a8d710e72261a0d4c0ed0bee19ac0d4819d035a3f1c30d89b9124906a6076826b08da01242fb866b04160e7c0d484fd098206661b482930bee010c0cc81fd020d0666149804321ae17dc0cc8203037e186c2988924840717dc101852b0f16011a0d4c0030351082e23684e71c6a10fa102c46d052617dc335839f040619dc2cc809b0e32432c18282af020e3712101c2930ab638e45a241fd85ba3eaa02fc05f12e507e60ab8e7b1bfd07d60688b0c810f021c17b41f1810e3da20f0c0871ab507560438eae820f021c08341cf810e27c20e6c08720ad072e0439062838b021c7de41c3810e306a0dfc087180d06e6043831e836f021c74041af810e1d1a0d6c08705d906ae0438d0a834b021c19a419d810e3ea20ccc0871cfd065604388c68327021c3cb4159810e05620c4c08710d105fe043835082fb021c45d417b810e2fa205cc087017105ce04390588297021c0a54163810e08f20aec08710d905460438f9e829f021c1204149810e399209fc0870c8504ee04385dc826b17d47b1412f94f2291c7ee8af6825702ac17a89b1148e28f450c8193076d04965278af515ca2ec44e741158a7e04c2080c49d0261) (ReplayFast.packedGroup 6 0x125c098403b893204c201cc119026100de24f8130806309c40a2402d8652061a015c01915ad009e3cd8292803b11344bd823701f62d5c0fb8b58803712b43534007818e03e2000c001003900164d08001800a000438181c88003001400380010bfe006c2ac8025004e0a2c0ed8007005a06941998cbc804f000400380250bfe156400d81db056a210a012c17903de3fc4444401b841e161400380010bfe203c045804315d21df4362801b228600943ec824b014100960e8827703fd006e2ff8001101e2ba43c085590b0a001c16f814d056200e42778083143237e47a68f2c800f001400085ff19e2189440781c68003001c000807e800f001462080070e0606ea003c0010bfe001c0138583004a0b6c002850b09a2006a013c0051ace0722012c4a10329006e000800500562ab467840019816001400d82dd01d21624012816b000216bc17a8045036a33c2000c50b1816001400d80e90b2600946ed83c302d60b74000804f06221a542ed85d5052a35041ce81cf00de04340954025803603a42c9850b05ba083c012876718820014605893d228e010c01380ab14a2032c51540279816142c49e9147041e03a46ed90c305ba161401382d9171e00dc0e080311cce01cc24481b90a5232d2013c2dd1c7638ac08e82d4804b00b402f401b800a000401380250036044c3bf874900761dd4712812f09b210bc3be867f0eee1cf42a7829d009604c488183b91af6374c2c4834914fe2b9c1a389d08097302c2028690807700140008027004a006c089877d0cfe302c17a86910a9e0a742024025800a009c1708585005a00ec0e5804b0a9e0744012858505c2072c0e8805b096224e4523405b83a224e451e404b9882012c02d87950a9e18043bf874900ba0bcc1ed8a2a80bb0f6c533405b8a9e12bc33d404b958e40ec57b403b800a1c0c01d854f12961d6a01dcc4102621614285803b0096017425a854f0c020d243bb85890e7a016a02eca71138e246412f404b826200ec0138005020a0bd40858027020a04c401d8c41000a1614285844f0096153c53c86c10c01012e2c282f3009500ee62080270b0a142c5048a2b147a15f4302844f0c921b044d88105148d009e002803b004e01e402e8a59010a310409885850a1612e42b882010772390c29c85410c021ddc377873d2206018c25a80811479018e3c0870914fe2a6c8348a5080bb142c0bc8ecd0b2612e2025c13100ea0bd40888113089e018a01dc027000a00042ff803b02f619c4172807100ba1644605858500de068c0258f65201a0a2405b808e807704c452c80ab141229444d8870f1479009e60580010a1600ec6ea86f9004e1a4201dc00514b200ec042c58914ba2a6c2a7894b0b6102065468e1b14e101d619f8a508077001404085d300ea02ac3d48a0914a200ec51540758a1616142b883c9097201d41048005181617fc0e284bf0ce1020628584b902f200141858a5900020e0c5ec407f8bfe230c003407584620b94090407385ba376c107818880c71dfc3a487751c4a1ddc39e813105ea11f41dc816f0b122dfc57b83db158d0176285805d012a0824629405f8b0a328c123405b815e3fe2013c081041a114c013404b887a12841e1900280930734098403d892604c201cca4d152e061457d402ba09e26aa014cf4b1dc63862012c93914a1007e2368032803b007c527802513ee43dc00e8afd0c4a40d2012cae5004a2a6400e8afd0c4a293c14780290056006c082804a805704c42c2820f003a2bf42f68af5005616242ba83b90e22140c03f402b889e33fc7c5879902061cf40f480908053007401c4025804a0c540034025803a2bf401e801d15fa2b942f680291c163a743cc879f0db61c2418c8277004a04240e88fa3149d009600e8029062a2bf453e8a5505222b9470585ed1e3a3a7413b87990f3e1b6c3778b831de6429c4e781d10402086c07289f6803b268400e89cf019a293c0928049004a397c098401d803a2684148802b0262211c56a401d803a29f2025c9cf21ce30ec56a4039934200ac4e78ad500962bf43128e4115c900a60148afc805700ac039801e805700ac0148a98805700e4171866f035e00e4015807500bd00e601c802b80b6007c24f81ad15fa041457a802b1341016e4d090e712662b54068804300b500e657a8039134100964d08ad5004a018c025d0f702d6439a012c9cf0af62684098804b14fa43dc87382dd0b5e12840ac8a99004a2bf2025cad5139e03346b8401f94fa007c756804b0dc101d608290e713ee293c7ff8e850b1a01ce00e8afc80bf29f407589f680a72efc098404b8e62444a01ccad509aa014c02589cf0322033c87b805f15fa00e406e81b1162641b202fc05f15a900e601c805a80c729f47e08ae480bf01d4572404b95aa43dc0258a7d00af18a40688fb28097014c26a804b0229014e56a839b00a62bf40688057003a016e7368a7c80af2b544fb80d107362b1435d89ce80a7014c31288f71589014e2588ae48097007457e84ad15aa43dc0258ac50b060d7a025c43303e9010e08c849f041e0d2c5818f4f1c5500ae0d284a5126600ac038813101de0464103900d01360cac1de80e080572b543db802b139d00e6527866905b643dc0d289cf035e2b5409880d31cbd009618a8479024e009453e82dd0b0e083c05880db007a409c51f8fd08053))) (q (q (ReplayFast.packedGroup 6 0x6e000866d007a00bc4b5801b12ad00f6000866d14c6289400dc5ef05e6006c04285aa805f0004312866d01a22a8c0428dac805b00b40008007034e063401e40298002001c0d3818d005200bc01ec96b133a18a40cf88b3130900c67a08a0e805f00a4016c0010cda1c0c528802b20aa02148304029802a2f2c0008031007a001c01980410cda0b8c7e7879d005e00a466283ab074a01a4033802d1f39019e00080070cda07c410c8015034e0b8c19c8bc3047602847788067179d01a6000866d05c61e745d180070a8224941948bc30002001c0d3818d05c619b403d807d086601a41798a68805f001c0d382e303b62494194828500e600ba014c0010cda0b8c0208fcf0f3a001c019803d094a027407181db0052249478c8329005f00bc27c881501121c4a020c007007a00540d38bcb008202740ed80711721010600a8007034e06345e5808315a210cc550403d8002001c0d3818d008201bc4cc895f1f9e32fc01e406f9332016c7884041800222cc872403d800225ac3368ae3130e265403b801b010900c600081dd0ba20af401881f3007a2b8c020806f00fe256c02b8a0280ff0a3c03b899514e603444d340778c4a1c7c8308799081a25aa020c5e10ba22b345188a6b00de0bcc5cb403d80020af401881f303ca07742e88007034e063401e8ad114de01040378cbf0e3e28dc373828f0269010600381a705c601bc04f403d800200c4060803d00823f04000800703ba174415e81f3198a069c2bc85fd00ea2fbc2c589a280df15ec2b940418002001c0d382e30cda25ac53c8089141e059c3bd403d80020af400381a705c600f44b58089141500f600086291f8222cc04640318002030400a8007006619b40208049007a00c40148f18807b000401b800703ba33142e982bd002a069c253803d0bfa2844571807f00f22fbc0738d090b4a343a020c015000e069c778803100ee010453c84ad1e8d0106148804100d612b44238acc80d705c46b88ad0808312a47e08ad0806337d46f485a51bed005600082e3000e069c33680350882108420d8edd006600541d680c103ba00c409e8c130ba21b1c142802906720b342bc403591660002018c001006600541d681dd0ba200c431e84a5000e069c0518440806300040198015075a077400381a71f9e0b8c3368c130062110404e83f302be029c02080c4806300040198015075a0774171866d182617442ea80990836108401882d3006a057c05380c107d100c60008033002a0eb43638fcf000e06840168031196900d6000801500660eb436382e30cda3b8c19c823f005100560008007034e077a003c001000e00cc00a810508e1005600a8000800f0004003801585c619b419d81e30681001e000808b05c619b4003806f0fa9001e0008fcf000e38fc00a899f0a3e257a00ac001000e0b8c7dd866d00660304307884d20460364884863d0756029419d82e919aa024c064815507a21374000824d04021fbc37484a713fe298c65c8a64800f001c000801f006e3bc401982e30cda03041d683ab074a086419d8f3102aa0054000801f1de200cc0498bcf09ae3f92003c0010c7a0b8c336834101163eec7e7833b04ce055c01a806b1b4238c4003408b8002007c7b9809b01b200e4778808b0286335403b8bce8117000460180010136036400f80391de2076c5c8808b179d026e000803301521b1c1d58fcf0cda0b8c19d834104ce38fc7dd818102663dcc08180a5050a026c81180ab0292051c0a183d319aa260c28f895681570004052866d05c60cec17483410c7a08fc0b083d3019219e44b589ff14c6022453240a9800219b4171833b1dd60d02052c00105c619b419d834104ce027414240a1800219b4024409f800219b4568877b1319024e2a083ad01250276000866d02f5024e0008bcb0c362ff2047c00102c63e24782808e812303c45a7408f811e037459e81db169e07ec59c408f928218a42e6893f1ac640d2046c07f133623dc4c1408b93f212b449a4089800217d4073828f0cda034428486a30dce03f420582aa810b15ec024408381a20352040c081000215043638083151a01b4564408381062a2c0618a9a810709fc0cb8b7b125612c43808117005502065688adf15263f040c58fc5022e047c53c90ff051a1c04424407f933626942588ae280ef01dc852899c80ef12d403b407d922a293451580830099019e1748dc91b9a191c033407995c629242588a5280cf2fbc6f1806718f501de256898e80eb38f4039c0951d6101c602d893480bb2e3c0de8d60808f2f1402e8bc68087113c0ba401d807200dc021400f9b5a16fc6a4400591ea032400281050cde069c25182e302ca13f448f81b700de0fcc03b886f001e000400f861b00fa07ac02340058192069c25182e302b600740388f7301120012038c2e3034e0594251866f00de007c2518071034e1ed434581050cde0c8c30d861303b6011c7f8817d04e206fc2eb81e119cd00760648071034e128c171815b020a19bc6b4833d1ee60a141328b330c36007c0ed801d01e2186c0e98b9c80e3059474684a3034e00cc171815b03060414038843d00ee00340798e27000901c60b28e8d0cde128c0d38e15087e0fcc0db406f868204fc11f812880c712c417881b280bf11d446e861e80bb0e4c149405b886a0a4a027c47909a5012e24a81308087) (ReplayFast.packedGroup 6 0x6c0038009002a0154009828f1972010400e851f03ce1914012807504f1004e01e803b0be23f0465480270e521cac0128e250e6a1d345d183e50a3a33fc017808d07b6015a004c0010022006c003802b0032004c4c58ae300c6002200ccbbb12b1004e0008011000e004c00c402b8002004400d800700563f4c00c402b80020044003806d12bd006e00080110036001e568802b005a001c57180131475001e568802d006225740b880068063004c85a899a805b005402c804500663f0428f802514f100ae015804712b900ae0b8800715a1006e00d80198032005402a8039003b00ac0218041003a147a015c28f0bea11240738ca90a121ca4373809b055a079c0164019802200640238009832e00c40048069033600aa018c03115c642d456c4031851e00442f981e70a3e213c01282eb00622d72023c047134a147c7f88025013d011e00e851f133d00664af806d003228da00dc4b1002a2b8c0098a3100da256a009c1e705e22e8c7f88bc28023000406e88f50096006c6604007948e23ec56f4005800211c45e64001802600044af899111f62622000c00701ba004c65580010022011c4d88039031e0012023c0e7002a0bc45734013800e23d2008c00712ca023c5e1400780a2001c5e6806b00ce06941b44007800201440098091179a01ac0338007179603fc0238255009e014c0268387071a004402f8531127a24940388f6d07a6020a026cbcd00d603fc5e58099085601347ce40538002014c03e8bc280a72f340358067070e0e3402f893d0a622f0c41b8924809f0b7c251800100ce20b4029815b0852060c027400780a20b7c0488bcd094601ac00084e709ea021403c8007178601f40408ddf014e1d7c4144081800201f45e684f505be0244251806b17be058203cc327083a004476580d702c1001e5e6806b000e2d745e78bb7178e0c5c231801480a3000402880791785011e5e6806b00ce3b2c051804707160e1c030805f0a620264026852501022492051cbcd00d62e4a050c6951249027e03a8bc2810302e478a40038006020204ec00313b9002e00187c88003002c000409b82ee0002049c0030179024605d8000811f000c7ac408d8dae0002045c0031ce502260018c00810b000c73e408380063a9a03fc0031e4101f60018f0c80f7200c00040798006296203bc003025901d6001895280e7000c4fa407180060a9a009c003002501be363800080d711b400040698cca0002033c66b00010196305800080c317e4000405980062a5202bc003142501560018a8a80a3000c185404d80060a22025c003036101260018972808b000c4b84043800625da020c00312e900fe2aa8000807b000c50d403b8006255201cc003143100de001828a806b187c00040338006285a017c003143d00b60018a9c805318540004027800627ea00fc003055d007671f80008037000c5a9401580062a32007c00301022f42003c0011a8a009a002c6a51255000e00189890002001c001800515a219b40158ac9146639dc3b08a6d034a2702003c0031566001c0018ac8800f000c0028ad1086626240158a330c4a1d84021876f138202842c289ec800b0004003800f020a037400f80050035003e000801f0006076c07887130039000e01486250c4e18a432880d1001e03244b582e3006e00e400a815b02be000c03089510456258a007c0290ca203443148941001e18940288948801f00a431581d311ea003a014c02d11ea00a2016c001005a00a4068800721ca0014019861313322604017896b00aa303c47b85890e9a129c7448416805f00a400280d1133200b44c08433005e00543f282e100a2268c02284ad1b3a267a017c02901a2257c3b7894e805b00a4068802f005a000433681d30dba01644b5402d805a00a2017c0d121e600b604e88f4805336b42bf802913ae00042bd8033000e186c33687c10092279c080808e805300042be857b1e0a00a43e08101130200042bd8f050afa00a43e08101216a2462014c007145604046b888070e661b8c14f82a1051a074450485a30d9100760008033000e186c5ce401b8066186c0484015800219b42c28048800f00fc00380030002001c0d3803308e2000400d866d000e06940c6801d005200b400a8a2f12c61bc451b402d803a2b9a00ac01d13460004014801d0036001c662866d034a0054171808901ce3efc55b4029803a001c0d382e315a22b8452580891339007600d8007034e189400e8ad1005215f4017802d000e069c00d801d005200bc56882e301122662017c57d15a228ec0c5895c805b41844c740298002001c0d38ad10cda06941718a2912fe022455c401d80023f3c016801b0cda001c0d381a5002a0b8c00e84a7005100b62f585ed15c50076000801d0036001c6628fcf0cda069c0d2801505c600bc0148de91a1a17ac016402f80023f3c00d866d000e069c0d2818d00f212c409c858b144e00dc01c804b009a174c88a401d80023f3c00d866d000e069c0d2801505c617bc01484a7095a012401b803900961c6c00e4029998a063426d8f5d0e960ba47128ceb005237a4686802d88660192014c0751de200dc01c82d30bb600ea00dc007034e06340148589005a189400d819f0afa2b4453c871f0f32218c02b895c803700b40148589006a001c0d3818d000219b400d8ad114f225fc035808500ad)) (q (ReplayFast.packedGroup 3 0x1600080f71e5e01fc050400380023cbc05f8bcd20a2000c032813b0a1600047978023001a008407b8095179a01ec0018635012601947188097017e07b42ce8173142201dc5e14003800203dc797803500c2025401081ed00fe32d2000c0010022001c0308003000a00fc01a86350c6600240058cb5197a022411c8a9e801718d4318817900ba0994780800a801300dc0ed8935013a35f2001cbcd000211c40008007007e01bc0048bd10006257c4c8816d1345002601c8049000e000400780030011003e0088001179a016c5e584450116004c014800e802733540bd808700e62e42004c03f1bb20052003c0110002) (ReplayFast.packedGroup 0 0x7c000905101ee3cbc04a8021017e000c002801703d9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25851 : (runProg 6 (evenMask 217) (s25851,get4 s25851 0) p25851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h44 h46 h50 h56 h64 h68 h72 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25851 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4079,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R (R Z5421 u91 91) u106 106),Z1023,Z1023⟩,⟨Z1975,(R (R (R Z6879 u4 4) u44 44) u68 68),Z1975,Z1975⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7820,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4384 u106 106),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1210,Z5580,Z1210,Z1210⟩,⟨(R Z2319 u46 46),Z7006,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3337⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z4600 u50 50) u107 107) u114 114),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1588,(R (R Z5962 u4 4) u68 68),Z1588,Z1588⟩,⟨Z2506,Z7225,Z2506,Z2506⟩,Z3615⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4853 u50 50) u76 76) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1792,(R (R Z6785 u4 4) u68 68),Z1792,Z1792⟩,⟨(R u62 Z2792 62),Z7520,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4199,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1083,(R (R (R Z5448 u50 50) u91 91) u114 114),Z1083,Z1083⟩,⟨(R u71 Z2013 71),Z6914,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3120⟩,⟨⟨(R u7 Z342 7),(R Z4435 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5653 u106 106),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2388 126),Z7037,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3432⟩,⟨⟨Z647,(R (R Z4651 u50 50) u114 114),Z647,Z647⟩,⟨Z1635,(R Z6495 u28 28),Z1635,Z1635⟩,⟨Z2635,Z7314,Z2635,Z2635⟩,Z3674⟩,⟨⟨Z787,(R (R (R Z4892 u50 50) u76 76) u114 114),Z787,Z787⟩,⟨Z1846,(R (R Z6807 u4 4) u68 68),Z1846,Z1846⟩,⟨(R u56 Z2881 56),(R Z7601 u44 44),(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z88,Z4251,Z88,Z88⟩,⟨Z1119,(R (R Z5480 u91 91) u107 107),Z1119,Z1119⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z6936 u28 28),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z428 65),(R Z4519 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R (R Z5732 u50 50) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2435,(R Z7072 u28 28),Z2435,Z2435⟩,Z3472⟩,⟨⟨Z684,(R Z4737 u76 76),Z684,Z684⟩,⟨Z1658,(R (R Z6739 u4 4) u68 68),Z1658,Z1658⟩,⟨Z2666,(R Z7359 u28 28),Z2666,Z2666⟩,Z3738⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5015 u50 50) u106 106) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,(R (R Z6838 u4 4) u68 68),Z1902,Z1902⟩,⟨(R u57 Z2944 57),(R Z7723 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4339 u91 91),Z247,Z247⟩,⟨(R u7 Z1149 7),Z5531,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,Z6979,Z2204,Z2204⟩,(R Z3261 u125 125)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4566 u50 50) u106 106) u114 114),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1541 126),(R Z5801 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2481,(R Z7148 u44 44),Z2481,Z2481⟩,Z3569⟩,⟨⟨Z704,(R (R Z4808 u76 76) u91 91),Z704,Z704⟩,⟨Z1723,(R (R Z6757 u4 4) u68 68),Z1723,Z1723⟩,⟨(R u117 Z2746 117),(R Z7446 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3826⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z5245,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1954,(R (R (R Z6859 u4 4) u44 44) u68 68),Z1954,Z1954⟩,⟨Z3018,(R Z7752 u28 28),Z3018,Z3018⟩,(R (R (R Z4026 u50 50) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4086 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z5425 u50 50) u91 91) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1984 7),Z6887,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3102,Z7831,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z324 71),Z4390,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R Z5602 u50 50) u114 114),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨Z2330,Z7020,Z2330,Z2330⟩,Z3373⟩,⟨⟨Z621,(R Z4619 u107 107),Z621,Z621⟩,⟨(R Z1600 u91 91),(R (R Z6006 u4 4) u68 68),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2530 u50 50) u53 53),(R Z7252 u28 28),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,Z3619⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z4862 u50 50) u76 76) u106 106) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,(R (R Z6790 u4 4) u68 68),Z1814,Z1814⟩,⟨Z2825,(R Z7530 u28 28),Z2825,Z2825⟩,Z3874⟩⟩,⟨⟨⟨Z35,(R Z4216 u106 106),Z35,Z35⟩,⟨(R Z1101 u30 30),(R Z5457 u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2021 71),Z6921,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u1 Z389 1),(R (R Z4447 u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R (R Z5681 u50 50) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,Z7041,Z2402,Z2402⟩,Z3443⟩,⟨⟨Z653,Z4672,Z653,Z653⟩,⟨Z1640,(R (R Z6714 u4 4) u68 68),Z1640,Z1640⟩,⟨Z2644,(R Z7333 u28 28),Z2644,Z2644⟩,Z3707⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z4929,(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1856,(R (R Z6813 u4 4) u68 68),Z1856,Z1856⟩,⟨(R u56 Z2888 56),Z7626,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4318 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,(R Z5489 u91 91),Z1125,Z1125⟩,⟨(R u57 Z2086 57),Z6959,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3232 u64 64)⟩,⟨⟨Z440,Z4527,Z440,Z440⟩,⟨Z1479,(R (R (R (R Z5755 u50 50) u106 106) u107 107) u114 114),Z1479,Z1479⟩,⟨(R Z2448 u107 107),Z7082,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3521⟩,⟨⟨Z689,(R Z4750 u76 76),Z689,Z689⟩,⟨(R u1 Z1674 1),(R (R Z6743 u4 4) u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u20 Z2675 20),Z7387,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3756⟩,⟨⟨(R u65 Z853 65),(R (R Z5030 u50 50) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1911 117),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2949 121),(R Z7733 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨⟨Z271,(R (R (R Z4346 u50 50) u91 91) u114 114),Z271,Z271⟩,⟨(R u71 Z1165 71),Z5537,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2212 u44 44),Z6987,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u126 Z3294 126)⟩,⟨⟨Z512,(R Z4582 u106 106),Z512,Z512⟩,⟨Z1553,(R Z5810 u107 107),Z1553,Z1553⟩,⟨Z2487,Z7156,Z2487,Z2487⟩,Z3575⟩,⟨⟨(R u7 Z713 7),(R Z4819 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R Z6761 u4 4) u68 68),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u117 Z2757 117),Z7455,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3830⟩,⟨⟨Z943,(R (R Z5268 u106 106) u107 107),Z943,Z943⟩,⟨Z1960,(R (R Z6864 u4 4) u68 68),Z1960,Z1960⟩,⟨(R u57 Z3022 57),(R Z7760 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4091,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1062 117),(R Z5431 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1992 7),Z6895,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3106,Z7848,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4398 u50 50) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5626 u50 50) u114 114),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2339,Z7026,Z2339,Z2339⟩,Z3385⟩,⟨⟨Z628,(R (R Z4628 u50 50) u114 114),Z628,Z628⟩,⟨(R Z1604 u91 91),Z6103,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2613,(R Z7256 u28 28),Z2613,Z2613⟩,Z3642⟩,⟨⟨Z771,(R (R (R (R Z4870 u50 50) u76 76) u107 107) u114 114),Z771,Z771⟩,⟨Z1818,(R (R (R Z6796 u4 4) u28 28) u68 68),Z1818,Z1818⟩,⟨(R u117 Z2863 117),(R Z7563 u44 44),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4224,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1107,Z1107⟩,⟨(R u56 Z2042 56),Z6927,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z402 1),(R Z4474 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5697 u50 50) u114 114),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2407,(R Z7049 u44 44),Z2407,Z2407⟩,Z3451⟩,⟨⟨(R Z674 u46 46),(R (R Z4687 u50 50) u114 114),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1649,(R (R (R Z6727 u4 4) u44 44) u68 68),Z1649,Z1649⟩,⟨Z2649,Z7338,Z2649,Z2649⟩,Z3713⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R (R Z4960 u50 50) u91 91) u114 114),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1867 u68 68),(R (R Z6817 u4 4) u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7637,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4327 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5498 u50 50) u91 91) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z6968,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3246⟩,⟨⟨(R u26 Z456 26),Z4551,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1495 u125 125),(R (R (R Z5768 u50 50) u106 106) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2452 u107 107),(R Z7091 u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3528⟩,⟨⟨Z693,(R Z4783 u76 76),Z693,Z693⟩,⟨(R u65 Z1694 65),(R (R Z6747 u4 4) u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7391,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3762⟩,⟨⟨Z864,(R (R Z5046 u50 50) u114 114),Z864,Z864⟩,⟨Z1925,(R (R (R Z6846 u4 4) u28 28) u68 68),Z1925,Z1925⟩,⟨(R u121 Z2955 121),(R Z7738 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4015 u76 76) u107 107)⟩⟩,⟨⟨⟨Z293,(R Z4362 u91 91),Z293,Z293⟩,⟨(R u71 Z1172 71),(R (R (R Z5553 u50 50) u107 107) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6991,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,(R Z3315 u120 120)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4590 u107 107),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1560,(R (R Z5827 u50 50) u114 114),Z1560,Z1560⟩,⟨Z2495,Z7170,Z2495,Z2495⟩,Z3593⟩,⟨⟨(R u7 Z722 7),(R Z4831 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z6772 u4 4) u68 68),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7482,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3837⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5280 u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1965,(R (R Z6869 u4 4) u68 68),Z1965,Z1965⟩,⟨(R u57 Z3032 57),(R (R Z7764 u28 28) u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4100 u50 50) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R (R (R Z5437 u50 50) u91 91) u114 114),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6908,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3116⟩,⟨⟨(R u71 Z332 71),Z4419,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5641 u50 50) u114 114),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2346 u125 125),(R Z7033 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3424⟩,⟨⟨Z635,Z4646,Z635,Z635⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6247,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z7295,Z2623,Z2623⟩,Z3656⟩,⟨⟨Z778,(R (R (R Z4883 u50 50) u76 76) u114 114),Z778,Z778⟩,⟨Z1830,(R (R (R Z6802 u4 4) u44 44) u68 68),Z1830,Z1830⟩,⟨Z2868,(R Z7591 u28 28),Z2868,Z2868⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4231 u50 50) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z5473 u91 91) u107 107),Z1114,Z1114⟩,⟨Z2058,Z6931,Z2058,Z2058⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z421 65),Z4506,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5718 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2423,(R Z7058 u28 28),Z2423,Z2423⟩,Z3456⟩,⟨⟨Z680,Z4702,Z680,Z680⟩,⟨Z1654,(R (R Z6734 u4 4) u68 68),Z1654,Z1654⟩,⟨Z2662,Z7347,Z2662,Z2662⟩,Z3722⟩,⟨⟨(R u1 Z827 1),Z4983,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,(R (R Z6832 u4 4) u68 68),Z1871,Z1871⟩,⟨(R u57 Z2938 57),(R (R Z7693 u28 28) u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4334 u91 91) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5515 u50 50) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6973,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3257⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4558 u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1499 u125 125),(R Z5782 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7103 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3563⟩,⟨⟨Z700,(R (R (R Z4803 u76 76) u91 91) u106 106),Z700,Z700⟩,⟨(R u65 Z1701 65),(R (R Z6751 u4 4) u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7440 u44 44),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3787⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5229 u50 50) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1937,(R (R (R Z6852 u4 4) u44 44) u68 68),Z1937,Z1937⟩,⟨(R u121 Z2962 121),(R Z7743 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R Z297 u72 72),Z4378,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u20 Z1193 20),(R (R Z5566 u50 50) u114 114),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2295,(R Z6999 u28 28),Z2295,Z2295⟩,Z3325⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4595 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1579,(R (R Z5855 u50 50) u114 114),Z1579,Z1579⟩,⟨Z2502,(R Z7217 u28 28),Z2502,Z2502⟩,Z3608⟩,⟨⟨(R u71 Z736 71),(R Z4838 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1779,(R (R Z6780 u4 4) u68 68),Z1779,Z1779⟩,⟨(R (R u117 Z2771 117) u125 125),Z7488,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3860⟩,⟨⟨(R u20 Z977 20),(R (R Z5302 u50 50) u114 114),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1971,(R (R Z6873 u4 4) u68 68),Z1971,Z1971⟩,⟨(R u121 Z3046 121),(R Z7768 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4082 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1046 u53 53),(R (R Z5422 u91 91) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1976,(R (R Z6881 u4 4) u68 68),Z1976,Z1976⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7822,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4386 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5586,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R Z2320 u46 46),Z7013,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3339⟩,⟨⟨Z599,(R Z4602 u107 107),Z599,Z599⟩,⟨Z1589,(R (R Z5963 u4 4) u68 68),Z1589,Z1589⟩,⟨Z2507,(R Z7248 u28 28),Z2507,Z2507⟩,Z3616⟩,⟨⟨(R u71 Z746 71),(R Z4854 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1794,(R (R Z6786 u4 4) u68 68),Z1794,Z1794⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7522 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4203,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1086,(R Z5453 u91 91),Z1086,Z1086⟩,⟨(R u71 Z2016 71),Z6916,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3123⟩,⟨⟨(R u7 Z343 7),Z4439,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1355,(R (R Z5657 u50 50) u114 114),Z1355,Z1355⟩,⟨(R u126 Z2390 126),Z7038,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3433⟩,⟨⟨Z649,Z4667,Z649,Z649⟩,⟨Z1637,(R Z6562 u28 28),Z1637,Z1637⟩,⟨Z2640,Z7320,Z2640,Z2640⟩,Z3675⟩,⟨⟨Z788,(R (R (R Z4893 u50 50) u76 76) u114 114),Z788,Z788⟩,⟨Z1850,(R (R (R Z6808 u4 4) u28 28) u68 68),Z1850,Z1850⟩,⟨(R u56 Z2882 56),(R Z7614 u44 44),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4314 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R Z5481 u91 91),Z1121,Z1121⟩,⟨(R (R Z2081 u72 72) u120 120),Z6937,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u65 Z430 65),(R Z4520 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R (R Z5738 u50 50) u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2437,Z7073,Z2437,Z2437⟩,Z3505⟩,⟨⟨Z685,(R Z4738 u76 76),Z685,Z685⟩,⟨(R u1 Z1663 1),(R (R Z6740 u4 4) u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2671 56),Z7365,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3739⟩,⟨⟨(R u65 Z847 65),(R Z5016 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1903 117),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2946 57),(R Z7727 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨Z267,(R Z4340 u91 91),Z267,Z267⟩,⟨(R u71 Z1158 71),(R Z5532 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z6980,Z2207,Z2207⟩,(R Z3263 u125 125)⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4567 u50 50) u106 106) u114 114),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1542 126),(R (R (R Z5802 u50 50) u107 107) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2482,Z7153,Z2482,Z2482⟩,Z3570⟩,⟨⟨Z705,(R (R Z4812 u76 76) u91 91),Z705,Z705⟩,⟨(R Z1735 u50 50),(R (R Z6758 u4 4) u68 68),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u117 Z2748 117),(R Z7448 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3827⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5252 u50 50) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1955,(R (R Z6860 u4 4) u68 68),Z1955,Z1955⟩,⟨(R u57 Z3019 57),(R Z7753 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4027 u50 50) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4087 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1054,(R Z5426 u91 91),Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z6888,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3103,(R Z7844 u44 44),Z3103,Z3103⟩⟩,⟨⟨(R u71 Z325 71),Z4391,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z5611 u50 50) u106 106) u114 114),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2332,Z7021,Z2332,Z2332⟩,Z3378⟩,⟨⟨Z623,Z4623,Z623,Z623⟩,⟨(R Z1601 u91 91),(R (R Z6007 u4 4) u68 68),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7253 u28 28) u44 44),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3620⟩,⟨⟨Z754,(R (R Z4863 u76 76) u106 106),Z754,Z754⟩,⟨(R Z1815 u107 107),(R (R Z6791 u4 4) u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2830 56),(R Z7535 u44 44),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4219 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z5458 u50 50) u91 91) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2022 71),(R Z6922 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u1 Z392 1),Z4462,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R (R Z5687 u50 50) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2403,(R Z7043 u28 28),Z2403,Z2403⟩,Z3445⟩,⟨⟨Z654,(R (R Z4674 u50 50) u114 114),Z654,Z654⟩,⟨Z1642,(R (R Z6715 u4 4) u68 68),Z1642,Z1642⟩,⟨Z2645,Z7334,Z2645,Z2645⟩,Z3708⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R (R Z4931 u50 50) u114 114),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨Z1858,(R (R (R Z6814 u4 4) u44 44) u68 68),Z1858,Z1858⟩,⟨(R u56 Z2890 56),(R Z7628 u44 44),(R u56 Z2890 56),(R u56 Z2890 56)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4319 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,(R Z5493 u91 91),Z1126,Z1126⟩,⟨(R u57 Z2089 57),(R Z6961 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u26 Z450 26),Z4528,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1485,(R (R Z5756 u106 106) u107 107),Z1485,Z1485⟩,⟨(R Z2449 u107 107),(R Z7085 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3522⟩,⟨⟨Z690,(R (R Z4774 u76 76) u106 106),Z690,Z690⟩,⟨(R u1 Z1675 1),(R (R (R Z6744 u4 4) u44 44) u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u20 Z2676 20),(R Z7388 u44 44),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3758⟩,⟨⟨(R u65 Z854 65),(R (R Z5036 u50 50) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2951 121),(R Z7734 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4011 u76 76) u106 106)⟩⟩,⟨⟨⟨Z290,(R (R (R Z4347 u50 50) u91 91) u114 114),Z290,Z290⟩,⟨(R u71 Z1167 71),(R (R Z5542 u106 106) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2213 u44 44),(R Z6988 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u126 Z3302 126)⟩,⟨⟨Z514,(R Z4583 u106 106),Z514,Z514⟩,⟨Z1554,(R (R Z5817 u50 50) u114 114),Z1554,Z1554⟩,⟨Z2489,(R Z7163 u44 44),Z2489,Z2489⟩,Z3579⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4820 u50 50) u76 76) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1760 u106 106),(R (R Z6762 u4 4) u68 68),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2758 117),Z7456,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3831⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5269 u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1961,(R (R (R Z6865 u4 4) u44 44) u68 68),Z1961,Z1961⟩,⟨(R u57 Z3029 57),(R Z7761 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4095,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),(R Z5432 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1993 7),Z6901,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3107,(R Z7849 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4399 u50 50) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R (R Z5632 u50 50) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2342 u125 125),(R Z7027 u44 44),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3386⟩,⟨⟨Z629,Z4630,Z629,Z629⟩,⟨(R Z1605 u91 91),Z6111,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2616,Z7267,Z2616,Z2616⟩,Z3644⟩,⟨⟨Z774,(R (R Z4871 u76 76) u107 107),Z774,Z774⟩,⟨Z1819,(R (R Z6798 u4 4) u68 68),Z1819,Z1819⟩,⟨(R u117 Z2864 117),(R Z7578 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4227,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R (R (R (R Z5467 u50 50) u91 91) u106 106) u114 114),Z1108,Z1108⟩,⟨(R u56 Z2044 56),(R Z6928 u44 44),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z405 1),(R Z4478 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z5711 u50 50) u106 106) u114 114),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2412,Z7051,Z2412,Z2412⟩,Z3452⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4688 u50 50) u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1650,(R (R Z6731 u4 4) u68 68),Z1650,Z1650⟩,⟨Z2658,(R Z7339 u44 44),Z2658,Z2658⟩,Z3715⟩,⟨⟨(R u1 Z817 1),(R Z4969 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1868 u68 68),(R (R Z6823 u4 4) u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7654,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,(R (R Z3990 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4330 u91 91) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5502 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6969,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3254⟩,⟨⟨(R u26 Z459 26),(R (R Z4554 u106 106) u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1496 u125 125),(R (R (R Z5774 u50 50) u106 106) u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2453 u107 107),Z7093,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3531⟩,⟨⟨Z695,(R (R Z4799 u76 76) u91 91),Z695,Z695⟩,⟨(R u65 Z1695 65),(R (R Z6748 u4 4) u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2686 20),Z7396,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3763⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z5208 u91 91),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1928,(R (R (R Z6847 u4 4) u28 28) u68 68),Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R Z7739 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z4366 u91 91),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1174 71),(R Z5558 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6993 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3317⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4591 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1566,(R (R Z5838 u50 50) u114 114),Z1566,Z1566⟩,⟨Z2497,Z7173,Z2497,Z2497⟩,Z3594⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4832 u50 50) u76 76) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R (R Z6773 u4 4) u68 68),Z1765,Z1765⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7483 u44 44),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3854⟩,⟨⟨(R Z969 u91 91),(R (R Z5286 u50 50) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1966,(R (R (R Z6870 u4 4) u44 44) u68 68),Z1966,Z1966⟩,⟨(R u57 Z3033 57),(R (R Z7765 u28 28) u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R Z5438 u91 91),Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z6909,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3117⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4427,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u26 Z1296 26),(R (R Z5642 u50 50) u114 114),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u126 Z2377 126),Z7034,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3425⟩,⟨⟨Z638,Z4647,Z638,Z638⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6271,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2629,(R Z7297 u28 28),Z2629,Z2629⟩,Z3666⟩,⟨⟨Z779,(R Z4884 u76 76),Z779,Z779⟩,⟨(R Z1839 u44 44),(R (R Z6803 u4 4) u68 68),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2869,(R Z7594 u28 28),Z2869,Z2869⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4232 u50 50) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,(R (R Z5474 u91 91) u107 107),Z1115,Z1115⟩,⟨Z2061,Z6933,Z2061,Z2061⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z422 65),Z4510,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R (R (R Z5719 u50 50) u107 107) u114 114),Z1447,Z1447⟩,⟨Z2429,Z7059,Z2429,Z2429⟩,Z3458⟩,⟨⟨Z681,Z4706,Z681,Z681⟩,⟨Z1655,(R (R Z6735 u4 4) u68 68),Z1655,Z1655⟩,⟨Z2663,Z7348,Z2663,Z2663⟩,Z3733⟩,⟨⟨(R u1 Z828 1),(R (R Z4985 u50 50) u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1893,(R (R Z6833 u4 4) u68 68),Z1893,Z1893⟩,⟨(R u57 Z2940 57),(R Z7695 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4335 u91 91) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z5516,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6975,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R Z3258 u125 125)⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4559 u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u126 Z1530 126),(R Z5789 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7105,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3564⟩,⟨⟨Z701,(R (R (R Z4804 u76 76) u91 91) u107 107),Z701,Z701⟩,⟨(R u65 Z1703 65),(R (R Z6753 u4 4) u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7442,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3820⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5238 u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1948 u46 46),(R (R Z6856 u4 4) u68 68),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2963 121),(R Z7745 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4379,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5572 u50 50) u114 114),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2310,(R Z7000 u28 28),Z2310,Z2310⟩,Z3326⟩,⟨⟨Z547,(R Z4596 u107 107),Z547,Z547⟩,⟨Z1581,(R (R Z5856 u50 50) u114 114),Z1581,Z1581⟩,⟨Z2503,Z7220,Z2503,Z2503⟩,Z3610⟩,⟨⟨(R u71 Z739 71),(R Z4842 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,(R (R Z6782 u4 4) u68 68),Z1787,Z1787⟩,⟨Z2772,(R Z7491 u28 28),Z2772,Z2772⟩,Z3861⟩,⟨⟨(R u20 Z983 20),(R Z5418 u91 91),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1972,(R (R (R Z6874 u4 4) u44 44) u68 68),Z1972,Z1972⟩,⟨(R u121 Z3055 121),(R Z7778 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4083 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1049 u53 53),(R Z5423 u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1977,(R (R Z6883 u4 4) u68 68),Z1977,Z1977⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7826,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4387 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R Z5592 u50 50) u114 114),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z2323,Z7016,Z2323,Z2323⟩,Z3341⟩,⟨⟨Z609,(R Z4614 u107 107),Z609,Z609⟩,⟨Z1594,(R (R (R Z5990 u4 4) u28 28) u68 68),Z1594,Z1594⟩,⟨(R u57 Z2521 57),(R Z7250 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3617⟩,⟨⟨(R u71 Z748 71),(R Z4858 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1797,(R (R Z6787 u4 4) u68 68),Z1797,Z1797⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7528 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4211,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1097 u30 30),(R (R Z5454 u91 91) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2018 71),Z6919,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z344 7),Z4443,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R (R (R Z5666 u50 50) u106 106) u114 114),Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z7039,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3434⟩,⟨⟨Z651,Z4670,Z651,Z651⟩,⟨Z1638,(R Z6695 u44 44),Z1638,Z1638⟩,⟨Z2642,Z7326,Z2642,Z2642⟩,Z3677⟩,⟨⟨Z794,(R Z4897 u76 76),Z794,Z794⟩,⟨Z1852,(R (R Z6811 u4 4) u68 68),Z1852,Z1852⟩,⟨(R u56 Z2884 56),Z7615,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4315 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1123,(R (R (R Z5482 u50 50) u91 91) u114 114),Z1123,Z1123⟩,⟨(R (R Z2082 u72 72) u120 120),Z6940,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3211⟩,⟨⟨(R u65 Z431 65),Z4523,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R (R Z5741 u50 50) u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2441,Z7076,Z2441,Z2441⟩,Z3512⟩,⟨⟨Z686,(R (R (R Z4745 u50 50) u76 76) u114 114),Z686,Z686⟩,⟨(R u1 Z1669 1),(R (R Z6741 u4 4) u68 68),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u56 Z2672 56),Z7377,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3741⟩,⟨⟨(R u65 Z849 65),(R Z5020 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1905 117),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2947 57),(R Z7728 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨Z268,(R Z4342 u91 91),Z268,Z268⟩,⟨(R u71 Z1161 71),(R Z5533 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2209,Z6981,Z2209,Z2209⟩,(R u126 Z3291 126)⟩,⟨⟨Z499,(R (R (R Z4568 u50 50) u106 106) u114 114),Z499,Z499⟩,⟨(R u126 Z1546 126),(R (R (R Z5805 u50 50) u107 107) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2484,(R Z7154 u44 44),Z2484,Z2484⟩,Z3572⟩,⟨⟨(R u7 Z707 7),(R Z4813 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1739,(R (R Z6759 u4 4) u68 68),Z1739,Z1739⟩,⟨(R u117 Z2749 117),(R Z7450 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3828⟩,⟨⟨Z917,Z5261,Z917,Z917⟩,⟨Z1956,(R (R Z6861 u4 4) u68 68),Z1956,Z1956⟩,⟨(R u57 Z3020 57),(R Z7754 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4028 u50 50) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4088 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),(R Z5429 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1987 7),Z6889,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3104,(R Z7845 u44 44),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z326 71),Z4394,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R (R (R Z5619 u50 50) u107 107) u114 114),Z1235,Z1235⟩,⟨Z2334,Z7024,Z2334,Z2334⟩,Z3382⟩,⟨⟨Z625,Z4624,Z625,Z625⟩,⟨(R Z1602 u91 91),Z6079,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7254 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3632⟩,⟨⟨Z758,(R (R Z4867 u76 76) u106 106),Z758,Z758⟩,⟨(R Z1816 u107 107),(R (R Z6793 u4 4) u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2851 u53 53),(R Z7557 u44 44),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4220 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z5459 u91 91),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z6923,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4466,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R (R Z5693 u50 50) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,Z7046,Z2404,Z2404⟩,Z3446⟩,⟨⟨Z657,(R (R Z4675 u50 50) u114 114),Z657,Z657⟩,⟨Z1643,(R (R Z6716 u4 4) u68 68),Z1643,Z1643⟩,⟨Z2646,Z7336,Z2646,Z2646⟩,Z3710⟩,⟨⟨(R Z808 u72 72),(R Z4952 u91 91),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1861,(R (R Z6815 u4 4) u68 68),Z1861,Z1861⟩,⟨(R u56 Z2897 56),Z7630,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4322 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,(R (R (R Z5494 u50 50) u91 91) u114 114),Z1127,Z1127⟩,⟨(R u57 Z2091 57),Z6964,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u26 Z452 26),(R (R Z4529 u50 50) u114 114),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1487,(R (R Z5760 u106 106) u107 107),Z1487,Z1487⟩,⟨(R Z2450 u107 107),Z7086,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3524⟩,⟨⟨Z691,(R (R Z4775 u76 76) u107 107),Z691,Z691⟩,⟨(R u65 Z1689 65),(R (R Z6745 u4 4) u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2683 56),Z7389,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3759⟩,⟨⟨(R u65 Z856 65),(R (R Z5042 u50 50) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68),Z1919,Z1919⟩,⟨(R u121 Z2952 121),(R Z7736 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4012 u76 76) u106 106)⟩⟩,⟨⟨⟨Z291,(R (R (R Z4348 u50 50) u91 91) u114 114),Z291,Z291⟩,⟨(R u71 Z1169 71),(R (R (R Z5545 u50 50) u106 106) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2285,Z6989,Z2285,Z2285⟩,(R u126 Z3303 126)⟩,⟨⟨Z515,(R Z4586 u106 106),Z515,Z515⟩,⟨Z1555,(R (R Z5823 u50 50) u114 114),Z1555,Z1555⟩,⟨Z2491,(R Z7167 u44 44),Z2491,Z2491⟩,Z3589⟩,⟨⟨(R u7 Z716 7),(R Z4825 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z6764 u4 4) u68 68),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u117 Z2761 117),(R Z7479 u44 44),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3833⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5271 u50 50) u106 106) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1962,(R (R Z6866 u4 4) u68 68),Z1962,Z1962⟩,⟨(R u57 Z3030 57),(R Z7762 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4045 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4098 u50 50) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R Z5435 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1995 7),Z6905,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3114,(R Z7851 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4400 u50 50) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),Z5633,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2344 u125 125),Z7028,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3388⟩,⟨⟨Z631,Z4642,Z631,Z631⟩,⟨Z1606,Z6183,Z1606,Z1606⟩,⟨Z2619,(R Z7283 u44 44),Z2619,Z2619⟩,Z3645⟩,⟨⟨Z775,(R (R Z4875 u76 76) u107 107),Z775,Z775⟩,⟨Z1821,(R (R Z6800 u4 4) u68 68),Z1821,Z1821⟩,⟨(R u117 Z2865 117),Z7582,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4229 u50 50) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,(R (R Z5468 u91 91) u106 106),Z1112,Z1112⟩,⟨(R u56 Z2047 56),Z6929,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z4491 u50 50) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5712 u106 106),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2413,Z7055,Z2413,Z2413⟩,Z3454⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4690 u50 50) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1651,(R (R Z6732 u4 4) u68 68),Z1651,Z1651⟩,⟨Z2660,Z7340,Z2660,Z2660⟩,Z3716⟩,⟨⟨(R u1 Z823 1),(R (R Z4973 u50 50) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1869 u68 68),(R (R (R Z6825 u4 4) u44 44) u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7657,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R (R Z3992 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4331 u91 91) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5508 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6970,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3255⟩,⟨⟨(R u26 Z460 26),(R (R Z4555 u106 106) u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1497 u125 125),(R (R (R Z5777 u50 50) u106 106) u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2454,Z7096,Z2454,Z2454⟩,Z3533⟩,⟨⟨Z696,(R (R Z4800 u76 76) u91 91),Z696,Z696⟩,⟨(R u65 Z1698 65),(R (R Z6749 u4 4) u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2700,Z7438,Z2700,Z2700⟩,Z3767⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z5213 u91 91) u107 107),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1931,(R (R Z6849 u4 4) u68 68),Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R Z7740 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z4367 u91 91),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u71 Z1175 71),(R (R Z5560 u50 50) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6995 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3319⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4592 u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1574,(R (R Z5841 u50 50) u114 114),Z1574,Z1574⟩,⟨Z2498,(R Z7192 u28 28),Z2498,Z2498⟩,Z3595⟩,⟨⟨(R u7 Z725 7),(R Z4833 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,(R (R (R Z6775 u4 4) u44 44) u68 68),Z1770,Z1770⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7484 u44 44),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3858⟩,⟨⟨(R u20 Z971 20),(R (R Z5292 u50 50) u114 114),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1968,(R (R Z6871 u4 4) u68 68),Z1968,Z1968⟩,⟨(R u57 Z3034 57),(R Z7766 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4062 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4119,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,(R Z5441 u91 91),Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z6911,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3118⟩,⟨⟨(R u7 Z336 7),(R Z4431 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5646,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2382 126),Z7035,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3427⟩,⟨⟨Z641,Z4648,Z641,Z641⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6395,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z7298,Z2632,Z2632⟩,Z3671⟩,⟨⟨Z780,(R Z4888 u76 76),Z780,Z780⟩,⟨(R (R Z1843 u4 4) u44 44),(R (R Z6804 u4 4) u68 68),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R Z2876 u120 120),(R Z7595 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4246,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1116,(R (R (R (R Z5475 u50 50) u91 91) u107 107) u114 114),Z1116,Z1116⟩,⟨Z2067,Z6934,Z2067,Z2067⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z424 65),(R Z4515 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5720 u107 107),Z1461,Z1461⟩,⟨Z2430,Z7069,Z2430,Z2430⟩,Z3469⟩,⟨⟨Z682,Z4730,Z682,Z682⟩,⟨Z1656,(R (R Z6737 u4 4) u68 68),Z1656,Z1656⟩,⟨Z2664,Z7350,Z2664,Z2664⟩,Z3735⟩,⟨⟨(R u65 Z840 65),(R (R Z4996 u50 50) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,(R (R (R Z6835 u4 4) u44 44) u68 68),Z1899,Z1899⟩,⟨(R u57 Z2941 57),Z7699,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4336 u91 91) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z5519,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6976,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R Z3259 u125 125)⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4560 u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1535 126),(R (R (R Z5790 u50 50) u107 107) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7122,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3566⟩,⟨⟨Z702,(R (R Z4806 u76 76) u91 91),Z702,Z702⟩,⟨(R u65 Z1704 65),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7443,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3823⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z5240,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1951,(R (R Z6857 u4 4) u68 68),Z1951,Z1951⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7747 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4382 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u56 Z1197 56),(R (R Z5575 u50 50) u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2316 u46 46),Z7002,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3333⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z4598 u50 50) u107 107) u114 114),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1582,(R (R Z5862 u50 50) u114 114),Z1582,Z1582⟩,⟨Z2504,Z7222,Z2504,Z2504⟩,Z3611⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4843 u50 50) u76 76) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,(R (R (R Z6783 u4 4) u28 28) u68 68),Z1788,Z1788⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7512 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3862⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5419 u91 91),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1973,(R (R Z6876 u4 4) u68 68),Z1973,Z1973⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7791 u44 44),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4084 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,(R Z5424 u91 91),Z1051,Z1051⟩,⟨(R u7 Z1981 7),Z6884,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7830,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4388 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1232 u72 72) u120 120),Z5597,(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨Z2325,Z7019,Z2325,Z2325⟩,Z3372⟩,⟨⟨Z620,(R Z4618 u107 107),Z620,Z620⟩,⟨Z1595,(R (R Z6002 u4 4) u68 68),Z1595,Z1595⟩,⟨(R u57 Z2522 57),(R Z7251 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3618⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1813 u107 107),(R (R (R Z6789 u4 4) u44 44) u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2818 126),(R Z7529 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4215 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1100 u30 30),(R (R Z5455 u91 91) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2019 71),Z6920,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z387,(R (R Z4446 u50 50) u114 114),Z387,Z387⟩,⟨Z1361,(R (R (R Z5674 u50 50) u107 107) u114 114),Z1361,Z1361⟩,⟨Z2401,Z7040,Z2401,Z2401⟩,Z3437⟩,⟨⟨Z652,Z4671,Z652,Z652⟩,⟨Z1639,(R (R Z6713 u4 4) u68 68),Z1639,Z1639⟩,⟨Z2643,Z7332,Z2643,Z2643⟩,Z3679⟩,⟨⟨Z800,(R Z4927 u106 106),Z800,Z800⟩,⟨Z1855,(R (R Z6812 u4 4) u68 68),Z1855,Z1855⟩,⟨(R u56 Z2885 56),(R Z7623 u44 44),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4316 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1124,(R (R (R Z5488 u50 50) u91 91) u114 114),Z1124,Z1124⟩,⟨Z2083,Z6945,Z2083,Z2083⟩,Z3231⟩,⟨⟨Z436,Z4524,Z436,Z436⟩,⟨Z1473,(R (R Z5742 u50 50) u114 114),Z1473,Z1473⟩,⟨Z2443,(R Z7078 u44 44),Z2443,Z2443⟩,Z3519⟩,⟨⟨Z687,(R Z4746 u76 76),Z687,Z687⟩,⟨(R u1 Z1672 1),(R (R Z6742 u4 4) u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7383,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3753⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5023 u50 50) u107 107) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1909 117),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7729 u44 44),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨Z270,(R Z4343 u91 91),Z270,Z270⟩,⟨(R u71 Z1163 71),(R (R Z5536 u50 50) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2210 u44 44),Z6986,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u126 Z3293 126)⟩,⟨⟨Z503,(R Z4570 u106 106),Z503,Z503⟩,⟨(R Z1547 u90 90),(R (R (R Z5806 u50 50) u107 107) u114 114),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2485,Z7155,Z2485,Z2485⟩,Z3574⟩,⟨⟨(R u7 Z710 7),(R (R Z4816 u76 76) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1751,(R (R (R Z6760 u4 4) u44 44) u68 68),Z1751,Z1751⟩,⟨(R u117 Z2755 117),(R Z7451 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3829⟩,⟨⟨(R u20 Z926 20),(R (R Z5262 u50 50) u114 114),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1957,(R (R Z6863 u4 4) u68 68),Z1957,Z1957⟩,⟨(R u57 Z3021 57),(R (R Z7759 u28 28) u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),(R Z5430 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1990 7),Z6892,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3105,Z7847,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4397 u50 50) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5625,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2336,Z7025,Z2336,Z2336⟩,Z3384⟩,⟨⟨Z626,(R (R Z4627 u50 50) u114 114),Z626,Z626⟩,⟨Z1603,Z6099,Z1603,Z1603⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7255 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3633⟩,⟨⟨Z770,(R (R Z4869 u76 76) u107 107),Z770,Z770⟩,⟨(R Z1817 u107 107),(R (R Z6795 u4 4) u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2862 117),(R Z7561 u44 44),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4223,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R Z5463 u91 91),Z1105,Z1105⟩,⟨Z2030,Z6926,Z2030,Z2030⟩,(R u126 Z3200 126)⟩,⟨⟨(R u1 Z401 1),Z4467,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5696 u50 50) u114 114),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2406,Z7047,Z2406,Z2406⟩,Z3447⟩,⟨⟨Z663,(R (R Z4686 u50 50) u114 114),Z663,Z663⟩,⟨Z1644,(R (R Z6725 u4 4) u68 68),Z1644,Z1644⟩,⟨Z2648,Z7337,Z2648,Z2648⟩,Z3712⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R Z4958 u91 91),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨(R Z1866 u68 68),(R (R Z6816 u4 4) u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7631,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4326 u91 91),Z194,Z194⟩,⟨Z1128,(R (R (R Z5497 u50 50) u91 91) u114 114),Z1128,Z1128⟩,⟨(R u57 Z2095 57),Z6965,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3245⟩,⟨⟨Z453,(R (R Z4531 u50 50) u114 114),Z453,Z453⟩,⟨Z1490,(R (R (R Z5762 u50 50) u106 106) u114 114),Z1490,Z1490⟩,⟨Z2451,Z7089,Z2451,Z2451⟩,Z3527⟩,⟨⟨Z692,(R (R (R Z4778 u50 50) u76 76) u114 114),Z692,Z692⟩,⟨(R u65 Z1692 65),(R (R Z6746 u4 4) u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7390,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3760⟩,⟨⟨Z859,(R (R Z5045 u50 50) u114 114),Z859,Z859⟩,⟨Z1924,(R (R (R Z6845 u4 4) u28 28) u68 68),Z1924,Z1924⟩,⟨(R u121 Z2953 121),(R (R Z7737 u28 28) u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨Z292,(R Z4350 u91 91),Z292,Z292⟩,⟨(R u71 Z1171 71),(R Z5550 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6990,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,(R u126 Z3306 126)⟩,⟨⟨Z519,(R Z4587 u106 106),Z519,Z519⟩,⟨Z1557,(R (R Z5826 u50 50) u114 114),Z1557,Z1557⟩,⟨Z2493,(R Z7168 u44 44),Z2493,Z2493⟩,Z3591⟩,⟨⟨(R u7 Z719 7),(R (R Z4828 u76 76) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z6771 u4 4) u68 68),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u117 Z2764 117),Z7481,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3835⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5279 u50 50) u107 107) u114 114),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1963,(R (R Z6867 u4 4) u68 68),Z1963,Z1963⟩,⟨(R u57 Z3031 57),(R (R Z7763 u28 28) u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4099 u50 50) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,(R Z5436 u91 91),Z1070,Z1070⟩,⟨(R u7 Z1996 7),(R Z6907 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3115,Z7852,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z331 71),Z4402,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R (R Z5638 u50 50) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2345 u125 125),Z7030,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3415⟩,⟨⟨Z632,Z4643,Z632,Z632⟩,⟨Z1614,(R Z6194 u28 28),Z1614,Z1614⟩,⟨Z2620,Z7294,Z2620,Z2620⟩,Z3653⟩,⟨⟨Z777,(R (R (R Z4877 u50 50) u76 76) u114 114),Z777,Z777⟩,⟨Z1824,(R (R Z6801 u4 4) u68 68),Z1824,Z1824⟩,⟨(R u117 Z2866 117),(R Z7590 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4230 u50 50) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,(R (R Z5472 u91 91) u106 106),Z1113,Z1113⟩,⟨Z2057,Z6930,Z2057,Z2057⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z4492 u50 50) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5716 u106 106),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2415,Z7056,Z2415,Z2415⟩,Z3455⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4691 u50 50) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1653,(R (R Z6733 u4 4) u68 68),Z1653,Z1653⟩,⟨Z2661,Z7342,Z2661,Z2661⟩,Z3719⟩,⟨⟨(R u1 Z825 1),(R Z4981 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1870 u68 68),(R (R (R Z6829 u4 4) u28 28) u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7673,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4332 u91 91) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5509,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6971,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3256⟩,⟨⟨Z462,(R (R Z4556 u106 106) u107 107),Z462,Z462⟩,⟨(R Z1498 u125 125),(R (R (R Z5778 u50 50) u106 106) u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2463,(R Z7097 u28 28),Z2463,Z2463⟩,Z3534⟩,⟨⟨Z699,(R (R Z4802 u76 76) u91 91),Z699,Z699⟩,⟨(R u65 Z1700 65),(R (R Z6750 u4 4) u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2713 u114 114) u120 120),Z7439,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3773⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R (R (R Z5216 u50 50) u91 91) u114 114),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1936,(R (R Z6850 u4 4) u68 68),Z1936,Z1936⟩,⟨(R u121 Z2961 121),(R Z7742 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4371,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1182,Z5561,Z1182,Z1182⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6996 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3321⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4594 u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1577,(R (R Z5842 u50 50) u114 114),Z1577,Z1577⟩,⟨Z2501,(R Z7198 u44 44),Z2501,Z2501⟩,Z3596⟩,⟨⟨(R u71 Z733 71),(R Z4837 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,(R (R Z6779 u4 4) u68 68),Z1773,Z1773⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7485 u44 44),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3859⟩,⟨⟨(R u20 Z974 20),(R (R Z5301 u50 50) u114 114),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1969,(R (R Z6872 u4 4) u68 68),Z1969,Z1969⟩,⟨(R u121 Z3045 121),(R Z7767 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4195 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R Z5442 u91 91),Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z6912,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3119⟩,⟨⟨(R u7 Z338 7),(R Z4434 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5652,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2384 126),Z7036,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3428⟩,⟨⟨Z646,(R (R Z4650 u50 50) u114 114),Z646,Z646⟩,⟨Z1633,Z6471,Z1633,Z1633⟩,⟨Z2633,Z7301,Z2633,Z2633⟩,Z3672⟩,⟨⟨Z783,(R (R (R Z4889 u50 50) u76 76) u114 114),Z783,Z783⟩,⟨Z1845,(R (R Z6805 u4 4) u68 68),Z1845,Z1845⟩,⟨(R u56 Z2879 56),(R Z7596 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4247,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R (R Z5479 u91 91) u107 107),Z1118,Z1118⟩,⟨(R (R Z2079 u72 72) u120 120),Z6935,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z427 65),(R Z4516 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),(R (R Z5726 u50 50) u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2431,Z7070,Z2431,Z2431⟩,Z3470⟩,⟨⟨Z683,(R Z4734 u76 76),Z683,Z683⟩,⟨Z1657,(R (R (R Z6738 u4 4) u28 28) u68 68),Z1657,Z1657⟩,⟨Z2665,(R Z7357 u28 28),Z2665,Z2665⟩,Z3737⟩,⟨⟨(R u65 Z843 65),(R (R Z5006 u50 50) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1900 117),(R (R Z6837 u4 4) u68 68),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2943 57),(R Z7701 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4338 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5526 u50 50) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2200,Z6977,Z2200,Z2200⟩,(R Z3260 u125 125)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4562 u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1536 126),(R (R (R Z5796 u50 50) u107 107) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7141 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3568⟩,⟨⟨Z703,(R (R (R (R Z4807 u50 50) u76 76) u91 91) u114 114),Z703,Z703⟩,⟨Z1712,(R (R Z6756 u4 4) u68 68),Z1712,Z1712⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7445 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3824⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5241 u50 50) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1953,(R (R Z6858 u4 4) u68 68),Z1953,Z1953⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7751 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4383 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5576 u50 50) u114 114),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2318 u46 46),Z7004,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3335⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z4599 u50 50) u107 107) u114 114),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1583,(R (R Z5959 u4 4) u68 68),Z1583,Z1583⟩,⟨Z2505,(R Z7223 u44 44),Z2505,Z2505⟩,Z3614⟩,⟨⟨(R u71 Z742 71),(R Z4852 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,(R (R Z6784 u4 4) u68 68),Z1791,Z1791⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7518 u44 44),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3863⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z5420 u91 91),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1974,(R (R (R Z6878 u4 4) u44 44) u68 68),Z1974,Z1974⟩,⟨Z3071,(R Z7792 u44 44),Z3071,Z3071⟩,Z4078⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25851 ok25851)
