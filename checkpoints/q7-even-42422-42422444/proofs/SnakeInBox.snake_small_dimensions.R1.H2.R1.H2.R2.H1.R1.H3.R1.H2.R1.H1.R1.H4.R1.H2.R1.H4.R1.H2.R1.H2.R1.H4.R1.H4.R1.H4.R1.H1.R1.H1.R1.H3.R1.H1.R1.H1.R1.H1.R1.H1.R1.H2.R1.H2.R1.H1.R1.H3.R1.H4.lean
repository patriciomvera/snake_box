import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s34832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900814488306286603) (lf 972885277557784644) (lf 57349)) (node (lf 2886000675) (lf 1080962874132054068) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 7969714090555602108424) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960551) (lf 7305658333195195957270) (lf 7449960551) (lf 7449960551))) (node (node (lf 221195) (lf 109958276907019) (lf 221195) (lf 221195)) (node (lf 10994466657705893576714) (lf 1117004865827602486) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 6493920523659648335884) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 7305676349792728727578) (lf 3318163) (lf 3318163))) (node (node (lf 11879587985) (lf 7379472334386467536924) (lf 11879587985) (lf 11879587985)) (node (lf 16174686383) (lf 9150566955237920948296) (lf 16174686383) (lf 16174686383)) (node (lf 136354476007624) (lf 828759097855049740) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244337) (lf 7010528450110397169700) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 9150620974244193681436) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 666609718516678668) (lf 175926223028272) (lf 175926223028272)) (node (lf 1035953273856082082) (lf 7305649324896429572116) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424613) (lf 909820590197129258) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204359) (lf 1116987274916986924) (lf 8781650087062056714310) (lf 1204359)) (node (lf 55528894341157) (lf 900818888634728500) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745161) (lf 747672311913824264) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856913457) (lf 855785094336987158) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112710479093893) (lf 1008926172358901850) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510409228) (lf 1080990361923141686) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901350691461298454544) (lf 828744804203675660) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3244301) (lf 828753601639006240) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 8855247889082935050268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 8855419052257054507084) (lf 12148170915) (lf 12148170915)) (node (lf 120410617757850) (lf 8191246158425383026700) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375425) (lf 101166076264484) (lf 3375425) (lf 3375425))) (node (node (lf 86321998758028) (lf 1026915279751790636) (lf 86321998758028) (lf 86321998758028)) (node (lf 13356277955) (lf 5534653800828964536328) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 855785094202769428) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539307) (lf 8781650074967428808752) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483134469) (lf 1116991672695062580) (lf 1071978764487688286) (lf 2483134469)) (node (lf 99517413499013) (lf 8412724202890844700724) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410282221763) (lf 101164197412872) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 882787995705966614) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 1035951066443415563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 9150503900445091135552) (lf 3154468903) (lf 3154468903)) (node (lf 14497235092) (lf 8781343810401557757964) (lf 14497235092) (lf 14497235092)) (node (lf 3277083) (lf 891813892027105312) (lf 3277083) (lf 3277083))) (node (node (lf 450583) (lf 8486367050803601473564) (lf 450583) (lf 450583)) (node (lf 101167217803412) (lf 8412724223781565628506) (lf 101167217803412) (lf 101167217803412)) (node (lf 123160269373598) (lf 6493929535256949604372) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162443) (lf 828755801064947750) (lf 3162443) (lf 3162443))) (node (node (lf 14966595743) (lf 8855337969871575646252) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 7305577260705321746440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 81370840432660) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 108864000032838) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 1008911878707740736) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 981890277923356726) (lf 12416508069) (lf 12416508069)) (node (lf 13758980293) (lf 909801898499457032) (lf 13758980293) (lf 13758980293)) (node (lf 16712122552) (lf 1071939182068891670) (lf 16712122552) (lf 16712122552))) (node (node (lf 1187857) (lf 1080990361923141643) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 8855473088855513284672) (lf 1450033) (lf 1450033)) (node (lf 1540282755110715414) (lf 8191093036038052151308) (lf 1540282755110715414) (lf 1540282755110715414)) (node (lf 3227943) (lf 891800692518862880) (lf 3227943) (lf 3227943))) (node (node (lf 1261056275651919880) (lf 9150503880653881835548) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12752142490) (lf 1026943867457142880) (lf 12752142490) (lf 12752142490)) (node (lf 15101313184) (lf 693635713455046676) (lf 15101313184) (lf 15101313184)) (node (lf 3408215) (lf 909818391173873702) (lf 3408215) (lf 3408215))) (node (node (lf 123705863954589) (lf 1008900881645305900) (lf 123705863954589) (lf 123705863954589)) (node (lf 4899528771) (lf 7969669054559328321544) (lf 4899528771) (lf 4899528771)) (node (lf 1630363545429098570) (lf 8191075027137100775446) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441023) (lf 7969885257028256448574) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548869) (lf 1008900880973791239) (lf 999906876395864132) (lf 548869)) (node (lf 11476967587) (lf 8043645206227906461748) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 6272631650169745866760) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927727) (lf 747680008495218710) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269899) (lf 981896878013235276) (lf 1269899) (lf 1269899)) (node (lf 11745468587) (lf 119853881704502) (lf 11745468587) (lf 11745468587)) (node (lf 16040714439) (lf 7305577262904345001996) (lf 16040714439) (lf 16040714439)) (node (lf 3449251) (lf 891813891624452122) (lf 3449251) (lf 3449251))) (node (node (lf 1812111379) (lf 8486276978811053899804) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 9150593976835685220424) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224275530) (lf 792710507210866700) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391797) (lf 765702101975515172) (lf 3391797) (lf 3391797))) (node (node (lf 18143888187405) (lf 7379508371979579588652) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389089) (lf 1071933684980760588) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134604255219359170628) (lf 6494001592850987663380) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3359079) (lf 999900284157935664) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335435) (lf 918833285130780683) (lf 111057654382666) (lf 1335435)) (node (lf 10773348923200854310916) (lf 8265060178308352278580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119310502125705) (lf 7453250292487068925960) (lf 119310502125705) (lf 119310502125705)) (node (lf 1657386792662138928) (lf 101165136740374) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7527046280383705464964) (lf 1035947770391609434) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 1117024657037197366) (lf 95119232770189) (lf 95119232770189)) (node (lf 680003) (lf 675616915288408076) (lf 680003) (lf 680003)) (node (lf 3162383) (lf 747685506053357600) (lf 3162383) (lf 3162383))) (node (node (lf 3557007381) (lf 918820090991263772) (lf 3557007381) (lf 3557007381)) (node (lf 1482805) (lf 1008918473831350348) (lf 1482805) (lf 1482805)) (node (lf 6510338139) (lf 8191264172823892541452) (lf 6510338139) (lf 6510338139)) (node (lf 3522881) (lf 855774096133701668) (lf 3522881) (lf 3522881))) (node (node (lf 2214846487) (lf 7379562415175108132908) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 6272523563778688778248) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 972878684514615316) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375473) (lf 104465953325118) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9463472261) (lf 109955995058183) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 9150593965840568942644) (lf 1368103) (lf 1368103)) (node (lf 981897982156300426) (lf 882780299124572168) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 135255098540210) (lf 8781532967083465801750) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433745) (lf 1080987064931844192) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 981890278997311552) (lf 7449468967) (lf 7449468967)) (node (lf 5973368903) (lf 7231844329804901122060) (lf 5973368903) (lf 5973368903)) (node (lf 3440925) (lf 101165808025632) (lf 3440925) (lf 3440925))) (node (node (lf 10604437638) (lf 7527172387765978988572) (lf 10604437638) (lf 10604437638)) (node (lf 1396149973036711958) (lf 9150593986731289870426) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1843297) (lf 675621313334919188) (lf 1843297) (lf 1843297)) (node (lf 3342667) (lf 882806693175001126) (lf 3342667) (lf 3342667))) (node (node (lf 12819095703) (lf 8486421102795223040044) (lf 12819095703) (lf 12819095703)) (node (lf 13490495683) (lf 8191020976244990836744) (lf 13490495683) (lf 13490495683)) (node (lf 66528037642343) (lf 8781650059574266019860) (lf 66528037642343) (lf 66528037642343)) (node (lf 3187075) (lf 999910180299456586) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 1116998269764829248) (lf 1237127) (lf 1237127)) (node (lf 12416508041) (lf 1116998268757737526) (lf 12416508041) (lf 12416508041)) (node (lf 112713499443340) (lf 1071931485487497224) (lf 112713499443340) (lf 112713499443340)) (node (lf 7449862207) (lf 8781650060673777647638) (lf 7449862207) (lf 7449862207))) (node (node (lf 5435957261) (lf 1117019160754192486) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 9150666030031676768320) (lf 62126769446957) (lf 62126769446957)) (node (lf 794713) (lf 6494001588452941152268) (lf 794713) (lf 794713)) (node (lf 3195179) (lf 8781541979780278698016) (lf 3195179) (lf 3195179))) (node (node (lf 10404098780955983101962) (lf 8855419025868775440412) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1564735) (lf 9150621011627589025888) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 828750302298767380) (lf 6913040483) (lf 6913040483)) (node (lf 3391835) (lf 999890383721447462) (lf 3391835) (lf 3391835))) (node (node (lf 123708011454621) (lf 9150611975841031946284) (lf 123708011454621) (lf 123708011454621)) (node (lf 6912860231) (lf 5903651732698609958920) (lf 6912860231) (lf 6912860231)) (node (lf 1974501) (lf 6493992586751244533782) (lf 1974501) (lf 1974501)) (node (lf 123154362793995) (lf 972881979022901310) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548899) (lf 1026915279751708679) (lf 8781560015069509140550) (lf 548899)) (node (lf 12013887651) (lf 864790091615698996) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 738665111048454152) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957436235982) (lf 7231889371298733047830) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 42334217805837) (lf 1035940071326973963) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 1035951066443415606) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 8191020978444014092300) (lf 53331750395977) (lf 53331750395977)) (node (lf 3383707) (lf 882790196339834906) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 7084360458003596869660) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 1035937872572366920) (lf 16174686353) (lf 16174686353)) (node (lf 12765570287405265141786) (lf 101164465651724) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522869) (lf 7305703376888051138596) (lf 3522869) (lf 3522869))) (node (node (lf 1279039888305586188) (lf 8486313016404165951532) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115624272032) (lf 87968782811168) (lf 106115624272032) (lf 106115624272032)) (node (lf 13134604255219358924836) (lf 6494019607249497178132) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3228009) (lf 8191246178216592326704) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1597603) (lf 1008905279020367883) (lf 118754235842640) (lf 1597603)) (node (lf 99517413499043) (lf 8855355988668131672116) (lf 99517413499043) (lf 99517413499043)) (node (lf 972888033719779464) (lf 792708308187611144) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 958563) (lf 1071957876451164182) (lf 958563) (lf 958563))) (node (node (lf 253969) (lf 1080983766665396314) (lf 253969) (lf 253969)) (node (lf 11879686285) (lf 8412616123096857378880) (lf 11879686285) (lf 11879686285)) (node (lf 1728659) (lf 8781325796003048243212) (lf 1728659) (lf 1728659)) (node (lf 3293455) (lf 7010555469509138186272) (lf 3293455) (lf 3293455))) (node (node (lf 12147925139) (lf 1035913683047727132) (lf 12147925139) (lf 12147925139)) (node (lf 1387172460461588500) (lf 8855464088253328293964) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510338079) (lf 1071933684510752780) (lf 6510338079) (lf 6510338079)) (node (lf 3227973) (lf 8781532974780047196196) (lf 3227973) (lf 3227973))) (node (node (lf 4228112411) (lf 8412580083304722071596) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 7453115184498247565320) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 7453367392674450538516) (lf 135805726941351) (lf 135805726941351)) (node (lf 3482023) (lf 909834889216999492) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 126450682740747) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 9150611980239078457396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921925) (lf 8781532959386884407304) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 891795196571336726) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 1035953265466703883) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 8486511185782886891584) (lf 12819243183) (lf 12819243183)) (node (lf 5973270551) (lf 720652913172807692) (lf 5973270551) (lf 5973270551)) (node (lf 3211553) (lf 8191210140623480274976) (lf 3211553) (lf 3211553))) (node (node (lf 2214780937) (lf 900805694495195164) (lf 2214780937) (lf 2214780937)) (node (lf 16711622837) (lf 9150612001129799385178) (lf 16711622837) (lf 16711622837)) (node (lf 53332287299617) (lf 8781325800401094754324) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490125) (lf 972878685722574886) (lf 3490125) (lf 3490125))) (node (node (lf 2214846493) (lf 8265123224305089069100) (lf 2214846493) (lf 2214846493)) (node (lf 15369576645) (lf 6124994647185017716744) (lf 15369576645) (lf 15369576645)) (node (lf 62129454227529) (lf 6051252714582900473878) (lf 62129454227529) (lf 62129454227529)) (node (lf 3416479) (lf 130854232637520) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4899020805) (lf 918844284475113544) (lf 4899020805) (lf 4899020805)) (node (lf 12416589961) (lf 1026930672914726966) (lf 12416589961) (lf 12416589961)) (node (lf 6376005711) (lf 8781650052977196253192) (lf 6376005711) (lf 6376005711)) (node (lf 210014103650366) (lf 828750302701420570) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 3288604689) (lf 136348502524010) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 8486421118188385828936) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769417) (lf 828755799320117260) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375405) (lf 8191327234213792120864) (lf 3375405) (lf 3375405))) (node (node (lf 10671595675) (lf 1008892085552283676) (lf 10671595675) (lf 10671595675)) (node (lf 4228309039) (lf 8855473108646722584676) (lf 4228309039) (lf 4228309039)) (node (lf 7181492323) (lf 720657309608706068) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 792726999885283370) (lf 3318163) (lf 3318163))) (node (node (lf 1008911880453079196) (lf 864790088797044788) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127007486173379) (lf 7305604282303086018568) (lf 127007486173379) (lf 127007486173379)) (node (lf 1876141) (lf 7305649325995941199894) (lf 1876141) (lf 1876141)) (node (lf 1008892087766876188) (lf 8191327250706466537534) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 1204357) (lf 1080958476085461003) (lf 1071965570347958342) (lf 1204357)) (node (lf 29140078338083) (lf 8043681235024925491252) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729259970569) (lf 6272640657369000624136) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080995317645164718) (lf 7969786155846221561878) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000834017453136398098442) (lf 1080976070084001868) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 1035953265466703926) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 6051207673089068548108) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293449) (lf 7305649331493499338784) (lf 3293449) (lf 3293449))) (node (node (lf 12013723795) (lf 8264952078723155656732) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 1117002666804592712) (lf 3691421747) (lf 3691421747)) (node (lf 120410684874907) (lf 855760901994168332) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473719) (lf 8781442902787499622436) (lf 3473719) (lf 3473719))) (node (node (lf 88521223348365) (lf 900814488306368556) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 122053643190352) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 7305703368091958116372) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391851) (lf 96764003221552) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409359877) (lf 98963160465419) (lf 130849266532432) (lf 1409359877)) (node (lf 11611185285) (lf 8486484157588052852788) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 909828288926007304) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 8191210135125922136086) (lf 679987) (lf 679987))) (node (node (lf 647179) (lf 1026943869403299936) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 9150485886046581620800) (lf 3288719403) (lf 3288719403)) (node (lf 14564352149) (lf 7231817308207136849932) (lf 14564352149) (lf 14564352149)) (node (lf 3490073) (lf 792721502327144480) (lf 3490073) (lf 3490073))) (node (node (lf 12147925125) (lf 7379562406379015110684) (lf 12147925125) (lf 12147925125)) (node (lf 101716973625493) (lf 9150621000632472748108) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025195727) (lf 5903633724897170210836) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227975) (lf 999889283538616356) (lf 3227975) (lf 3227975))) (node (node (lf 6375858207) (lf 8265042159511796252716) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150531) (lf 5534689829625983565832) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108016365720846502) (lf 8191246162823429537812) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3252619) (lf 1071964475802632260) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 136348770959414) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 1080962874132480052) (lf 15503515811) (lf 15503515811)) (node (lf 1495239061920104516) (lf 8191246156226359771144) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 206716307144808) (lf 8191264178321450680342) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1433759) (lf 1117018060974129252) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 8486529200181396406336) (lf 16040452267) (lf 16040452267)) (node (lf 1540282755513466950) (lf 828752500785184780) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3195173) (lf 8191237162221244547104) (lf 3195173) (lf 3195173))) (node (node (lf 5972959253) (lf 8412634117704157593628) (lf 5972959253) (lf 5972959253)) (node (lf 12819259547) (lf 1080983764853407834) (lf 12819259547) (lf 12819259547)) (node (lf 1585320401054597152) (lf 828747003763834900) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244369) (lf 7969849215037097885734) (lf 3244369) (lf 3244369))) (node (node (lf 6509830161) (lf 8855419034664868462636) (lf 6509830161) (lf 6509830161)) (node (lf 13758931077) (lf 7231799291609604079624) (lf 13758931077) (lf 13758931077)) (node (lf 13282196226605860044872) (lf 7231844335302459260950) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3539325) (lf 7305793463174249873470) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13490069641) (lf 1026930672914726923) (lf 13490069641) (lf 13490069641)) (node (lf 101166211170440) (lf 1117002666804314166) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449731147) (lf 5903624713299868942348) (lf 7449731147) (lf 7449731147)) (node (lf 3227907) (lf 720660609754202138) (lf 3227907) (lf 3227907))) (node (node (lf 10805715085) (lf 1117024658043895920) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 8265123239698251857992) (lf 11879702701) (lf 11879702701)) (node (lf 15101272265) (lf 765688907835981836) (lf 15101272265) (lf 15101272265)) (node (lf 3506477) (lf 828753601907441700) (lf 3506477) (lf 3506477))) (node (node (lf 14698127515) (lf 1026906484061798428) (lf 14698127515) (lf 14698127515)) (node (lf 12953575583) (lf 1117019159479009382) (lf 12953575583) (lf 12953575583)) (node (lf 15369789635) (lf 6125057704176870785044) (lf 15369789635) (lf 15369789635)) (node (lf 3490145) (lf 8781505956480817807402) (lf 3490145) (lf 3490145))) (node (node (lf 2617548835) (lf 1008905279020384308) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177416278150) (lf 7010483398720960593928) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129856929895) (lf 8781388851895389683734) (lf 62129856929895) (lf 62129856929895)) (node (lf 810742494416699403) (lf 8191246189211708604484) (lf 810742494416699403) (lf 810742494416699403)))))) (node (node (node (node (node (lf 90117) (lf 918828891043889196) (lf 999906875724660804) (lf 90117)) (node (lf 6644097059) (lf 1116991671687888948) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 8191075019440519381000) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960527) (lf 747680006884605974) (lf 7449960527) (lf 7449960527))) (node (node (lf 352267) (lf 1080973870792310856) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 1008926169741606966) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 828743704692031500) (lf 14966972619) (lf 14966972619)) (node (lf 3326211) (lf 7453250302382673575962) (lf 3326211) (lf 3326211))) (node (node (lf 792721505079361672) (lf 7527046286976412385308) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132504104607919) (lf 8412724213885960978504) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 7305703363693911605260) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 7231889378995314442276) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236565) (lf 1116978477548781596) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028256) (lf 675616917771436044) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 7453223277486374420500) (lf 1876069) (lf 1876069)) (node (lf 3457381) (lf 999892582744703018) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335431) (lf 98965106638900) (lf 1071965570348154950) (lf 1335431)) (node (lf 55528357404677) (lf 8855337974269622157364) (lf 55528357404677) (lf 55528357404677)) (node (lf 99135164195684672269221896) (lf 8781397851398063046664) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129856716849) (lf 882806692101259286) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112711552966797) (lf 1008926169741606923) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 1117019159478976566) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461164236816) (lf 7231799293808627335180) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3260685) (lf 7305658338692754096160) (lf 3260685) (lf 3260685))) (node (node (lf 1220629) (lf 9150395794262824747036) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 9150566957436944203852) (lf 12148170899) (lf 12148170899)) (node (lf 999919527894007962) (lf 891789699013197836) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408193) (lf 972878685588357156) (lf 3408193) (lf 3408193))) (node (node (lf 87971467526284) (lf 94565113970732) (lf 87971467526284) (lf 87971467526284)) (node (lf 13624713411) (lf 5682227753418909384712) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 882806691967041556) (lf 61029808136231) (lf 61029808136231)) (node (lf 3285391) (lf 1071953475720249392) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 1116991671687872523) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 8486511179185817124916) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416439491) (lf 1071957875511640072) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859795) (lf 7969876227838769135638) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 1035951068926492768) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 8265123235300205346880) (lf 4228243499) (lf 4228243499)) (node (lf 118761350267028) (lf 6051252709085342334988) (lf 118761350267028) (lf 118761350267028)) (node (lf 3293467) (lf 909828290536620064) (lf 3293467) (lf 3293467))) (node (node (lf 86871553228934) (lf 864776897476165660) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638307680295) (lf 8486511200076538052698) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008928926708908190) (lf 828744804740546580) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195211) (lf 828759099599880230) (lf 3195211) (lf 3195211))) (node (node (lf 10671579287) (lf 9150485875051465343020) (lf 10671579287) (lf 10671579287)) (node (lf 11953940559313576148996) (lf 7453151213295266594824) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243941) (lf 1071938082557263892) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473785) (lf 1071965575314260038) (lf 3473785) (lf 3473785)))) (node (node (node (lf 319495) (lf 1026926274868150283) (lf 319495) (lf 319495)) (node (lf 11208532105) (lf 1008911876090232886) (lf 11208532105) (lf 11208532105)) (node (lf 112713566560397) (lf 972852292208951304) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905708208312) (lf 8191327228716233981974) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1140957193) (lf 1080990363735162982) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 9150620994035402981440) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 738667311682322444) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 7969885240535582031904) (lf 3309863) (lf 3309863))) (node (node (lf 1261056276323024904) (lf 8265123215508996046876) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 12752076954) (lf 8855464099248444571744) (lf 12752076954) (lf 12752076954)) (node (lf 123709958062240) (lf 6125039689778361270292) (lf 123709958062240) (lf 123709958062240)) (node (lf 3424599) (lf 999890383050244134) (lf 3424599) (lf 3424599))) (node (node (lf 123708011454623) (lf 8855446056262632734764) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630151028807) (lf 8191029983444245594120) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545429098538) (lf 720658410730946582) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473791) (lf 8191246185913173721150) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286731) (lf 1008900883591462956) (lf 1071964470836527172) (lf 286731)) (node (lf 12013838499) (lf 8265006135112823734324) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745223) (lf 6493992579054663139336) (lf 57730333745223) (lf 57730333745223)) (node (lf 110620845065368920025317422) (lf 8781397859094644441110) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1400971) (lf 981896878281670732) (lf 1400971) (lf 1400971)) (node (lf 11611234467) (lf 1080983764853276726) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 7453151215494289850380) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 101165405175834) (lf 3482023) (lf 3482023))) (node (node (lf 1812127763) (lf 774704904928591900) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 8486529204579442917448) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224275482) (lf 8781442889593360089100) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424565) (lf 765702103586127908) (lf 3424565) (lf 3424565))) (node (node (lf 1279039888305635348) (lf 7527082324569524437036) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691323553) (lf 855771897982861344) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134604255219359170596) (lf 828753600833699860) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3408231) (lf 7305766433879904206896) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597579) (lf 981883680853491723) (lf 999910174930747466) (lf 1597579)) (node (lf 11611185315) (lf 8412634130898297126964) (lf 11611185315) (lf 11611185315)) (node (lf 119310502109321) (lf 7231916385199915925512) (lf 119310502109321) (lf 119310502109321)) (node (lf 1657386792661942320) (lf 972878684648833046) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7527046286980976582794) (lf 119855827992666) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11611234469) (lf 7527172407557188288576) (lf 11611234469) (lf 11611234469)) (node (lf 679955) (lf 7969669056758351577100) (lf 679955) (lf 679955)) (node (lf 3211535) (lf 8781397864592202580000) (lf 3211535) (lf 3211535))) (node (node (lf 3556941829) (lf 981870486713974812) (lf 3556941829) (lf 3556941829)) (node (lf 1387172460461703204) (lf 8855446073854818779212) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 794719) (lf 909804097522712588) (lf 794719) (lf 794719)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 7527136367765052981292) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 6493884492663606050824) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 999900282278887444) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408241) (lf 972881985465417790) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000343173) (lf 109960223064118) (lf 10000343173) (lf 10000343173)) (node (lf 56628540137507) (lf 8486529193584326639668) (lf 56628540137507) (lf 56628540137507)) (node (lf 981896882577490058) (lf 7969876220142187741192) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 991349) (lf 891795194960723990) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 1080987065200279648) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 8855419045659984740416) (lf 7449600047) (lf 7449600047)) (node (lf 5973368855) (lf 7305631306099873546252) (lf 5973368855) (lf 5973368855)) (node (lf 3490077) (lf 1071957877122252832) (lf 3490077) (lf 3490077))) (node (node (lf 2214780949) (lf 8265042150715703230492) (lf 2214780949) (lf 2214780949)) (node (lf 1396146124410372118) (lf 8486529214475047567450) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 53332690018385) (lf 7969669061156398088212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375437) (lf 891813892429758502) (lf 3375437) (lf 3375437))) (node (node (lf 14966579351) (lf 918828889097732140) (lf 14966579351) (lf 14966579351)) (node (lf 13758931139) (lf 666607518621007880) (lf 13758931139) (lf 13758931139)) (node (lf 62129454243913) (lf 1071938082557460500) (lf 62129454243913) (lf 62129454243913)) (node (lf 3219847) (lf 118759604551760) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1368199) (lf 1116998268757737483) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 918844280247222326) (lf 12416589989) (lf 12416589989)) (node (lf 1695823) (lf 8191327221019652587528) (lf 1695823) (lf 1695823)) (node (lf 25636487262) (lf 1071939182069088278) (lf 25636487262) (lf 25636487262))) (node (node (lf 2214731785) (lf 131948912394247) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672337) (lf 8043699260418551283784) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901705) (lf 828753600296828940) (lf 8120901705) (lf 8120901705)) (node (lf 3244331) (lf 999887084515360800) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 9150566931048665137180) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592311) (lf 1080987063388291168) (lf 4362592311) (lf 4362592311)) (node (lf 7181475939) (lf 7231844334202947633172) (lf 7181475939) (lf 7181475939)) (node (lf 3440987) (lf 8781650069469870669862) (lf 3440987) (lf 3440987))) (node (node (lf 123708011454609) (lf 9150620983040286703660) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217785703672605851654) (lf 6272586614173472079880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974477) (lf 828752501456273430) (lf 1974477) (lf 1974477)) (node (lf 85770967105564) (lf 999903577189777470) (lf 85770967105564) (lf 85770967105564))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915279751708683) (lf 972886377069412422) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 8855301945472603127860) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 8191093033839028895752) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957436235950) (lf 7231916392896497319958) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 80999653353768227677749252) (lf 1035940073810214988) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 123152416636982) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 666609717644263436) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178761) (lf 84669375315994) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 7379508363183486566428) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607889) (lf 8855473093253559795784) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245066955) (lf 999900281742016524) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359031) (lf 792723699739787300) (lf 3359031) (lf 3359031))) (node (node (lf 88521223397525) (lf 810742498040643628) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624206496) (lf 101166210785318) (lf 106115624206496) (lf 106115624206496)) (node (lf 15369543845) (lf 7453250299084138692628) (lf 15369543845) (lf 15369543845)) (node (lf 3309929) (lf 891809490222497840) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7158066364012550996100) (lf 1008905281906409524) (lf 1071975465952673872) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 9150503893848021368884) (lf 125905692565667) (lf 125905692565667)) (node (lf 118760746303624) (lf 855785093397463048) (lf 118760746303624) (lf 118760746303624)) (node (lf 958547) (lf 7231979443291280621590) (lf 958547) (lf 958547))) (node (node (lf 647185) (lf 1117012563415990362) (lf 647185) (lf 647185)) (node (lf 11611185293) (lf 8486403099391829803072) (lf 11611185293) (lf 11611185293)) (node (lf 14698569923) (lf 6125012663782550487052) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 7231916398394055458848) (lf 3326223) (lf 3326223))) (node (node (lf 99516339626117) (lf 85769020948508) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740197) (lf 9150611993433217990732) (lf 101716973740197) (lf 101716973740197)) (node (lf 778331) (lf 999876090070286348) (lf 778331) (lf 778331)) (node (lf 3342661) (lf 8191246171619522560036) (lf 3342661) (lf 3342661))) (node (node (lf 6375596059) (lf 864785693569187884) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 630578719991365640) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 882786896194338836) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359091) (lf 107764488208452) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 126453166161974) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 1035926877456089140) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921869) (lf 7453376393276635529224) (lf 44535388921869) (lf 44535388921869)) (node (lf 16645021926) (lf 8781541974282720559126) (lf 16645021926) (lf 16645021926))) (node (node (lf 1302663) (lf 125351439925259) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1008911876761583680) (lf 16040468655) (lf 16040468655)) (node (lf 6376022039) (lf 6125057699778824273932) (lf 6376022039) (lf 6376022039)) (node (lf 3244321) (lf 8781505950983259668512) (lf 3244321) (lf 3244321))) (node (node (lf 5972959255) (lf 8855337961075482624028) (lf 5972959255) (lf 5972959255)) (node (lf 16711688377) (lf 1035947768177016922) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457315920) (lf 5903651739295679725588) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539277) (lf 999900283486847014) (lf 3539277) (lf 3539277))) (node (node (lf 4362346525) (lf 8412697176895033917484) (lf 4362346525) (lf 4362346525)) (node (lf 13490495621) (lf 6493929528659879837704) (lf 13490495621) (lf 13490495621)) (node (lf 66527500738633) (lf 6125039690877872898070) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441021) (lf 999917876880851032) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740205138888510980100) (lf 981894678989979720) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 1035937872303685686) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449747535) (lf 1071931485487693832) (lf 7449747535) (lf 7449747535)) (node (lf 3162371) (lf 7231844337501482516506) (lf 3162371) (lf 3162371))) (node (node (lf 5436088337) (lf 136347495776267) (lf 5436088337) (lf 5436088337)) (node (lf 91882494649641645491191824) (lf 918844282260521032) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510288969) (lf 7231889365801174908940) (lf 6510288969) (lf 6510288969)) (node (lf 3391789) (lf 972865487422292000) (lf 3391789) (lf 3391789))) (node (node (lf 120407194837147) (lf 8855446047466539712540) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 9150621013826612281444) (lf 4228309023) (lf 4228309023)) (node (lf 7181459523) (lf 7969714097152671875092) (lf 7181459523) (lf 7181459523)) (node (lf 3375457) (lf 101166478917674) (lf 3375457) (lf 3375457))) (node (node (lf 1008911880453079184) (lf 900818886352879668) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 927851487757353094) (lf 693629114774667272) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1679533) (lf 738672807629848598) (lf 1679533) (lf 1679533)) (node (lf 1035913683047514123) (lf 972881980096708670) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 1335429) (lf 1116987273641295879) (lf 8191327255104513048646) (lf 1335429)) (node (lf 55528357404707) (lf 8265042163909842763828) (lf 55528357404707) (lf 55528357404707)) (node (lf 57730333810761) (lf 828753600028393480) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407076245678) (lf 8191147084731138834454) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293082253) (lf 1117004866834595916) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458404) (lf 125351439925302) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553310987325458780586000) (lf 6124994649384040972300) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326217) (lf 738678305187987488) (lf 3326217) (lf 3326217))) (node (node (lf 14161207443) (lf 8412526031313100505116) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 9150666034429723279432) (lf 3557187619) (lf 3557187619)) (node (lf 122060489244874) (lf 7453367388276404027404) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522871) (lf 882806693040783396) (lf 3522871) (lf 3522871))) (node (node (lf 720662262378037388) (lf 918828887084285996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 1071978764957499486) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 792714903646765076) (lf 61029942616103) (lf 61029942616103)) (node (lf 3441003) (lf 972874283515314224) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483101701) (lf 98965375500340) (lf 999917871512141912) (lf 2483101701)) (node (lf 12148056197) (lf 981883681927544884) (lf 12148056197) (lf 12148056197)) (node (lf 99739700883462732043010058) (lf 101164197216264) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666395640378834994) (lf 855766399552307222) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 385055) (lf 1026943867054456843) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 8043699256020504772672) (lf 3288719399) (lf 3288719399)) (node (lf 14161584277) (lf 7305604284502109274124) (lf 14161584277) (lf 14161584277)) (node (lf 3162395) (lf 8781442900588476366880) (lf 3162395) (lf 3162395))) (node (node (lf 810733704834072708) (lf 8043645193033766928412) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101167217918116) (lf 1080976068272013388) (lf 101167217918116) (lf 101167217918116)) (node (lf 123710025195679) (lf 6051207677487115059220) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293511) (lf 90166933454884) (lf 3293511) (lf 3293511))) (node (node (lf 10805829787) (lf 8412616112101741101100) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 5682263782215928414216) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071983720075411622) (lf 891794097059708948) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375481) (lf 909835988728627270) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 900825483422728199) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 1116991671688314932) (lf 15503581351) (lf 15503581351)) (node (lf 1495239061920104460) (lf 891787499989942280) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 206716307144792) (lf 972859988790345750) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1695903) (lf 1117018061242564708) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 1026926275271098432) (lf 12819226791) (lf 12819226791)) (node (lf 1540282755513466902) (lf 7305649320498383061004) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3227941) (lf 882793494874718240) (lf 3227941) (lf 3227941))) (node (node (lf 5972860937) (lf 8486421093999130017820) (lf 5972860937) (lf 5972860937)) (node (lf 12819194011) (lf 1117012562409242714) (lf 12819194011) (lf 12819194011)) (node (lf 123710025179297) (lf 7231817312605183361044) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260753) (lf 855775195645329446) (lf 3260753) (lf 3260753))) (node (node (lf 6510092321) (lf 9150566939844758159404) (lf 6510092321) (lf 6510092321)) (node (lf 15369543813) (lf 7305586267904576503816) (lf 15369543813) (lf 15369543813)) (node (lf 61030076801099) (lf 7305631311597431685142) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359103) (lf 882809985938522174) (lf 3359103) (lf 3359103)))) (node (node (node (lf 900799099506311300) (lf 1035937874518523976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101166882275464) (lf 981896874993221686) (lf 101166882275464) (lf 101166882275464)) (node (lf 6375989319) (lf 6051198665889813790732) (lf 6375989319) (lf 6375989319)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619))) (node (node (lf 11879456909) (lf 1117024657037197323) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 8412697192288196706376) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950553) (lf 8191120057635816423436) (lf 16711950553) (lf 16711950553)) (node (lf 3522861) (lf 747687703466000420) (lf 3522861) (lf 3522861))) (node (node (lf 14698143899) (lf 8855464061865049227292) (lf 14698143899) (lf 14698143899)) (node (lf 105565935485086) (lf 9150666050922397696102) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789603) (lf 6272631656766815633428) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 7453367404769078444074) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 1026919677798301748) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 7231844327605877866504) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211051) (lf 6494001593950499291158) (lf 7584211051) (lf 7584211051)) (node (lf 94567328563244) (lf 891820485338775620) (lf 94567328563244) (lf 94567328563244)))))) (node (node (node (node (node (lf 155653) (lf 918828891312324652) (lf 107759119499332) (lf 155653)) (node (lf 6644129827) (lf 7379562419573154644020) (lf 6644129827) (lf 6644129827)) (node (lf 48933703852103) (lf 720650714149552136) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960495) (lf 7969741119849947774998) (lf 7449960495) (lf 7449960495))) (node (node (lf 614411) (lf 1080973869248479243) (lf 614411) (lf 614411)) (node (lf 10994736873683535806474) (lf 1026940568519524406) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16040714443) (lf 7010429357724455305228) (lf 16040714443) (lf 16040714443)) (node (lf 3350935) (lf 765696604417376282) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 8264916049926136627228) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 1008916274808094792) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 7453277316283856453644) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326257) (lf 7305676355290286866468) (lf 3326257) (lf 3326257))) (node (node (lf 18143888236557) (lf 9150666010240467468316) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 101164465954828) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731139264549) (lf 738671708118220820) (lf 57731139264549) (lf 57731139264549)) (node (lf 3506533) (lf 101166881570864) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597575) (lf 900818890580885556) (lf 972888576092667978) (lf 1597575)) (node (lf 55528894275589) (lf 9150485879449511854132) (lf 55528894275589) (lf 55528894275589)) (node (lf 119310502125765) (lf 6494019600652427411464) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454063665) (lf 891813891356016662) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6346382602072256233604) (lf 1026940571136852058) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 131948912394294) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 7305586270103599759372) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 747685504442744864) (lf 3293453) (lf 3293453))) (node (node (lf 3556941843) (lf 864776894657511452) (lf 3556941843) (lf 3556941843)) (node (lf 1466531) (lf 8412724216084984234060) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 8781541968785162420236) (lf 1826911) (lf 1826911)) (node (lf 3440961) (lf 999900283352629284) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 1080958476085542956) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 5903588682303826657288) (lf 14161584323) (lf 14161584323)) (node (lf 13208364209916567371846) (lf 891813891221798932) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3309935) (lf 882809992917844030) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483200005) (lf 1116991672963498036) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 1008905279691817012) (lf 125906229436549) (lf 125906229436549)) (node (lf 8043708269824413548682) (lf 7305793433487435923464) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 8191237156723686408214) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 123154362876000) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 8412697187890150195264) (lf 7449468971) (lf 7449468971)) (node (lf 14094467220) (lf 6272613637970259607564) (lf 14094467220) (lf 14094467220)) (node (lf 3326235) (lf 101165807829024) (lf 3326235) (lf 3326235))) (node (node (lf 86871553228934) (lf 8855301932278463594524) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638307581975) (lf 1008926170412744794) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269275294) (lf 7305586274501646270484) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244363) (lf 7305703377987562766374) (lf 3244363) (lf 3244363))) (node (node (lf 12819095707) (lf 8265060173910305767468) (lf 12819095707) (lf 12819095707)) (node (lf 11953940561512800755716) (lf 666607517010395144) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66527500755045) (lf 972858890352525332) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506553) (lf 111063023091786) (lf 3506553) (lf 3506553)))) (node (node (node (lf 581639) (lf 1035933474257109003) (lf 581639) (lf 581639)) (node (lf 12416589991) (lf 105560230330422) (lf 12416589991) (lf 12416589991)) (node (lf 13758980237) (lf 999873890375827464) (lf 13758980237) (lf 13758980237)) (node (lf 16711876792) (lf 972859989864153110) (lf 16711876792) (lf 16711876792))) (node (node (lf 2214731789) (lf 1117019160485757030) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446959) (lf 1080969471202246720) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510288969) (lf 8781388846397831544844) (lf 6510288969) (lf 6510288969)) (node (lf 3326247) (lf 8191246169420499304480) (lf 3326247) (lf 3326247))) (node (node (lf 1261056276323008520) (lf 8412697168098940895260) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 11946770586) (lf 9150612004428334268512) (lf 11946770586) (lf 11946770586)) (node (lf 15101264032) (lf 6272613642368306118676) (lf 15101264032) (lf 15101264032)) (node (lf 3490135) (lf 91266445082662) (lf 3490135) (lf 3490135))) (node (node (lf 106113677893777) (lf 9150593961442522431532) (lf 106113677893777) (lf 106113677893777)) (node (lf 6912811079) (lf 675614717875765256) (lf 6912811079) (lf 6912811079)) (node (lf 1630363545428901930) (lf 8781370837496880168982) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506559) (lf 891817186803892286) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548875) (lf 1008900880973791243) (lf 909835981749305414) (lf 548875)) (node (lf 15235063971) (lf 8412580087702768582708) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 828752500516749320) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192058063) (lf 6494019608349008805910) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1663115) (lf 1026932871938015243) (lf 1663115) (lf 1663115)) (node (lf 11745452195) (lf 1117012562409111606) (lf 11745452195) (lf 11745452195)) (node (lf 53331750412365) (lf 666609716033650700) (lf 53331750412365) (lf 53331750412365)) (node (lf 3514795) (lf 999900282681540634) (lf 3514795) (lf 3514795))) (node (node (lf 5570224147) (lf 8855211860285916020764) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 8855464086054305038408) (lf 12953460881) (lf 12953460881)) (node (lf 1558297154224209946) (lf 882806691430170636) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473717) (lf 828759099465662500) (lf 3473717) (lf 3473717))) (node (node (lf 1279039888305635340) (lf 8264952087519248678956) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115288670369) (lf 87968782614560) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678058756990325784612) (lf 7305658332095684329492) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424615) (lf 7969849220534656024624) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335443) (lf 1008905279020367879) (lf 8781650089261079969866) (lf 1335443)) (node (lf 12148056227) (lf 8486421107193269551156) (lf 12148056227) (lf 12148056227)) (node (lf 118760746303684) (lf 7305703361494888349704) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194289) (lf 999900282413105174) (lf 16175194289) (lf 16175194289))) (node (node (lf 7527046286980775231620) (lf 119853881704459) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11611234445) (lf 8043681241621995257920) (lf 11611234445) (lf 11611234445)) (node (lf 1794259) (lf 8191029985643268849676) (lf 1794259) (lf 1794259)) (node (lf 3244303) (lf 7305676353091263610912) (lf 3244303) (lf 3244303))) (node (node (lf 99516339626131) (lf 1008892084880850972) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387172460461703188) (lf 9150593979034708475980) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510338079) (lf 8781559983183671934988) (lf 6510338079) (lf 6510338079)) (node (lf 3178821) (lf 882795692287361060) (lf 3178821) (lf 3178821))) (node (node (lf 6375612447) (lf 8043645201829859950636) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 7231754255613330292744) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 101165002719252) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441009) (lf 104465953521726) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11074084997) (lf 123154362794038) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 1026919678201331764) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981897982089117834) (lf 8191237149027105013768) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958565) (lf 7969885235038023893014) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 1117015861950873696) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 9150566950839874437184) (lf 11879702699) (lf 11879702699)) (node (lf 6376071239) (lf 7453205258689818394636) (lf 6376071239) (lf 6376071239)) (node (lf 3522845) (lf 855771895499833376) (lf 3522845) (lf 3522845))) (node (node (lf 1543675913) (lf 8412616103305648078876) (lf 1543675913) (lf 1543675913)) (node (lf 12953526453) (lf 1026940568922259546) (lf 12953526453) (lf 12953526453)) (node (lf 53332690018337) (lf 8191029990041315360788) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440973) (lf 909828290939273254) (lf 3440973) (lf 3440973))) (node (node (lf 14966841503) (lf 8855355984270085161004) (lf 14966841503) (lf 14966841503)) (node (lf 15369543875) (lf 5682272789415183171592) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755017) (lf 5903651740395191353366) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375485) (lf 122058139484240) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1630343) (lf 1116998270033264704) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 981894675969933366) (lf 11879620745) (lf 11879620745)) (node (lf 5436465227) (lf 972852293282758664) (lf 5436465227) (lf 5436465227)) (node (lf 25636487230) (lf 6125039693076896153626) (lf 25636487230) (lf 25636487230))) (node (node (lf 3288473609) (lf 131948912394251) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446929) (lf 8265060189303468556360) (lf 62126769446929) (lf 62126769446929)) (node (lf 729161) (lf 7453232280287582666764) (lf 729161) (lf 729161)) (node (lf 3260715) (lf 87967910199328) (lf 3260715) (lf 3260715))) (node (node (lf 10404368998033136959498) (lf 8412724189696705167388) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4362592303) (lf 1117015860944126048) (lf 4362592303) (lf 4362592303)) (node (lf 6778806339) (lf 7305631310497920057364) (lf 6778806339) (lf 6778806339)) (node (lf 3473755) (lf 1071947978162110502) (lf 3473755) (lf 3473755))) (node (node (lf 864779649745649808) (lf 1116987273641803820) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127007083520195) (lf 828747002958528520) (lf 127007083520195) (lf 127007083520195)) (node (lf 1974445) (lf 7010501420816051503126) (lf 1974445) (lf 1974445)) (node (lf 900805696441352220) (lf 104460584615998) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 1106053) (lf 1035922479140667403) (lf 999907975236288582) (lf 1106053)) (node (lf 8338730055520019054755) (lf 9150449850652492824628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 738665112659066888) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080995317645164718) (lf 7305703369191469744150) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000833945388945089052676) (lf 112157300195339) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 1080987063388209206) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 8781316788803793485836) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211529) (lf 6493992592248802672672) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 7527082315773431414812) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 9150620998433449492552) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245066907) (lf 7453340366678639755276) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408183) (lf 8191147092427720228900) (lf 3408183) (lf 3408183))) (node (node (lf 88521223397517) (lf 8855247897879028072492) (lf 88521223397517) (lf 88521223397517)) (node (lf 869299194036617376) (lf 12348989520) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 125909249589412) (lf 765693305882492948) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342697) (lf 972874282441506864) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1089541) (lf 1026919677798285323) (lf 122052770775120) (lf 1089541)) (node (lf 125906229436579) (lf 8265123228703135580212) (lf 125906229436579) (lf 125906229436579)) (node (lf 118760746287240) (lf 882806691161735176) (lf 118760746287240) (lf 118760746287240)) (node (lf 811091) (lf 7305766419586253045782) (lf 811091) (lf 811091))) (node (node (lf 253963) (lf 1117012563684425818) (lf 253963) (lf 253963)) (node (lf 792728653582860428) (lf 900825485704495168) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 6272586616372495335436) (lf 14698569875) (lf 14698569875)) (node (lf 3408153) (lf 7305703374689027883040) (lf 3408153) (lf 3408153))) (node (node (lf 10537312389) (lf 1080949679992520732) (lf 10537312389) (lf 10537312389)) (node (lf 101716973740181) (lf 1035940071595622476) (lf 101716973740181) (lf 101716973740181)) (node (lf 778319) (lf 1071933684510949388) (lf 778319) (lf 778319)) (node (lf 3162439) (lf 891802893152731172) (lf 3162439) (lf 3162439))) (node (node (lf 4228112407) (lf 9150449846254446313516) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 8190984947447971807240) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 891794095449096212) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391859) (lf 999906881764573252) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221601413) (lf 131948911968267) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 8855473082258443518004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 891787498379329544) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 909809593470238742) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 125353654567012) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 8855446067257749012544) (lf 11745452199) (lf 11745452199)) (node (lf 5570617367) (lf 6272631652368769122316) (lf 5570617367) (lf 5570617367)) (node (lf 3277089) (lf 7305793446681575456800) (lf 3277089) (lf 3277089))) (node (node (lf 5972877321) (lf 9150485866255372320796) (lf 5972877321) (lf 5972877321)) (node (lf 136352328261812) (lf 8855473103149164445786) (lf 136352328261812) (lf 136352328261812)) (node (lf 1585320401457315872) (lf 6125012668180596998164) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178833) (lf 101166210678822) (lf 3178833) (lf 3178833))) (node (node (lf 6509830173) (lf 8486484153190006341676) (lf 6509830173) (lf 6509830173)) (node (lf 125907571875973) (lf 828744803935240200) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642313) (lf 828750302432985110) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473789) (lf 1071975470918910040) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9731907717) (lf 1008916276754251848) (lf 9731907717) (lf 9731907717)) (node (lf 101166882275492) (lf 109958276907062) (lf 101166882275492) (lf 101166882275492)) (node (lf 5302214727) (lf 5534689831825006821388) (lf 5302214727) (lf 5302214727)) (node (lf 3187075) (lf 7305631313796454940698) (lf 3187075) (lf 3187075))) (node (node (lf 5436219409) (lf 136348770959466) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 8855355999663247949896) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8120967257) (lf 7305676342096147333132) (lf 8120967257) (lf 8120967257)) (node (lf 3440941) (lf 999887085186564128) (lf 3440941) (lf 3440941))) (node (node (lf 10537361555) (lf 9150593952646429409308) (lf 10537361555) (lf 10537361555)) (node (lf 11732417495893667069982) (lf 1117018059967381604) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181459491) (lf 8191075026037589147668) (lf 7181459491) (lf 7181459491)) (node (lf 3408225) (lf 972878685991010346) (lf 3408225) (lf 3408225))) (node (node (lf 1008911880453062800) (lf 918833285130797108) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8486430125394151096454) (lf 693629116385280008) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131956697825452) (lf 7969732112650693017622) (lf 131956697825452) (lf 131956697825452)) (node (lf 1116978478555529244) (lf 1071961172301643838) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 1597573) (lf 1116987274648551468) (lf 972886378143219782) (lf 1597573)) (node (lf 55528894275619) (lf 8412616116499787612212) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852041) (lf 7305658325498614562824) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974385) (lf 792716004769005590) (lf 1974385) (lf 1974385))) (node (node (lf 112710479126669) (lf 1117004867103031372) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510458380) (lf 1080989262411497526) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553901283135817486237712) (lf 6272568601973985820684) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178765) (lf 738678306798600224) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 8486313007608072929308) (lf 12013756563) (lf 12013756563)) (node (lf 3557187603) (lf 8265123241897275113548) (lf 3557187603) (lf 3557187603)) (node (lf 122060489244826) (lf 8191237151226128269324) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309887) (lf 891813892295540772) (lf 3309887) (lf 3309887))) (node (node (lf 87971467575444) (lf 981879282806997036) (lf 87971467575444) (lf 87971467575444)) (node (lf 5033730115) (lf 130849736343656) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 792714905257377812) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457387) (lf 8781623053369664536624) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630585349) (lf 1080962875676033076) (lf 8781650096957661364312) (lf 4630585349)) (node (lf 15369412773) (lf 8855419039062914973748) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385788735498) (lf 972878683709308936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 7305793441184017317910) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 1026943869671735392) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 8412634137495366893632) (lf 4228259887) (lf 4228259887)) (node (lf 14564237461) (lf 7453178237092054122508) (lf 14564237461) (lf 14564237461)) (node (lf 3195163) (lf 855785095008075808) (lf 3195163) (lf 3195163))) (node (node (lf 3691241495) (lf 8265006121918684200988) (lf 3691241495) (lf 3691241495)) (node (lf 101167217918100) (lf 1117004865827848268) (lf 101167217918100) (lf 101167217918100)) (node (lf 123160269373646) (lf 6124994653782087483412) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342663) (lf 999889284209819684) (lf 3342663) (lf 3342663))) (node (node (lf 10805829783) (lf 8486403088396713525292) (lf 10805829783) (lf 10805829783)) (node (lf 55530505150469) (lf 5903624711100845686792) (lf 55530505150469) (lf 55530505150469)) (node (lf 1108012517094375590) (lf 8781541973183208931348) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408249) (lf 108863999836230) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1105927) (lf 900825487650652224) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 9150666023434607001652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495237412451287052) (lf 8781541966586139164680) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136905775325369) (lf 999881586957221910) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695919) (lf 126450951569419) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 8855464081656258527296) (lf 16040452263) (lf 16040452263)) (node (lf 1540279456575832086) (lf 7453223273088327909388) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3162407) (lf 8781532972581023940640) (lf 3162407) (lf 3162407))) (node (node (lf 5972959241) (lf 918820093004709916) (lf 5972959241) (lf 5972959241)) (node (lf 12013887643) (lf 9150666044325327929434) (lf 12013887643) (lf 12013887643)) (node (lf 15101313240) (lf 7305604288900155785236) (lf 15101313240) (lf 15101313240)) (node (lf 3342673) (lf 891803991053746214) (lf 3342673) (lf 3342673))) (node (node (lf 87046201075363972919820304) (lf 8412724198492798189612) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412634141899923931268) (lf 7453160220494521352200) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 720658409120333846) (lf 61030076604459) (lf 61030076604459)) (node (lf 3383707) (lf 882809987549134910) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 1035937872303685643) (lf 1138699) (lf 1138699)) (node (lf 101166882259080) (lf 1008918473160097846) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449731143) (lf 6124985642184786214924) (lf 7449731143) (lf 7449731143)) (node (lf 3260675) (lf 747682207518474266) (lf 3260675) (lf 3260675))) (node (node (lf 10805715081) (lf 1117024658312331376) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849709) (lf 981894677043822664) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885001) (lf 765688909446594572) (lf 16711885001) (lf 16711885001)) (node (lf 3178801) (lf 6494019616045590200356) (lf 3178801) (lf 3178801))) (node (node (lf 14698111123) (lf 9150611967044938924060) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 1117024657037197418) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 6493992585651732906004) (lf 15504007363) (lf 15504007363)) (node (lf 3375461) (lf 909820588586516522) (lf 3375461) (lf 3375461))) (node (node (lf 3422855203) (lf 1035926877187260468) (lf 3422855203) (lf 3422855203)) (node (lf 1646665) (lf 7305631303900850290696) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 828753600967917590) (lf 7584211047) (lf 7584211047)) (node (lf 864785690750451723) (lf 909834882237677636) (lf 864785690750451723) (lf 864785690750451723)))))) (node (node (node (node (node (lf 286725) (lf 981879282806915083) (lf 972885278631592004) (lf 286725)) (node (lf 11208532131) (lf 7527136372163099492404) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874311) (lf 8781370829800298774536) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927759) (lf 8191102048734865047574) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155211) (lf 1117002667811340360) (lf 1155211) (lf 1155211)) (node (lf 10994736874783047434250) (lf 1035947767908483126) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966972615) (lf 7231790286609372577804) (lf 14966972615) (lf 14966972615)) (node (lf 3416479) (lf 882806692369694746) (lf 3416479) (lf 3416479))) (node (node (lf 1543675923) (lf 8412490002516081475612) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 8855446071655795523656) (lf 16174686381) (lf 16174686381)) (node (lf 50033349713947) (lf 792710505600253964) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375413) (lf 7453250307880231714852) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 810742494550982700) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 76973666336780) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 8781388850795878055956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539301) (lf 972878686393663536) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1204363) (lf 900818886352863243) (lf 999910174259544138) (lf 1204363)) (node (lf 10773132750418740527108) (lf 8043699249423435006004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 110514274869385) (lf 7305676339897124077576) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657386792662138960) (lf 909828289865531414) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7526974222789667537028) (lf 1035947767908483083) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879686315) (lf 136347495776310) (lf 11879686315) (lf 11879686315)) (node (lf 745555) (lf 7453160222693544607756) (lf 745555) (lf 745555)) (node (lf 3326221) (lf 8191102054232423186464) (lf 3326221) (lf 3326221))) (node (node (lf 29139004465171) (lf 900805692213346332) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466515) (lf 8486511192379956658252) (lf 1466515) (lf 1466515)) (node (lf 6510338139) (lf 909804095912099852) (lf 6510338139) (lf 6510338139)) (node (lf 3473729) (lf 1071957877390688292) (lf 3473729) (lf 3473729))) (node (node (lf 2214846491) (lf 1116987273641377836) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 6051162634893771505672) (lf 15235326147) (lf 15235326147)) (node (lf 13208364209916567371814) (lf 101165002522644) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3342703) (lf 891817192172601406) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630814725) (lf 105562176487478) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 8855446060660679245876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 927853687049044106) (lf 7453367386077380771848) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 882787997316579350) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 123152416636939) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 8486484164185122619456) (lf 4228243495) (lf 4228243495)) (node (lf 14497120404) (lf 828750301761896460) (lf 14497120404) (lf 14497120404)) (node (lf 3391773) (lf 972878685319921696) (lf 3391773) (lf 3391773))) (node (node (lf 10134634630) (lf 9150449837458353291292) (lf 10134634630) (lf 10134634630)) (node (lf 1396149973036711974) (lf 8855446081551400173658) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 122610177917086) (lf 7453160227091591118868) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260747) (lf 855785095410728998) (lf 3260747) (lf 3260747))) (node (node (lf 14966579355) (lf 8412634126500250615852) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 7969660047360073564168) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273498697) (lf 999880488116797460) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539321) (lf 972888582535184458) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122439) (lf 1116998268757737479) (lf 1122439) (lf 1122439)) (node (lf 11879637129) (lf 1080969471201902646) (lf 11879637129) (lf 11879637129)) (node (lf 13758931085) (lf 74773770665992) (lf 13758931085) (lf 13758931085)) (node (lf 3113076) (lf 999881587628425238) (lf 3113076) (lf 3113076))) (node (node (lf 3288473613) (lf 1117019159478976523) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 1116998268758081600) (lf 35737416605713) (lf 35737416605713)) (node (lf 8120967257) (lf 6272640659568023879692) (lf 8120967257) (lf 8120967257)) (node (lf 3162411) (lf 891800694129475616) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 8486484144393913319452) (lf 1269787) (lf 1269787)) (node (lf 104465551409306) (lf 1035951066711900256) (lf 104465551409306) (lf 104465551409306)) (node (lf 1859683) (lf 6493974571253223391252) (lf 1859683) (lf 1859683)) (node (lf 3359067) (lf 1071947978161913894) (lf 3359067) (lf 3359067))) (node (node (lf 123705863938193) (lf 8486529189186280128556) (lf 123705863938193) (lf 123705863938193)) (node (lf 6912794691) (lf 8781325793804024987656) (lf 6912794691) (lf 6912794691)) (node (lf 1630361895557480490) (lf 6272631657866327261206) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539327) (lf 7969903271426765963326) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286739) (lf 1008900883859898412) (lf 8191264204709729747014) (lf 286739)) (node (lf 11476983971) (lf 8486367063997741006900) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 7305649318299359805448) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192058031) (lf 828755799991205910) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 1026932874555457612) (lf 1155085) (lf 1155085)) (node (lf 783720904639398026) (lf 1026943867054456886) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192783) (lf 7969660049559096819724) (lf 62128917192783) (lf 62128917192783)) (node (lf 3547567) (lf 882790194729222170) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 9150359765465805717532) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 9150611991234194735176) (lf 16174817457) (lf 16174817457)) (node (lf 1558295504352788506) (lf 909828289194442764) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506485) (lf 7010555471708161441828) (lf 3506485) (lf 3506485))) (node (node (lf 1279038238836817932) (lf 8412526040109193527340) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624272048) (lf 999887086058979360) (lf 106115624272048) (lf 106115624272048)) (node (lf 13134604253569890156580) (lf 8781397857995132813332) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457383) (lf 855780693203468336) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597587) (lf 1008905281637974068) (lf 999917870841004112) (lf 1597587)) (node (lf 15369281699) (lf 918833287144243252) (lf 15369281699) (lf 15369281699)) (node (lf 110514207752328) (lf 792708306576998408) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175186096) (lf 101165136936982) (lf 16175186096) (lf 16175186096))) (node (node (lf 139275) (lf 1080983764853276683) (lf 139275) (lf 139275)) (node (lf 97318390243469) (lf 8265042170506912530496) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 675616916899020812) (lf 1728707) (lf 1728707)) (node (lf 3260687) (lf 7453250305681208459296) (lf 3260687) (lf 3260687))) (node (node (lf 10537312403) (lf 1026906483658768412) (lf 10537312403) (lf 10537312403)) (node (lf 11363716796102272647188) (lf 8486529206778466173004) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510338127) (lf 999876089399083020) (lf 6510338127) (lf 6510338127)) (node (lf 3195205) (lf 882795693897973796) (lf 3195205) (lf 3195205))) (node (node (lf 2080595991) (lf 8265006130714777223212) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 7305541231908302716936) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 1071957876316946452) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457393) (lf 891820490707484740) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221568645) (lf 126452897726518) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 8855464075059188760628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 882780300735184904) (lf 1679437) (lf 1679437)) (node (lf 958517) (lf 8191246163922941165590) (lf 958517) (lf 958517))) (node (node (lf 1433739) (lf 1117015862219309152) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 8412724209487914467392) (lf 11879702695) (lf 11879702695)) (node (lf 6376071191) (lf 720652911562194956) (lf 6376071191) (lf 6376071191)) (node (lf 3178785) (lf 7969849211738563002400) (lf 3178785) (lf 3178785))) (node (node (lf 5972877333) (lf 8486403079600620503068) (lf 5972877333) (lf 5972877333)) (node (lf 136902151184565) (lf 8855464095949909688410) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332689952801) (lf 675621314945531924) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457357) (lf 101166210482214) (lf 3457357) (lf 3457357))) (node (node (lf 1318945) (lf 9150503889449974857772) (lf 1318945) (lf 1318945)) (node (lf 13758963909) (lf 5903633718300100444168) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642341) (lf 6125012669280108625942) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391869) (lf 12348883024) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1122313) (lf 918844284206678088) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 1008916274136809526) (lf 12416491657) (lf 12416491657)) (node (lf 5436465223) (lf 999873891047030792) (lf 5436465223) (lf 5436465223)) (node (lf 25636356158) (lf 6272613645666841002010) (lf 25636356158) (lf 25636356158))) (node (node (lf 5435957257) (lf 131950724382826) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 8412634141893413404744) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 991321) (lf 6494019602851450667020) (lf 991321) (lf 991321)) (node (lf 3309867) (lf 1071944679627030560) (lf 3309867) (lf 3309867))) (node (node (lf 87421711769747) (lf 8486511165991677591580) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592287) (lf 9150666047623862812768) (lf 4362592287) (lf 4362592287)) (node (lf 6778806307) (lf 7453205263087864905748) (lf 6778806307) (lf 6778806307)) (node (lf 3490139) (lf 7305703380186586021930) (lf 3490139) (lf 3490139))) (node (node (lf 1008894837821505680) (lf 9150666019036560490540) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007486189767) (lf 7231817306008113594376) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876173) (lf 7231862349700968775702) (lf 1876173) (lf 1876173)) (node (lf 1008892087498440732) (lf 1071961172301447230) (lf 1008892087498440732) (lf 1008892087498440732))))) (node (node (node (node (lf 1138821) (lf 94565113888779) (lf 108858631127110) (lf 1138821)) (node (lf 1351717) (lf 7527172400960118521908) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 8781388844198808289288) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957436039342) (lf 792716003158392854) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 81000834017446539126980612) (lf 1080976068271767563) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 1117015860944044086) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395921) (lf 5903633720499123699724) (lf 53331750395921) (lf 53331750395921)) (node (lf 3227913) (lf 828752502127362080) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 8043591149838238384156) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1080973869248757832) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 7969849200743446724620) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424567) (lf 792723701350400036) (lf 3424567) (lf 3424567))) (node (node (lf 86322065875085) (lf 9150395803058917769260) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115221553312) (lf 999910175803162698) (lf 106115221553312) (lf 106115221553312)) (node (lf 1892455) (lf 765693307493105684) (lf 1892455) (lf 1892455)) (node (lf 3359083) (lf 999895880608383024) (lf 3359083) (lf 3359083)))) (node (node (node (lf 872488965) (lf 1035926877187244043) (lf 1071978764487606352) (lf 872488965)) (node (lf 12148121765) (lf 8412697181293080428596) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 891813890416492552) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 7969849206241004863510) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 1026943867054456839) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 8855337980866691924032) (lf 1433647) (lf 1433647)) (node (lf 14564352197) (lf 828747003226963980) (lf 14564352197) (lf 14564352197)) (node (lf 3424537) (lf 792721500716531744) (lf 3424537) (lf 3424537))) (node (node (lf 12147990677) (lf 1116978477548355612) (lf 12147990677) (lf 12147990677)) (node (lf 99517816152213) (lf 8855473095452583051340) (lf 99517816152213) (lf 99517816152213)) (node (lf 778271) (lf 5682272796012252938260) (lf 778271) (lf 778271)) (node (lf 3211591) (lf 8191264186018032074788) (lf 3211591) (lf 3211591))) (node (node (lf 6375596055) (lf 7527172396562072010796) (lf 6375596055) (lf 6375596055)) (node (lf 55530236715075) (lf 630578721601978376) (lf 55530236715075) (lf 55530236715075)) (node (lf 1108016365720846534) (lf 7969885233938512265236) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424627) (lf 107764488405060) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074183301) (lf 136348502523958) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 9150620987438333214772) (lf 11745419427) (lf 11745419427)) (node (lf 44535388872717) (lf 7969885227341442498568) (lf 44535388872717) (lf 44535388872717)) (node (lf 1693419988130267224) (lf 7969903249436533407766) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695879) (lf 1080989262411497483) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 9150593972437638709312) (lf 12819226795) (lf 12819226795)) (node (lf 6375923735) (lf 6493992581253686394892) (lf 6375923735) (lf 6375923735)) (node (lf 3326241) (lf 882793493264105504) (lf 3326241) (lf 3326241))) (node (node (lf 2214764553) (lf 8265060165114212745244) (lf 2214764553) (lf 2214764553)) (node (lf 12819259563) (lf 9150621008329054142554) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401457250336) (lf 6272586620770541846548) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211601) (lf 1071957877524906022) (lf 3211601) (lf 3211601))) (node (node (lf 53330676293661) (lf 981879283881033772) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369609413) (lf 7010438362724686807048) (lf 15369609413) (lf 15369609413)) (node (lf 13282160193960349040712) (lf 7010483406417541988374) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506557) (lf 130854232637544) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13490004101) (lf 1026930675263766600) (lf 13490004101) (lf 13490004101)) (node (lf 96768164659336) (lf 1080973869248479286) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989323) (lf 5682263784414951669772) (lf 6375989323) (lf 6375989323)) (node (lf 3195139) (lf 7453205266386399789082) (lf 3195139) (lf 3195139))) (node (node (lf 9731940489) (lf 1117024657037197319) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161333661712) (lf 9150503904843137646664) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8120901705) (lf 7453250294686092181516) (lf 8120901705) (lf 8120901705)) (node (lf 3457325) (lf 1071944679627227168) (lf 3457325) (lf 3457325))) (node (node (lf 120407060603027) (lf 8486529180390187106332) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575599) (lf 9150666049822886068324) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 720657311219318804) (lf 15504023779) (lf 15504023779)) (node (lf 3440993) (lf 999900283755282474) (lf 3440993) (lf 3440993))) (node (node (lf 1335331) (lf 981883680853508148) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 828750301493461000) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 738672809240461334) (lf 1957999) (lf 1957999)) (node (lf 1116978478823964700) (lf 891820483728162884) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1138823) (lf 1116987273641295883) (lf 999907975907491910) (lf 1138823)) (node (lf 29140078338053) (lf 8486403092794760036404) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874249) (lf 7453232278088559411208) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856913489) (lf 8781442895090918227990) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95118293049477) (lf 1008926169741606919) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351104630041640972) (lf 1117018059967332406) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901350691461298487312) (lf 6493929530858903093260) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195149) (lf 8781388857392947822624) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 810733701947621404) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 981896876067078220) (lf 1482931) (lf 1482931)) (node (lf 122060489179290) (lf 7453376395475658784780) (lf 122060489179290) (lf 122060489179290)) (node (lf 3350935) (lf 909828290805055524) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575436) (lf 1008900880973873196) (lf 87971467575436) (lf 87971467575436)) (node (lf 5033746499) (lf 5460866824533992112136) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365607) (lf 8781442893991406600212) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506539) (lf 999895881279586352) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1409392645) (lf 1080962874132037643) (lf 1071975465952804952) (lf 1409392645)) (node (lf 15369281669) (lf 9150566944242804670516) (lf 15369281669) (lf 15369281669)) (node (lf 120410416455883) (lf 999900281473581064) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 7453367393773962166294) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 1035951068658057312) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 918839884214009920) (lf 7449485359) (lf 7449485359)) (node (lf 14497235140) (lf 693631315408535564) (lf 14497235140) (lf 14497235140)) (node (lf 3244315) (lf 882806692772347936) (lf 3244315) (lf 3244315))) (node (node (lf 253975) (lf 8412580074508629049372) (lf 253975) (lf 253975)) (node (lf 99517749035156) (lf 9150666036628746534988) (lf 99517749035156) (lf 99517749035156)) (node (lf 1008928926708908190) (lf 6272568606372032331796) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457353) (lf 1071946878650482724) (lf 3457353) (lf 3457353))) (node (node (lf 12819112095) (lf 900814490588217388) (lf 12819112095) (lf 12819112095)) (node (lf 11953832472922519257092) (lf 828743704423596040) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1108016365720617126) (lf 909808493958610964) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424633) (lf 999907981276201030) (lf 3424633) (lf 3424633)))) (node (node (node (lf 73735) (lf 900825483422728203) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 900825483422728246) (lf 11879637157) (lf 11879637157)) (node (lf 1495239061920055308) (lf 909801896888844296) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16712122584) (lf 82470352060438) (lf 16712122584) (lf 16712122584))) (node (node (lf 7600842271574581133446) (lf 126453166194790) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 9150611986836148224064) (lf 16040583343) (lf 16040583343)) (node (lf 1540282755513368598) (lf 738667310071709708) (lf 1540282755513368598) (lf 1540282755513368598)) (node (lf 3211559) (lf 7453376406470775062560) (lf 3211559) (lf 3211559))) (node (node (lf 1261056276323024916) (lf 8855355975473992138780) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12752142506) (lf 8486529217773582450784) (lf 12752142506) (lf 12752142506)) (node (lf 123709958062240) (lf 693635711844433940) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359063) (lf 8191246172719034187814) (lf 3359063) (lf 3359063))) (node (node (lf 106113677910173) (lf 8486511174787770613804) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 675614716265152520) (lf 1630279) (lf 1630279)) (node (lf 58830516477995) (lf 7969714098252183502870) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408255) (lf 891817185193279550) (lf 3408255) (lf 3408255)))) (node (node (node (lf 106507) (lf 109960223342664) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1026932871938015286) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 6272559594774731063308) (lf 7449862223) (lf 7449862223)) (node (lf 3293443) (lf 7231889373497756303386) (lf 3293443) (lf 3293443))) (node (node (lf 11879456905) (lf 7084324429206577840156) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 8855419050058031251528) (lf 12953460911) (lf 12953460911)) (node (lf 136904298930377) (lf 8781415867995595816972) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211569) (lf 828755800930730020) (lf 3211569) (lf 3211569))) (node (node (lf 8043492070650799079562) (lf 8855473069064303984668) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356162593) (lf 999873891919446024) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 828752501322055700) (lf 15504007331) (lf 15504007331)) (node (lf 3391845) (lf 8191264189316566958122) (lf 3391845) (lf 3391845))) (node (node (lf 6644080675) (lf 98963160481844) (lf 6644080675) (lf 6644080675)) (node (lf 44535120453701) (lf 720650712538939400) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584211023) (lf 7010510428015306260502) (lf 7584211023) (lf 7584211023)) (node (lf 900814492534374444) (lf 909834883848290372) (lf 900814492534374444) (lf 900814492534374444)))))))
set_option maxRecDepth 524288 in
private def p34832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfee03683faa33707042a346c18d820a1a8ccc55b232f07042a246eda12a1512360c6ed0d811c763b8871c8e931c7c3a446bb8f921aea8a2c07f01ce0a6402080928dc313fc32f424f8f721f2c36d86e10dfe08a412785c305e11b8e00991450dc5050e0de8142a32b06f406f5131a2620a1a8adc48922b5464e2cb80d90c25464616c861aa1d30ff425040c18182188c874518f8a0e419a8c6c29901ce43b28c5c063049d1abe35780c0a313018c1a2910aa30f129c836473d8e7a025a8c2c2ff01bd460e18080dea303188c24e517f8e6a1a4a8bec72b0e520e1221ec39f0879442e88580c0a1df0b0487747438f961d0a8bdc08b059a037a224c08d08911aa602f80c10d521f243498073000e43c2185c30b01bd45e608081eea2ef14ac250444d811a11328bac06b059e037a8adc2dd22b545ce1bf8938a2e3122c2a3516f806e025a8b6c0ed08ea19ea8b4c46d00be0e7c8b4516b80be45a620483eaa2cf1d5424e46b38d6603028b2c0c10d521f243498072887b177421e51638a9e41da8b0c6970eb119ee207805f0cf5457e35480c0a1d343a417a50f1a1e2093a3dac7d10f6a18ea8aec6970e01456e2d9861aa2b30dfc17a51578a9e1282885d10b04a543f600980c121fa19da377c7710ddd4556087915380d2072c0a2514f836202048a747318f721cc28a8c10f2265453e1ba81690e3a1dc4361473d8e7a0302355c6ab018143fe06090ff02d141de06084a120ee1aa28a6d1470709452e25385270a150a0604182808cb3192c32c46ed8f461bb28a4c75d0e3e1a9a890c6ef0ee21a92157c08701f60abc89051478f7e1c92340c6810eb945163b8867ea28719643e7c6670f7a1f443e750a5a14a15528a0c7df0ed31f443b447bf8f821efa358c6b1018144fe3b2877b0fc9425e327814b06591b9e373909705dd44f60f483928657193c195513b8a5619ba32dc65b0ccd44e627184c0a26f17148325135872e439e07c90e68dbb03dc36e513380d207240a15131818243f4374512f8f921b9a896c7b90dc11a5e3dc8696a2571ba488682f0a253012c848469f8f961a7a875d0eb05e1419e31d866720ce1eca893c64b20dd4496829877ca24742242c5512180a6029288cc08300c6080488c82830dbe1f2c374510ba2161b8288fc1e9072d441e03191188e7b1aa43e4869c8e73039c14c82f08dbb021c02480a48d0b1cf4340c0c10d0a1aca33ac6dd0dc619d434086930e76441a356c6ad018119ee06086a90d5a19d433d86930e72441e8838072a23b1ee439c511b8dc61dc439d51198402093a88bc1c9222b01a40a4511381be009c0a25109a2120302888c09305de443e34f910d8f961bfa885c7b90d59442635882f30e071a04381510780120faa873c0870332439a882c7a30d8143e687c86dca2071f2436e46bd8f961af2880c4830a8d1cd63e48734a1ff1af487ec7cb0d5543ee0878142a1f31f243495085811a421287bc6810dc543d62b585e10d231a443cb50f38fbe1e663e88798a1e31b8c06086810d6143be100824ca1db0bbc875c0c121d31bf43e486a8a1cf014405247af8c521a2e34587aea1cb1f6c33650e3847a4272870c4870a8d429e243855c89e313c424c85d5214d1c6e1e784be8d1f1a3c38d50dfa1a2154a729ce531c02166c72850dd86a6198286dc4fd0cbd43660e78396a1af01e421750d583aa1552837c7db0cdd1a1e34387cf20dd1c263e88708a1a703742a250cd8cce155c86687ce8fb71f6c348c6910f9b1f3433350d1a1821dd2867c1db07051c4e3ee87128fa71f4c33350cd8fa21dd2385c4a70a151a2638583830d121c92865c7db0fba1c1a864c32d041b199c106870aa18f075c862c38321871c8c860c6870f9e199a85fc5fd07ca40623dbc14106911ae63db863a8d1b1a3435c47678fba1d9a85ec1e90ac942ee344871706911d7e3ee875ea1730d841b18325051d1b2636490b78f821c2a181c3130606037a85ac02d005e160204ec09d03ce067a859c1e5013a067a858c4e9215f050426d50ad85aa0a3a855c4fb0cbd42a633586270fb61f743d450a78cae154c852c7bf0f821dda851c36b068d42861b083650116082416b828e8a830ea42a0509f811a12041d4844ca13b0d3419d4b31966242742e185cf1671427659f85c5166d2cc65998b310b922cba84dd09b18c6101c62b509ba126319c2058c54a1330bc436e90978f921bf284ac0cb01b607ba849c41b080a316a1f9c06d07e5424603380fd00f5423e18f833aa11b034406b8032a11719342c890898cce1e04106c7c10fa5082e105820d0c91421e036848107e54216241844ca10701b432f865107f5420624580dea0ff070429f46638ca2198a83ec5290aad07d607e8067085601ea0f8c1f5018e07c283dc4ff0cc941e60808314a0ef1f243aa507585a618622a0c08d0902111229ec54101b614f2839c66707021f3c3e88722a0e3091411a80328cb71f3c34387bd0cb541be3258666a0db10e4835c50920d3199c3b390678fba1f32832c64b0cb2162c831c7bd0eff1f443bf50618536417e33386f70f621f5282ec4390a1d416e2d99048a0b3196482bc66d20ab1eec829c7dd0fb5414632584ef0cb5413e08f817ea09b12bc2588032a097192c32d5049841e0b5412e50478a4e129c284504585d20a6a32bc64b0cad410e24984991659) (ReplayFast.packedGroup 6 0xa7c37a90b70f020cbc31b858e8fe7048c040807f0106063c14f87f304424a2a3a9c3b500fe0214448928108ba1d4c366874f25114a2e09b8836a513048c040807f031e1fcc09b8837250f193c341528586324a0e388832aa5034a0443e52338d2248ca940d27f114e130425292510ed614cc3b184ed09b60504428527f895a1302849d09308b949f61da845ca4f70c7c1b25279895a1312934c085010617a493488e0a4ef05e40d0527587ae13122f2c7cd0f2e1792930c085010617bc2f4889111c22374911926124cd49ce1e884c6a4e308f41a0526f86320dac1a4526d8d061e742f3526b8c9649ac4708691243949ae325808501061f343cb926991ba499e2fd85e4a4cb07a41c8526386d20d82930c7970e95497e3ba8552a4bb05e428e525b8a521432928c081010a12942569250a4b30c3c1cb52578f7a412a92ac1350989494e2bd857900650c2e256851a85fb0bf418552518a1e229a8a3d04b228e0e0a927c1e703c2037a926c1cf0ac1492e09b833ea4931efc82852478df60a7a922c4f924870f4425f524186d20e0a91fc6cd0ccd48f63e78656a4771d3c3b65239a43a17a43cb88d10c9a1f3291bc2d9246b082414752338bde237491788d0a447021403f9222a46319343d9522f810a020c90d522d91a248ae3268682a453139c913c64b0cb54896182838ea447125422d5221839e0e4a90fc1d70319487604280830bd2234446e921b8ad6179a90cc0630e76447487b86ad0016462a90bc08508f21d0290ac08701f2037a909c3a1084a0fca908c055014d483e1cf840f22ff0fac8bf80728a2b121c0dd92070a2a079c29f520d807a03b420c807286eb0af41bf86b10e3a0dd2905cd2d0b46347a904c049014d481e28a904ea40b032c0648616a407187c2cc860a85070a4c0fd8282a4031a4c03951ff837e07ca8fec5030a7d40368fe847108f640328fed02708de403a2d4c5a90b5e19228d4d1a91c4d47ee3168314a3f30b4418a51f7875a0eac32450ff81060b0c87f513181060b0c89851f5a1f2462a8f9c6b90ed614228f8c42900f5468e8d1829aa3df11c43a0519580d246528f6c0d903d947ae2b4858ea3d306c40b451e7837e07b28f2c37901bd478e0e69080a3c3154424d51dfa31600441f551dd890e0fea8edc2bb0b361884305508185be42028ecc48707f1475e1d091d5890e0fca8acc03701c645628e9c457012947462ce8d2aa39f0cac3848723070147362908546a397055c75751c987420fca8e3c03107b9426615d859b0c4242648c551678e82459a8e2c2df0c31470e0168246a383083419551bf87420fea8dec59707f5082e1058246a3771a5c03951b98c761c1a8dbc5871a5546d62ce87d7220d46ce2ce839b07d546c616f912b8912037a141c2b922560a0a8c6c755093545be16f837aa2db42242c7516b805a046419e8246a2bf430438a515981264484141515783021b72373c083052607ec37343a78e520e0a1d2c3a7074a192288dc0530566119c054511983661d02888c7130e0d442e3bc8552a1e30aec3eac0e700820a643ea50938ea21eca3eec3fd0a011f66896824c8faf446c1f546e785721b9a3eac07f22211f4603f918c8e7b01fc39e47cb80c643c23e4c06322151f06042916c8ceb019433a46c185861b023dcc47122ad1ec615e9158887b021421e47a788de45aa3d2c07f22dd1e8e16091188f231074849407380be01ca2c6c64d0b19163e326858e82d302040b4424d80c6093204bc07f012d0a1604182848507020c141416b810205aa0b6c08102d90fae03283ea812701fc049425180c6094212ac06304a9094e03182528877021421d409580fe025204cc07f01310cbe327832e865b193c19643318c9e0cc2143c083050d164632685908b1319342c4458b8c9a162a35cc7c10d711e363e0878c8ec71f043b147178f821c5a35bc7c10d6d1e063e087808de71f4437946c78fa21b1a33cc7b90cf11dee3dc87908db71ee436d47418f92457a339c7c90ce51cae3e487408e531cac39447118e561c4237dc72b0df51b3639586cc8ef31dec3bc476f8ef61dba3b2c77b0ec91d463bd87508d971dec365479d8f621e723c7c7b10f1d1d3e3d8874e8e7f1ec439f47838f621e0a31dc7dd0c751e5e3ee87968f131f743c4471f8e3e1e9a3cac71f0f291d7638f875c8e671c7c39947718ee21e923c9c7710f251b563d186d48cef1f2c33b472f8f961cba36cc7cb0db1199e3ec86668f671f5c33346838faa199a31dc7b30c75004e34180128cff19fc009467d8cfa004a33cc679002519de33b80128ce719cc00951af83620b0c1ba50ef80c643ba8d6c65121b542b604590ac888b023422240ad810e02b2054c0870151416e035905a888f0234223444b811a112a12ec06b04b90a3e045828e87eb01b41fa407b80ce01ea053c087014d029604380a48157021c055414580d20512827c089209d05fe044817e87ef01b41fb43f980da0fe28d5c6510cbd421e1d4908683eb013c0fa504980d64122373c6e7050546a60de90fb80d243ea8d3c10f028f01a40a351a5853e468e38686f78f621bda374c5ef069a091a0a1c0690285093e03186eb049e1ba26b7cd6f030a060c6454d6f999a061c6b7414980d206f40a446c1810606c43608168a21b443437451a1a0d2411a8cfc1c10ab607ba8cec55b03e1)) (q (ReplayFast.packedGroup 6 0x4ec606b80d30a8a3f4a9d7c0d701a6019c2a28c3ea75b30f40a98bd49807035c069854518054ea66b493a9177e01a403393ab82962f529d4c0691ad2019c5fb4d699ad205440ab8d429ad335a40a68dd4a74f2f7c0a58bc49807034c0628fcd1ed613f47e6806718ca4e9c1a98c02a74f01b40a88ef51dca103c0a0884a980701b40348e671c9e3784207938e979301a40338be31792300a7b5c35303e52f260a58bc89ec7034c06b8545265a3d8c7b553a5987e38b40a68daa9ed7034c06b854500d24cac4274f5fa74a3da47af85991ed54e969d2901f0b3640829d2c59d0b4641027b1c06d00d640d480a859d1ec54e8e4738772a74301b47df539f8ed2452a9ced10b0fc94e6e1b5866f27330e049cbc7290fcd4e5600a80230bde17cc123539382f20672423c84d03b6211a9c8c70906594e069c090b0a71f21d40ed885ca71b05440ab8d489bb705046e98de30b3a376a9c5c1511dc14e26036806900ce389461b81511d814e1e03480671c5230ec0a88ec4a70b01b403593838aee16f29c0c75f0ee54dfe15d87ca8ceb19d48c5537d83f24dee164918aa6f3126c9bbd1bb0eb14dd602480f700f54dce24483f4a6e3036c06581f2a6df032c064861aa6db0e8c222536b8212061c0b5400f852a4dac0b48005001e44829b5c6c3220a1bbc3518281000e024a9b4c50502d9448615c9120a6cf01840db86b0a6cb0e241af4255858209529b1c4bd08654d8608d8144a6bf493c2b0535d8f3a1db2889c06922254d6e3de877f0b114d6627e871aa6af18dc19753558ad616229a8c52926a218d49a9c5e121e619aa9a8c52924d64d129a7c19f033a0144054534d8b8e15a42c484590f0b1d443c2534b81224d26341874f08bd4d1e1918131067d4d162948508a6870dac1c1534180aa02b299fcfb91886100c7e1533d8f021eb2941c56b0b161e1e9418786a6771c241975339a16e0caa99bc23706814cd68fa8072a66715c48335331811a022428f532fa65e32a42288ca2a65f114c22a8e40a65b1944330532b828238b2994c49521bd4c9e8688554a64b414c33653238c964c863e6876722954c7e273904a9d1b14a4746531da0964b843de4d599ad235640c28c828f8f0cb438887c720954c6e27c84bea633162c98bc7830e194c5618c931382520cb2988c31906594c3e043808903414c36043808926194a0694086669acb15ac2c54d578116355c9878185030e3592987cd57010e022c63f818319894c360f4819ea61710e42f0530988721422983c12303414c1669b8c75030a34e2981c8b52603023404492faa5ff10e42f352fd810e02240cf52fb895a148297cc4a720b9155e3f287790aad4bde341868b0c4d1ebe3d786829cdf1a0c3c185889aaf021c0458089196a39bc0c48d56a5eb1e742f1520f88ea483a979c6830d1618aa85dd0bb0fc14bc61a492efa0961a3c3e352eda2220d22975c027019a0512974c6b90fc14b9e170862aa5cb192c91e52e380aa02a2970c64f21814b7e30090e4842308441098648a5bb19241098364a5b7411c27385270ed21dd42aa52d981060ae435852d780c607e433952d5810a11dc3a052d3858e06e435652d181f60a9405452cf82024b360df80dea5970404964c1c101bd4b1e24483f89f170e341c48f8aa58b013403d52c38ba6173c58952c18b9217342e28b0ca57f173c2c892bda0c6196295dc56b0b1d4ae62298451190d4ade1749072a56b18a4959c68b0f854ac6327906ea55f15a42b88a9aa55b323c0aa8c74a557450428552a981f23232953c29305010a0e2ee8282a54b141421d5121852a4482951c41d082a390a950c2b90576339a890c09322420a0294fc61f16254a760d7810b02d14a4e0209292a2c3458424e529b81160b5c06f4107820e042c63b52998cee1a5294bc05b0065443615c82ef221a0a0294ac47d0b320faa949c4530532025c948d10f05e14a3e31182f4a51b070c08b8144a5131204944528b8bc649f61b4827f06bd49ae3b787e524d317ec3355261856203ec0545251833a156c28e5069a096415433748e7a0a619aa470c5690b15237689d855511a31de43f248c1860a0e5a453c351067922461a9866490a308dc19d47f38bf619b23a9c369227514463a98511246223423a9c8510ea6021403f87510ede494438d84bf24fa2242288c7f3114e020404284a70a6614443b6879d24d121f6834925a90cb193c3e648518fe6229c040808510ca2304294925b0ed61d8c25390b110a1219693584fb11cd20de256871a902b0b5c1bd47f38fe6238403f8083106e23442f89269102a1e843ce88dd0df61f8c2fd829d24d6239c17082e910ca0d4c1c783690cd920de3f988e1010a020c41b85f311ba2244933879f0ea221f291cc539088d21f693588e7010a01fc911845b08ba230424983b510fa13fc90ec4ad097d20de326905f102a1fcc470926b11ce01fc041829f053a085c11082e9106e21941a7908e8fe71fcc90e923911c148ce3ce922aa43b487494588c124c2488c46888910c9a48ca945d26b11ce48b627d927ea43b1d2c3a7879724d248b23f9c5ed0bd2487440a88d10f421b3437d87f2a5130ea41fa52818d9a063a3a9c753250218fc25f5281a4d6197c47347538ea64a042f98814a5034a043a983b502460f5c4689289106e49ac47383510cc94a2603f80830442) (q (ReplayFast.packedGroup 6 0x4d6c32c413f8b464dea09ec06900ce04f409f93c117bd0f8e35086db045104fe09f813d00d210242078e5e827b04fc1f184030812103c09e900487c73fdc09ec13d081604fc3ee83e3029a0ff4206806717fe14042ad84d718c9103627d84d7108d0f8e0a587dc827b1f740a5813d027e101c204806707c6119c5db43e387fa04fc203840900ce009400a83dd176e031400a85f1015104f609f840908161f74206803f0fb20f8c1fe8025002a008c8fd93d9071a4ed41ee844f0be61ba40748407081201ac033805d184230c409e8c14a76b03a4203840900d6019c02e8593184231846188c1508a604f28fdc40927791f6606b802508c2111a1f1c067277a156c26b93ba827b07e415d93d307c61a8409e87d8a1df43442ac4f8b8a2e05fa676c07f010a33b27b5c24704e5315e0a68e24827f1f7409f814d00da01a462b4f6385d20e12725cf63082a106480b4c579c96107c7284c5580da01a47284baf8312039404a413f80ce01b462a813f0f22315a09fc06700da31547b587dd00d22f6c61b83fd004a00540a0814b027e2ff42ad8c59175e17cc2f883dd1fed2ebe238806b00da019c60e80d5018a2ebc87782bb058e0b246168f8b23f63172877d3e300d601b40338c1d01aa017401186ad225a43bc9da53e381aa01b4033802301064ed61478c26975f0354062806d00ce005407480f5175e30b405485eb071a0c529c5c65f202718fc2604f6b80ce01b43ee8c3700ce01b40348bdb07fa034c06293b518ae14040a58f6b17f93fde03680671fee311462a841318b53fde0338ff7279e313a7fbc40107fe4e2a3eecff7202601b403387dd188a316c036806727c3104c62a53cf880e4f82959d2b30c4d1f763ee90131fee135c034806717b210045f24ff79fee106420a93cf27c54f4e14c80969fef4f3c809806d1ec73d8c7fb53cf881e100c3ee901300d2135c7235013881612f403390130fba01a426b8bb9081e353a9e6c40717951a06340849ea71f17f42d2501b8bfa3fee1b5866c9ff305446b6440d80ce10347fc8ffb18753fe62068409271d1036033806d186e3fe47de440b80da019c80d879108164f3462a440b88161034633501ba0364f4c9e6501b80da019c84d8c6c8fbb406c9e787dd27b94f7e10087ca8b23088419893170b214f7620693d3881e102481853cf8fba4f3480d51078582441a9e6c06d1b71406e3ee806d00ce426c62d806d00ce426c636806d00ce426c2028c668dff1b6437f4ed7853243aa601c2190f950f8e15d81f905321cf404b83e30d4244b48c547dd98061f7476b901b279a0ffc03384bd189d4f3660187dd1dae406c9c5c06718cd2ece62f84551765406e0338407080212f46244ed78fba300c036806718aa3b5c20984bd18893b5e3ee806700da316a3eec7dd1dae100c20a806d00d24054725855b27153fee2078fce9ff3107c7e04ed798063b5c3ee4f63883e3fea76bc4bd00da01a476b84091ff238f42ad93d29daf400c720855b02a23b5a3eed3cd0fba406c2078f62a037035c069854527651f769e6901301ae034c03687dd20364f3c25f5013a026300a3eec7dd108e13ac466501380da019c25e93dd202636e462a53dd897a01b40338db918ad404e03680670f2136e66dc841d083e40726dcd0130842405a601c06d00ce300c5e08db5083e36ea601cc0308124f72601c06718062f123eec54909ca1f746dc83fd108e14049ef53e1880231229efc06718c54e769ce866a9b7336e43ee93e127ce3d8c27293de9ec710347b1903aa7cf4f8425e93e327cb100c80253e380da405a9f0c3fd108e1084207850127bf035c069806d0a8a406a6dcc7dd1b724f762078dc0a7b71c241984db981ae034c03685451b7116fe2df863d0b754f6606993d7818a07ca736c1a91cd94f4671181511d7d39d69e88e75030e332a9e8c189030632ea3eed3d1083e10743ee83fd108e01b4280901ca7ab18e426c53d382a23b529e8c4e500da1f740338c57279b0ff49e653cf895a14fa9e6c8470a014f2e0fc937e8fbb211c3ee53c9804a00542f585e907b91f760338407081210143ee8c6ca78f035c01293a0a78b0e7c21d53c3903a210411088d897d31ef45d2c70906552e8e5d18bbd173e06145dd4ba397462e940c38be8974706240c18ba2a77f1dfc9d7c2210b214e862f58446a71f01b40338c37080e3102601c06d00ce2f2c2038bc0908f4ebc4238c03028213f44254c03908e034c9d080c503e64ebc60184fd271d300e06b80d300d2300a8bfc011000e45fa601c5451bc1211e06993a1018a07cc60193bf277a4f040a08846a78301b4034806717ca101c5ed53bf80da01a420f84091ca2054477353bd80da019c602840717f94ee62b48588a75301a403393a8a7434ebc27e93b906a6300c0338f6327424eee204840718dd4ee6425814100d20d4c7b18e2ca75f4ee460193af1ec601b40338c6b0812406a9d7d3b72772034c0628069275e0d4c0f9938f109605046ef53b9a76a4ede03680670865473e18c91ce98073d8c60153b589d213b443a4f6381ae034c2a24c039ec60d4c60193b500d2398c9d980d3018a07cc0a88ef0a76b300c9da93b7276601a406980c503e605746f053b786a63d8a9dacc0302aa4ece036806900ce31ac5f184d118b14ec62fe90a8a75f035c0698069275e4ec40aa85451c59) (ReplayFast.packedGroup 6 0x234e138862e910302bc0018409110201ca28cc07f0106020465a8449088e14640178879874604ec262480190f208844004881815e02e403f80830d361d7425087b90a924254662480d8036007414780dd088d1a4628787f90b761be43ee86f10e96113c40680dd05b2111c1d48690901b1f743a5844f051e00c4223848509021a4604280830b7e144434885710bcd1e862d186748deb143c3fc85bb0de21d2c227864f0dea220440c88d301f2158407d86f11102021403f80830bd223b47bf8f7d1d5e153c40687a1117523b606487dd051e08245f548d38de222043a5844f0152014402480ab0102021404188d31d0630a46c981952395234e22780a900361f7414782cd089e02a4024805304ed231e0bc851e91031d2c042807f010617c42f682b3055a235c783922f0f3e1d4422e85871f011bd628787f90b761bc43a5844f1102032c2248447003a0e8c1d7851d0dea02b40cb84c491031d2c22786f925c62214054481782f21474409c64706c91be637886f58c9e204a378c74b010a01fc04188ed102e17a44698221053e1bd437886f90f7e1d9c3a8845d076a0eec440883f118e23cc25f84ad27d923ce27e905111e522b644280a9015a032c44ac82b0891221600e805124f2112a403c0c901960a3c01884468b771fe4287874b0102021403f80830a4a16ec47688170bd2234c110829f0dea1bc437c90b70ece1d44286845d115a0ed425688948b77143c3fc85250c9e01fc041888511f616ec68d82170cce491c4034d1b810202140418e83038e01fc67b85e90c9e1d2c409844f00fa3c1c2f280fb24c23e047be92e3002a01247bd8c29082a161c43c842f0602121c06f45e581060214327862f0bee17922ddc8fb0a1e1fe4442864f10261f742dd80c9051e08241888beb8bd20204042807f17d632f466e835b199b1ff407e827697d703dc13b45bb8a1e193c3fc88130fba23ec44285e9001602dc042807f17d633b42dd8d05199a0824123828f1a56013402d82d91762346c696920d0b3647d22ddc08100fe021465e81c70fba33b431682cd1a5634b4147859b0046084c288917b090e16ea666c07f010a020465e81c700fa09dc033862f10c7122c16c80de8ffb021403f8d151a0a33341c9837f10c61ff25f5c7dd0e96113c054801b0092014c14782cd04ed23ee28787f90c9e1d2c409844f015e003400180b90102021403f80830906111c2248031003a0e8c1d883a90a2e23ec65a8e7f1d0202a407b8e8517d60ffc03986930e6a0fac2b8926c91f7020403f87dd051e032416b82d901520d846608cbb19661904457c5a30b821442442c64f0e96204c2278819903217d4341808500fe020c37b874f0f3a0a7c22e85e7042e0ed42b385949087121c909481f8d920cb2409c5f10bda210c46b48078e960204042807f110a20642f48813245e1e6c3cf87bf0ea21dbc22e850d076a0eec4038801095a12fc27e9051103d22163a58081010a01fc2f885ed11ae48bc3cd879f0f7e1d443b7845d0a1a0ed41dd88af110a12b425f84fd20a223ea40bc8ed0bda205a3fcc50f0ff248ca44bc4950aa51fe63fc85250e96193c040808500fe1a0c3e6874f0ece488c22e850d118e0ed44568897243948ce28787f90e9648cc91188c7112e15729f7d23f0319218e1108862a7db021482388aca4671d3c943522b84420a7a44bc4e30ff21d2c27c84fb010a01fc44088f30926175422d874d8cae1efc3a64895898a22360918330907f13e42ae48398f7e196241ac1e90ac120ae0bc90768ff3021404192670d23193c348474b8c9e0214041874b0bd217bc44a88970d22499a14ed05f05391d2e3a5864f111a17ac46b88d30d2220aa3d0d22f0442491c3d0474b8c9e20d43fc85f30e9520d6041807f04420a7c414c6fb104f193c33347f98c9e210c40b474b90862252287c50f105217bc41a450f810a01fc3fc88270a1e20fc249845b0e961e5c91988388ff31fe441ad22b1069210e348922e8ff3143c41f87f9010a01fc2f78839105248cc3cd879f0f3a1efc3a887e32446116c41886250c464fac2ae84e309fe195c42153eb8a4a19aa919c50f107e20ae042808324cd143e042807f0bd617a441c8829106a48bc3cf87510ede11741dd88270a1e20c49199047105548ce41c85e9106a48bc3cf8751010a01fc2f5882908ba0eec41383b50f361efc25684bf09c613f48258842a45720e4919922e8ff301fc041922b107e17b42f487f9107220d491787a10df60a72915c085010620e493387a10df61e7403f8083053a1fe42f8922b10694fa632890dc8a1f020404283b509f2143c25f53e789fa12fc31f865e8a1f1294256850f10554f8e3d58628a7bb19142de53c1863e0d828bfc48505b2185233ad17f0ce909561008254a77b14cc8c353bb8ba2172c2ea8b72a76b1024725537b8bfa17ec588509b9b72426a9adc365054642823c8cdb918ce1e446364db9a7ba36e2960c5c30ba2173c58a5209961e4b04585508180ce03dc84051fb83f20b1c12650ad81ee482283bc4ad0a393fde32483a5184315fc0194bb7873a114421d47dd841e42b23ecc0470826161c1e046e98906145c2a14117822e44ca309c20704b9184630880dd0c251b6e15e80f50c4a41da233c0550149100e2b48402881b15a43ba87730efe414c2c485990cd5102e18c90668807)))) (q (q (ReplayFast.packedGroup 6 0xc6453e5499969a2d1458f8b53176e2bf2a4bc4e326395256a1f8b42a9271804335525786321ed492b549186f642e2a47c31706bd43fe87f8448a91b00c4147548b81220642a44c28f06bd521e07c80a4a90b0c5c1b254838c8219142db548182fe0dec1b1544b8dee1e74150944b0bc151fe26b8c90a3830c6432791c0a8fb1e6c3c088e0a8f71e4c39d5479a1ea51de2fb9475861e18baa39c52b0cd544de2b49136a8e309943305081a1021eeaa37c5f70c5d51b6187838ea8d74c5c19853cfa79e18baa34d3991ff5519e0ed90eea8cb0dac7415463952e51144f2546183b60e12a2fc36128bb0da4837545b86d644eaa2cc22117d30c645f4904aa8af059c1b48366a8ab4b3c508545385b20d7aa28d27d0cd9460e1889182a89f138c32d478588ba1e142c7544d80a602b2a25c5f705c218baa24c4e32355511e2fb8ffa9253256449494458442510e18c832aa883088468d543f8d061e74a1d543d84420cc2a1dc5710c021782942d2850ccd02de04880b6a127024484953ef932628bc04893eea8730c64a17543783ae50d61b590c4a8674c5c197468986d61a22831c58920c6195aa18c60121e950be10b832aa85b12d40be851c976f12445db542b8b8a1962a14c36b153d509e2e9923ca84b14ac99354238752120422354218c8e0d82a0fc0dd06f50e9e1d387e6a3a7295c8e98a24a83b0c642539066a83727e451a941986d6502a893c533224d505e3278e82a82b04f443a46c78d8e1c8aa09c56b2245504603d8276a2d745ac825540f811a413425f84c1074604bc019532b8a564caaa06c5cf0ba6288aa05c53320dd50260ea90ee90f3023443c8032a80f075449f540581b60deaa01c1d327e5500600e8878a7fb00741d193fca4ab0f6492a53ff8f361e049aa53fd898a4fee088813aa7f307b42b053f78c96193452853f5827a221a42ec13d10b94fce1b59146a7e304f443f53ed8c96193c420525f8ed2497a9edc12306594da60129368a7a7073c1c153cf85c20e128a6d14d20954de652e927114914da606b844ca6a307cc0cf483990721f829a6c31724d94cfe2e48656a5a70dac55352cf86d627fa344c68926214b0e2428616a51f20e43cd5271910a28fa936c16706c1499e2bb91f4a48f14cc284523383ae0642911d23f0321482e3d58626a40f17f43355203a7d2294a8fac6510b6d474e300933ea3a328141b589f2a39717ec3008b12a36f0504718516f8bf6180452a516ba7b61ef2898ca93224314cc9cd50ff890a426e183862e8f23426c3c85081a0a644ea82ccb6d0a522d6a7c0c5291eff075c9934f7d81ea459a7bdc0d903e53c1e3b184d89d5f4dec58b4e8589fe1572741c52b20dd3a0693385fb1cff1e746d7c7e30cd934b66d08daf0cd236aa695c5fd0cd934a60dd80de9a4f085c1984d1f827a209268dc20d066134564aa85cf12a533fe09e87ec99f7075c0c54cf9998216fa67bc1d715d133ce0ea818a99e319346664ced8c720cb2666c56b24d9330616c8616997b075c9f74cbb81de4de2007c2bd001d32d60d890fe996706c48984c29821e45aa201c5c508052fae0739120976f0eec9a64baf81ea4a3a47dc06325a523ce23e920291db021c84048d780824f4a457c40f279d22162fd9350910306cc9b448198b8a4b0a406c0e923a5200616892ce8f7303cc3dc47b181e21ec221ec47508791ff632590588ff311b45db47a5807e2eba3a5c5c311c11be61b5866e8deb07348b746f1869a49c2348c0e30f4916ee18f835e8a33071c903450f814e015444242ab900e203405440b7a0be0a7a057c053048d01f63fc850f0e96113c32785bb0de21bd428c807d103201fc041808519ee1d2c2f882ab11ae3374917879f0ea246dc22e407d8dea020403f80850a3232f40418cf70b7634a42f687dd19da01f41ad8d15015e19a469640af810a01fc30684891a5614442ce8d1e80fb1bd428c85bb00fa01fc37a8083010a146467b85ed0fba17a40408cbd0a1e0324147820906b633741888ccc80fb021403f8d2900fe021469380af1a3e17b40418cf70a1e01f466e8209016b0a3c16c82cd0c5d01f6036807f0106021467b8081197a01f4696862f22f607143348d14815f01fc041808519ee17b43ee8ced0bd2143c057800d017202d405b83df0d223374104828f048e0b64026920b176248643d3469187be33b4042807f0d222ec4033807d241616fc288407d8bd217b4040807f010a32f40418cf700fa18b416c835b01be06ec3fe4691815e02e405b808500fe10248e886748a33143c3fc85bb0de21d2c227864f0df2146440c45e58892111c25683a30989146628787f90b761be437a874b089e01fc04185e90a32032c4038447006200741d183a9048e33cc67a8cd519f20ffc86b88008a33143c3fc85bb0df21bd43a5844f00fe020c28c86910bca12142408cf500fe020c67f8cf911da02bc006800300fe020c20480730d261cd494a8cfc8bcb1bd4041807f0102143c3a5844f0b761fe437c85190d2232d49e386f100fa11240b980df06021792348c08100fe1f7444a80dd090a120414780310426112c0bc851d1966330465d863f115d1466348850f0dea1fe42dd807f010633ec3a5844f19f2146400e8881088d146637a807f010633e428787f90b7633ec3a5844f0a322206242848119ea2204476cba919e2) (ReplayFast.packedGroup 6 0x17ac2f4883f12b2138c4858a5b149a28842e992e4921717a42f5895b12f2242c4c1895d12a241442e983bb277e1ef24adc64f0bd217ac4ac84e312b6196c4f6495b8bd617a44ac84e30bd617a4781822113aa0244094895a93ab2cf4094916a831f12b428e81671056143c2f585ed0bd2063c48f8a45149a07544ea418f8c9e063c4bc890b126626461109284831f264459489e1031e2a4a4eac64d27dd264632787b30d9604a4679495b8c9e4a02498c64f247d24be16487ca923b186c3174785860209ca287c7850a1e1d4e27d855c8a1f143c3c285eb0892112c00e83af074612fc27e8031090a17a42f6824701ba0ec484f91f504ba529422480dd089600c414783af01b6023421b837b21720d7c0b383170ea6193448e94b910fa527248ec56b123a2c9c32687cd0fa61d9c494925b0442275248ec56b0c9a5254a0e9478923708844974753a89e2d7c327852b1e5a21f45a5450f90561e14256851d27fa17aca118447090a143c32885bf28e218ba287c4ad0a3a05ec3c285eb284620ac9fe8447090a17a4a6280cb03de17b428784370ea5063e048818e8ea712b428e817b285a05140b3882b13ce1d4c48d8931122a24745db891292632c9c4c88a2d13fa02440ea8141192d246e50d891b14851d4e256851d02f650b40a2882b15da1d4c4988b2712b6253c295849102823972593c64d28611d4e32694c10f9a333418b905304fe1d4c1af4aed8c9a2bb4593944b21ea18044ef4b2792de246c4a54aed964e246c57649e7a89e193c4f354c589fa19944698432a98304a4864543b862e432632790c893cf1a0c333874f0f3a1b34a1d89e712ed3cae3268f2aa89f2904a278a4aa973282c4fc94b914851a2609481d30d1152ee11094c296bf2b3c5af8a8f29730daca514931a89e24c2a3cca91123629baa27c52b1e591e16046878526d251e4a00c5610bd6112422580dd01b600c4017801d075e0e8ca27940110f151e6a3c87850bd652e451f8a331492149c25385e927ee41b2a5cc78528f210dc2f685e90c9e1f4c3e690b70ece52e4a31904713b6511454654b996a2411c5b25357a16e4d5aa5bc2670b7d52d6546836b159952ce54689db295f08848e0549180a2520607d80a4a8f31e142f58449090a51d43c285eb0892121484d9478a8fb283c5218a390a52076c40f54798f0a17ac225801d005e00c422480dd26d20a3ca3c9427281d51e606d80dd290151de0b390b8a8cf0d941b082d785ae0a3aa27c83510f1509e2719226a80313140c985ed29214f1e2488552a51f112c1d183af1201435e0b390a586d20d8a480d497097d207e852904a8f0b10dc256882b0a3a059c2f685e90bd624043c293f7124628cca6089968f0b240425685e90bda20ac3278785121e25f4110856b0fa624a418c89368f0b193c4808785086e51e440f4b2f863224be3e98929a16e1e0419794b70b1d207e256851d0bd617a42f6816713d22ccc0488a9f031f0c64094881f031d246e2b5860128760f942e3879b12131e342d24901895a14740bd87850bd6508c2f493c71056023421b89011212246c947891d21ae246c32589591252244a484c9010f0a10dc256851d02ce17b42f485eb1212192ca3c492989c6509a484c64b296a51dc51549018f0a17aca1185e9278e17b4256851d02f620ac046843728fa24bc4848929165e240486bd475090a183c22380df0746435a597c4ad105617a4497856b0c9608843e987810b1e0ed4a2784be92134a3c484856b0c9608843e99401216e1e042c783b528ce24c2497c64b095a1f4c85b8b2f125d51f63c2864b0bd617a42f684ad0a3a059c21b86830cce1d3c366947d28f22684a5d8a7ea8fb192c3e990b7165f4c44a57865a93cf2cbca5d89e6a8971a0c2b580910442512aa3bc6830cce1d3c36694b8920324042e983bb2111256625684bf24fe0e8c02c83dc925325642b58437120624a4386879d28ee1782a33c4c502464c42a00c5c528fa50ea3c2c5e90bd61e12661d0870b7d22b629585528f0b531c2b5882b0bda12b4a16851d02f652f4a62864f086e50043c2896112ea251c48782210fa61a0c3c0944b25760ed422b84bf09c6519a3c2c4ad105650b428e817b2802531c2b585ed297a531421b94b315822b5c4da809104421e141da88ad098a07c409d81d5198552ce256882b285a14740bd9401298e15ac2f694bd298a10dca5989e5165a08840488785076a22b426281f10276074c661d4ab198552ce256851d02ce52caa63c82b0bda12b4a16851d02f652f4a62864f13d217ac56f897d02ce50045998cbd16c953169fb89970bd6248c50a8167280228cc5248cbd812232f2a61d46b257553063d980910d961d44a5c54bf80b204eaa5ec64b24921f4aa00d4bd2802111aa5ec0cb27f152ee04894b988ba063ca5bc3b502461312a5aca2b0122263a98cd319066152ce32787b30d9604a467d54b181e24f2aa57c123227152b60eb9342a95712b4a54c05b00ae1312931c66f02ce498aa53c36b20e552961a9830f04e9528e3008e7f28754f3e39193cea94342dca214ce188ae3382a4fc37b06bd4a3e2e2928f28754af61b591cea1134af49aa4f3189ce4c72796d43b21e6524a795d08926a93c0e98e8b74858b08847988f2b1e5a3c0c8458407058a4a5447987710e7552765138a3514722edc50c549ba0ce)) (q (ReplayFast.packedGroup 6 0x14ac29e92db25ce40d424c8a18a48f28c451e8a5914aa149c92352e7945e28ec58b852720694b6e5188a3d144614cc248903499db17ec29590369433285c6768a18a4e310e496d523f946a28a45228a47210310e491f4a2789de4b922acc8890bde156409b85e9297a4de24bcc0d5051d20f61c8826b072515662f784c5261e191c25784b1107a25e40b38559067e0cf48388235048a031406a80a9051e4d940d14979a8ce06740d0801b03ca02a22acc8890bd220f426384c50c86129427185ef0b2a15644bc905124e125e651a8a45148e289c299926a8ab31ef43e287690ef2289c840945f12f20da424a92e70ab2073c0d14a27946a28a482e8a4492f3452c513483d898e140426284b1095e190c98785ef0bd222242ca883d20e2019c036842e907b4de431f84e30c9643043de883d270a08bc4bc483d907a4cfca3e5475a2160d84a38c1bf0339517e8a58a3ca4e3297452d8a3f146610e49384979847e413241ec23f107a25e2a27ca590baa2882a25ca1b0baa291a9bcca5b147e28cc21c9378a05b14a430084392059512605481a2a8730d841b1808b251550c6044808b06c550b606180cd280307cc97e53fda51600cc7f5c17528cd3b4698781a3033a4b8c0ba80c5006515362a68feb0aa23b422a6c54d0a963b32767cecf1fd2153c7f853ef86324322945c325064e00ca885c19d034203e40f94ced892a33b2798ca8d15022a9c293906c99db10e44514b59859a0a3a444c889167712b459bd301105605e42908483251e1512595c3d7163f0e8c22348898a7a2222582c4390bcd2bf6192857b0c912bd621c88849147149c92f904691132cac451864f1e622bf42f48af507a21f3482988890a56139433585fb15fd222644487b30ef20f44456888b892a124457f488987b60f441e683d716462c84444888b15d617ec24c852b09ca40dc8178611096e15dc3288b0519992bd632785290fa61f342f3876320a610e458f926907a20f5c2728af4963f14a4a49926907ae2cfc59b84a70cd613642fb83df24cd2bf659583d107ae228c32785e916762d6458f8afd092a2d563d9852b09ca442a59dc3d1076a193c29486670f9a1ecc38887670ef22cec58b9349219a023c0e7819f0346059c0918ced0a152c5e24a8491162d2cee1e883d716762bcc24c84e50aa52d4e2b88601251619b2595cb2b1e62228c32785e90bde2d545a985fb234314ac9994b5396b62c7c3e687b3092a414c3bc852b240e154ca248b5296ab193c5ac86670f9a1c44829852b29262d542bb859528722a2a595cf311656228a59ac4fd11212cae2f485290c9e199c3e6871120a61d9c2f78b350bce524c21c9269166e15dc2ca914b042e059c5954b358c9e1f4c3b193ef0a52193c3e69053240e468424c849515e62cf48d68b34a343193c3e687670a52199c38891a10a16059c3d987790aa6138c25f864728bd4fbe29484a721622a92798cf3111454cce3ed866aa04f124481352e780a602a493081e50725496e936850aa343129431c91a0a48f10e47964b2ba142240618b832a914717a44808b2b168e17ec45183d707a22c7457c849324b62d249238ac321ba0d4c32886111fa14ad631f84b70cbd228e2f48b470bf62744451864f0bde2c7495a8b49248e2b0c541831925ce131c26284fd094a1a0c33387cd15f2419c999868b0d1e414c24981410aea0d241a5866b0c560dcc29a82eb26fd4b9e18c8141024617ec196870d0e0e1c3c34590530d1a19b41b493db097e138c27e815f15f2073c24992e707254f6e31f84b90cbd491e4e882e9248e2a0a9dfd3990cd94ad632786670e222a0c18c93db0632131c26284e30c86412c3de870925692cae48085e90bde193c59593bd8bf64da63e69053239d4ad6a17859496574ef4595523da91e0caa5b3c3690fe52a4e95a8658920317a45b58b4512022a4c5b64b05864e1922549c64f0a66129c54983190f9a41bc83390530ece0da42b392070cd6142c5b385f702ce19442dc87dd06c524065b5864f12020f4458285d509d648f2480c64f0cce196c480871109c6190c26385951a4f048c69353078b7a16e4959c48907e54a3e06c81cd2171496e2ea92b30cb1491e7fd836b273145ae2bb916aa14b17eca3945e78f9a1d9c341879d0a52496c9a281670c6a179c837827f214948fe253853324d614228e7c5330cd546869ed84c4a2d7499c2de848505ba185a87fc4a7248d430e29986f8a1170c6414fc64f0fa61a0c85b86f7065e0a7c04793069e7324c40c84f03892a024422d4e5d8aee1652679c52b240d33868618384999b00cc1928ff6992f04a41984bb78a5643525d2c29906612d7e1f2938e969708848454b2986562c9e384876095db0d4c71649e78ec61daa4eac2e9132308848e74979845e41324a8c65920ca1ef431b8ba490fb014405242c5811a063c9b49401058a143c0c785e9148a10dc526864d234228ea162c5eb058a063c87f42c5831e17ac225801d00621124242850f0bd2091c4a894750892112c1d783b112b600c406e828f01960074054864f07460e6424280db213e023421b82c523ea0dec25f90b909fa059c43e9498858b2d6c4f68b75167a0884162852919c23ce24aec22123822a4a4adc64f13c22d844c88a9292a317ac0c7928e9217075c2aa418f831e1d4c0c785ed095a14740b3882b0a1e) (q (ReplayFast.packedGroup 6 0x155697492688a8344946b2450fa9a213ac4c389010a7a15042aa8a990a5629fc55e864f149a10e457a8b970a1e293a55ed0c1160a1f7c37c8a9a94ff28ac327906f06d629fa54cc4eb29a2261c480853d0a82155418f852b157a2b643198a9922fa42c454d4a998c6610e47969345172e1dbc22583af07621f9432486f90ca22a6256cc4eb29a2261c480853d0a82505c2aa4abd894e45f48588a7e8aab14ac0ed84e9264e155431987770ec642c4542454195b62af456284390a562c145cb8f2d089215042258485076247d456c4901930e229c597949512012afe3e6876721821f7c89d914b269a463a480c64d157e240458289b29203193458290c10cce1f3450887df0e221d9c110913b22960da40b3890106c12afe294864d157e15ac253906f2642419c9a6c36926992cbe453898729a251543268a0915762b24295856b21821a0c3ef87830e9e524c56394b9235a2cbaa4ac64d282d518609b833ca82f149ca0b54558c9a51528bec5290ec21d943b487e5292a452a86bd14b21ae44ea877c1db09d212548774a9da5c21eaa533d2e10e45299686087231ec5261e4c381670bd653442758a670a56299456e8b4f22961dbc3f286f91539299653384eb29a2261c0b3852b14ca45f4a6c94610c66142c3b787e50df219ac2fd8a9aa2fb14ac4e98b4d05d2076c2fd917d0cd529962958a65158953761da858ea9b7023c1da843708d1536629594d922961dbc3f286f90cd617ec4d154d98a56275c0ed84e9274717ec9d1855494cf19344c3816729a2299ca2ac52b282f076c274932694cf17ac533852b0c9a43043ef8a6524d22b22533c52b1596129c8a5876b0ec642c45334a65894e452c3b5876f0ec61f9433585fb216229929edc5fb29ad3e8637c90cb28853b4667687de853f088414f4e8384423b42676c64d2181261e275898727b617ac18f864121b650b4192941706d20d8c85c87dd059a032406c81f3033e02bc9ba8276930f261c9ed942d29b2048ca1d4987a7b60c7ca16864729a214f42f5852b1d060da41b190b9059a0b649ac945519da0dac4c38fa114013a0e3268e829f4317ec1748fa099db284c502849919d953660ce910b01b206fc85c53dba8ce0d942f593db102a0a3406383150fba006c8509359282139fe73f94d78ad6178a9edd3db28e9505ea0b8a0d131e293c4fd852b29ab0ba49cd52dda5ba519a678c43719e15346a688895966e191c0bc8365112a2cac40a54d388824a2aa68c4ad02f2148492e843f1656151299cc7b30fa61dbc28586392671533e1a98390a99b49541e5928aa997174418c928384424a0a453c31f026e229a97ac6830ad64bd2a64c7090d6951f618f817928f9531e2268468a98b279c26d535da6ba1782895c06d2255530698b858ea97312441dd8459257610dc11089ad25f705e497d4b2f8c9a2ab450289a914be12b41108b2ea8fb42841a8908ea6a30c7c1a7947c912b147c44a82ab100e036c9a854a59732148282bd05720951c9e3458726a8c30ba4860872328c1527608d8146a7034e042a954998a56437aa4ac66f290b059c1b493c0a8fb428419d47af85d21eba979c2e925e551e63e681670a661d9c285545f863e20cc019888901aa0dec2dd544f86a64962a25c49509222adaa24c05503414ff62fd8ffaa7cf190433053d78a56211a9bcc815018e06fc9a7481586ca20541b0536585d218a21eac3d50b294cfe3c487a8a5cf14cc836517da2fa1f9a96dc5fd0c51239e47387a8a51f032c2a25271886e116a92fc483088d48fe13f85e2a34b17ec999467d84b216f22bac27f290915ce299850a808b193c3e990b72886011418c87b30ede102c2ba906d0d7241740d98573021205a4882867ca05f519c00d9027833a068407c80a8a04b013c13b4ed1a34a0caa595c0cd251d063e0c7928f1732063a57ecd1f027a4c744434a198112007ca1c4979a5160d7a451c023042a0a3406f488992f24ff243fc3f30b7d21ce04480cd019e0deca1c4833811200a4a3345599c5630f40a68da889d715641eb83cd07b613ac419831f026e0cf4987833f069e08d48508ed127fa05c49eb48338ab20f5c1e884eb0bd22cac1ed83cd111214f491f90270a56285c42384e9205e12dc25e930f27fa2bf432e8fcc89d7156459583db07a20f341eb84eb063e04dc987833f046a3b449fe81cf027a21bc43f8875110e49c4439474d906620bc9fe44eb8ab20f5c1e88b2b0bd20f3422583b5111213ac280925f1146285c81290310e9a296c5198439147d1d3650c88a289d728d45148a451492291c50d944b087213ac249874d08b12cae256882b02f214842418b2a9433513c2ea8a18942f125424c8a16a4bf13942738a24914728c451e8a59144610e424888a2a48f452c293925ea2d705047304f0793fe3c1c25390b0a0e315c42fc85e29e0f149c51d4559967615625ccc4830a892c5e2de85b704b6185a2acc5590bde2c5c18f8137067a1314987833f069e12bc258824520e203149ec9448962f17bc2f48889247e13a42ac93e725b6156444485e90bde48fc295853d204e2c5c50c84990aa62e648684b178a5628bc5108a3b162e129c801855308023c1c3bb50278a56491c8138651213e45aa813ca31147a29645118439204d4b6e44485590bd217bc91f852b0a7a4b6c27e903aa5b722242f485ef247e) (ReplayFast.packedGroup 6 0x495e45589eca1532d8c287804513da0a6c32388aa96c7143c14d831f008a196c52d495b844250cc95d48bb8c9a4c9a287c8bb0a1d246e2fd84990ba242a245bc56b116d143e2b5829b062e191c3268045166e246c4d3850f13b5246e022864d05360c5c18f856b0c8e2cdc48d8a03147e143e29384a70f6a143a45bc64d12350a6e5b1829b116e13ac4ad49d78a6648ea45bc8b716c60a6c2b58b3b0c9a495c45b8b6313ae4c7292dc643095e4c1a92bc9d1133e129c2779256984315f461048b78536011459d8b4916c615ac25388b6a3731f7c3f0877f0ec635948dc92baa477129c3d9940b0ede0da492d467d8afe19f289fc17906c12d8e89f84ef16c548c682691f58796131289fc65b16c70a6c0228b631491422e0a086f91e6344fc26d4b638536011409b833f119a1bcc419914a93af138c32682210fa642dc3c0833125760a7e091829e93a7414c931850a85370a6c45dc4e70cb51e1e3c392ba9157193411087658fa61bee3c090b706620cac091863729ba131214fc3b5098d0a6e4eb804511561d9414f816705350a7e281864d053e129c45d429f8c6a274a14dc0451156275c3b2864d06ca09fc14f856b05360884a0e89a6853f27b48458aa685371d9428180450ad619343e987cd282642dc3cb85e30536510c4d3429b8c9a199c37d87d3216e0a7c14d86390632188479885eb16c51d96022864d14061ecc29384a70ec9275e02288ab1676276c5ad8a3f04422a342b589d6925319343ef87e112521ed28dcc40109b1468e0a08dd4915704dc19e834d1155453e116823b28bd22ae09b833f2142059c8a79323229e139c09b833f214205e43798833008a08b411d91a31156452a8d1c13720961ef43bf833f214205c410b86f325760ed426284af28bd463e95d84390efa1d9c286514f826e0cf41a6864d026e0cfc11d822d008a1bcc419914b10660094434888903b60d7c1b490c4a29708ec1169131209a131426083c90a0144c6116823b0065448610b909ca1af0dec16f82db0b7d42ce974866ea08f09fc1ad839305c2468c1954feb8bf649a487985e29807452424d4b6b8ede48c25b1ca5d288a2aa25b0c64d21821f34a0987ab0f2e18a4597c29329ad2bb6099823b067d2afe9ff94d6951f03d431182bf21d5274e32688bb0ad64c845ad48bb8fa61ecc783876f22962a3245bc64d152e274ca3148a7862218ba32dc64d0cb507660a081d88ecb1d948584605a2220cb20ecd4c50a15063e91d8458808b07640c784eb008a2cec5a08a8f0a7a261c0a0853315d901160ec818f09d618145928b61117622dc0c08a8f29a22d044538a410632432425380448c0b063c27581d90c0a2a3a44ad3250f5118160ec818f09d62b3c4ee85eb16c60ba45b0855586d617eca3441d9831e07644f0855512ba29122aac1d9031e0c7c2aa834f26a20cf40b3817903262d141c885e786d229f22aac1d9031e19342aa8895168a1f343b385e70ae7059c25385728aab07640c7947d15a6063c5a289e10bd62dac174913083b32cec0c781d9157e2cbc2b5864d094e14cc836949b145107660c78b3b0aaa2afc2f58b2f03020df42b5864d0f9a1d9c82984a70a66502c83381d90cd6142c18e83190c0a453a597c56b146a2744541822113af19344eb87d2957f2b642aa4a7d894e14cc955866e8aab063c4538b3b0ad61934597855513a250644cf4555831e193459d88a70aaa15ac597941b04422afc3e691c10ece29f454ac43921fd15560c788a716761552531c2e92731264627e8a1a8de700b47f545558bd615ac32685550de626344e889e3133e17ec2538ffb1e0e1f82379c56b152a0ba44c885fb14c608848e7856b0fbe1dfc379879925760a84a6d85e094c744844fc4991946a2a0c55e89908aab2b0c5058ad514c6129c2998554965f2b0c505941d14c52afe51a94af15052af61b58a8295330cb40a58348952b193454a8b47148e088418c84a72372510a4ecc4870b7d274e18c91b891bb138c32f4603828213b41f28e4c8bcf0c7c09b947483b349a4523418f89d6063c54c8b3b0a56276432781d9169a2a6c25388dc83b313ac0c78a9916762764327852b21821f4c83785e700fa1c543ef90b713a62a14a49866b06320dc41b984e90282180c993832b0696076460145e78bce43043ef866b0bb62afa4ecc52b157a28da46ed0c10a1f1d84858418f8a1e2cbc0c788dc93af0c643268f071253129449448dd8c9a1f4c85b88dd13ae14a432687cd0ece43043ef8761094e452c82390d702ce2afc13f8637053e42c44d148dd8c9a15ac859864d0fa642dc86087df0a5649a446e89d9288a2a2a4ebca89288a275a845c221211545f611094a09e0f0c6435c4b2f8c9a143c597818f0a5643043b08f070c9a43043ef917d29264fa451c517d8c9a15ac859cabf0bcd3c1e7838a3a831f143c597864d09d605e459b864710660d841b2946706d2008c859818f22f942ce1bc836902f219342fa90b3253610fc8bec8c7172f14948374b2f8a1e2b6618f834f28c1155618c8554957b29344fd84a721621d843b287690fca4d149348439149e17ac5154a998a1e13ac18f834f26a2261c19e816702f2064c29e839106d22a64295866f273e1f7a54cd32b150929fe21c921a91bb0d4ca27830f039e0e3c332836909c623724c3d28d028e00b4480c32728cd))))) (q (q (q (ReplayFast.packedGroup 6 0x1145b18562981b05e441592e910292d8e439835516c521ce32384bf0e3649541e593f510e64a2a5b1c045130e38ac0f081e7102a064c2638da907b20f3c03d814d18792cae05080450bea22243238325064e130425f925507961184846855d0aca4ba40c991cc911301140508b2b0aca064c9c54833947e14cc51f918714651e1641592390a41028602280a10bd613ec57684f91066191c18b88890f0a13141da88f116c630340b38d7f0f0e495a6bfc22113b642a44d34c0d86c650cc0d048f182f249423c2c88910660c94576804509f60d5427c93f5014217ac09a824711e21e1497e910102e215842a38483090e51523c2c19322520d8c3ee8785051d23c60228179260220ac2ad9100911320cc192864715da011427d8355014217ac27c8beb06b24d3c0f0837b05a20b6c971813522523daa419caed008a13ec1aa8987014217ac27c88f1205e05c40bc8b6313ae20cc0d1923126ea505a419caed008a13e427d80a10bd623c4817817916c6275c32692ab1d060d7c4198355130e4fd40f3855b1112006c05a488980f630348268889048e13141d08f251bd6135c78e4c0d841235fc6f5814d18193a0e0bc817106aa2fac1ad837b01ba0b4416f82db08923c7c962827a91e32bb402284fb0c9a12e4478836106be05c40bc819316c6275c37d879b25561f7413f8e8329ae151c2fb80dd090e16fc147865304213a0e2b0804496c72854501932b147d23c6576804509f60d5405085eb09f2518c9bc40a1814217d23b2c35f04fe3a0a050c765008a13ec27c80a127ea1d32050c04516c60d7c1b08179014213ec57688f113a9028600d801d07b2028414780dd298d27565538ae706d62752478c04509f62d8c1b0817915da4d349a8835f04fe1d9427c856b11e2068c0478e8313de14cc7f54e839d060c6455488e714f123c6576804509f62d8c1aa84f911e20d7c3ee8765261e079c8489461098a0f2c9cf8888a8c30d543ee904d273f0824146831504e51d963b285f4a69b285452e899714064d3451f5101833e4e7c85c476595da01143b28b6328c205c40bc9100a8c3011427d835509f204d4192824706c602743ee828f00f60b34139476589722d8c02284fb15da13e4326836102f21d949554b63808a13ec27c94610c8e0d649fa8beb16c61d34971d2e303412d8e5b185f497d70324063837a96c72bb4a308325026a091c02284fb09f24fd41ac8357013a01eca3e8beb16c61582a0dc2db04e5474e4f5822114ad2d8e9748b6297d712f427d836913aa0d54322864109f206040f0819928360dec21b909f05a20b7c16d85c117d6528c8e9822113d551f6323930129a614823b2c8f90eca275e326822113ae276a3b2c64d0ec9518e0b89462a5c74b8c26248f994ba265c9918a2491e323e4478881d2646221a880c4bd0326065c2b0910108d127564f68a5b154e2df44ea8ae6a8d3085c1394b2b808a205459581e10ac1518602285f509f613e4576946102e20d54a31c37b01920b4416d9418a8c30114850946706ca027400d828d0fba0c54a084f7586aa38ac7ea8fc71eea1774a2fc141154d51563228647026a12f41d9928aa867015497183dd01925232793c9cf044228ca78fceff1e4e177478f4f1b87420fda5f5cef91e1a336477f8f1b0402010c5f5541f94ba1744512541d8ad617823a6c647261e1d32a0dc4bd033211a2a0cc27b258a09d2a0bcc0d1bd6054474b4aed863e04dc19e834d15d9453e2e38b7a95db453c57652318346014c0d180a9166e15828a7c045063e04dc19f90a102f205c419e86f310660d44130914f004a12bc26283a50742194c2df860d0c1e151c9af4aed8bea0c7c09b833f214205c4379883315da48c4012914ea46308b49189130a8272d641af50af8a6642ba9ffc34d24b14efe898833a96772cec1af50af894e42ba9cfc0c901514d4656689db151a2d74a5a89d4a69b14cca6a532b8a66129c8455327894e18ea992c9ef04422972905c77f2415498e1b59262a6471744990c5fb16c14ba60b88b2aa557275c5ad4f319e6219aa931c5fb05d24efa597c533094e0504798926891cf17442fd8533094e19ac47387df237218a43cc8b2ea4770dac1d38ffaa297194437050a98a66076625381d896c7507c2a34b3b84fe535a59bc0cb0a8d26e60bc836106ee0de44dc4b0586d61f6c69549e186d64ada4dcc833008a05e4a33809d0046037c21f8539118d25762fd88b78fb63fea405c5250ac1143e110878689d7088418c83bb0f0d0a6e2e185f916c1011614d850f09d6202c02284ef16c9202e14d850f09d601149138b648a1f0a6c02284eb0a1e2dd4273850f053613ac022922716e9143e91484eb053601142878a510c9e202c3238b3716a214a4582880fa1822ccc3ef85eb24d22dda405c29b008a13ac2878a510c9e2cec5a8852924751d36a6684c48a1f0a6c02284eb063e04dc19f86f311b2236c8a5429b8a1e0a6c18f874d148a25744f0474d8a1e0a6c1938325062e191c45b8b6309c6130425f8123026a0ed43a6895b1016203c01984f7079226e23a6c29b0c8e2d8c27184c1026a12fc45b850f063e0c943a684f70792286a5b1c65b116f0114287829b063e292432389e5062e22da287c29b064e0c9432380450a1e2d8c27184c1097e04d427388f511e200cc27983c916312d8e5b1931d2151) (ReplayFast.packedGroup 6 0x2bb6034806700d62f4446288cd01ae034c00a802309de38142808dfd16762bb409181571c0e374c29f93d9095a0d341c684c51bf60f4470482771c06091c31285ed11912bb6034806d00d6380423d88c5119a13bc702850107fa019c5e887e900ba2cec01c81571ba64f641c4838d1bfe2bb40dc80ed057a459259dc06b00d2034c0628d3d167620bc1a6813710c207cc3f781d31ba52cee46288cd16762132884d29900e52cee18c92ef06952316036806b00d2211c46294151462380426684fd1c0928c60a0884c918b21340a088c5105e0d4403680691c5e38942ce932d117d231642688c506a6218406280d303e6213418c80d500d2019c1bd836b24de2f5c6eb871502ae4e42462c06d00d601a403382791c5e389410b859d117e30349f488609073192425c833e861318743f480d500da01ac034806700ba008c2df85f7118a196441c87fd0f7a0da40dc8799109a0dac1b88861167619041af828f0a6a2bac1488309146203b48844b3b80d601b42df85f70b7a4e143228b3b11714b8e170838e8dc707e437191fa975f0afc5d74def8a4a37ba476c1cd11d9235e07388d6a557193c9fb440b8c9e102a127c2bb049d0dd60d583748faf168c3eb813ea4af001c8c54ba5a1821f4c39190b7174a0e1292ad4270ac94946025807aa47352f4553523185120d8a8f2c1290f8d473616992caa37314a4337518781b2036c30b51438112023429051118602183c3174a19819a033c1bd8a18a20303dc05450a983d24962007c0e7001d2f4e0ab814b17a542169468f22a08f03342a2502f8a8e157a2d8c5b10c913f560f481a29f7314942af49d587b627527c3c0c91ef53dd60df819a9ed700cc0ba94389e8b1244a4c4f27837e2052792c4e913c93c8e6b48bf727562efa78fc3cd095e1312741c08901160d92720cfa51f6a19a47dc4d73811a35ca47cc1cd06c105de0bb88f89c7b0da43fe480d80862032708c31f067935ce1d18032978f38446b98bc702a2352a708cc0117c2055c6ef4c01829605346004def88ee40326d4c5330a562d2259bc0c7166d35fe16f861a82df05bc0ce81bd024130f692f8520981b510c888926e82e705cc28e4b6385721f02597c11b0c912cae203841f186d2ca60968032964f0c84191803293ab0f344ea4aed9e8a135c6fd4aeb97ca135c62d4a319c3a135c7c949e785ba09724eac13713a925464a8910a93ab4d1c19f8321006526e68268033025e13024c3c7170fc1256e08981150c9125460e0819c9253026c0cf48f9896a1472478c1cd06f5239e51884911445237624c888b15d520e641c866a91130ddc8f248078a4a1572275c0a109c6256c27547ff8c9a450a3b2c22126311d36243843289d717ac27584ef014113ae050864d09d61d344ea8765136a27bc4ae89a68ecb275427180450cb623e4a578aa9264629e23a6c0a109c6011446e863f0c82130434085648cb720dc3ff44eb8142138c0228565063e01140f08681102a0cfc0bc84eb01ba151c2ae44eb86f60c4e91a85ba8143196c05040af86d241a2050c0a1008a02bc3a685f503d2159402284f909f625443238317062613ac4f68b5b154e088447344eb89d61d944038888862701140f484fb130e13e49868179105623c4419934f033e149409a84bd28460c4c07b910106d226e4110832b0e0e1c4c49487b7154d26e64e789c3077626e44ebc141134d26e67208bd9081238f2494c56b044224a4a37867092a31e144a8864d09d61d9444488070c720c649738a809113273c4eb89a6900f088419587870e0e0eec3af90af15011d9653c89d715ed13ae59189db151a13ac580474d808a256c27d84f90bd64fd43b2831711121d34091880716b62a9c8578b270659201e403856b0c9a0cb499387068ecb01144ad84fb13721d944a8c9ed16b62a9c110831911cf2ca4857476589f213ec2f5880709f617ac3b289ef165e269a3b2c5eb09f213ec4a881e904421d9437d87e1044214cc473866f15520da418c8361208e0d7a3b2c4fb09f2254411084a50972068c04785610eca14941b491b90cdd254653c8b2f1635201e5ae89db151a532c58040af8142256c050804515da25442fa930d03d213e427d898714b6265c4208a03144a28cc0a083bb13ae28fc2568179105623c43c2853910664d3c0cf92e9097a0c941818807015e37bc70982931c21275e25384390a6642bc4f3850892a325444add0bd008925462f5864d008a13e427d8a2514b62104501856b12a20c5c4448a3f094e1ed43b090ae92a329744cb8a5b1372239c51f48898c8e49540bc947c8143196c05048738b8a173c52a47ff879e1c6c26384af0aca15740cc908508d11bce1108950859704f43ff40a195da028416585eb0de6191c18b8641064a130425f8123026a0ed432f824706aa3c8c9e18f27281e3f1c419887313da088452d4873887228fc4ad89da906705e429046f3859617ac3c280a115da193444492ab1066275c02285eb0f0a21cc37981e1028a1a041aa84c1098e3c8c257805b08960f74123883f0412151c2458f7490e715940224785808a12b40bc946700621e12340c1e103262052165caed01422cac2fa804510e63034379844f0a922d8c1aa8c3d25d2151c0a280dd019611ac245848306f60c547d58f871c563b1c7e38fcb1faa0b2c0da80f100c202143118680987b)) (q (ReplayFast.packedGroup 6 0x2016236849c9007016c1234605900617144c58805138a13ec32f863f0982266c091831906a626ac0a0860524dd20164cd88030b8a262c18c814106a626ac1b5868c900719843328651139213f44db85cb0b8e200a2e2c5c5139e1efc4e383510cc2199432889c90b8e13f44db47bf86a208f49f3833a8b8b1efc4e485c50b92200e4e385e913991efe4cd892d138e173c2e989cd136e24f445989ab138e085c116823b0f7e200c40291110c5e097c13585bf13960a3c1f69423006605046148e271c62177470747bf90062014a2389cb0fbe1f843bf87bf25760ed4826931b263e2712459c803100a0d34459946c927b24f44d58a31863e427249ec99b127a49243f0493da8b61be44e28525107d24b611e85770b2a17a44e685d507a226da057c30f015e0e4a484c4830889232609b927e8f87124c1dd86f38c4e4cf42c44671927a19c4379890912ea23243e1897291930d4c187892d289d1f0e1a9896f0bfa23241708305120a28c44ab85ef12da25c42e187c327c528c6227896f11920c142fe861d06a617d433086650c8218f487185951232193c3ed866d06d20e440fa835f209209e2464c353071e0e5c1b48d2b0fc623244b686610cca09f431e81f50b292426379896f0ce224f448489730b92289a484c5ed0bd224144b689710b8a24243e187bd28551bce338893d0de617b418785e9120a25b44849259125b51b413e88c5837e218607e81ee8de724f433886f28fe323143f947c38efe3594110908f12311bce4b993e912ea1fc41a6891910c225b42e786590de61ef43e189050f321a2c2f9897112ae17ec844941d08a2189a430c97327d225d42f7897112ae22e42fd894b0baa124c81c8861240a461c0f747f192e64fa44ba87f112da17bc4ab88b9129617542498fce917315dc1e885948fe325d42e787ff12e919c649e8217117225b4338896f27d225d43f889730b9e41942b589708fe319c44b793e912ea1fc401c85ed061e24144b8856b20ca174c4a5890911660e3a484c34d125a52bc48c48b386d20c3c92c81bf0c5e44442fb860d20ae037c27180fd086616cc13d46718c9a15a445989730bda0c3c48289710c0228c489b838f12ea0da44848919125a0c64338832a94630d341a9891912ea171437948b38ad217f43a588b30b861dfc1b490650f5625d4314835325c524269f4830f27fe51b484a8d7f0c5d233682684be8f1f1e3c3f148c98bfa170c2b4878f0b4e092413a48c586d24b8a45fc1b906e221a2338c70720a61c4c31d867109a60d2245cc217047a24643279285125922ce69591250e95228648487e090eb4fa41a9904904e921a607a847121d921862fd8e3d07260b84549484d80b635ca417c64d25e9207e85d866e8ffb0d8c04585f321711fbe07a91808fd3017c8b247d788a21f622c6c495219912ae170946887833d441a28faa868703b40394309a45221a2012c58d0049080e39883c08257085c13c4025807212ac01c93d70ffa04f40a087d70686138c06b80d30a8a00e4036806b00d2019c012852b0a020c243f487ef1c5a2f8c7038e4f1a9a080c1c6812b079e386c41584451cce03b472c859d241d1ff61f388568fdf01a45e487ef1aea05446a647ef829a055c6f047e98072034c062806903e621a45e481db1aea05346f047d7807214ac1a18021002a12f409d84e301ae034c2a288470a020ff442b820390824fb4036806b00d20c640a08e071c9e39141cd882b1166129c8578f310ec211f43eb82030f691a3685d913a8b4305e4a1043438686035c06985450b42035c0698545108e00e403484e902c6398a2d0c03909ce01a473193b302a200e4273881e8b1b48a401c44aba7ae21021f3c847068714ac01c43098072034c0628069004200543fa813b03de07540948d3882c7050442b40eb89ae3d4a01cca31007101760a6814b180900e6426806b00da017445f85bf0bee231401c84e3119a412c3dd875f20a604f457680d701a603140348067002a058c7128bd504f615147fd90af20ae19ac29a886111420b1c33a83051056038c07580a503de331a02ec8c5119a01742e285c9117217a44644163918a00e427188cd20961eec3af90530f7a1c2406b80d300da01ac2df85f70a8a3fec857886111420d34415882f262a1fba02ec8c5119a2bb44268309117e31542d1805d06861ff202ec309117e31541f38aed0b42213412588c50072233427186570f8a1a343de877f0c9601a43da84ab17a2397c09e88750fd201b4033805d02c632ac884803d0b1a22e41e8842e995700ec96b920097a301a40338be482c703bc07981628613231446680d701aa01b4035830907d3185c2df4039918a23340368069007213bc726403997a204f457688c5119a01a403384ef17c200e46ef8bc701d60fa41a6833910c221346fa905103f200ec3dd807320a61a4c881813f1ff50fa64628bd106aa231446684ef00ce01a45768bd100722f1c00a8021027606044178be11bbe03ac09e87e900ba0df44268cab03560b1c0ee86d30d9e1a5c896874100e60fa492b4cab8632231497888cc807301a40338be1027a1fa406b80d3018a07cc1c481ef06fa0d341c68e37105e213470c8343058e03b46558d4b007201cc93f86970a7e398c23d88fa995706040e781230332057c65586b50faa4cea5e8c8c5119a2cee03484ef1c55) (q (ReplayFast.packedGroup 6 0x275c45a4c1d81a2033c014861b04ba31742cd8c1c90a70334013814517b605044294d8181a2033c8d5861a9afb10fc29c851a8f8717443e14d7b863a049c19644dd82820dac1c084dd0e490a9615286dc9af310dca0e487390e6292c2e48a4e9adb07e41284d638c6e0caa6b0c1e90abd357e0fc8d5d8576462a6adc4531975030607a80c08a8315043f94d559eaa38bc1a28fac9aa30d34a364d4f86a648926a6c42907e50ebe1d785130899352e14583649a93006c8e34d47892640126a2c0510159350624591cc9a7f0d5413a48f9838e23e269ec1af034e06cc6f04bd181da18945e84d378a9e07723eac37f057a1f52685c0310052008c00d89789a0f01248804d0580b212fa677c4a7261133762fd85e298a7122c5e14be799ba2f9c629456d8532004400486df0d3e1b6446b82290ada0ee47374ce98222045428e4ce78b864ec266ec18918a5335e7d3859d1e8d335622083b2925b167449647a188fa1e823edc0e300e518c66d7879d0bc21fcc31887da89bb1c5c3b183490c721372664d397268532e665c81870306332265cccb9031239ca663ccc7191132de65b8c7c99a7356c0c28d6a998f35b40c28d5c996f35540c28d6298a7331c0c18cb697cf061c7384bdf9aee324c0c28d6097a706240c38e78978b236c410822110890f8e020829907c6235a5e1c2df0c2d02be05784bd1777073c2b2497fa75a05740a88e2a8f4700b409d46d3879a17d2368c02b07b9127e4ad813a81cb042c0b540af839e159436980e5015e1e8c0a5897f249a210c2e280e5011e073c1be854917be2f6c791846f0da206ac0d38bd7179a0e1c044810317a62eec5ee84530f4a1a9c3ae849b093e04f431191e317cd2eee23084830a2e4db2368c03f01ca077436886bd0d3e0254227845317ba120c9b685030a2e4dac5e649d798b21414629497f82ae1b4e0e780e5015e1e8c2b284f909f61b4c4eb81cf0ac2159442185c512fd275e07280af0f46073c2b284f909f61b4c2b0884313ad1b4e0e785610aca138c292808f1faa0df42a489550da62f145dd8bb90282249a5ddc843178211bc072928d22a62eec08281a703ba1b4436b86bd0eba05ac24d8503089e114c5e18cb189064db2369c0e50a9200dc36981ab20d11b4e0ee91bb0da532ae0a98bb89937353c6e384d71b7530a6281817e979345741774b1382a2353a497c3dd005e04ea3d1c1cf0ac2159429284f909f624bc3d18bc91852270c0488af707ae2c4a614c5f116272c3c58c864d16252f262f685eb1386024457b4b13a34a2c6a3d1c0e5015e073c2b28561108612f40c281890f464a344bf89d797824f345e2497f82a24e342048d44925f073c92a47d18032352a3d1cd5d1abe10245dd45c583964452287cd3702a22eea0e8c1cf1e4502be0e7856509f2271c0e78c290aca13e407b84bd1faa158442180ff06fa1524655826904de02bc46985bf0a1e07442e287a30352387470b8e151bf61674203929e8f4701fc3d18d9b1afa36746c48d9908de07e42ce892e8f4706240a581dd1c3a38546f48dfb0da61674896937c8b8b387c0a58d9e83a307442e2806305761e8c4bf87d11b7925fe0c4814b21e237e23e8cdc31b0e11bc3e847a38576018c03f87a308fa03043e88df3029636123d1c2bb00c61e8c0c4814b21e237c23d1cd811b6a11cc3e845c58b8a1e8c6c6814b1c011e8e15f807f00ca11f43e880c11df51716705814b1b1d030615f80c083a316fc05e81a90f4617145d786230e0a25fc3ae81d10942101c704497f8b7e3514729818912fd17160d480bb1be617146a447a3835202ec6fc8d510b8b06243ea41d18b46188c0e8897e8a1f16fc28789d705761e8c2e281a9195232c46578623080e168c58949d798fa052c64d45c58b8a11bc23e8d308f4732940a58c888b8b1714649814b195d17162ce8511125a4f2c2038cde8a1f327c6818d071a16342467481a908de101c2cc82c9125902be0e78c290aca32ac137834d04d203dc25e8fd509f6138c2b0884301fe0df41da8d3d07262cdc1ad8517056a143c05792050c3a4dbc2cb85c50f46327c6818d071a0a33bc67481a908de02140fd82c10f951e8e95082f50e0244b43738bc919cd1b9e0fd82932219171664c8cdd19aa337c66b8cd3035202146a6450f8bd64812057c3690a4a073c1be92050c3a17a49b785970a1e171437387a3015e275c048814115011e8e6a38d491a8234fc69d82b925251b9e834890f124652ec4be450f83121b9c834890f124625f449b83190a1d1b9e83489828b8b01fc2e28d7b1af21b9c14b87a31b1135ee6ca84531b2517166c18d7b1b22365c14c85c49b0701fc6bc86e7052e17146ce4d799a7635e46c28d831afa06a46a6c20108da4dfa6a5c02f07b934f60e78c290aca158425e84b701962cdc29084610bc932ae61480ff21b1315604182b9052643b2614c1cf15d92f4615c82f4979307e48c54aed809e01ec215856492df1ccc353494192de076c4a0494f929e17444bf49cd81fa06f40f9454d8a9a3b3a4e5d10b037a06724e4c0fd03e5271e88a8147018e006403d49ab89020ea41fd493d8b364df437287950bad24b690c83eb001a00443e548278e22209a459c40523c117fe1d1925e895312a433c452f8bfe14bc3354605911216ec8bd838e8b8b17144c58605139e4c7430284ef139d) (ReplayFast.packedGroup 6 0x145c64881b7022e31d23b8cc8d0b2e0aec5d786a908de11cc2388c89192a32444798c7902a231d40e58770975f000c005933491e7165c0e0848700da16cc63e8c930576007c5d780df191a03f45cf841f183a322c4799086983b021423686a891e703f4243919911e610d25d7cc930b6631f415d859705b231fc0418201220e1f2c372875d175e323460cc46d181f421c6454baf8382121c1fe85450a923234312846d0946322c227942291e7210c1d181c109061dc49568b9f084e0fca3b8c14526c204642d4452d828a31d2004cc0f175e166420382bf0c4603d42378065170200241f5873b223a1e4c3b887590bae23cc2508ced0f9a1f7c3cb922f0d5a0dbc298866e8013003431182bf01ea101c2378065170200243ac86ad094214b41b7906e801300440048623057e03d460782f1052216642038697225a01cc8c58b9f18fa098c63d82930fba31fa607c4070c4603d423787010e0a44743ae92950fde12841cc839f0a56113c645925f19212fde64082bf01ea10243d08c7d17ee30261308c8297ef320464985990812188c23780f518f600ec03986990d361e4c3ae85d9245212825f8c46f19192f769468c76979b2f9c6ac4bc58c2609f25dccec717572fdc0aa8dd4974f05540ad815d1a712e865d082970526327a5d0cc99052a37a25b1d3d11869286695c8db291df23bc6df8455191923be22b84511915238e4718efd057a3c02471c2b905863c3a46fc0ef26ee2012452c39b252921662378551080a1282402c45110091b9e1b281c506bd1b0e0e9923a8d0f013c03d45df88120ffc62745438ae24c2a29fc137261d0d9e046808b01120d9c32385208a0f13e42b2430789f249ca142c4f90981081607a86e6803f08143de9051003d0816343801e8057332437c401f860e4c0c18388a5019a030c29f87f728020c1c29f87f7003e140c45288cf01a2033404492fd28620e242a18e8c803f0c1c29f88a50fee140c46780d1019a007c04680870056005c045808913ae21147419439285a4bf43278859062e0da41c583890a8614a4337881f1f123f246898f770fc24a7414a85071e0e1b0c10285df0dde0a1229fc307114a233c0ea80cd018606040f7853f13ae060401380170112211409d81291aa514fe46781d5019a030c0c081ef11be140c0688027002e14144eb8845027604a429f8d7491bf06040468087004e005c0448e771ade275c09d450988724d742844307860e034401583fb060e034401591ad07e5229618380d1005622941f9914b07f5232e32690f4914b4c0445a88a506d250c2452c9d7108a193ca0547458c9a502a183c9d7060d143e10b82b488bf024422f4307860e1d144228859063201bc0668027002e051446587f7027604a498887070e26237ca18850f071205046a1450f86d2023404380891ad2143c4098d57260a22941c38d6f035e05445b18d6691bf005c013813b019a0514061835503da3c8a465c7451195236e75e81511c41232e465943091ab05346d048cb908a216418c8369261e048c461c8bd0659143e037850f029a055c6e6450f8a1e354a45ec14125d91d163a288b18056005c50c48a9881e392a3a2c08b01121d1486e48a5868e0d242ce8ff89133075c67048538c9e41ca183c08b011250c41b4830713ae214c1b2864121ba23d442288e90c9e4b7a429c0cf019a0dea409ce75198d0c1e18380d1011602242bb83650c8217a458b452390a6148c5d382931755148e14a8297181510ee2f48616860f033c0618017005210ec29188db00f62264474825d0b860c1ca1888fd002e00a44eb88130bda091a409c9d7108a0ff4013801704ea34fc1c492fd0fee04ec0948812860f148c46d889911d2170c47e80cf00520974136830704e2275c5e28f1d0b3a3be244cc523010e022c04483651126275c134826704c60ad44108bc51dfe3c3414a8cd8912719049ee4523802e030c03d852309fa1992291c523002e030c03d84fd1b02234a447c1411a75204e04380891aae32dc663859d220e17643ca86e48ff70a4c640474798f6161c6434523811a02243fd863f0a4614845f845238ff6030c00b807b1d0a005c061807b011a18fc04485230ca24d6430887468ff7197c061801709fa01ea3a3c7470ff6223c2e188988ff702343fd88cb11de40b445847fb8b8622f446a8af511491d1e47188c311be22a457a8892887710ec3fd80cf019a204c3a3859d11d250c486e837a8e8f033c068861b019e00a412e808d183e022c3a38c230b32237a409c6411d051d1e60c85dd184510ee045808908761d1632083648877022c044843b181e16da21dc43b01a2033c30b443ba6022fc421d94310ff6033400b802921ae17b44eb93e9178a091c26b8c128877204c97585970ff602340438089179a2e845f18bdd0a0a11ec0d9839f181210ec3a28747223a44141f5936b099a10045dc8be1097a2f62604cbe3011a2f740448bcd0a0a302499888b4981319440468bdd010e2e840158017089e11545ec90db07b92ea6068904693af022c044927a90a72ea4604829918491fee42987fb13ae204e409914317e3034406685469027022c044881293af02245f8808d13ad1fee32886610ca21fec044808b0b7a303e32283648ff70334013814517b6022c613808704ca098461682b5181e0a4c0a087fa90a7307442949d78a3e)))) (q (q (ReplayFast.packedGroup 6 0x1aa60a98c8e8387365464480db010a02046458c770752070c0e38c751922133c1f98429191d0bc61788c790d52020463b81c31b011aa66468d930546363c63e81a519921aa2178cc8d1b260a8c6c78c7d034a0bc40dd81bf173e31dc6428081058e1aa26c9c0ef01e63662151c5971b2a32246468d93173e1bfc63c8da1084e10a46498c87191e15446cf8d95191226ac6468d8f18fa018c0d280d9191623bc1ce849b0eb21d5439887410fae0b0415d8c7b18fe320410482a3051d36866ca8c8901b60fe26c9c5971b2a32240d280db1b5e364c1fa92890742322c64380851b4136be6c78c7d19930b1c6648c849b27165c6c98d95191206942128c87007a1fa46cfc0851b3d368601e87e89b2b363c63e8da118ea072464282c7191a06f463c80f31b2a2e7c204846f0cea168c64a8c8d1b4231d40de8c7901e6070c63b8081034a363c63e80630392321416381cb192236545cf84091ab218748c94d959b4231d44e38c8d08de368463a81c318ee02040d28d8f18fa018c0de8c7901e6072464282c70d5a44740e58c911b66133464746158c2a365464a4da1991a11bc6c78c7d00c606942688c8f1b5e31e407984d7192207340e38c8518ee0b1c1a280810d5a44748968151173e36846d9c3fd0856324c8d98c869b43363c63e80c7258a36826d7c1c128fd36868fd8c7a989f072c0e08c4e9b3f26ac6454d8f834a363c63c86ff037607040df8b9f18ee32446428081190609941308c93190231ec07682bd007632346cbc41f1b2d363e6c781a502a231d464181c90386072c1328c8518ee32446498c810102367c646805f083e11c436d4d9f82a231d40e58c910a9e32326cdc0f101da366663c86ff173d34ee15f8d3a9b2f11c43f44615991e364c5cf81a501b6036437f8c7902a631d464181c304d209c41378c7718fa320463d808100c60b1c0fc80f11aa61f2c37e85970f62187430a4d95837a31e4641815d173e070c63b8081039632440d2847f192609a4138826f18fa320463d859b2961364e64792ad02ba06f463c4d9188e632326c7c5d7173d36360a88c789b1332046c3c265190534ee31082f4999306fc0e48c4f9b0231e25c0cc8f2426321a305c06d003e037c94d82db05a231fc63e8c810106080430580ed17024dfa298c2c908d6121c2408c91191a322c20f80ef183a14c425047fb81de1fa23a3c10123291c7e1338c9919011bfe17885d784d2320a178cc9301fa31f42eb82f1191e07d437f8c8908521c7c84892c518fe007401a8c7b0e8e08043fd46ff85e2323c69d8c9103ea321c2eb8c7d1926007c07e859d08020e6c23d83eb0e76447487b8759220e31fc16c86ff18ea46542428c8d1916332464080f5127b189440246ff85e2323c69d947e85e3323449e85d71926007c07e8067189e3224244871f18fe0bc406f9195038231d42678c9085e3175c63e8c9305a6320407a8625184608041608c8718f61d1c023829305e21bfc11447fba6e6165c88386df0db2320c11482710ff5175e2eb893d83ea323c0278c9301fa01ec2138c8d189e32222ebcc9318fa32546438d870bae323c20b8c231279175e64a8d87190e324c63e85d7127a104c64645d7992603f49628429191a175c6444d879926188466c493d98f61d1c49e4d8587fa10641fa83a1190d1c7e24480fd00ce022c16c80df232a070463a8c91099e323c2149091003a4aca305c01f0b3a166c64491b11929041e16a8c7f01060b3c64082dd192a018415b80dd01b203d423986230d661aac38f86bd0c1617743348c8b1922151c281851718ee041c0b64d838c463df26c0c15118e92cbe0a28119165d35d687c80729adf0e1c37a4d6982a214b26b3c4d70a59356623891629aaf019c07f80de9aa706ac15e874091e7020c16186ac816702cc05e846f08da11c42398c891916324464a808d135635044798c809a7f0e9494b4d3b80ce03f40fa81c10ab6321c4e48d3b191232341cd846f07fe324c00f85d70916037c15b82d905ba31fc8da8c7c9a7710a48ec93e90a0134e62038c929a270fac670c59d19252f760db81b317ba31d265bc0ef00e5175e6278c8f03ea321c1cd8c950012187c640826d0bad313e00f80fd189e019c2378065196e0034008839f191633842428d130b3a31f416e80df034a07040df8c91190a152c36d8cd89a2703f4033846f09a2133463a8c91037a4a348898d4123c631dc16e8c81190a06c463e80f526fd32de65b8ce1992a002466c4cb781fa313c2378cb707d6167426884cd18fa31d464882dd037a122c8894cb7803e03f4627806708de1cec88e90f70eb233846648c81196e331a670d11d0eb2313c237848b1922152c6638cd9990233261388c82998f03d431284a0996f152c64881c101be0adc16c82dd18fe31f41008c9f8b3a462a64cc0091925313e204840507fe2e7c64781f5190d30b616c848522fe111c01885ed051d0bc614982f08baf1664643874708024a54a3d85d6875f120c1d74c2781064f7a3d0c0f5059210243d04c1f8a2e427a5c0c59b220e1b9438f8b810bba307c6454b8186d2476c23f8b8120dd3096310859b05ae020c0408c7f06b631da16bc2bb00c61f2c87581f704020a4416b8c7e984709bc6414c1f991a0024644909f1846307c6424c23837206c4648851718ed307e0d28c1f18ee06bc88a8c74983f) (ReplayFast.packedGroup 6 0x17c04282bf08d6360c3f492b9006a0e8484642cf9b0e121c64083fb0742321c01e83a919160b3c647841d11be189464942cf9086344c64389ab007a322c6498d871902189446f413fa2061cd409f80112529094e6cd877082db070c03586990e061a4c02f801f01be45d416e82db190232546428d9b242e0dbc69d411d817e070c0a292ac817f00bc1298c8902da31dc05f846b08f611d421e8c90817f1f5c1298c890b5a31d42688c8f023a31f43058c910042009c05f81a9036a31e464286ff0ab614545cf8c95059e32343d08c8125960e2c9b842cf81ba466205fc11d18fa0b3c64282531912338408e8c7d02da31dc05f8c2706870d6c63f42cf84a632242d68c75023a31f41a282cf192a0d0c67080bf023a1f2463e42cf823a31f41298c89017e168c3e4860b192205b463b802f010a322c24182ce887b322c167c517089904763058c91023a0b5463f82dd192a020c05f82cf1902366c2d68c7500c20b6c64281b50d661d2421e80dd0386151a21ec16d18ee094c64485030a2e10f4645411d82da31dc08f811d005a16c4646867b173e094c6448d8717ed16c62d88c948cf7094c38f8c888a2b122c8cc434382da31dc0178085191612140be844c82db094c64485ad18ea51fc1298c8917e2009c28a8c81068600840e18d9b0cf6037c2d68c75035e020403080bf020a1aac35e816d0d53140c59b45158a2a32542d68c750042009c0e182d3170219ee28a8c950b5a31d41298c89091651fa305c25319120dd62d684d718e90d0e6cd8515192a0d0c63e85ad18ea06bc1298c89017e041401780dd05be0b646428c7f068a313c1ba816d08ea140c2268c8a8a2b1f5c2d68c750282094c644847d0b5a31d40d780bf01020d0c63e85a30f910d0e01683430a2a366c64085d7859e097228ac3430a2a16b463a81af0102094c64480bf0bae3254641826919262e7c2cc867a8baf0d0c01689e68a2b094c644802d08fa279c64a43438686324a1bac253191216b463a8081035e041405f84d1191e135c64880610d621c7435586bd23d246bc0c0837506fa467463c434384a632245f887d70b2e16b463a81af0102094c64480bf190609a433d8b9e85e3175c63e42538b5a31d40a085ad18ea018405f802f04a611ac2438481091232446458c8d192a06dc0428d930d661d742678c8f05e20fdc1fe8425190e324c30f880485e3094c2438c910b5a31d423581b7191a364c05f84811916021403086b30eba122464a80cb00320fbc03d8b9f1926107c30f917684a700bc12983f2849b1bfc17840078686001c126425387fa16b463a802f0386365464286a9016202f40db81a9035e324463c8c770dfe047408f8b9f0a2a31f41fd82530b524aa412ac60b1929094e12a8c81017e00bc0e183fb0b2e16a41298c950dca188c3ae84a10a92151228ac2db0a291aa66ca8c8507fa16b463a80bf005e008401386a907f62e7c2cb92ad02a2484c63c8c87191a324c400803d1b2602cc6c44d9587fa16b463a80bf005e00840da83fb0b2e1aa45cf92ad02a2484c63c8c87191a324c059803d1b2609546c4cd59190231f431285b30fd218bc42a4d59975e1f22354c6ff08521aa463c42558b5a31d403080bf005e356416782d1059a31f46428c7f036a020c12a87d70d5935662d68c750042009c0e18b809a27107c6494515804e00840e180df0b5a31d401781b7035206bc6488c7918ee145408e8d129aaf361c63e4d3981ba0972689c3eb07f5095689691bd04a9313e35f912d0402303e1a2824c8c17182c64948819916165c4d547d79b26323239bc59b192516b60e1911487d716b42da864885fb31e40a88b9e817f0bf405f8c95057e362205fc2fd056e00b412e87d7091232242428c8b073e122c6488c8d05fa02fc082802f0032008401385971926101c1f587370d7a4a2c44085ab023e31da3ebc027056e008417e802f003200b494587d70b6309742d5c5ab0b611f5e17e82b7005a070c08d84b518ea09742d98c8909ae151c64842fd856e0084013802d038631f416482bb058232546408c7f0fae0a3c17e86168faf31f41648c95090a322c2448c89073e122c6488c8d058231fc1638c85017e04141ad8c7711021afc88e8d391a2514c60d68d5883ef166c164918b0dca1d742984023805a070c29685970046096463e40238fae00a401181c303ee020c0428c7f19160b342408b819aae037c5cf87cb820236320fbc2c908e6364c0fb87ca8faf00a401181b7035206d46488c79190a121c40047a78b2e16cc3d38c888c2b134463a84cd0b8a3242151c2bb0dfe31e407884890352018c21482a30b2e0fd494491d907320e846458c91190e4b5495c872d0fb2324a151c2bb01e207e48c586df21ee1cbc1518c9108e24d9c0428c0e85471224843884307e6322c64383990fae324a0e1c615173e070c1fe8d950546322230ac1c3191a365464480db083a10545c041c3991a070c2388c910c2a313c5cf4615991a070c2368c8b1b2a322430a8c8f1b1f10a48434615991a070c2388c91039631d40e082f182a631e20e1c1c3190a07240e68c7519220bc42678c8e85e30bc45cf8d95191210a4151c0db018e363a0e1cc8d1b260a8c1788b9f1b2a322406d80c7038631d430a84291b1f0fcc664c01d00f5185630a8c8e8387363c63e8c8d1b26070c0d282c72311)) (q (ReplayFast.packedGroup 6 0x3242005c003057231fc15f8c950576416c63e400380120314001800b01664aa2005c5ad18ea02e417e4007863e0cfa001c003001216b463a80b9173e054463c8c8307122faa001c5ad18ea002405c8b9f00061f2c64040038012038405c8b9f00be16b463a8c85036a000c356912d0e821a4c065800d190e002c63e83450f92001c646859700e207dc8df8c88801716b463a8c85036a02e45cf805f0012038400187410d260034643800b006a00ec63d82070012032406280c301722e7c05f825d0b2e00cc6b983a1191632243e08c92801716b463a8c85036a02e45cf805f0012038400187410d2602fc0e18d6918f2008c9544003990a16b463a8009018a02fc0418085001631fc645800318f608244268c87001a1a4c8818c0f181231f2006c00901722e7c05f81c302da4aa409f400385c202e410b8277001200f463c92a901722e7c0418c7f001a000c17085ad18ea0384824859702aa324c312841f00e61a4c34c87350e061e4c3d382f50bb218bc9f98854807b02e45cf85ad1b01008e05c8b9f0012038468980728013033c64480090046121c5ee8c908047033c64480b9173e00242d68c75036a321405e81c3035e31dc044806d036e32448f182548013323405e80cf1912008c0048c7d057602e45cf8d9b020e321c01e84150fd22ebc0428880820f083c63f808b017a033c644806d0046002463e82bb01722e7c6cd805f03860e8408386ad010a322c24080df05b2325408e8597175e0ff4843411d801231f439b8510820f033c644811d07e6047464680bd019e3224011800918fa366c2448481192a322c311808507ee165c08382d71909083e64680bd019e3224011800918fa0aec05c8b9f1b36017c0418201184e4b6435685970dde1a5c0b68c87074204749449373191632542ee8286823b02e45cf8c8d0d2e05b464380cf1912109408e416d807a105465b4107817a008c0048c7d0576366c05f81c305461f2205ec0b9173e16b495680bd192211c464640bd819e32244218c87191a02e45cf80bd019e3224011800918fa11b420a8c8b04a626aa067cc8d0046002463e82bb01722e7c6cd840908de338433a400980460b8405c8b9f00120b7464a8c8d019e2fdc64440cf819e00240118c8d05aa31fc15b8d9b01722e7c649841f041e096c63d928902d9033e00482dd192a008c646862308e60b5463f808305b6321415b80cf00d6366c05c8b9f017e070c1fe820f18f6081c64c8c8919260a0464882cf0b2e051463a81b5020d0a0605c8b9f00be02fc0dc8d970e8200d43aa8374841f00ec14981fb00e61a4c897828082db081c01180b9173e002416a8c7f05ba325415b80dd019e01ac05f8c8b0bba05b49068c8700b600cc1d08c89081e166412d8b1080133234035802305c2070c649801f01be0bdc1078c8900120a0a17bc0b9173e324c0118d9b017e070c17b8c890b66121c2408c951922322c12c814508f610f217bc59708d602e45cf841f004618946cd81c30012325424584851922322c8b4873b223a1c0c3ac8cc70f72152463c81f306fa2f4417b8c7f05221f7223dc1b718e90d0e01e841511bd008e0118c8083ef102465b40238046324a09fcd6918f1008e6ab8023003e070c2cd859d192a3224169912a804702e45cf802300d201ac0368c750fae31f4644840f03ee213c1a28c85190609ac63d803b00e61a4c09f834319290fd66b6803b1ae907de641802303ee01b403585bf191201a463a83439ade51fa0fbc0b9173e01ac63e806d19121f5c64282c717e214b2011c47b192a007c05c8b9f03860d0c0118c7d0b7e0b240fb917b01be31fc3eb82d10106441c642912d07ea16b463a81b5068a36446ac43f581722e7c20c8421190e323c4218d9111f63242011c34308f6325400f81c322ea008c644825f18f61f5c1fa402388d602fc24383f107de323464885b1006a008c84645b181722e7c646841f0c3e364c65b86990d361e4c3ae85d9094219542a4854b0a02323a1a1c3431aad0fd605c8b9f007602fc0e1920f1916120c6b38c90868711ec64a80b9173e070c16481f722f631fc3eb910722061a4c1a18c8908fa14b21a1c0b9173e361405c8b9f00e600f42d68c87255a0e8421283f483ef0b2405c8b9f08d61f5c2968c89090e12046468c911916187c20f8c1d03ee06cc0dc820118ee0d0c642452d881e19d223dc01f01722e7c0e182d3191a037c6c9846b091212142458c89191632448b480850e76447487b920f007631ec12f8c7d11f6441c6428c7f06b60d5c9ad437580660e841d48c871916104c40242f1857e1ab205cccd901723232151c3450a5902e617880bf038602e4296424d857611bc203859d198e1d6488e912d23bd02e615d8d9b19261bfc63c81a9017232242378407125902e61ba86ff18f206a415d8063192618946cd80b9049a323c2148c190d621c0c3d88c85190630941378c95054631ea05cc2bb1926021405c800b19160ea4240847b191e106c6638759225a46f48c5447b810a363c64543758dfe31e40e185490a9e32441ba80850102322c3748c7686eb1bfc63c81a918461bfc63c8551191e153c6488d9b192631ec0fc83751912210c243842907e60eae1d584c486eb11bc2ce937e8507325424583751921083e64086251b3612242408c9519160974103820f18f60a0c63f443d883e) (q (ReplayFast.packedGroup 6 0x1840318e0897ef40cc3108f9497e313447a54bdd93d627bc2e189e897a713bc2748b0897a30d348544bc58c8e12bc258913124950e9e1d38d2a899b13342678e34977f190432285b897730b3c2f24baf8ac22e8606580db03d92e7e30585c0973313e498d84c7096204ea5c0c7991af1296e52d89468a1f023c2874b7191ae443c39c4b2197a633440c18cbe8da3005c3684b11804e04ea57cc06d08662172569c97d0ba22612547c1cf1f71296e0ed897494b35034a0f4a539aee01746f14a4d949a3adc3108eee949b189430f8eba92e30b1c1618f408caf195c56981d312e129165b78cf7130928ee08c913289b3129c29984d8945f2d041dd8b1c944350c485c478f8b861e3a508c2c7181d216607988588bbf101c2ef47ef88e61fba275c58309d502862c180a08cb713e432d400f8362003a4ffc47527891f6e01b87da93cf121466045118332144228ac1930a29228e19288a2932711cc547496f81ce4a4a4a1c64f1e0d24b6076920e923f053c60043ab87420eaa47dc52b15f1237e5e2827a91b7192c3278a3e911704ec02c921c90ab039c76b484f81ce4a440494777826a04bc610465783aa076c4a144db89b6236c508450ba6b218fc86d44f18a56174a26dc4db148a13a426d8a450a5613c452d850b1116195c51744f18a16296426d8a450a5613c451784950aa61dcc8298cf3240513c62788a3b094e1ddc4ff44f193fe136c522852b09e2142c52c81410eee129428e928d109e288442a8e668eef136c522852b21621d8c3bb90d5017a247a46ec1411cb5195e3258a590f9e195a285c50b0bd22932285c50b11ba247c26d8a4503aa193426d9425148923762f684db0089236e26d8a450a564b3c4ff86f90fce1ca426d90cf1489230e37b82a0914b10d48df8432909f13f441b4657909e195a445c64b14b2136c9948a448a17136c2748a4489e3142c51084f114b217ac26d8a4509d228bc9e387750eee1d8c4ff90b10c664302278c50b1442136c522888b09e2296a445ca2109b6291424c853d095a222c2a2848b090e42fc5299267149a17449f48a1126e2076c776488b9442136c52284990c3a14f40e581c7230e148484390bf14a6499c52685d1118627fa285c4db0a7a142c52284e91116296c32f863f0c8227fc2e28141019e247c0ea8ddf0ddb0704376450b89b6291427484fd0a15222e26d92291489174e0eb802a89b752f452d90ab09b62964a5e8a5b0ca2294c2fe8611111627fc2e981411cd5174ea5e8a5b0ba6149426d8a59114a19444ff8a530b96170c5108a4d09fe17c4448899329aa2842461c1411cbd2296a5e90ab14b5225627d84c0911717142e9411b821e046c26048818916185a42ac5cb2405213e2e785ef1499213627d88909077193416a481989ee489a400c6512155136e26d85d38aba138c27d850a87b308bc1ec450ba44e296a26dc5250a16136c52d84fb0ac9136e2f58a2f0bd229342b284db09f2288226dc4e30776174c32b90630f7618d43af84db028227fa285c55b0bd2293432685250a1614e440c8801142120660f4921d24fe206408894be903312b493f8521059e4e82400d2cf20dd142e0e085e9149a19342f68525107628ec2a384a701ba502c3d983690ede51dc28547d78c9a43123e5c73720920d7a33bc67716f618045be46778bf617f45bc456d91b630ca113cecb1c620544621412783f2018c14c804100fe1b7c2b6869f0db219dc8a28227063a049c86445a78ae218042d347c98122417c150478f8ad2481c3c7938e8f8317ec90593548f4f225431341c38bfa070a30ac615174232723d0c31911851dc60a0815e8e9314ac45d473b9d4237f40a88c1a8e6f0b6c12e4735838a0dea38fc44106151c7627d86648dff04a49f746f3960a269a377c46f09391ba602183bf12de0252372c64f0d06199c3c187111ac6162a21ec06508791ace18683968d63067c0e6848b0d2705e42a34685891635fa2c0c2cf0b0242d400d813a8cf731242298c468ceb4cbc71f4615811e2e846f382991c19182e8fb83f28bcf03248f6412d826604b461045cd81f202aa2d8c477254916b60cf80510339014e02b8053034115668c88d7f06bd14b6088817e8a2b04440dd817e8a2303e4286c051014d057e094815f29924c42240d1f707ed11ee46e888b1641002600493bb08f6174c2e68b7088f74eec23d8b7682e714ec0b9447b8b064eec8a7443d914a11f434243d9a4a616521eac4950c4d0dd6099800685fb510c8658ffa85ef1654322833e85eb0f6426242f18aee0f5216bc133067d0b560e990c4859f00bc00e813a856f27bc4f28495139d0a8e04684832591008e0118d0919c60a4c67e4287930a04a452e42839c52369c0a68c3a85030a0481a86211f2d0a0630f86231f3d09560dd886084a715641298d4302b62f52129c155029e2efa107ce6918e205346e44207887249ac28641c38b8615a4379418f8872063c67741b592fe2ee209fc31923c904761e784c6820f0d941af81670bcd033e92e883311f22e6205fc1cd0a8902f62f98044817311c40dc874081670b7c966407181e20bc201ec04b23e1008e0118f71052e3c5a011c299052a3c2a006c1c51ee9002e07991ee8013482440c92c11635000e2d68c7501722e7c6c680030012040464082bf192a16b463a800b1912185426b8c8f0a2a) (ReplayFast.packedGroup 6 0x49fa08ac8c9026e074206bc327063e04ea06ac015277d034e7b1872726c903162e2928d20ed01b600a83d880d7005440b925d051630ca034c1bb032607b2033c3cb097d00e628881990276045438d4025802a04cc59440218cf62eb200ac0d5002a0d4c00a8665002a13ec1f34015802a035401080d701a600e40338cbf0fd6009490e85471ac1019e01c801501aa01b4033834d0fd610c201cc01501aa09cc182830f07a20f3c2fa401581aa0084062803903d201a400a806b026e32fc612834080d72bf4034c4ef27e9005606a834d1a3e04f4425831927ea09cc18282cb004200e40f4801500d500e601093f501aa09cc1828015007201a41a6838d027a0b2c68f884b09ea0c64035d4590f8e21dc09185ef24c2068a034c13d04e603541878039004201ac033888300d20e2c9c393a9092a04dc437939504f101a601c93f509ea212c280806b00d20f02010c7f504e60054010872f0276009409f882309de4c7209fc13d09de172409f84f90fd904fe277813f0fd6347a3fac01500421cbc09d80c504e6035418280a500d220743fa88410252000c048889b272a17bc42b93c3111d1cbe00a80d5069a03141398305014a01b40348067027a52f440e87f510ae4fd40a08e2517aa328401b87db01221a5444d872f079e388c412c39b077d172606a806900ce094c1c68bc684e709cc2e4806d00ce1fac219427384e64fd42e484ef027a347c425904b0f761c4c09e80d5063205043db887b06d20e4a2e4c0d500d6019c1a6827a84e70354139834d004909ce1398501004a139e2e4833c84e74fd401c806b00ce04f413984e7042e24a44128be9109524a606980c500d2019c09b81ef12512a4e627833e91cb04dc6494497892e43f2443c5c9067d21ee06a81cf03d2057c3f645c98c8e130221dc1370989100e30a81510a450c2685584fb2025058e085816283e7140c22241638a0605aa06aca93284e100c06a8a9302c60c2406980c500da01ac03485c9087613e401c81f303b6376c42b443b88062a4c21d81628b9310ec47244039526138c0b1813d06122be41a8884b110e100ca018cfe8807058c09e8af906a2221c06a887b1526303c2018bab0c86191c2f48b3b1071100e549813d01aa21ec57c8163027a0d4444384e32096220c3de877f080621dc11e85c8880704dc3a58403042e0ed4649d24b189f191c2624c0f82c604f41a8888709c6412c3de877f0c82303c441924b042e08f43a58876981f18fc5d5c1372792131257cca931a3e324c09e9497110d2a6632787d281ab2a4c0b18af901aa4fd41a88c9291b30c641b58ffb0fbe1f8491d87090e2e2a6206aca9302c6035421dc3511929035657c8bab00d601b42df80d701aa10ec46c4bab99da1f7c5d5803900d601b42df85f728e52eae6768af9152613fc035806d0b7e17dc3ef83091ff6215a57cca9309c62eac035806d0b7e17dc54984e320961eec829947309f200e2549ca9315f22a4c09e93b727ea21ec2778bab80d601b42df85f7027a0c24607884a95f304f48d593b710f52a4e06a80d306f604f4184806d00d601a49db884b06d605046ff8e350b3a38ea2e4c5c900d6019c13b93f105c217e454947c5989e38e20e8c55b2725058e0b181d10f8a1fae27c80248f8b019c0e8806d08650f061e08e2a89570c7c89f416383a2034c062806900ce058c0f981ed09f204dc129416383a22be4184806900ce06d49d484f9026e00e40ed8dd502c601a401c81db1baa019c0da84e3271201ac39d8cd720961f143bc87eb09ae43520e8caf9061201ac0348067027a4fd40e883b50956330465f8cff03a61cec6ea8bab1096335e1a291469983347c2558af927ea4ea4091813d00d2019c0da84e30f8e0c6442544ab83a20ed457c93f5027a0c2406980c5039e07b44258cbf1a3e13bc2554cbf826e32de2628c998c8e0cf259dc217226e21da0e8c13d10962be49fa830900d2019c64c8b3b09c612f40e884ab1c22347a255d04b0f7a1c24035806706320cac255914c993b0c643db4b3b827a212c0a08af916764fd264cc13d10960354069806b1e9201a4711834506f63e9264ac4ff0049324e27d802495f32be483d83e695f30354069837b061201b4035813d10960dac57c86610ca2335c43d4af980d601a46aa49298a0206d242ec5f90c4d211e6278e368b1315a42e1858886130c2449484f910b90c2601c852b108e0c22494c06715f107960f2892899230164a244c8f895a413a646c35d0c91319e58485d116dd177e2ef8c6727ca405a645c6771fe9177e9da85df18b5322631f84fd2485321e63781511ccd321630f86251f39320e2f986dc990302246944c7f8a5614cc51a40c188e60302073c0e71a2203d468040e781ce03a47c24c7d884e3c6a63dc3a1084e032c1f94c7981ea03cc75a46318bf618c263bc46d08a6126c8a4809698eb13e42634c71a09a1312627cc4f09ae133c7f04c4f9fc613447f84c33896a12cc0194675a65e19d465384571ca912862398623094130c6080838b062930be2b281c10ab9309e6138c310c46319a613c61f0c4230ba575caeb18dd06be61381a7035e374a613ce6d1b9d235646a8c32984b446c0d14c23890a111a49ec17d096a0482431c0f5082624f2045c08b10c53076040911898333c2466f82951e25303e82590551ff53026162830a9803)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x371463681571de510ee68f843a9233074c48c496d86d61eda122c23d048905be0a39115023205ba4a2c94503b625ca49fc93f03a6501c56743218c8e0c8229fc53f197d0d9e1b38d9880d74cc403544a181ea1282459c0f3116521e6079896c848b21e429f824498630b4461844a9895e47d2086c10d09512e963278ba48dc7018c371460593ae1812451c0291145093e0fc824e97a303c46a9400b835a002a459c46f116525b60d68d36913750c444d493f927e076c4b6491983b6246257ecfb71f820ffc7e746f1826e1bc429f834d15fa2f446d74323a34e051c191833c87830c7c87183c090f314fc43c4db584b208526cac6e7293d2bf657e91f51b2936ce622931a9afb07bc07e85ab04f5215603f885487830f046be85f499af08b411d833919ad335632c887706810c86190865905ea21ea3f8c5fb0f561f7c3f886288b17159c32291210b1532161a68647096212bc06a4c4587a60f2432c87c705092fde17f8387291123966428bf6878709641e143c78afa0fb41e384b319a9091609b88e5098a09146224daf869a447c18285f49b430f442bc411b8236051a1c8d115222e06f41c842f1848a0bc21e1c28b0429004e00987330785222e088888a9b3f05ec6cf851f0c8e23e26cfc17b0a410b16162851e997f0d3465f490182fa240249ec3271279366e187861384fa09ec30982db071d32fe09b8cbf067a365e1e983c910f536566cb823b045a36526ccc86f227d365e19d8341026621ea6cac02510f60cf26c9c9b90b7936460e993428e6b0c7c8478d910e6a42826c8c31f211e48d41af4d8f80ae00ca6c6c0d9051e36261bc85ba9b0f191c28d4c45846a1f1a457cb370ac122a645488af27c23112595cb2b1876103c7de41c58b7642840e290d6862703641bc83129b0b0dac73f4d8390ee001a6c0c0c904b650626bcc1e9008935de4dc85b89aeb2e842b14d7381960c526b7c57727060e849834d6987a213e46b44579847a15e26b4c01f0af635a425f4d6d89f24c6c2bd8d69895e12c46ac4d67860a447a6acc23f045e00ca2bdc5950c8612fa2bcc01f05ef165417b85790af619626abc0db09164fe26aac1d3128134a692f82c49a2b0f6c4944435a682341c21a4d0d95f209da441c3c911053416768866c8b03160424f4ce3818e4a3a638c05503452eae25686488b5716ac31746598272196257fc545038e148252cce2902a230ea513cd050981270602d90248fff10dc18547bd9756037a3ddd40b15fd1ace21c943e8cb304c401945cf8a7220d205cc2bd01710f66a5789c08783275c18f909d069a42840bd8605027b07ac35940cf819e2ac41e08a26819f033c1ec864b027a173c68a81d32869173e1ec80cf0ffe04f66388d28819f0f6409e80cf144e173c52c83c106320dac32c8aff10561eec2928d5520951eee3dd90530f7a1e6438481790df2149492e8817118e191c13f8437227e205490d8bc502464c4426d465986320dac68640cf819e04f445883d9026e19642e783c115fa2bfc1b584c109c614cc8344659863e492c10b8137027a22c432c8ce3156d196618f924b042e04dc09e88b107b2196457f8ce3a57e0ed457e84c48cb319643dd9053218504f61ec8ab106d604f450e831919c62bec415852520d2355640f81530055338e1ec8ab106d6449a09ec3d915620dac4588137019e2bec2998ce320d1045609e882a819f12b4415831f022a033a6a0c4e30ac9202e83781cf101534fe86281cf1a2534a64a69403156123ee29988fa9a3f14fc57e4d09826e14fc6844d13972e157a051c0a3033d34363268533094e3432346c1410d19343e0a08533103d343685985851f410f661ec8a709a132bf42604d01860a44f21ecc3d9144d2ee65dc925e99ff4a349e04cfd8fa2005267bc5ed0089338e57e913899c329e4277922714f11dc60ea84e90ee1337e98a8a7899b31df43cb94d699af1f1c2604ccd83a6468a090c12105ea00ca660c0c905ba5042650cca11bd60a5c7074bb39cb6390c2288e56976333045d8845308a234325d8cfb108ae343a010c0211766114422b8bb0998334447e284551f65325615c8f4099272c3c63892269903256497d45278a4e4332638c4ef161d313e09b8e10986752f458d4c2592b20c2a610c27904ea303e07f807a93974a344e54b9f8c86191c5cf4be99d9231040a88e2e978b0714a384bad83aa22ea466c30d11992eae0f58564967703ec0554015802a31c2045c01501152ca600a8c80964f00546194afd802a2f123bbc0150eed2be600a91828547005415149d5802a4d7a4dcc015184104b600a812c92f3005469f40b3802a02ca494c01524a5233600a918491930054466489b802a25e2302c0150c09226600a8d40911f00547b54889802a2222441c015137121ee00a8b2690f300544ea4877802a44c2437c0152515215e00a9438909700546664841802a21e2411c0151fed207600a92ca8feb005494d47ed802a48523f5c015249d0c0e00a830281bf005406f4033802a00ca3e3c01520991e2e0e981908e5f1e643c547278bda028233dc1d30709172621c88ca8b4317cc27544f585d222621f3c2210dc90b2e1a68305046e0b2a1ecca770b9e29e21e0cab70b9e2ae2165d33704fa44a41cb4273a0123ffc2828e90815b02b49a08051098907462d08832827f191c419413d83a2) (ReplayFast.packedGroup 6 0x1f1c1e483ac85bf16d48478237045a097c18f86f104da18bc39a80b505be0d7a378ce11097a423c11d822d13ae1f1c32c831f019e13f437845bb8cb20f2425f45b5863e0cf4098825f211e08f411b822d13ae19642fa873501b203742a2871f078d15b60f8893f16ca2e2ca1244dd87fe3f721a0c40708023f6a067c0cf0682097c5f580c9063e423c1af8851045a0a3a168c141155106d659f8a81139e2b0417484dc819f033c33281b509f6033e847822d063e214412f856d211e08ec4eb822d0f8e0b447088659047a097c25f83a10f22033c4aa8737157220ec58742d1863e423c116885104be0b442b6c735060209ec6c087ca85a3097c2b68beb23ce0c7c70883b1211e08f412f82d1019e2ae44aa8ccd14f10b462b68e11097a0c7c12f85b511f22bf41bd91d905a236022b6c31f1c220ec4847823d10a2097c3f8856d0b761cda3f8c5e70e691cde0678ab906d629e22ddce11097a30d22dace11097a2bf4708813113ae423c1168659063e214412f83a923ee0c2c32985b5078e10c413d41b593ae06d418f8850836b097c0f88737063e384439a83b101920d040da825f063e1cd484780c906820c0411685bb0f9609ea39bc25f063e423c7088735045a08f4098865901b203741e38737088217d239bc545061516ee6de86510a0116ae06e8d728b171934891453f9da219aa218c0d9018e0c521e3c17f10290ec6946915106c10d3e7588ed30c463b321a6c5fb16e9097e12f8a31045a275c06a8c45190a4c6a12fc34d04be035419e89d70c8e365c262425f946208dc022825e864752f46d4425f869a097ca369259037e0c3c51889d7066e08ec11680d50f8e07bc2be8d7d00f2237a157d4a50a39097e06a853f13ae28c4116834d01aa32140988cd5079212fc12f813113ae28c4116834d19aa03541e48c85064610c419b823d046e08ec27184fd0ca652f41578bab0762146c2dd852519c60da405285ab0cde1f7c3f2877f0ef20f1c2c58b310cea225c1a7458b946208f42c58b6521aa25f21e3cced16ed0abe3298337055d097e09889d7146208b41a68cd501aa08f411b825f078e17d212fca31045a08dc12f45bb872a16ec2be828e886328c44eb8431045a0d3411d8b2a886328c413689d7066e035464283c90e6e22441d6c3ad08611cde51880d509fa275c64283c9066e09b4378c42f075b0fb41d686530c911b4e308903f25ca19da331c08d010e2ec4438460591aa38822d5c4690be6373c89a44218a0a318220bceed08123b9a1d9ca5302ae2c4a189cb810626108420b841b189108d611a8be4859323bc50c8db081ab035456c82c907650f0672d92a317c10ece68480d48643489c53c82cb11b90c4e625831308261054636431398c6106481842cb96362bdc24a8b0885930354378850081ab0d3406a405d80ba2f92157c25f04224b746c4852c84bf0c7ca338d8d0a5908d672f84151c8d035606a8341061a03f41cb40d5a11e03544eb830f190a09ec1878d51045a0c7c2d5873681ab097c02d89d7046a0b2c4eb825f00b60abc06a85f4855f12f419e89d710f60c84369425f9bd20b2c1648cb7055e04e427d823d045a097c00488a90626373a12fc22d059232dc09c89d7165608f425c82cb04be09ec17f83b3210e373a12fc22d0c0a0cdc12f839706ca0f0428a4605851e032406c80dd0c090c4e84385df297a1fc458c42af855e44d2164d08f06260b2428093ff1aa20c3c2be9095037e07bc0618c850c5e130430d83371af90b2616483138cc6379c1898bd3047a002447d8c6d1bbe3c6c6dc497f9bc6373a331cde70cc62f4c11e823b045a52f46f589d706462cac1d08791161e2c244bf87489bd7379c6f4c9d7190a12fa5e9c4ed17a508d611a83cd1655379e18985009bc7421c2ef4ddf97a6184481f8ddba3963aba47dd21d11f62e062768b8091f72f4c47d853d20752cae43d8b2a8fd33d440aa8dfc81c71fec3f480e31a2137566ea859b0b3a3f0a6eacf4b0b323d5a6e9ce5f1c8e115c6574cffa22e33fa625d0072002107c62542c9a65a366a163c03107e50b0616082c9058e3de25c0d00718da1054818457d819203640f743b38afa16fc96183b2915309ec39b838e8bbf22a42ef47f196362c3c2fa84690bf62e043f84dcf8bea52042344dcd867213141d5863f0c860fdc1309306984f309c6394dc9a0823e0c2ee902a986b37246e6841f082630d26e6cc41082a3eda6e3c53316a10d06962807b02720d026ccc5fb0f4d32860a08ca0864312f41e58d9881ab321425f84c1079604c419080d49abb07e40938d5c91cb239481f8f9b0c4640c26dec9d7063e38446e386450afa15fc595c65906791efe53985c314e10d3e0a08a968677124459f42f187a20bc472e83391b790c4e1a7866505960d3c330864106760cf425e87bf026218f431f932d0bea275c850831302fe0354220830b23b20eca57ecb2b15f937267e78c3b08323eca6e3c4b90c9135b61e88d6c9b8b3a8c75384d71ba5370e1ed813524f136fe41f842d185e43824ecd2e90a8e18344ec4c3d895a30f41d185209b7b08d400a44978772125a6d7c0cb114908c663a8c450462221a6ccc321067930f62568c3d20ed26be0ea89ae9aa7074c4a24d37828e3c8a494c135025e24a268fcc2f03d92c9624c8b24997f179c3f64acf9cca44548d389c7037a)) (q (ReplayFast.packedGroup 6 0x97c09393470cb205fc1e583ed0b7e09a421740258afe0f0a010c0cd004a0ccc130826b04de08ec1168339042e049c1a8825f13ae428446e8167251a04c406c87350b7e0fb443b893d023e151c0ba85bf213e0f7c06494bd014a033c271842508d200840da40cf825a1934a5e811d09860cf41da8da9019e52d4378918f11a9033ea5e8da9038a083c14080ce826348d46ca40cf948a4312012c25f019a0d440968127019e009427180a0825b52f41a6873716ee27a454f8adf14c63fea012c25f063e001c0228681059204c403c80250b7e1cd44408562804b275c003812d063e0fb41f780250ac623e4451413184be0c7c003868104ee04cc21884330ac612ac1f78546819f097c18f82c9019a001c1d889d7297a0d44093859707fa04c409c834f019e18fc1b4873706be09fc1e585bf07da196414683a50852109427184f904ee0c540708dcf086e23542b5921b0f3e1de41d99353049a17ec86a8b6e876707c433483b305be14ac4ba43b39d563a7c6038de5068a0fd21d2c36906be09fca5e871b0de20e9432694bd04ee0b842188433078e508c18585250766093414ec091053909364c189850ad63faa067c25f024e0c7c16480cd000e04e41d88351049a13e425e85f5019e09dc36e842908d216fc39a92c2819f07c4a5e81331b9e0d7c21b827f10e2375c71d8e33019e37b2126c25f063e0b240038131049a16fc1e5c735230e4b0c44082d186160f1a126c127049a097c18f82c913ae001c0988139069e18fc4dc83b107da196410a828d05a20e9621384be85a309dc099907905a205740a98bd685a32fe40aa8dd6849b033412f831f0592275c003813102720d3c31f871b06a20b4439a9187240a16a444090d70b7607b42a6824c85a310d41d882c9297a16fc1ef9423036a0e9413b842711ca0b445d943a582663fa468b84531fcd0d3e4dc8bab079635da164c25b0fba36520b9c17301bd00861648021029a19d20e2ca7d159905fe1e4865882672fac8fc4127819a0d440e28009297a184433b831f024e001c6e5826f046e42841ee8c72824f097c0e280cd06a20c7c09394bd0cee18440c0800902fe0ce4099868107623cfc77b8e6b02a231cc9ba827100f634d47d18beb0faa139a19fc6530749049e0668351038a002412f94bd0c2219dc18f8b9d067e31cc9ba827104de09a469a8fa3000e3cfc7b683b1009607e40938e6b00f628445f584e6867f097c0e280cd06a20c7ca5e86c30cee1844004833f20160d3c36984bd000e372c11b90a107bb4a340a68e6a869f107481c433fa97a19dc308841520710cd60e983a6838b05fc06681c526ea09bc1348335026e068c19f81e70c82191403d801d260d0cd606681c504de001c12f80cd06a205fc0e2827104d252f43619375009644a419a807b0192031c0658beb240a43ec2df887b0be6508c2b284bd069e1cdc378867507ba174416846f195020dac56043dd87760f721a7c6f115a621445bb8adf03a60d3a428c64d0ba22142378c6f11fda3e3c7fa8623167d21ee2df835f058e0a3a1eecdd31a8e0b420e2c1c5046e221c00341c587ba52f406683511a12138c443887b02fe02840e28b0e910f04dc1ee487b88760f7239bd42915bd0f7612f80cd06a252f4361817f0e6e08dc47783dd110e0cfc320864510f6520c58b92051aad0f7609c84bd0f220e842f983dc91df177c39b823715260c4c25c80cd066a097c1f5827705f20a9c6ca48d5a5a62b9a39bc17f297a03341a8825f0d861cdc46a81c490f7210c5d79212838b033412f831f000e21ec116826111ba484c0e248dd81ba1c7ca4448d5819a0ce419a8139026212f425d879111530e8412f89d7112e0fac4dc83f3042a0a346b982768e6f033412f8351297a1b0c2ef8dcd0e6e001a361cb1b12aa2ae453c8b190bf61b0a39bc737097204e40668339063e177c1f5897f04ed071667c81c490f713043c8863f0c8e429c305434d869a2dda438c2d11d02517a1e5d187078d0ece48789a7136a0c860e9802a82ff03341a8817f0a0200245e986d282ff097c0668351064209bc18f8007009601ec0638815026e0444063817f0a02338c90e8c2508c20c2a02ec3b300ba2f2a190c0cd06a221c406683510a0203341a8825f079621ec6a487d1112e0e8467f87910641225e4eb86591b050c865e9832090f70c4ca5e8b0f0c9a225a1e5c31f13ae033412f8cd70be6001c9a3813913721cdc25d83cb08c2196412c8215051a09dc2188315078e338c28d4737819a275c66b8007063e4d1c12f873704b221ea44bd4bd12aa2ae453c82df286921ee25f921d0c7e0f1c06d9187173d21c62808d0890a30b5457447f180f210ac19b473782722322066cc4f01991cd606e8bc328a51c7e06e940489bb4dc48cc434189ba0d047ec84131fbd13767f284dd1fd91bc668c8fed08ae3f722ebc0c9019618622ddc2d3062916d647c854481171bd4045835e89cf0024645427984fa175c13c43ada97a19dc5718ffb15450b2e82182ca866f347c2b2424d9fe63e347ac8fe9049a3f8216fc1d503a62b5a067c587127d0336067908f045a08ec16f833d2602034406684f909ce097c19b807903da40ba19ec7c71b650cde83d833709f20eb406180cd003e4bac0f68be885bf423c11d822d019e0b7c2da833d13ae1f1c2dd45b58c8e0cdc26043ad8cb2) (q (ReplayFast.packedGroup 6 0x12fa014c01b0051019e25780668683322486d41218952048219fc48317710436030810c85a70b4c660420b800e082a19ec40108790ce6079853080db0df46aa403980a200e2014c02900d90cd60dd9076866707ac8cf4315894e14220b9d30d0b9e05ca180d3410b9a35140559279115d0be698b93ae85ef48746df42f1860622241c742df95fa198a168c0e918ed0b260f48506858f190c49484c4851b07a49a7428191861c3212fc3d109f215ea12bc4e9176d09365a88b7519de2cca122c4ef1e4908f666c8d648477519c08f904e80a7014c81342379d3a37dc0a88c14845b1d344524213818601ea107c49316490816326916c83ef12642498956838b32e46698002836b4e349d3403b807607da0b0c48b0ac104e63c487cc819b076c06641338bfa4d92093c1d3031503360e98904814b076c0e98974804b076c3eb4021957a2b0a006c2df14b5001e00385ed0041001e0128007063e008406683510bd604dc21d833f0019022e245855c804b001c12f8025063e156406d88dd090a122c01682d0804b00842f48021004a229c003831f019a0d4412f817f297a022c32686670d064304394879d0fbe02940b08b53154e195c9a140a595ce2d4c571408ba97a2dd449f8b73153e2b7c300923a804b00842f480cd0042234c0128139004217ac003831f13ae03341a8825f024e029413b83010ca6022c6ca8213107100960668021027203341a8825f0042234c003831f13ae049c052827706023654109802d003600943298baa804b52f401240a5a0920292093c7cb11ba047c686408b8aca30bc2f38815191e365425f8d49051d0166a33811f0a59001e01085ed000e008412f831f13ae0b2402280590c1e18346ca89d5246a0a3c37a837500620d9c4ec40598042001c0668139063e492a003c0210bda016401085e9063e03341a8825f0592001c307860d1b2a48d413f828f006217ac223808b0a0e20fc27c862d233648743f88276811752f409381330616367c671808a826752f4099400784be016401085e9114e001c0bfc4f9066d001e01080cd000e04e6135862e800f097c0668351297a0164010831f059216fc09383ef07da229c4eb8007268e196409c89b91b6a228c13f88f90bd6111c18581339b5252f4326868320de1e7446a86f114fe52d2093c93f16ca2a7c56f80cf8a5600aa02cc0210bda097c18f802100b2183c6ca85f7297a03341a882c9246a0a3c00385e9003600c495980cf0bd635243168277225201ec2b08beb0a4a14fc58787370681033e12f831f0592008402c860f1b2a0a3c0669235003617a413f85f706a218b413b807b17d62f4c067864d297a20bc46a90e4819f52f439b856c80b300842f68021063e275c12f82c90b7e330c06785eb0bd2049c40a8059078e14b4016801919f90166185853900b1049e06d82c7023f036414786e6819f097c18f82c913ae03341a8850119ae03341a88cc3004216fc12f94bd063e275c00393470272009418588f9090e016657c862e804b14045e981f1004a0f1c29e8da9018e3bc4731807b02a231aa010c021023e0162010c021047a001c18f80cd06a2097ca5e80cf15d22aa45be86110cee2dec7fd85710fbe1e64093923f0265049e7fd87e70e521f7c3cc836b16fa27bc2f1923b04fe0e040e9836505260a544c2819719c901660938058825b4e6469540cf804209140674127848a0082067c9d7004208f406783d105ed047e01089d705e20332067c0cf004208f412f94bd019a0d4402c8677023e0f341eb9347112e06d40e2812d06d629e449b85cb024d04b6336812d0fce172c394817e838b52f41d6939702c106d6145813282ff29e46c8895482c32a8c6c88980823f52f4066835100b219dc06780210be215e42f7811f025a0dac0938936825b34ac3d387e30d164d944e18493139d047e4f5811f13010166010823d000e0c7c12f8e5d0be2016416483cd268e0f2c25d887f0b7e032c03d88a8819f0084122825f297a03341a88ae7025a18442fd8021047a001c4a380cf157217bc56085f1136a35140488da11a69033e12f94bd019a0d44573812d15c615c453485fb004208f40038123063e172c067836906be09fc66e879b0f321adc3c687ab271e169c42e8409080a0d140b0412d8042091412f94bd019a0d4401085f1136a08f472e85ef000e35141e894bd1582251c04883b515ce17ec18f8ab909264d1c1e58b892695033e3d384930bde2b02010c02104be52f406683510cee033c099827f025a2df45bb8ae91b0a2aa2096c25f019a0d4401080cf026609fc148831f297a19dc096817f036a52f40e2882f154d07163268b04836b2a8c6c28b7882ff2dd45b98a9f0ae24ff48798cdc826708dc003831f04be36541b280c905f217cc15a81970a1904b6a5e8ae715c62b7c534886710d6170c09687df0fc61dfc3cc868b0e9641c442e8131840a18a2096cb531a56481c3cc837306e21eac42e88690c51033ea5e8677025a19340678ae9116e2aa2067c12d297a19dc0674127824e047c4d3412786d60cd208fc1d301a5033e32694bd019e170c08f87af0de5047e573829b1369033e5718b7b154627844f5400d800e08ec116831f13ae097c43b888f02ea2fac40a80a90019029612b8d94804b4a3440a81c906c100860108237063e492c0108237063e0094066800713ae) (ReplayFast.packedGroup 6 0x306c1b3c73b068f055c166d0fb1b1504b61b5812c855f18447eb41d185d24af20e5c7c516f207442f68b7b0f9a414c0e58ae327fa2a8a0e8c1cb15c627ac15782e916f617ac4f5800714ae072c57182cd03a2260459c809112621e2a166c1d10f5d0abe0038a570c9e072c57181d113024304391867a83bf09fca4741d183a2072c57181df16f627ac17482af16e619340038a5723a60d9c429866704fe0da4388923c83a317cc0ef8b7b055e2dcc32681cb03a22da457190ef16710abe0e886dc83bf33dc0e8c7a703be072c0e88ae283bf072c571864f03be2d5c0bc82af16f64adc4f590c5039e16b4035864f172d0abe0ef8b5703962b8c2f685e913d62dcc110864f218a199c0e78711111a4e4a0efc1cb15c6193c19481df16720abc5b990c50cce1f4c0e787110f020b345bd85ed23a60cac31b858f0776141c58a42cd83be2ce41578b7303962b8c32786830e9e199c347885316f210e446586230c42116c3728aa31aba0c641a342af8bd22dec5bc8281887218c20efc64f03962b8c2f58b7b256e17cc4f541d186d62a8a0e5c1cb0bda0a020e5c00714ae072c4c086ff1545072e2a08b7b050218440e8817103be0b345b480a3167212542a0817106c641241668b6906c2191c55186771ece3fbc1a28e610396497481b852916ad07465bc81d10f2a15045bd8b69110a2d5c89f81790c8e0aba3cac5411a020a020e8c541050210dc0e88b7916ae10e42f98b388a830da40038a570c9e1e52098c7f30fc61a2c73f8541026236623e2c64f0f4d1eee253894289cf04a498a81d509cd1ebe09489808f2b19dc8724281800e295c327828113022a8c3e990b726290a0614087a6858f1c5c3db42818f2a27ac551828116e645f43b5832905022dcc8e98b3915460c640228b790142138c6b0852519de1e1c5ab83b524390a0659c8aa3063201140f48b79058e1dac3dd8123065a1c1c3898aa306321edc1b4828102ce05e43d747bb833a04540b387afa5f22d5a163caa3063223a485b871728864c4410b81231faa1edc1b4913d24c2006402a82c70b291e9e0038a568f47457490647958bde13ac5b942cda27a07a42d6819f01f634041b180a9059a1ff2140d13d03d20674091819f01f6023c2d682e11a0227ac05485ef16e6088414083308f1317ec8e744cd899a211a3bcc52b27391dde00384da88fb145c4844445830e00fc084808100ca11f415f86af0d56441434f816b012a140c2278444846b050411a43c187fa15b478d83f7005e051c1e0423587fa1ddc2b68f1b07ee00bc0a382348eef39440a491a7138e3b9c6dd815718b51d3652385c314811d2e3a58a1f0b8628723a5c5d10b96292a39bca0b148e0ba44c644318862294239aca0f03b6290a397c01b0f451cae3ca871da97a176220bc4170e3a103c2038bfe8e3b3b8420f8bfc8e3723b4358461f8c3e1272379d4bd15511bc6281853c87b304d43e3434b839a1fd2124cc3306960f64583913b0fbe09246768b0c87b30f644a986f1156e03545118a7706320d2c45e93148de313ec1a58249161a193469f46ef82821edc40f87170a4a1c949e9855e87b3092458685a104922c341a5864d09f632043dd434b84922c3453b836b156e0354511834b07b11b4e253853323e50d2e53b836b069509263698249160e1bbc53b42498e3a092453b8007144605041a98ab724de1a3c3f38ddb1ff50d2e1b48d4f156d092653b8007144619443788e5d0be235bc124831902820d2c38a8709262a254c85580448de3001c5118a77042e510c383871306324fa44b68ab68ddf1dc44a986dd8be20112369c00714451b26326864f1439090e31f82430cbd1ab64f9822113310b7679e8f3318263cdc4968f14848718fc8559371095e191c32184fd260e182c2db82dd0c7e42ac9b881f103422ca467b92048427005c1094233848608cc0194417882e3012042c065010a11d4356406d928201b40ea8ad08d8725140ea8d5315a91ade3bb84c48d0b30e461f850517d91a0600383548ceb0824003824686770cec903465984421962336c22123d5198e3278d1a8cb3001c501461b87fe1bba2f3c0f521d6459c148844f1a0d014e15980528b9f4dc42eb8f7b0c3116ee5e38ba70b76247c0ac8bce8b772e9c6558bbc899b13343e245a78aa6182a2bfd1d91aea0fe22bdcf2706c115e66b88bff029a37722b6c3f907ee032c664455987560fda2a9c4870ac115365268eed1dee188c75c41f7929607dc4b9420f841e1254577453f8dba2ceca26827c8a631804999450d8e5e178a272c4e51e89142686a8984852f0a5c7b744ef8a56154c4689206858f345416344e78d920642261c56b0bf61f0a1d5c2cf075512ae87d89ca895304a44874447859e12a221ec9e503aa243a19ac6ed066910ee09a8c91098910d609a83d3098910c652e85c314ad0cee892858885970b2c5b7833b16350f76110864d07b910968b784da883b0a2c68543f581b2036c30d43ed910623221efc8f90a8d0f763e993570b150f2e21f8468822f454408b819c82e712b40b943678c9a0d9a1e3ca5f078752bc4d443b3879e20fc27c931b18ea15941d790e708d10ec6395918c85ef13e417b405780ae0eb68e1813a874b352440143158a660c521bad15f21450d9e110906086a315a45af434f861e18bc41f8685071d0d362608a27125e)))) (q (q (ReplayFast.packedGroup 6 0x39ea0eec0ff1e8605ac00282cd1d42191432080c71e8e0e541bf8b2f1bfa0504492416b859a05ac168819b81ee067a0b5c2d10302056c7a48005059a3a841a386450c8210447a780e1018e03fc07b8f4319d6010c22b880d04121a8c35286a70daa1c0c3ae87ef1eae1c6c7a3837f057a0774179848f165e1e9c39e415b800a0b34750834708223d3c07082e5183603fc07b8f4319d601fc19c8f51108610ac7a5806508de056c0b584bd1b16066c01f820901261a741a187411e8e0afc3588f5682d70b3475082e5183603dc67583391ea2056c21580ff000a10441d18a3b02d637f21d1cf431d423d1c1ca917282b706240ad4347835606a47a38a3b1bf90ce61668ea1000a191432080c702a62cbc6fe42e580de0b4641c82cd800a191432080cb018e03f460d8b2f23321fa2104c0050c8a19043238295191a3d020b5c1af01fa05ac75041af983605340ad416b8296056e25e8d8a811f08247a7844f094100160478c1b000a3d443f4815b1b16031c87d408f800a3d4410484111e9e038406380f701fa33ac7508551011e3d2422b816b030206240c28d8b1cf61b942968f4d0a0611b41d887f882d703dc6758f4f011e3d2422b80051ea203f4750855101fe3d0c20880e1101a1a9c3ae82d10945023e0478c7b1e95023e07b8ceb00fe03f475080ff1e8600147a882091e9e03840478f49035e113c2298f4d074632c423e85031cf606140d382cd02d6041408591531bf90b3623780650aa21b1488286bb0eba1abc367885905ca07720d7cf4f01fa3a8407b8ceb000a3d4406388b30eae1a7c3d28d8b09a243ec6fe40c38a5a39ea047c0fd1d4203dc67584111e9e115c02188b30eb21cc4412400584123d3c070808f1e960d1c67580c301fe03f47a18ea1000a3d2422b80431eaa189430d87570e861a7c3548462800b030c07e8ea101fe3d0c1a38ceb1e9e023c7a5820901c2032c002844f08a63d341d1847d1cf612f40d38d8b088a0ea47ab400581860d1c675808f1e96082407e8ea11e9e11bc20880e1018e338c59b85490a06126c3ab86bd0e861a7c23189ff0f4a00147a68d8b0a2e1b948aa8e7b035e05aa061c34719d63d3c0478f4b08de082406580c90186306c1668ea1103a3d0c19c844f04120d1c6758f4f0943114c7a684570bfe3d22166c1cf0599118e07080c70f4a02544ff8794868f082407b80f905990d0e1b4837f17a20e5442f42cd9d4218c460d408f811e0b34675408f819608247aa88431e9210447a780e108ae023c7a1810101fe306c1a183671eae0d1c4d58f4d100a187483a436788e6187a1a3cf491e9e115c104841101c216a41d78f4d08da126c2a48ce286873a843ab869f0f5e163a047c20910863d247a78457011e032c7aa841105c218941a384291836040c19c855b20fe0d0c2398f4d1eae26ac28985a8868f476430582490b5e18ba19cc4111e9e03847aa87db0c4a4582104c2091e9e3d4c2a78ea101fa040413d42099ea608247a582cd19d60ce475080fd068e1e2c7a6434781fa306c01b8f4f08e2104465d8f4f0196113c22b8b1f1e910ce603f80651e9e10441a3833906ce306c07f82d11e850d1e1a38f4f08e20d9c60d80ff1e860af415c8f471e821f143ab87430d3e118c7a6839f08a616c43f844639e9e038406483a911ae3be491a829106b61f5404c43a9889e115c7a483a318450d9e03781cf018e0d9a1a3cf5707523d0c0808ea101fe306c06384d7068e37f21d4c07f00ca3d3c238841101c20afc25087550e8230740dbc1b70f010b463128f54859b03ec07b827a8077306c01d8ef884133d3c7a9847105a20b347a683a9041233ac07b80fb18363d0c15f87c51eae1d64611869708c61f2a104cf531e9e11c410486a70eba1f147a1810101fe20e67508847183508267a982d1059a3d341d480c31072306c07f80fd1e863a8415f82b91eae3d04611844f213e235c3d28ef91b1633a41048d8e90733d3c23888391e86040475088478f5e055c6c5483988221f143ac882f8d2e1f6a3eac1851cf51ebe03780c7105d0b367a78471018e1ebc3ac87570d2e1d0c34f87d51e8603ec08080ff19d63a8422987a5059920be87d873a8fab10447a782bd05723d1c7a087d519d620bc7a487db18f6306a417c7f90a0a1fc61ad8e7a8fab03dc07c8c1b1d42055c39d91511b151f2e0b68f488f5f10447a780e10936114c67580fb0f5e3d0a168cf4f1ea611c420882d119d603dc07d80f91e861ebc60d805f1e9e11c40708755183a1cec3e3d28d1cf51f1620887af1e9d0b467a78f5308e2104407080cb00fe0b446fe8061036e1d043aa849b08ae3d242678747a4263d42168cf4f1ea611c420880e10196032406182d11d4203f43a38c1b1e8600dc039869b0eba1ebe6638f548f17306c01b8f4f08e210446ad42d180fe3d3c7a98471082203243c5800b00be000460d80ff1e861ebc7a682d105220a6414a8ef9246a3d023d7c05f183601e4843478b88223d3c07080cb0eaa126c22b84531e923d3490990871ea2109c0ae8c1a88233d3c06583fd0f163d4420884051e9247247a547a780c237f23cacd8b0dca3d323c5cf4f01961e2c7aa841324263d223c5cf4f1e96101c7aa47819cf64a346fe46e58302061473d81111f151b7691b8f408c631cec0ab91551b150b36166873a8b1f1e946c545419d42) (ReplayFast.packedGroup 6 0x168c80b40279ece167480c40198f622f4437e401395fe14f2008c5030899002e14c82bf0c42213a002cc8308d100067a780130016001475080270072306c00c800100260014750802703da00bc05880bb06fa002c01c80111e960a4415982b11e862f2401d402780223d2c00280271d4100be01b80130016001475081e30072306c0178019a1ce521c6c58019029a05146fe402f8016004c01c8c1b01de0df40088f4b08de01941598ef9055a0ac40174039990642b201bc0111e9600147508001002607bc013c1bd1bfa070407540138016001475081991b16004c013402f9e8631547a040138016001475081991b1600447a580131bfa053c7a8802f0ab603aa017c0111e96002c0028ea1033200bc0098dfd032a2544075402f80164dd41fe8049000a3a840ca8011005e0e2c17f87fd24c100be7aa8ea106fa3d2c2378f4301ea18940178f571baa34ec3958704805f06540cc82751e8603d46c58e7b021206041c7805311da113c7a981b300fd004600580051d4200bc9ba8429000e3d4401c8d8b029e0042017c00b000a3a840178d8b0a2217cc873402f800a3a84013cc1b029a00460a48dfc8017004c6fe800b1e92001475080271ea21fa40a78c1b1b16004489440278002002c7a480131bfa00dc0d74013800a05247504011884e2fc2005c00b08263d52005cceb08ae010c00880130016009c0468f4d073a0efa013c2e11836017c22b804301d200147508b93007a05b465d86950d361a5c2a4869f0eba2034348849d03020a4430e9179186206947a388f302564182005c011183633ac399800a8027004460d8f4319d620bc22b86a10eb21a4446b87ef05220a5477c86dd1ead004667584570086004c00b804d00963be46c58f550b0e009c7a188d707c61a840088202804f115c02180051d4200f4017845701d2001475086a10eb2203424d8181030e152412a8e7a8027000403d8ceb08ae010c0748f55002609b477c8587004e3d5c1b3802f0eb1009e0028ea11eaa007c000807b002600f4675826d1df2009c73d858700de115c0218b9311323d4c017845701d21a843ac880d0936061c860854b0d6a059201ec47308e23d5c44c8f52804f3d542c384570086009c40686a1005f1cc41e24027800a3a840dd8007076a000401740139eaa001c6758457076a03a40028ea100023d0c13a8625002639ec0dd8027093a1d5c34f880d005f06045cc81ee804f11bc23684711e963d3460f8f528027189400f845701d2001475080010026218c3f784a3093a3d347ab854908d611c40598f531e8e0a8c2be82d90302003c7a0401388ae010c07487590eae1cc434f809705220a547a086750b060f12002c001000a306c0138dfd02a6052c7a88d8b007a00dc0258f4b1e923d3c1cd83ff000e03cc01f8e7b002633ac0c2802e8027009c6fe814b1b16001460d804b0002054c7a880371e923d3c01e8f4b07360ffc00380f3007e39ec085808108de06a40308013011e01fc0419156811f009c6fe814b1b16001460d804b0002054c7a880371e923d3c01e8f4b07360ffc00380f3007e39ec08580811eaa01845c9826d1df2011c3ec872d0ce607f40ff84d520cd004e7aa8001089e02a400980839eaa3d0c13a86250bce0aa464a401384da4b4477c8f41008e161c0fd801280ff3d547a18625093a1d5c35e8168807f044409d8181032e33ac017c4570dd1009e94680051836469c6c581591ea217140008147003201ec2148f4b00ca3d3c23780f31eaa0ff40178027005a00dc7a48e7b1b1604240c181a71ea6153c0b18ceb007e445c7a3403f81020da436d8cb51e863d0444782a4806f10ac0278c2104da5062005c69b0fb5001603781cf02ae362c8d3873a8003031c002800119d603dc2a0400182b63d4c0028ea11e9e153c238841101c201fc047849b0eae1d543ad869f0daa00fc43c80950002010401b800b1df2306c1368f4305c6026201fc03f1b1600147508083018e06040c280c2807f3d3c0ad8f53000a3a842a784710822038401f818902c63d240498c030129024e0418f4f0196113c229936d1e9900160498d8b01fa306c002814d036e37f2049c08302b63d4c28a8e7b0366001406380c901961fb4675807f01fa306c01b81011e863d3c0ad8f5308e2104407182bd05723d1c1ab8f408107056c00286470a061474063808319d603dc07c854081070014049818106ba3d0404183591e8e25c40ad8f53037202e460d80fd01ae3a8205ccf4f02b63d4c2388411006e1fea049cf4f02b63d4c002841101c203ec675807f01fe3a8407e810118363d0c02f803702d606dc6fe82cd01ca39ec10481dd01263d1c05c869c859b20bc35f41dd86b200120dbc119028505ae0ad8f53036606da07fc0fb19d63d3c0ad8f5308e2001420880e10a9e03fc7a38a3b1bfa058c7a4815b1ea6032c26b84cf0e8e3d2a0b1c4571806203207fc15b1ea63d3c0e78005018e058c43c837f1e8603fc39d81190289058e0ad8f531e9e104436b875d0f7219a430e92051ead03ee7a7815b1ea611c400280e101ee03ec07c8c1b1e863a8402f816314763d1c1bf82bd10f21b3c60e87c682c703e407b873a82b70b440b582cd1d42001407b8ceb02b6035e0c48d8b0096035a0adc15b1e923d3c07b8ceb000a0b347508347101a1a7435d81dd14760d6459b8dfd02c6)) (q (ReplayFast.packedGroup 6 0x11b603e90fc88d701f44c9446380fa4f2a22bc07d0d55114e03e8740889b01f433f444580fa19e2218c07d21d5109e50b88e6883b1c7c05f4411935a076c4e843f5800e04fe46d86670e2204fa1dfc3a9111d0dde14a82991e090d3e0a086f2832b23041a78195060a0ddc43a82b486ef224407e84fd258906563308641069e48949ba907b118a06541568364869f4cb4182861285e326142fd8982832f01f40cb42df8246198a0c3c4e3030d09ee51989230122265a12ec38903e1096627c83ec825b0ba409642478632343a09ec123061101f6003807c807b0c3c92c946d06f204f42f485ed0c5e01142f581ef10c214fc9b7827b04fa4fa412c85b3100600f457e842f048e2ec41df413d861e18bc854946d06f20ddc09e834f09f2022c30680170f7904f6187862f027a51b41bc83772832456c16f821300f60bc400d860d04b90b7e187862f0bd617b409e85e928da0de46cd827d0c1a0e9416f82f0802f005c58843c189f6046c1e08e4c87c7193ca04416582ca06e21e2c9611582075c59643bfa97a2bda0cdd129033601ea0dac1b50af10ec634081f11d920036a5e800c806700cc4378d4a875700cca16813a8753107402243a78952265a1d1d4bd13dd0e5628c8a2727f613021c7c88906c10dfe0a485c50abd0d46243908285f30be4a224347982e30443118c0a86271e4478d8312868705041f284ed078239348d38db686730fdc1fc80311a710bce253829a85db0eac1f942e5a2521312171c07b009e131216cc5c30b8e0922089c00704750166016812f02260162169ce4918a2054476e42d199da4f3a045c507107e0a1427c808b095a466a166c12912f9033606689af11fd0afe6ec8bfb029a35aa02dc05b04150ae63268667040a1c446b142a9a97a269a152c00725550a860ea807e853713a49c0409782f2025a13ad4bd104107ee15c81fb254d05be0b78195174109b63279464837b15dc0de42558bf623620c3c179030d07b686087df0e461f4c38b836b294e0e0c17681ec830f061c90e4231a8d619b20ddc4f9046105be0dd816e848f17ac69440b19d0602c2014c02d005108eea5e8a5c841f123424b420d8c8e08ea03cc0791b5d082631c908a840716842f7818483fb193c8d041af830a06bc2f48248835f06140d785ef14d506be0c281af19c2193c2278a75040629b42f88785008a190485541af99c207f453a85fb0bde29ac30e864f040629b453a93330a4a06bc18585670ae2508c2ca8a7324ce0f6c16992c284071acc57a8a73100229ba0fec64f124e1f4c85b8217192d06160fe8ab114e20dac0c2894d04062c3c10484f11605082627d8d3f000e1b22101c185129a07f45588a7106d6192c91390c5218e138c0e78d131605061664981fd156229c41b58185000e33dc50e81ff89f60c6437741fd83fa52f44268b0e83fb07f44dd80d5143a06142f58aef160633dc4a6809109ce29c20fec5ed030b29c40ff8209030a25340ff8525105506160ff8525297a2c3c0fe8ab101aa06041068203030a41da106c1ff041314cc57d42038a562c0a0ffc1fd156203540ff86c9041a07f455880d5143a4c544a641ffa97a2c3c0fe8ab103fe2c0c27d90bc83ff152412480bd041e13a40fe8ab101aa1b2486f41fd83fa2c0c53880070d9251920fed4bd161e29c41b58249000e28744008b0b1a560e9c3ef87e10e121c5c988814b24dd07b618c8ffb0df24704851847f035a4f2a0eeca9106d62b420dcc1b30386291a0d9c4db037207744fc94bd149207b40fe8a290ad606e4148882d106217ec3e18315143628d48d681b3032e290a0fec5f3037107b62c1861d03da1d349f48a4283db27e426d81c3148e07b45208a0b0c9a25720d3c36b0c9a069a0f6c5f1037107762f88a40838717b40dc41bd8ca235bc2ca41b98372291c26d94bd149227e40e181bd148206e4523898d09b60a6c52141bd93f2136c0dc8a47297a29240de81c3a7d21cdc2aa8a0a837b290ca5e8a490372291c0de835313f2282c39b812c837b290c0dc8a4709b617e4a5e8a490c223f5c2e58341143506e60dc864d0bd229020dcc0450372290ca5e8a4927d227e45058919286906e62f48a410c9a136c2b88601035e31fc29841b7894e1ae20d9c3b50776264490e41af8f9a4ccc3cb85250ffe17820d3c0f721c90626414822105d20a84327820d0662062453241978b121dfc3d5877d20a617f469581c3240e406c45f8628830f12b429084611879061691684fb1115060e0c1894f12ed060e2e385cb12f505be0ca8cbe82db52f40e5416b8bf61de20b4c5ef16a105969f78a9682c724c45d2923282b72e940c8413f947e25ac98a8a8c815302a44d34131825225d2095d2e10ee9040632787b281ff17442fe8351267e189a07dc77901ef17ec26d40ef8a1e487a075c0eb08ee11fc80840eba01e11e481040e997fa03960a58bda81c714cc58040d7800e2892061c5710a1a169205dc4ed12a902e6016890081674fbc54f40b191120d7a054c659153d0266955906e812f04fc1b240938bf604c2047d1a7293a1312046d1a7293a05ba041c1bf0afa218446f4081800e280203fc4e90a564e8a02fcc990509014e0e68692809b0a241bb8362809301440888197027500fe1f28954807b00c400e8246807721cc21840398282457c937403787ea4452017cf652072) (q (ReplayFast.packedGroup 6 0x1c5c0038c9d147d006e07788b506d252d46bc801b0c8a0c9441e859507b60f34447401b81de0da4a5a80451af2499489e813f17ee006c93081a30aca12f4014413f81de16840b44131892600e208dc36b0e0e1c2482987230df22a3c1c140efa97a04fc08d803901de0fd427f855d166e05fa08dc11b297a06145a8813102be2c8c2f683bb16ba17440d6cf2b16b5057e2f98131823652f40c28b51026204fc56681d302be04a44ed822106621c3c38486cb0e463d8c5ae85eb29162c8a0c2c13f023652f40988acd03a6057c09485ef164624c40c880910be2276a0afc007023628fc27b815f209504c608d896b000e13dc98e89168237046c0d68967027e06141fe80ef09da15fc1f2823512ca17a40988968846b046c0d6896707ca171c11a892a835b06148d5411b835a03bc0c2811b07fa001c40085590d122a1c27683e5203a172c2e38249951617a454241ad81de046c0948185027e2004563834314c1061627d80ee8237001c27680ef13ee050427d811b030a17a48d58a371472171c7324185800e28f400389f70257050427683fd0cbe2b3c32885cb147103be00380ef0bd206b40958917037228dc0eb864d286a27da095c1ad0256258c136892a825706140958a82830b1a240d640d781ae06120d6c13f14c224ec00386ff1411057e46d87ce81df057c0778b47027e2b0c003807d0371057e00381ad09b606b412480ef0c9e50dc0af4249827e2b220d6c15f01de04fc00386ff141228f40eb81ad07061c8482993fc835b04fc003836b141103be0af813f000e27dc5308a831516193c0eb8a8921824a1c3d986670e461e74365871109ea431c1c2899d06d20b84077827f0be24f6c54240ef86be0d8c18b816701de0caa0afc92b000e245c09f893b00fa25a209fd4bd000e04fc44884fb0a7a001c0af852b035a09244fb41ad82be14ac29e81ad025224ac124c14106a60e4471641ad8a562cd401c889109c604ac495814126221c1c3af84df07ca06b2095c12b04ad057e44884e3000e06e44b18a8306324c540a0870702be1c4c0e787b706d2533a0d6d3e912cd03c607881ad086109062e585d503950866a5e8bdc84070ff438e40ed81da1e8c69d41fd9b8e09320efc24105ad06bea5686c719f5062618c849c819f076c0674185a182199c3ef841681af193486087df0e2a15a4205926f09a61be201cc00701ae062412485e9030a193401c82af09b6287c8e892de81af001c06b8189049246ac2f4818509c61c9c157864d0072281448991d105a90626003803909b600e44f982af140a06240c285f124c626220c4c039055e47442fd8d04807300e40d781df007206142f882af031226a432785e904922ad43e990b72886086410f85fb21ca0dcc1b890c10fbe1a0c345874f0bde2aac42d8aaf008a125429789390c564d2c6bd8f0305d60e7423641df81ae04f49f74189807206142f4824900fa06ba01cc2af0072297c157803903fa0f0a01cc03903fa035c0c482490bd626dc1108af303be180457891ab09c61c9c24d894883bf00e40c482490bd607f44db822105fa29aa0c4c1fd031226fc12a8998831300e4110818903a229ac10189268073035c0ef803919da1f7c16c82210c9e1f4c85b86830f3a1e0c32a944307ce0cac53a8849062e0c6c18e92bb16a60ef41dc85d90f26113216cc2af03fa2664a2d89a880730abc0fe864f05b2266401c89a885b3088432780d70fa6198c85b8123288a0c2453741df865207f432782d90d061f4c03e86f7216e266435692b7208a0cac1b481de85b307f415783c683fb0abc2f6824908c60b642f682490bf60d340fe8a6f06323fec24787df0e12425c91d42d981ae17b412482af069a17cc5578aab2896125c16c8ab30ca2197c271816a892f0abc2f98aab0bda09241a68aaf289617ec32792f6869b17b412485f3055e0d345358af304aa2aaa1a6c0d709f60d32247d3fd130e49ba1a6c5ed0492160c24785fb0ad617cc1948315092e29b44ac84ad0a4205e41a6449786520c642f982af093a2ab424b84ad069912761b586ee892f17cc640448f8bda0924157846394ea01f455a42af892e092406b835327d20abc53a861126f61272157c0d501ae0abc9f48353092e4374124864126f6065423185ef030a1efc3a582d9137a45f42474463892e092406b93e906a64dec308819501aa17d42c18463093b0e448db449b8252198a157c2af0492125e06a81ed01ad0abe30e80d706a64fa46ed82ae891b109c0dc40d7a97a035a071d37524a2068a06bc0d7091a038c55c824914f201f63278b0500f9123e3cd87e128a24f6a071c0d5144a038c4aa864f0cce1c4466f40e396320354512848d0492038c58492e10fbe4292071c0d5144a12341248a790632038c1b48b1903b31fcc16387e081c744f453c81e9061a0c1417f856501c61ff414640e389c6059c0bc8b0101c60762246c5ed14f217a40c289c3000e52bc512447f8906465a23ec0f5086104c62e5901c805f04c40dc4027805e009c2cd85991eb9118e0d789f2882f3fec37c847f06d60c6439487110d1e0e041c19443214603c40d6846283db0d4c01e40e5836a017420b841f080e03945e0407d80fa07b200cc07d0031083e03e820e88f301f4a58433d80fa0cf2239c07d17a101c603e8070818301f4060410d80fa0432238c07d0dc5) (ReplayFast.packedGroup 6 0x17ec0f4811d02f2067c23292fa823b2a7c01580390036371c0a084a709da3cc207fca9f000e294418c80ef0bea0c3c89e814106d20d2438a87090ed24c44091811503f903be54f800716ea294418c85ed16ee34041b481d881db2ddc599849502d62dd2072cfb51f62141474340d781ca00e2062c9c104ee12dc105408f97de1414623408d830600e203fc5df007101de11082308057142c015407380e60e9c09494af126d01ce06b8662805700ac05e865b005700ac2f983b2805752f42f585ef0056006c6d480ff0c9a01dc2718073023901de3e990c10ec61dd43ef808f00ee4354857893680ef49a45b6407380560f3c2f984bf041a001c397402b8bd60f3c93c85ef01de17cc01594ab000e0eb2028c7df0eea51cc12b82f0805720dc2719227079e49e407785f3106e13e404685ef024a02e4003813b00a20f2c015807704ee096c30b87dd04fa00d41be80c5089e0ff403f83350dda07bc12e80e100e61854076852b13c901ce1be834f028202a44d3802311c60d1c03986990d361c0c3ae812d1e260d9c78c412d85de189460c407f826603fc03f812d1ba23a7c74a8621069d04ce201843c825b4c942c382d30c42384c7598151185501fe07f823700464c9421e89ed00fe2792092d4bd0d0200340f880ff1d7e3a5c2c383b0805717cc41b84f901de17bc1e79279260252441e58007024a1a0400681f107623afc74b8587297a00aa092c30d119a0bfc444817b144103fe5bb8b7516ca0a844be40ed97c639a47338e4501da386a046c08d01df20dc27c80bc811b20dc27c83cf0ca6001c93c808d0bde160403b842e81af4fbc054408f8a122dba046c4ad13560c2c243801280574aac4f48b7716ca2b7c27a80bd12f9009640c8038804352a4105401b811a006c010802b004a17a401c8ac309e62b2c24c816b1591006e00d84fb003600840468a61004a00e42ae91ab158e47641bf86028057023c0468021158a009401c80ef00562b2c24985a11575023e0468021011e2b2c015c021011a29840a08025007213b400d802b10020f041f28ac6811f02340108ac5004a00e42e8808f076a03fa047c08d0042035c563802500721744010808d14c2050400d808f10022b0c29e852b1ccd03fe3e08ac881af009407f8038811b03bc012801b025a023409280d5007204cc541814101ae124c0f68b4681af035c00d4133825a14f409280250072006c248852b06a63f32096c84d0035049600d889109f60492095cafd00710496012801b01de023405e8cf714f62c740a0847b01af0d4c714402580360d0400d812520f6006c09284ff112200848a5802514c20dfc0a0812b185e3a1406b822c825700845638acb0bfa170c3088e6a824b006c59a853d0042006c0778ac314c214ac274814109fa023473140258042006c59a8ac48043001c00d8021004a28dc2f48a3d024a06cc096803913ee13ec0954125804227dc2a48124825b00840128a370682006a012c007004227dc0038021004a069c51e412586d6008463f868d09d2082206bd17111a50096012802106d6193400381c310161f5a012c36b0049034e32780d68043034c2a4802105220114077411b8b9600e2069c0210036049408d8a85150609241a084fb007246ac54381330bfa172c3d480d320a6073c7dc920682370494010801b027e04b427d811b027a4c42096cb41168617a40968b46827f0084092813f168217a45a382e90aaa2d1209fc801003504ce1248a870b9604ca092c1250036008411084fb027e006c27d91ab0cbe2a1c31f8569112a12fc09183b529820cc209fc11b28890496010822100562d1c0e88a82805733dc077402183fe006c01084fd0072076c0c4813f0a5600ac54285ed1516246c544402183fe138c0c48185027e0df400d8b41113e2a0c010831902821edc27e8c0d103e1c5438c868f0e2e00e410e82250a6a14dc384873f0fce1c949888ffb0be60e0c1c0812500e228bc0ab846b088a0f8421141ff830a07fc44f80ef06fa2a0c010831902821edc40f87150d1e1c5c04685370e121f9c39293111ff60e041c1846b02b2396a0ffc13f03b613a4295802b11762a120d6c4f3007106260c2837d13a21044295802b133906160c2813f003606b427f81ff03122a120ffc01b0bda13fc11a86e10c82452c0ff85650aba073c2928487005610b454383b5067507fe5dd81fe846b062454541ff81de07fc1ef855e83ff0df445887eb05120d7c5339240835b17cc0d685ed007207fc1b58a8b14f6130c54441ff807207fc5458a7b151217442498d9883ff07fc00d41ad969a2a142f68255169d04fe2f8813f030b267418c899d06d6006c27d86ee827f04fc4ce826d13a104fe2c185f3030a0c641b5868d027d06163278249150643bc53d417f87020b1c392413f93a217c45a04029886a096200dd4bd02fe006c2f68b5c8037001c51f801b00522b3200dc18500362d440038a3f027e1614546831916b617ec0d68039000e28fc00d8b510c9a43248339333024612941428da8827f05fc077801b16a204fc591830506fa2d6c0498369227a2d2424a84e902d506b611a801b16a22d742e8813f16460eec0d642358bda05fa0c2ca8d000e470451f417f800e28fc00d94b316a105a611082b882bf0ed41dd82f7007100a603e8a8c803717c42f48b5d00362d6c54687f30fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x12866e08d9d0c46372a24ece2902963b1224ccfcd0a0a3a2a24bd2b50aee194432483cd07b6007c43742418a46103c120449582fa212a249c93f07ea1b0a248c16714f9123e17e86f306321e1c03542f78d060bdc3a78459040111ee20d820a85ef193434182b90e9e096c0c7845f022908360c782f7041911b611887710de5119617791a088c706b43bc440d8a56224448881f109d2095c0ea840d1dc5112e091844982661302221c16d03120262220c4091f9d10fe0e091fc887b3f1c61c815d02aa46a4761443584b60f9c12e44318a5606b4485442d84b617a40af809888470ecc0c78143805617ac2f7842281df0ecc12d827b060220fc0a18347013217a411d81310d0634bc3a7853301de116a0a1c83f0ac215741d9827b04b6063c08a81430a66424c077c13301dd050e12d8d2f1a3a04c425e81f50476000c5da85e9029a1f440a18cac8847026411d83f50476136c0ad8b60883f04cc075441b883643141b582088837074c08a43ff87fe106c20f85eb0225107e0dc8115076613d40c7441b822a06e41d9818f197a096a1ffc167012604540dc84e91f0100e61ff8038880f101c01c4405880a00e2204c4090071105620a80388833107c01c440f881e00e220bc41b00710ede1db80388827104c01c4401880200e2208c4190071100e24c803887fb13b401c43e587ca00e21fac5d100710f86281854687bf140c22443cf8a06112a00dc51d00350f2e28f801a878f148400d43c5887e006a0bdc17b00350f0e221801a8783110400d43bd8a72006a1ddc53b003505f60be801a82f305e400d43b98966006a05cc4b50035016605c8058868717a41a1400b8082002a146c025051907b600381ec807b001c01e420f877a083a1d9c3b30bda08ea1d9c61d02b617c404c806b119610dc2b592ab0d061e7486087df076649a42928d8706fd0ece03585f1255643043ef878900350ec618b837e875b00ac01c85d105250e9e24a825a873b193c13d8b8686ff337493e87f286ef093414bd0a500d50a56016872f1a6d0a4e2f7809884830a541208cf50526340a120c377052d00fe0b68039007e09049c74371800e04521b3c00704b5002617786110012408a1a6c22503ae076a1a3c3bb00710c4e18980388687436c6a443238fa225e2174cf691ec2141473e429fa4a2131214acf0519b60a54788420d831e4fbc154420184b6088412e41ff892200e20eccb55007105fe2928c09064501ae0bf85f10132001c03584da830f20ac00d406b80d60804069923882ff1ddc0ec806b0402061c0ff82e924720dac18c817e830f061c106806b040217a404c864d03a650d491c4187830e006c2f480990c9a076439384e30fa61f3485b8767053e0cec26d429f84420cc414f82b8830f17a404c81870e4d0cee299940b290a1c2a04cd4bd013101cea5e807280a352f4028402fa97a00ba13dd4bd04f50cd6a5e83a685e352f4178430ba97a0f120b2d4bd02c902a6a5e80a8817752f405d403fa97a00fa17ed4bd26490bdea5e84a8859752f416540a5a97a0292179d4bd18cd0a1ea5e828685df52f433b42b7a97a0ada175d4bd11390b66a5e884485af52f43fb42cda97a206a163d4bd119d0b16a5e88fc855f52f447b42a1a97a21b213ed4bd15ad09dea5e8ae884db52f4540425da97a273a12dd4bd14650966a5e8ac0849b52f459f4249a97a2cb211bd4bd12c108d6a5e8974846352f44c24225a97a243a106d4bd1305082ea5e8a14841352f45014201a97a2b9a0ffd4bd16f907f6a5e8a6883cb52f44f241dba97a26d20ecd4bd13d90746a5e8b6e839752f44a3418fa97a265a08ad4bd1245025ea5e893680d752f40c78b3d00d6006c08a8097004a2db482c923903962df424a82f2839717b408a418f8be6045204bd4bd000e025c26d41858ece274a035c777297a01ac04bc98302524fbc553406b822a01ac04f813524ed01aea5e811511ea01ac04b883305162c9a035d4bd022a05e402685ed00d6220429281e516fa00945b68185013223d424182a3071e028c59e9423092a339ca4181ca830b17c408ac007297a063c5b68185130635e408a85e90132070e6a08726822b52f40c289831af22a9c26d8115003604043b793ef024615cc0ce4115a97a063c5b681851306069c2fa94bd02f223d46b6811525f6370c0cd8c3d036735b46f18038834f52f427585ef01310616a5e8185154d063ea5e8aa70a9201144c180070ee2136a0c4c5c70071061637f84da830748c406f4177a97a2a9c2fd8aa882e752f44f785fb13d9056e07b823a827f058430b413d82ee006a099c4ad003504b61009158824b49e400d40ff8d6e1922077c43701d7146c00d4093a0ee006a029d00d08ea03aa012c5f10592359c1a9837d004a026401c8305227a0da400385f300a6037406581730bda006c41a852501fe03bc59f85d1012503be01280990ad600e4955843901de1bcc11d83190da503be24980ee81ff2a9c12384da81df0eec0c74053860a44f407781e500a620d2077c305227a4c34444409996ea026400d8dc7054a129c836880e81db074c094815a8133001c04c40b389ca00e204cca5101660b340768adf2852026429288c7086e205c13f8179000e2dd41628e8116ed0266003809881db03fc02285f301de2d942f684e901d904760168cfc81ff03fc5ba85eb16ee) (ReplayFast.packedGroup 6 0x4aac09f8017006e44f41c981cf03d6467c0b0839528760d820b0c11504f6488a09fc84d027e001c10480370be6198c2f780a8827f001c4268423027300dc9f7407582b64cca01dd3ef012d005e003884d006e0c3c182830d002e00ec03a8139047604fc055811504f62e1433386cd0322073c0558507060d04fe00382d9061a0a349328167038e0da44668a7d077904e64268075061e00dc9f781018c9e14943e6905302ee19aa03ac561107e00dc01d83910716078ca1888cd00ea44a42ae84bd0202388c5ea84151c510406003803b107e157400b8037109a0c141c881e9071617340f1830f2862233403a84bd225204040d9809925560d3c07783f507ce0832080cbb1028209b203acdab1a86135c69684891b4900ee187803b05fe09941c3838d286201d406d8617007609941c68387286201d406d8017061a001c2df8561038e0a342b284f905d901d646681610aa616fa00bc01703c60bfc18283791442071c2b04017860a21340d38075070e0e2c01d82ff061a0c141878007109a17bc00b88890ac204fc88a8487296e0a541138f2316b205cc0bb887d00ae328200bc089010e0b5c00b8bcc80eb0bfca188101060a20d401d88cd02720fbc8438a21191e01d4075413985fe50c40808305106a00ec4668075078a03ac31f864706be19f41474101807650c446682ff060a122c24383bd00ea499413285be80eb2884614802d064e504a01dc84d007601d400f816d061e001c01b8d69023608ec32785ef00d60bbc12685710de64c4418c870d0e0e18ec3ce84a50bc2150c21b80eb077a0eec466407580762134187861105de3f5c01b826b071a09c46e58c732072097c2b28415097a469c169403b909a05b4182830f05c2001c01b80990ad200ec08083b5038608ec03a81390bfa1eb43f1866b0f1a14cc9c7813326360f920e1c305061e0b84003884d006e04e438687e3287a0e8c90385250a66061c10641398f061a2c47092db05f900ee9558099006e0864a20803a820302649dc877f0f5601d42c892db074501d696d823a80bf36b402f8da31e3636942038da680bf104c6d3403f847604c412d403780be00dc42685e9013200f60f481c2806f017c01e805f061e00dc01f862e80bf04042b0884d0202001c091813900be01d41438253098a04cc15f82f1026214cc7e642bf8bde2134091813900be01d400385f3066a0a1c1d6809907ce108a129c1eb020204e434381e3109a048c02f8075000e0ff41438253057e14cc04980eb251a0a0c098846105e30c5412d42bfa22a4e92129c133096e14cc7e94101824604e402f8075020207ac0f1919f098e1304343863f0c862cbc1294101824604e4426805f00ea001c14382bf0a4a0c0c17883b302020c56094823685e30a1c183864f02520bc4999430784b609ec0988d108607048c426805f027201d415f8565060613141da8007050e49d4211809907ea2d2c46083348607146425b8be7075e11a45d88236857f048c09c805f00ea4dd42e28f230666094a03acfd503d24dd4842819c80bf048c03a81eb03d2078c02f82bf233e122c26083e102650afe03a805f109a001c0f5813907fa17dc15f84a5026614cc79893690282193c10442bf82460ff42fb84c50d0e0afc29984a71e6205345bf9368857f03ac2428461163d01d603a8560828717ec12640e998de10845fa40758b8a01d2057c0af1dc23bb42078bfe815f02bc2048407180902be5fe84191dcd01d6091813900ea131431f86470b4e02bc0da80e9057e105401c8bfc81d3055c0a58bd900722f6a057c139024601d426286470c7e169c321884d000e09bc9ba8fd5050e1654057809902960fd47238e5f00723942057c59501320fd47768edb00723b9a03ac123109a04e400391d701d22bb49ba8075181e3f5414380af240a1532057c14b015e32a46528407195d03a6091813923ae06d402e8419080e03a209cc4f90aca213409183070132050c035856b09f242f400383b300be17dc0948138837716dc0b641438056048c18385f480bf048c02f80d513ae00ac18381bb0be9017e0f4884d050e048c02f8307050a4aac09985332666022e2fd806a80bf07a442682870116056c02f408b909a07a4143808b00d50406426806b210204c409985f1098a02641da83f50f81022e094864f0bf6048c08093330ea214942998133098a03ac1da843708c208dc098845880bf07a442683b30846096c13d8301026234c201fc60f0c1a00fc0f5838903c650c406f403f8246022c42685e9013200fc7ea9375033a4a342dd84e30e4d00fe091860d0c1e022c02f8143025200fa0a1c84d0bee17b40c78143109a17b40c782d90bd20264035856b04b60c042f2831502660f1c07583bb098a4a3418183a51a920a3c30a81410411022e283808b088500fe091805f109a00fc08a405f81aa141c045805f08870e34317403f909a17b411285e9013201ac11085eb046e057c3c38319012d00de426806b000e048c0b685710c0200dc3278129012e0c6409c803f0bd217b404c844325060cd201fc84d02da048c03585710c0204e401f8286827300ac1428237062a04ca01fc84d00d605b42b88139007d00de003884d02460ecc19a884d076601ac0b686010ae208240a0814304b609ec1808315026613141428f1b07ca349401b8ca4894734447c282991e41)) (q (ReplayFast.packedGroup 6 0x19042dc84891125006e1e3925f003503e60d0801d00a2191c01285f300ea037c05383c303060ad203ac1010bda481403586450c82191c2f8809900ea0ad407c839306b20f1c00d84372846149479681ba80eb191c13f835d00e90686182810083070d741e340518bda001c0c181d1004a0ecc2f692e100a1060e1d9806b0be202642b5864f250e43043ce87df06fd05de11a840308c504062f680070766009432787d3216e1f343cb90c10fbe05dc035810102864c4a0bbc0970461058e0bc801a82c30ca4136820123810546118827702c6074204bc09700fa072a0a1c6370761047e08f8c28827f0e8c20181e4827b06e4201823a827305949f783e3012d04de74990350a0a40a208bce291f9605540a98c3b22523b12083cc5f0a0a3192080c27704621a2437940e381c606e200fc01f058a0f5416340e58c9e4ce204dc02501360112071c3a7047502a64eb82d88137027404d40a1818e07840b8934e8137026401280a109c6026c0bc809e813702a41b3809b013202a4a57826c8173001c10540a980d610e404c856b0c9a1b4c87f83170eda1e7497f827f020d026e0128007031e193c04d806b094e02a404c84eb25ce0972054c09b004a01ac003818f0c9e17a49de83a281470dac154409b80d6009404e803702f2026c04c85f50e4e138c04fc13301260f1c25f83bd163d026e012809b000e063c0ed85e907460954154409d804a069a04dc117006d01360d69246806f00940224033855602741e087f510ad00c606f82a3037e508400d40298f7609b2012c02506d200a42488178804b00a40bc84a7006e0094014817902ce17b42f8809900660d7c18b85f300d619342b586b90ed61f8482e8030806700a40bc81670bda17c404c827f00d615ac2f980a30f3e1e743b787e320ba1e241264031828609647fd826c805317b42f880990c9a0134014836306c209fc18b806b0ad617cc05181b70f3500a601b802500520734026871f07c100a61b4804d006e009445885f10132026c21d85f3015200cc0188029000e01ac04f83470201027e01b809b004a22c421d85f10be602a401980310052001c1b4804d013e066c1aa871f02020f7c21c843d097a039204fc03701360094458843b0be217cc0548033006200a4003809f03424dd415982b106f60d54a0d40a9805a04bc014811c8147178c97f8142813f026c1b48037004a22c406381e103922f142d6809f025e00ca04fc031006e028c0268025116217c404c8029026e038c3408563020212f41a38b62813700dc01288b10c8e0d94145809b07b22f1204dc647006e009440a404d812600dc01288b10136067c04f81e70099027e1b183610512191c3f583bd0035026e01b80251162027c04d80a9077a02e41dd8182817300dc01288b1013e02a404d804c815304f400d83b90065013601b80250be60ef41a5813e806f02f42f685f1013201ac2b5813902f219340b08369009a00dc1e385251752129432383b9017242cc1b2803304fe077c73f83b3063205da026c16106d204e40bc8151009a01ac21b94232586528c0b680a90c7e190c2db416182a201ac09c817906c2191c1e3801b015210dc2928f2d02d9054609c817902a20d8c1b082ad0c8e067c1e3847f0035054609c8179027e0ab41ab857b033d04fe1b4806b02f20d9432386410c8a0f1c00d8437284600f437a94a305b617040b641398bda01ac05e81510272074412684390be202642b5864d027e18e418b934506c21dbc1b487e52371054605e81390be2026403585fb02a21724124415180d617c404c856b0c9a2bd430e84a706ee1f7c3cc87b50aea337209cc1670bda04e40e880bd049201ac2998206827f093421c86d2827317c404c8b6b02722a5403541398a5217b40b380bd06ee450438540ef855a067a054c04d078e006ca1192c30906520c2da407599e20f1a01ec8f106c500ee24c8fc4806f05e41e54017822230a2001c037109a005c03a8117007604fc001803d06d20e4c0e78138807b000c327884d022e00ec03a8037007a4c5419880a90bd205dc872403d904e000e03a813f022e0c0408b8075007a2134003803704f6082400191a702822e0c0774139a7de3ce4154809104d9045e01e88348203096c123826c807721340038115006e00ea03ac007109a0ecc01b81010c9e17b403a87cc820321340038827076501d63cb905326220cb43798637062e0dfc035403d909a001c01e83b3109a00f409c85ed020100f609f884d006e01d42f48099007a01ac08b8221298605440af826c82a300dc9f7803c822f213403a8007027e00f403585e9013215ac9558525002e00dc12e82a906324c4438387670e2618ec67787b7094a0da489e8393067e07ac8cf8116807b213403a85e9013200f42e2884d000e08240a0813f00ea01ac216825b006e09ec180833f0006329c6518439097a12ec08bc395078d01d6426800702a2082409f801700ea07a489e811702b6314c164803f22d501d6426800702a20b640b0813f00ea0c046b6803f073901d6003884d02a2149403a4151909a054400b813f0272149404b826d0552024401b92b112620da4910819082a304fc00b884d03d244f408b913d06d200dc3d0913d18a601ac1b481e90de609b40bb828102f2067c1648d07026231a473081511ddd0586003884d25561494a2e8007109a) (q (ReplayFast.packedGroup 6 0x26406982a880b30164051c0030202026c003800303b6082c04c82210006072c01782590c9a02dc13f88ab013219343e687670c8e04cca05853328ae1c2a04bc8ab03c902263c4806a810b1d1404c4077839a0f82017c5f3000e026c001802b001a0264326802f044a063c0ed8335218224c41fe90c90ec2049c9ea84d9014d00be001809b013200bc0e5820b0442126a017c099013600ac006864d19da1f4c3b08077022a02ec11084d9005d01de2f58018801b026c006401d8a66024a00ac0030132193423d400d8012007404c864d0006003400a8059039609dc12c87d30f9a414c003820b07ce088401787c90c42473a02cc0070006016411880970229016604c864d0033074c33387290d9a3d8c076823a802b000c02c8088801b022400e8003013200340ed836d06de001c001864d0cce1ca43e990b7044a09740ed861d00ca063c6bd8015043a006433d825d00ca193403b934905ee11d442a407780ca11bc23e4019800619340af81a103ca0d3410790cc802b193400187cd0ece1f4c15c802f02be43fc0f28451069a149a006c089003a0264326800d046e1a0c3e987cd0dee42dc3b38007022a0884017832b02d243fc2998a95063a0c6c22a80e50d8248aa006c01d0132003400a800700ed005600e8089000609641b7836d013200540e7830b0a0e001c2008434802b026432680030f9a414c33387290fa609641c282e7000e10d412d8201067a473c017400d813219340488015076a057c33387cd0d9a1d9c00c800d0322048c87f8124803302643268003002a057c86087750f9a1d9c82986670d9a1ca41da809101121144006818d032206c409181250de241f413e836d070a0b9c8e7833b067a0f9c1ff400d8006003200ac61d0112019404c864d010a06ac9a5846f01e6006414e82c311e6114c3bd8755002a11bc203820321d216648d040858112026404880650c9a000c333934b21261ca4366846f073e06340c881b10212028c111821b0442111404283850171021615e80f50109028e32686830f064d2c05b87c9040a4aec07a856f1965022600e801f803e000c04c864d0d061f343a790530112072c12c940b22760244837827d0a4a057c20f843708b9022604c864d0112502c003813311560452044c83b0131007e00180990c9a076c16a8224803b0264326802b001200742f5801f00d61f4c04480a90226502c017408987ea4c8200fc0990c9a05cc872401d803a000c0048099003e0f9c02cc0a303b5007e04c864d000e000c23d401d801200ac04c83f5080217ac003848f0225002608080038006002200acf2b00d5002600485f300d6001c00483b30c9e022433387cd0e221d9c00a86f30632007454a824c803b0b1400380b10765005632787cd0f2e43043ef86670e2217ec0a1801f26661494299841f012605f400e8437042e5074197809902463c7c1194009801204fc01b80890182001c3d987510f9a1e5c86087df00d60054320863f06fa019c02c80990ad60dfc0e882af07461bcc118824d05fa14ac0b240598112001c02c8073827a08ea033c06702b617ec0bb93330a4a14cc0d0841f012249c202cc00707a212fc27184c5024604e2004c0c1002a18fc01b80890012001c16580e300e60f4445c94a9098a016409d4073800e01ca0adc1d903a104fe0608089000e193c152823b01c604f60b5825a81830224003802b0182193c09e40c18112001c06081850525030601580150c82001c044837d21821f7c2f78099227651cc0d6942503b20da40d5813f08060d7c15782fd04fe0304830413d82b604f40bf4185805606e40f282f304422d2c1ee858b0f9a0ed40918635098a04943238533030900560038015006e4aac860877500e6069c0dc407380e602620d3c2570229005600485ef006e06dc117823f034e15dc04480070b2601ac2fd801f093e00520dbc1a7001217bc0448007006e22e472e82cb07b60f346b7934100d61f741ce90c111361f7c5b341a78112001c01b81d108da08ea0b5c1b900d6056c0b5908102fe138c099924282ff118c0dc40898bd2001c955830f02fe02220b2c0910f664ccc83780b70f921d441b985dd0182116a044d46f266501de12d82010571019e0ec8248805f04cc37d4009805e17a4004402f800e000c004816d00d64aac300817f266500260048003000e00dc01781648013001c0b680030012019c03b84e30112193c2324089847606e407184ee80ef1844177808902da06dc122807709d206e203bc16d034e01da0dbd03301c60adc03b85330de240f203bc133089612fc1da83d100ee0262044c2cb0a022f4c8194009805614040044067800e000c03385250a66024c20f8133011200dc00e817d045608e44204067800e0ecc32782ef266500260b6802b00ce17bc1fb83e5001106ce1d1824d012208c20d3c5330de22e6c99941a18a56079207cc0d921a502c6a17801c8153001c17e40a782ce149404940758972064c01d80ea80a3102462b8da4806300ec34284091f7e3a242828fba804b00942078407187500962208c40803f0bac0548a9d003d0076080801d02f6031c06d838f0c8e0c141bc80d9078e00c41c9401d80a2032408082fb051217cc01282b5014e007406e80b1000601d2028c1010006040402880f9060a01d608085f30c8e009403a801b06b207bc1c941838c8a) (ReplayFast.packedGroup 6 0x22621484d71f7902161a2847107320e6c6a68fbc80df01bc0ab8a590103469c6d3407d800604cc25f83c923560d444d5841e80f3475c053403d805e04cc0bc8187078e03e401e8483232e03ba014c0290bd6000c017807d100200a427d85ef00f202045098a0f141a0f94403878e8103000c03c802900fa17bc40080850102295452783e5031215a421288a11ff5021607b8003005201f427d85ef00f220043a58085026615741ca84bf08c20f1a042d1cf0fbe1f8c676868b26ca17cc4c7407d805201e40dc81ad0bd60214218877320a601f4a394085805e06b4509840301f501f60dc852b09b617ec2f78f7f0c9a293a02cc02f174207041f0402980b201e4014802f000613ec2b2833701fa0c4a014c05900f200bc0dc84e9005201f40ff8a0709e227d203ec02f0bd206e445687750a5633b4506832113f500a601781b903aa07c42468eed171a00a408d852b0b1a28b202cc00300f220040dc81d509d202142f4807d03fe22b43ba852b219a33b43198058810b00bc0dc81d509d207c424688ad171a434203ec749145501e603c8003005e13f486d863f097e0f241da84c1234e01f400391ab141e0d0450689f1037214ac206835103e205040ea8de080fb01f40038003068200ac4fd89f50c9a02140dc81d70a5646842c685f705a22802042c003068227ec32690c10fbe452c4fe883f0a4a524c26d407d800613f403e80070372201c19040838612000a03ec00309fa174c2928529012611240b38123035d01e6001802f09fe452c03c833680e70714409840100d72c845ef405993f614ac14d402f80060d4c0174057892e000a018cc2702ae1282017c003112213f402b80671e3612f4017884d00b217cc2f887d11182489484a81f50dda06fc2f2841f185200c2033d32d000501660338059000600bc44884fd01aa21340f689a513c626543b8890c80b3000c033889109fa015c9f48f1b097a00bc06a884d0c3a01ac1eb80591f7a017c01281f5138e1272035c0031122015c01784fd01aa213403589dd131e26843b8890680d70ed41fa806b1012277c0cb899e80cf000c9f4889100ae12f401784fd01aa21341be81ed00ce0f5c02f807300fa06e42138fcf172a046c0598a2c80fb193c094867108060762039c0730c9e04a433880b312bd01ce0dc8427172a0762033c00303da224427e80d527d2015c25e83b5005e2134271837d00be019c039812903721d2c0354073811a19c4035c4031f9d019e033808d12f624d417c892080cf04a40dc8a4f0a562eb202cc05903fe04c44f140599336262c4e287711205015e001835300ce0e5c00190dd0c7e224427e830d053e000c86e863f098a000c17f90dd0c820164741835327d200bc44884fd01aa0b3c397827900ae356491a811106c9019e00190dd0c7e0d4c9f4802f112213f4426909507f20b94095405980064fa41a9802f109a0c144608083244900fe7978f3b00723cd2017c00306a600ba019c033006e00fc02c8411020e2fca02ccffd0a0a3a3a01fc4190826023a01bc0370832104c626403798ca1044801403381d209cc20a8136805f000c42681950089006601280191f8100a650980cf1401007e72884091cbd006620c8fbc802b064c0f8400d823e519a004c665000700242f880070006003400a8259013a000c00681cb0416193c3e990b7262a07f200ac01f00d6003400181db002a072c13b844f210200ba00ac00304ee082c32782a10032005413e40198f9a414c14b40158c9e1f3482992870e9e02440048d6d0262117c22d83b5086e00540448132802b193c3e69053098a048c940816701120f1a006c009005204cc0068033006e17a49228019007e193c02c8131002a0e8a02cc00d001200dc2f480290266491400c8059007d006600680090bd2006412d8059849a01f4136401980b2003400485e9006600640d98091015209ea02cc0090bd200cc1128231022a193c04592f2803300242f48019031e02a41d14019801a00242f48029026600cc0568b87003100de00f8033001a00a40018009006e038c15b82cb0c9e0f4433381250e52048c0528f6302a100de004800d00e60034035803702da00cc01480090c9e1a0c333874f0e22019c1e888b91a4e049201bc0330052165c01b806b05de15c443290530f2e178421b93eb083d00de11d81b9022a14ac0eb855719e500ce014800d005f04cc0018037030e05e4050843b013e0ef42ad83c7269e067c01980c9007900a6006802904b6007c11d908100d500a60068533094e193c432876720a61f4c83591cf00d633bc2ed8028803f17a40044015803208c2006c5ef0013026c00380a30012007c1b582a9002a026432685330146129c3e6875f001a138426c841b0c9a199c388814f2879007e0428015802a17b402c4015813604cc00a802f0132193433386cd012e13e4142931b0a0e289c09183c9003e073c1b480b1115602dc0c88370816f001c13d40b1802a141c0e780990c9a199c3668275044a062c437926c812f026432680030146199c394802f003e0dbc04b81e5059a06841a691a1219a11ac1c24097813219348608775026622ac00381330132045412b809680b3028c004809b00b20e8c003818f015301f41544097812e06e2053d087083d0056003809b002a02640538003020200bc0b0834702d1029e00181010146)))) (q (q (ReplayFast.packedGroup 6 0x51e2002c4af0266029c0088004811718fc050809b26ea12e40d18c8f0c8e0292041c4bd01ad01ee099908700f6107a040c0810132405420c8c58810340d46378409203d01f67758ef508263b6203dc487210e004a03bcee51dea100476c40718d0e0a7a034c03700b9018e03a856480b31bc42998ef48057008c066401f800e180426d801f0bee1804015806300d2426c4d1822102d20ed404d805880d317a454d4063803e18042fe8aa480b30b7c263402b803e17f40158601154900ae003860109b617dc84d85e9003e180454d92af134606243b28123025224cc0418044803f007c3008776803f00ac2d1859b003e15a418c864f0b2e018c334834500b21ed43b084e080b3129402c84a7022e39442e2901e80c70c6497087150fbe0d2403184d30cdd018e00f8569081500ae18c864f06ea00aa02cc4a70136112403e91a700b240742658e5080b313542648e64805700ac30085fd011617b403d402ba95e007e300801f012e007c2fe86010055007e18c864f00b2167c034926f15321ae400f84d32735007e00f860700b22a6485b9443043e018c2cf824b00d249bc18c864f0d720dac86281a9021a01c2034c64f22bd016618c864f06e9007e30085fd0bee007c015809121360202015c5e90115007e18c86010c0e17f430485f7005617a41b5909b1022007a015c36b11d6007e3db868f0e2e1f9c392866f070603c41c0400f801e130431f80a0801f0f24005800f07f6477406780b6801f0f2425d83d300b203f400380690056007c0978077019e040400783a880ef01dc42b402b8056006a000c8d3000103a61348000813f027c00040bd84e20002037c2650001019e137800080bf09840004059a6c600d600591290625007e0478059019d0066217807e8017002c047809d0181002e04e80c10015005600a8019082610047ef40199fb6101c7ec40159eb634647948d5d1f1d002e051806f016e002c00c8067003e00548948024803f03bc262400b80de02f405b8b1f096e002c0e091fd02f20f1a005c06f016e028c05e84b7163e33dc0c080eb000201bc05b810703ea484c02f87d1163e1b446a484bd029202742cb8617162e520c2df89b90646099401a80550a660b74005801f15d6053464d400b813234847c8800b20410266203840f18c90216120802280cf03dc9ba8025804a01fa02fc09d018217c4022808e803f007c5f2405180522452012d0872426002601983ca800300040a38119222e4a341b040018012026c03380f300be02dc08f83f9000212f4894812a80030004004809b016e0fe400c810700a20094074808503ea02647204085a74a18143348c42804b002404d83f9010a247431f8311098a0ed434380250249017e03380090136049c2b6800100be3f04209813080bf002404d8407007238bc7648fb7029612f402f4131801238947d78ec1097a052c6d241278012026c79184bd16c600042098be881e701d400440998072104c7e04089811203cc201836b154101de0718076811302242018098824b3ebc3438c36823f02e40074117a10e4764075404d809a03ca08ac0db1851044e0fb81ff0806257a04ac029012904460cf835b02170ad4022402f805e124a001c34300050426017841c820f00bc7c34101805e0eaa07dc1bd000503de017816e81e700bc0ee40cd805e0332077c003005e090a076c02f0e6901b6017806c81d300bc2e740e7805e12aa072c02f1395038e017871e81c300bc32b40d5805e24fa034c02f00d1034e01786c2819f1d4c00140c1a156000a05dc02f139102e60178bea816f00bc9b840b3805e2542058c02f28e902a6017942c814f4ad400140a5805e2052051d1ad0005028632f8002813f1974001409d8ca2000a04dc4fd000502660178ad0812f00bc56d4095805e2442048c02f15b9023e01781f0811700bc5724089805e2b82042c6610005020601789b080f700bc4d9407589f6000a037d1ab0005018602082990dbe44b436c870104520fd439c40438086000a01dc02f0b55006601784dc802b00bc00a400f805e47fa000c0011876018400790870031003e0018061001e0004141811709f600bc01d8ec500c2003c0008283022e07c49b884b900ea064c21f83c6801f003c01dc061000230ec0ae815714b23f2c6d384bd021e04ac8a99087251a00ec04940618006000461d8061029238a40aa84fd1f9501860008c3b00de3b12021c4fd0865003e0a48ec48003000c00784fd0006003c27d8003000e4dd4688800f000201ec24e8da7097a3ecc02184b90096303c7c2925101c2032c06382131c5201847628fcf0a8a10047e68fbd07f20bb4843865101fe060420f8bb11f8a00ec04a847706b21a742398fa880f7000c00784fd138d003e0008ec51f96054c0ac80811c51000600180fd000241ec0a492511c52369c0a784fb1f95000601781f1139227340e08e291f9a00040cc93751b4e053c0448fca800300bc4e481c11f9a273471480fd1a22000401a804300f63ecc21584cf1f9500060178d11139a38a403089c9037e3ea40e08fcd26e203f47c38b291d1606940f88181010a000413182671f9e3c847c280e70946451400582bd001e213c34e8fd11ee6187422985cf0b66279c6f740858006199401789cd1c5227240df8fa926e203f47c38b291d16042c0e08fcd03ea3ecc0428f21258a) (ReplayFast.packedGroup 6 0x140088017098a000404e85ef0be60bd405080a3000e003c223800d23920344065803b10de1a1c1f580c4802f004400080a3013a0014262801723920e84068801b1ade0f6c43783ea8037000405180050022131400b91c901961a1c007921100f2003400587d1028a30a40da8011001e000404e80c10146002c089805d08322e8a00bc00500221314006800f0002027405180c10016005c0439375015a01542f880af023a00bc0a2805c802f001400884c50002028c005801b0be2005a00dc01f003a006c00080a30fba03ea00fc00500221314000809d0b26008200ec0050022131400d800f0002027405180c1001603ec02b806f004603a406680ae8037001400884c50002028c00580178fa21b440a280d70002027400b4015801e000404e80c1014600bc015400d802a17ac2f48011001e000404e80a3000e002c00284c50bda1f446a486d1001a18bc306860f05da037c0818017809e03a46c9400d8002028c007862d00de16fc5df800d00f100562f5800f002a17b49a04015802200142624011801e000404e80a1000e12f400893fb0096006400880010146001c00782cf210e0fcc8ea841f01b6005a004c00f0002027400380c10011004600080a3002a032c9288010802b0014000809d002a0c9c4ad92dd0be6028c003800f01420b3c00d83cf018217b41b282a704fe15dc0878105097a048c176801924a203a406385bf23fa17dc00e8039006900760078001013a028c00380c10b2e0354070802f29ae08f455f82e918021e6c02383b7068e07e485b8051089a4c4487b8250802b003c003813b0096004600080a3000e003c04e80a1059e12f40608019210e4754019807a801f002c007819d025e0052007c001013a0284060800f01b6039c05180a9001600140ba8011030603a400a84c50346015442583f101050056000809d0142001c008800f030603a419280c1026a12f408083f10031003e00080a3013a030400780a100161bc400a819d0b5a066c25e8024802b000404e80c1001e1bc4051800700160014946817500220d7400a84c50092007400f807d006e321a00fc001013a0304013401d8002027406080bd00ce042a00ac001013a0284051817500221914946800b242612f42de80e901ad0046000809d01420304054800b000a03fc25e8c71104500060058063002202f4008800100ce4dd400e83f9002a00f4036801f07ca3cd46918f930532033415a85ed01c209fc06985f9018500f6008800100ce4dd400e83f9001600fc0208e9b1d6e3b8466780e900790106008800100ce4dd400e83f90016101c6658e991d6a31e402082990c4a03a4751824f057607e40fd8b7112de4264756844f1dbe30b4774403f802200040339375003a0fe40058ee71d723a746688b9101d23aa41f28d5c8073019c9ba800b00723a6c75b8ee1199e00f675282bb03f2018464f403980ce4dd400584170826101c6658ed51dc63a6475a8041053212f431280e91026213c15d8ea2806b019c9ba800b1dda3b9c75c8e9d19a239e40328405007211bc07a8ef31db612f434380e900d6031c4e38ea9228a47f415d869f1a7a115a00fc11b0312034c2f480d4803b00040088005019601c2000c09b000a130425f83c9144e000400a800727f6215a000c01101c600746bf8000803b001404d84bf01c604242608a27002a004400393fb012603a41b48c7d0016471400e8f5f00da2e3ca05401d8136005408480050982289c00393fb00390056008800b01520054027801f01360fb40508325075218f405e806701d2085408882ad0089007e008801518fa003c67b800b26ea1a1c0d1819f01d2031c06584bd234e059c8fe85d70172133401a85331ebd005600284bf0136004414f80c7001e032c8fe84c50096066c0b380e90ada019c0038049017a33dc2eb80b9003e009c7af80ed0c9e005401ac0890099009e299800e803f001425f809b001e002c299807680230014008801f000e009c04f80350902421c78d92c723b20fe4193803301b6038c19c8c2906ba06042628049008a0a4429980371ed23e0c6e48d3318de0b040964035803e00443788028804f0c4c00fc011000a026c05084bf144e130432083c9114a034406d80e3077e005c05240118022107c4d580430022107c4d580930016006418984bd251a035a008c00f00160044243848b004e02bc03683e5003e408c80c841918b9009e04d822c802300440bd85448023003c00283c70b6a03e405f831f0ffa0cfa007c03d0089002e002800b0022009c0078075013602dc1fc807f097a00d40b18179016500d6007809b00ea004400580b707f210fc014c5330101003e002800e804f0014013800f897e13040078034804f01d40474011800a004404d800f097d004607e800522520b8a002c63f0c8e029c06080a1013612e4002800b011e1204058817101760062004c919012900160088005026618fc06086f10142026c25880a70c8e0064843860b022a0022008c005026618fc06086f1014212e404d80a701ca14cc03440058c7e028425c809b26ea068c008863f0142026c04580e924b6036406d80bd123a186409980c10de2191c30584af000a07cc02981a50c86029c0338595011a044c01f80591eca3e6401384788023022c06d863f0142026c05381330c8e182c9ba84b9000e129401480730c9e)) (q (ReplayFast.packedGroup 4 0x2c00080a3013a030400480af0032031c06c800f000a119c00f80cd010a0844147400d8012031c00880010146001417140098002028c00482130002027405180050022005c26280090d0e03249ba80bd003617bc2f9805b05ea001c0078447001a002c425802d051e00540108023003a3a642038e9a804700840068001002e17bc0028011098a02742f9805b014600249ba80bd000e003c22382f5109600b434380c9051e005400d800b1d6e101c75a401d801a000400b85ef000a0044262809d0be6016c051800926ea02f4003800f088e0bd4425802d0d0e03241478015089e002c00e86a10dd6235c0fd8cc4803b006c0068001002e17bc0028011098a02742f9805b014600249ba80bd000e003c22382f5109600b4437868701920a3c00a800b003a44540908495018247f40748597225a357c6e24021800a004400b82f5000202740518007001e111c262884b005a002400685ef0be6016c9ba80bd0d0e0324147801501d2165c0058e9d1d7233445c88d5d1d51002600d80050022005c2628001013a17bc2f9805b001a003c06080a3001602bc06a8009005e03341108f3b1e6a102460a401d803600140088017098a000404e85ef0be6016c17a80a3000e003c223800d0016034406e80cb0076212c3438467005a02bc14780148037) (q (ReplayFast.packedGroup 2 0x107a001c0110bd600442f68001014617a40068009018e003c04e80c1001600140558019015e000c02d80cd016a0212008c00d0022003c000809d0182028c0058019015e0ed406980150be2035401780e1002e09fc55f85f70061005e006800100120064063800f002a17cc90886e7056a017c4494015801a) (ReplayFast.packedGroup 1 0x2028c003800f0012036c176800901b603640008003000a01bc1f44005801a002406d8001013a030405180050bd6006458f80130052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34832 : (runProg 6 (evenMask 217) (s34832,get4 s34832 0) p34832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h63 h64 h76 h84 h91 h93 h94 h104 h106 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s34832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4207,(R Z7808 u104 104),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R Z5324 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,Z6789,Z1821,Z1821⟩,⟨(R u63 Z2836 63),Z7220,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4499 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5462 u91 91),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2016 71),Z6890,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,Z7336,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z368 71),Z4925,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1215 84),Z5685,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6982 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3547,Z7503,Z3547,Z3547⟩⟩,⟨⟨Z652,Z5049,Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6029,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),Z7088,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3778,(R Z7676 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4248,Z7831,(R u65 Z25 65)⟩,⟨Z882,(R Z5359 u117 117),Z882,Z882⟩,⟨Z1838,(R Z6816 u116 116),Z1838,Z1838⟩,⟨Z2885,(R Z7248 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z291,Z4622,Z291,Z291⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5500 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2055,(R Z6907 u28 28),Z2055,Z2055⟩,⟨Z3375,(R Z7413 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z436,Z4949,Z436,Z436⟩,⟨(R u121 Z1270 121),Z5729,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7019,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3614,(R (R Z7526 u28 28) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5216 u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1689 65),Z6714,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,(R Z7128 u28 28),Z2629,Z2629⟩,⟨Z3809,Z7731,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4306,(R Z7852 u116 116),(R u1 Z41 1)⟩,⟨Z907,Z5397,Z907,Z907⟩,⟨Z1902,(R (R Z6846 u28 28) u116 116),Z1902,Z1902⟩,⟨(R u121 Z2957 121),(R Z7267 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4655,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z5606,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6931,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3446,(R Z7446 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z4986,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5817,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7042,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3661,(R Z7568 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z740 71),Z5255,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,Z6741,Z1735,Z1735⟩,⟨Z2665,(R (R Z7165 u104 104) u116 116),Z2665,Z2665⟩,⟨Z3861,(R (R Z7752 u28 28) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4442,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R Z5435 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u118 Z1956 118),(R Z6872 u116 116),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7286 u104 104),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z334,Z4699,Z334,Z334⟩,⟨Z1182,Z5644,Z1182,Z1182⟩,⟨(R (R u43 Z2215 43) u59 59),Z6956,(R (R u43 Z2215 43) u59 59),(R (R u43 Z2215 43) u59 59)⟩,⟨Z3501,(R Z7469 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5010,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5839 u117 117),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7066 u116 116),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3718,(R Z7621 u116 116),Z3718,Z3718⟩⟩,⟨⟨Z788,(R Z5294 u117 117),Z788,Z788⟩,⟨(R u43 Z1767 43),Z6760,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7199,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3883,Z7778,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4225,(R Z7815 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z5344,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,Z6794,Z1825,Z1825⟩,⟨(R u63 Z2843 63),(R Z7225 u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4522,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1051 93),(R (R Z5484 u91 91) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2022 71),Z6894,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3333,(R Z7355 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z392 1),Z4932,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1223,Z5691,Z1223,Z1223⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6990 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3564,(R Z7507 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z663,Z5196,Z663,Z663⟩,⟨Z1638,Z6097,Z1638,Z1638⟩,⟨(R Z2581 u54 54),Z7096,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3784,(R Z7694 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4271,(R (R Z7835 u104 104) u116 116),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),Z5366,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1853,Z6823,Z1853,Z1853⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7252 u28 28) u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z296,Z4632,Z296,Z296⟩,⟨Z1108,(R Z5506 u91 91),Z1108,Z1108⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6912 u104 104),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3382,(R Z7421 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z452 12),(R Z4955 u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1288,(R Z5734 u117 117),Z1288,Z1288⟩,⟨(R u63 Z2404 63),Z7024,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3619,(R Z7537 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z710 7),Z5235,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z6719,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,(R Z7133 u28 28),Z2651,Z2651⟩,⟨Z3826,(R (R Z7736 u28 28) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4321 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,Z5401,Z917,Z917⟩,⟨(R Z1921 u117 117),(R Z6858 u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7271,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4662,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z5628 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2191 43),Z6938,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3454,(R (R Z7451 u28 28) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4991,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1364 u28 28) u59 59),Z5821,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨Z2454,(R Z7048 u104 104),Z2454,Z2454⟩,⟨Z3670,(R Z7589 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z748 71),Z5263,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1740 106),Z6745,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2671,Z7171,Z2671,Z2671⟩,⟨Z3866,(R Z7756 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4462,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5441 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6877 u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u63 Z3231 63),Z7291,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4704,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,Z5650,Z1197,Z1197⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6960,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3519,Z7473,Z3519,Z3519⟩⟩,⟨⟨(R Z620 u29 29),Z5033,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1553,Z5845,Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z7072 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3735,(R Z7630 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z800,Z5301,Z800,Z800⟩,⟨(R u43 Z1782 43),Z6764,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u126 (R u118 Z2809 118) 126),Z7204,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩,⟨Z3947,(R Z7787 u104 104),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4229,Z7822,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z5348 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,(R Z6801 u104 104),Z1829,Z1829⟩,⟨(R (R Z2872 u117 117) u127 127),Z7230,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z267,Z4535,Z267,Z267⟩,⟨Z1076,(R Z5489 u91 91),Z1076,Z1076⟩,⟨Z2041,Z6898,Z2041,Z2041⟩,⟨Z3341,(R Z7375 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),Z4939,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1227 84),(R Z5698 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2321 u61 61),(R (R Z6996 u28 28) u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3570,Z7515,Z3570,Z3570⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5203,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6341 u116 116),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2586 u54 54),Z7107,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3795,Z7715,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4287,(R (R Z7844 u104 104) u116 116),(R u65 Z33 65)⟩,⟨Z895,Z5370,Z895,Z895⟩,⟨(R Z1868 u116 116),(R Z6837 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2935 57),(R Z7256 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4640,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u118 Z1118 118),Z5592,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6916,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3388,Z7435,Z3388,Z3388⟩⟩,⟨⟨(R u106 Z476 106),(R Z4961 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5740,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u63 Z2411 63),(R Z7030 u104 104),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3635,Z7545,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z719 7),Z5241,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z6725,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,Z7146,Z2657,Z2657⟩,⟨Z3830,(R Z7742 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4351 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),Z5406,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1925,Z6862,Z1925,Z1925⟩,⟨(R u121 Z3046 121),(R Z7276 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4675,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),Z5633,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2198 43),(R Z6944 u116 116),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3470,Z7458,Z3470,Z3470⟩⟩,⟨⟨(R u12 Z551 12),(R Z4998 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u84 Z1435 84),Z5826,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2472,Z7052,Z2472,Z2472⟩,⟨Z3677,(R Z7593 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u12 Z759 12),Z5285,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u106 Z1752 106),Z6751,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2678,Z7188,Z2678,Z2678⟩,⟨Z3875,(R (R Z7762 u28 28) u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4472,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u84 Z1013 84),(R Z5448 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1986 7),Z6882,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R (R Z3237 u59 59) u61 61) 63),(R Z7297 u28 28),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4714 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),Z5658,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2259,(R Z6972 u28 28),Z2259,Z2259⟩,⟨Z3527,Z7483,Z3527,Z3527⟩⟩,⟨⟨(R u93 Z628 93),(R Z5038 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u63 Z1571 63),Z5854,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2518 57),(R Z7077 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,(R Z7641 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z807 u76 76),(R Z5314 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1803,Z6772,Z1803,Z1803⟩,⟨(R u126 (R u118 Z2816 118) 126),Z7208,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩,⟨Z4096,Z7791,Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4243,(R Z7826 u104 104),(R u65 Z21 65)⟩,⟨Z869,Z5355,Z869,Z869⟩,⟨Z1834,Z6806,Z1834,Z1834⟩,⟨(R Z2876 u127 127),Z7244,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z271,Z4544,Z271,Z271⟩,⟨Z1088,(R Z5494 u91 91),Z1088,Z1088⟩,⟨Z2047,Z6903,Z2047,Z2047⟩,⟨Z3357,Z7404,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z427 65),Z4945,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5703 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2339,(R Z7007 u116 116),Z2339,Z2339⟩,⟨Z3577,Z7521,Z3577,Z3577⟩⟩,⟨⟨Z689,(R Z5210 u91 91),Z689,Z689⟩,⟨Z1659,(R Z6677 u104 104),Z1659,Z1659⟩,⟨Z2619,Z7121,Z2619,Z2619⟩,⟨Z3803,(R (R Z7725 u104 104) u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4299 u117 117),(R (R Z7848 u104 104) u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),Z5392,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1879,(R Z6842 u28 28),Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z7262,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4650,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),Z5596,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u106 Z2166 106),Z6924,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3437,(R Z7442 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u106 Z486 106),Z4979,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1328,Z5745,Z1328,Z1328⟩,⟨Z2429,Z7038,Z2429,Z2429⟩,⟨Z3645,(R Z7558 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z725 7),Z5251,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1718,Z6731,Z1718,Z1718⟩,⟨(R Z2661 u116 116),Z7155,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3854,(R Z7747 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4364 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),(R Z5412 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6866,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z7280,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4686,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z5638,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u43 Z2210 43) u59 59),(R Z6949 u28 28),(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3489,Z7465,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z559 12),Z5006,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u93 Z1485 93),(R Z5832 u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7058 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3691,Z7601,Z3691,Z3691⟩⟩,⟨⟨(R u12 Z776 12),Z5289,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u106 Z1756 106),Z6756,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2691 u20 20),Z7194,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3879,Z7769,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4491,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5452 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6886,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3321,(R Z7305 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z362 71),Z4722,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1209 84),Z5680,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u106 Z2279 106),(R Z6977 u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3533,(R Z7491 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u93 Z635 93),(R Z5043 u117 117),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1582 93),(R Z5864 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2541 121),Z7082,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3762,Z7659,Z3762,Z3762⟩⟩,⟨⟨(R u1 Z814 1),(R Z5320 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u107 107),Z6784,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2826,Z7214,Z2826,Z2826⟩,⟨Z4191,Z7800,Z4191,Z4191⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4210,(R Z7809 u104 104),(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R Z5325 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,Z6790,Z1822,Z1822⟩,⟨(R u63 Z2839 63),(R Z7222 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4502,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5481 u91 91),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z6891 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3327,Z7337,Z3327,Z3327⟩⟩,⟨⟨(R Z386 u104 104),Z4926,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1217,Z5687,Z1217,Z1217⟩,⟨Z2295,Z6985,Z2295,Z2295⟩,⟨Z3550,Z7504,Z3550,Z3550⟩⟩,⟨⟨Z653,(R Z5052 u117 117),Z653,Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6033,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z7089,Z2560,Z2560⟩,⟨Z3780,(R Z7685 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4254 u91 91),(R Z7832 u116 116),(R u65 Z26 65)⟩,⟨Z883,Z5360,Z883,Z883⟩,⟨Z1840,Z6817,Z1840,Z1840⟩,⟨Z2888,(R Z7249 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z293,Z4623,Z293,Z293⟩,⟨Z1103,(R Z5501 u91 91),Z1103,Z1103⟩,⟨Z2056,Z6909,Z2056,Z2056⟩,⟨Z3376,Z7416,Z3376,Z3376⟩⟩,⟨⟨Z440,Z4950,Z440,Z440⟩,⟨(R u121 Z1271 121),Z5730,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2347 u125 125),(R Z7020 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3615,(R Z7527 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5218 u91 91) u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1692 65),Z6715,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R Z7129 u28 28),Z2632,Z2632⟩,⟨Z3823,(R Z7732 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4307,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,Z5398,Z909,Z909⟩,⟨Z1908,(R Z6847 u28 28),Z1908,Z1908⟩,⟨(R u121 Z2961 121),Z7268,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4656,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z5625,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6932,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3447,(R Z7447 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4987 u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1352,Z5818,Z1352,Z1352⟩,⟨(R Z2451 u127 127),(R Z7043 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3663,(R Z7578 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z742 71),Z5256,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1736 u42 42),Z6742,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2667,(R Z7166 u104 104),Z2667,Z2667⟩,⟨Z3862,(R Z7753 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4447,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),(R Z5436 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1957,(R Z6874 u104 104),Z1957,Z1957⟩,⟨(R (R Z3121 u116 116) u122 122),Z7287,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4700,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,Z5645,Z1184,Z1184⟩,⟨Z2242,(R Z6957 u116 116),Z2242,Z2242⟩,⟨Z3505,Z7470,Z3505,Z3505⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5029,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5840,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7069,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3719,(R Z7624 u104 104),Z3719,Z3719⟩⟩,⟨⟨Z794,Z5295,Z794,Z794⟩,⟨Z1771,Z6761,Z1771,Z1771⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7200 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3884,Z7779,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4226,(R Z7817 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z5345,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1826,Z6795,Z1826,Z1826⟩,⟨Z2848,Z7226,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4524,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1054 93),(R Z5485 u91 91),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2023 71),Z6895,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,(R (R Z7357 u28 28) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z398 1),(R Z4933 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,Z5693,Z1224,Z1224⟩,⟨(R (R Z2318 u46 46) u61 61),Z6991,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3566,(R Z7510 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5197,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1640,Z6313,Z1640,Z1640⟩,⟨(R Z2582 u54 54),(R Z7097 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3786,Z7698,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4283,(R Z7840 u116 116),(R u65 Z30 65)⟩,⟨(R u84 Z891 84),Z5367,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1859,Z6831,Z1859,Z1859⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7253 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z297,(R Z4634 u117 117),Z297,Z297⟩,⟨(R u118 Z1109 118),Z5587,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z6913,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3384,Z7422,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z454 12),(R Z4958 u91 91),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5735,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z7025 u116 116),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3620,Z7539,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z713 7),Z5236,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z6720,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,(R Z7134 u28 28),Z2652,Z2652⟩,⟨Z3827,(R Z7737 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4322 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,Z5403,Z932,Z932⟩,⟨(R Z1922 u117 117),Z6859,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7273 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4664,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5629,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2193 43),Z6939,(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨Z3456,(R Z7452 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z547 12),Z4995,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1365 u28 28) u59 59),Z5823,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨Z2459,Z7049,Z2459,Z2459⟩,⟨Z3671,(R Z7590 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z749 71),(R Z5264 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 Z1743 106),(R Z6746 u116 116),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2672,(R Z7172 u116 116),Z2672,Z2672⟩,⟨Z3868,(R (R Z7759 u28 28) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4463,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5443 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1977,Z6878,Z1977,Z1977⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z7292 u116 116),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4709 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1198,Z5655,Z1198,Z1198⟩,⟨(R u43 Z2250 43),(R Z6961 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3521,(R Z7480 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z621,Z5034,Z621,Z621⟩,⟨(R u63 Z1560 63),(R Z5847 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2512 57),Z7074,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3737,Z7631,Z3737,Z3737⟩⟩,⟨⟨Z804,Z5305,Z804,Z804⟩,⟨Z1788,Z6767,Z1788,Z1788⟩,⟨(R u126 (R u118 Z2812 118) 126),(R Z7205 u28 28),(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩,⟨(R Z4062 u91 91),(R Z7788 u104 104),(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4231,(R Z7823 u104 104),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z5349,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,Z6803,Z1830,Z1830⟩,⟨(R (R Z2873 u117 117) u127 127),Z7240,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z268,Z4536,Z268,Z268⟩,⟨Z1077,(R (R Z5490 u91 91) u117 117),Z1077,Z1077⟩,⟨Z2042,(R Z6899 u116 116),Z2042,Z2042⟩,⟨Z3351,(R (R Z7390 u104 104) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),Z4940,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1228,Z5699,Z1228,Z1228⟩,⟨Z2332,(R Z6998 u28 28),Z2332,Z2332⟩,⟨Z3572,(R Z7517 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z679,(R Z5204 u117 117),Z679,Z679⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6409 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u118 Z2605 118),Z7112,(R u118 Z2605 118),(R u118 Z2605 118)⟩,⟨Z3799,(R Z7716 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4288,(R Z7845 u104 104),(R u65 Z34 65)⟩,⟨Z897,Z5371,Z897,Z897⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6839 u28 28),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2936 57),Z7257,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4642,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u118 Z1121 118),Z5593,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u121 Z2126 121),Z6919,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,Z7436,Z3390,Z3390⟩⟩,⟨⟨Z483,(R (R Z4962 u91 91) u117 117),Z483,Z483⟩,⟨Z1316,Z5741,Z1316,Z1316⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z7034 u116 116),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3641,Z7549,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z720 7),(R Z5243 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z6726 u104 104),Z1706,Z1706⟩,⟨Z2658,(R Z7147 u104 104),Z2658,Z2658⟩,⟨Z3833,(R (R Z7743 u28 28) u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4352 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),(R Z5408 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1928,Z6863,Z1928,Z1928⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7277,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4679 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5634 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2202 43),Z6946,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3471,Z7460,Z3471,Z3471⟩⟩,⟨⟨(R u12 Z553 12),Z4999,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u84 Z1438 84),(R Z5828 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7053,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3679,(R Z7594 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R u12 Z770 12),Z5286,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u106 Z1753 106),Z6753,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2680,Z7189,Z2680,Z2680⟩,⟨Z3876,(R Z7763 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4482,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1017 84),(R Z5449 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1987 7),(R Z6883 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3317,Z7299,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z343 7),(R Z4715 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1206,(R Z5659 u117 117),Z1206,Z1206⟩,⟨(R u12 Z2260 12),Z6974,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3528,(R Z7484 u116 116),Z3528,Z3528⟩⟩,⟨⟨Z629,Z5039,Z629,Z629⟩,⟨(R u63 Z1572 63),Z5855,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u57 Z2524 57),Z7078,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3758,(R (R Z7647 u28 28) u104 104),Z3758,Z3758⟩⟩,⟨⟨(R Z809 u76 76),(R Z5315 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1813 u107 107),(R Z6774 u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 (R u118 Z2818 118) 126),(R Z7210 u104 104),(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩,⟨Z4103,(R Z7792 u116 116),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4245,Z7827,(R u65 Z22 65)⟩,⟨Z871,Z5356,Z871,Z871⟩,⟨Z1835,(R Z6808 u28 28),Z1835,Z1835⟩,⟨(R (R Z2877 u117 117) u127 127),Z7245,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z287,Z4546,Z287,Z287⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5495 u91 91) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2052,Z6904,Z2052,Z2052⟩,⟨Z3359,(R Z7406 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z428 65),Z4946,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),Z5705,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7010,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3579,(R Z7523 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z700 u110 110),(R Z5211 u91 91),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1663 1),Z6705,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,(R Z7123 u104 104),Z2620,Z2620⟩,⟨Z3805,(R Z7728 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4300 u117 117),(R Z7849 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R Z5393 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1893,(R (R Z6843 u28 28) u104 104),Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z7263 u116 116),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4651,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z5600,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 Z2171 106),Z6925,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3441,Z7443,Z3441,Z3441⟩⟩,⟨⟨(R Z487 u76 76),Z4983,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5747 u117 117),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2431,Z7039,Z2431,Z2431⟩,⟨Z3649,(R (R Z7559 u104 104) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z733 71),Z5252,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,Z6732,Z1724,Z1724⟩,⟨(R Z2662 u116 116),(R Z7156 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3858,(R Z7748 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4421,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),(R Z5413 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6867 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z7283 u104 104),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4688,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z5639 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u43 Z2212 43) u59 59),Z6952,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3491,(R Z7466 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z561 12),Z5007,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u93 Z1487 93),(R Z5833 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2487,Z7060,Z2487,Z2487⟩,⟨Z3692,(R Z7603 u116 116),Z3692,Z3692⟩⟩,⟨⟨(R u12 Z777 12),Z5290,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u106 Z1758 106),Z6757,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2731,Z7195,Z2731,Z2731⟩,⟨Z3880,(R Z7771 u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4494,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5456 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1995 7),Z6887,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3322,(R Z7322 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z363 71),Z4723,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,Z5681,Z1210,Z1210⟩,⟨(R u106 Z2280 106),Z6979,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3534,(R Z7496 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u93 Z641 93),Z5044,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5866,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2542 121),Z7083,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,Z7661,Z3763,Z3763⟩⟩,⟨⟨(R u1 Z817 1),(R Z5321 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u107 107),Z6785,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2827 63),Z7216,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R Z4196 u91 91),(R Z7801 u116 116),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4212,(R (R Z7810 u104 104) u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z830 1),Z5340,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1823,(R Z6791 u116 116),Z1823,Z1823⟩,⟨(R u63 Z2840 63),Z7223,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4503,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1048 u29 29),(R Z5482 u91 91),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u71 Z2019 71),Z6892,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3328,(R Z7338 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z387,Z4930,Z387,Z387⟩,⟨(R u84 Z1219 84),(R Z5689 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2310,Z6986,Z2310,Z2310⟩,⟨Z3551,Z7505,Z3551,Z3551⟩⟩,⟨⟨Z654,Z5054,Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6061 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2564,(R Z7090 u104 104),Z2564,Z2564⟩,⟨Z3782,(R (R Z7692 u28 28) u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4266,(R Z7833 u104 104),(R u65 Z27 65)⟩,⟨Z884,Z5361,Z884,Z884⟩,⟨Z1846,Z6818,Z1846,Z1846⟩,⟨Z2897,(R Z7250 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z294,Z4628,Z294,Z294⟩,⟨Z1105,(R (R Z5503 u91 91) u117 117),Z1105,Z1105⟩,⟨Z2083,Z6910,Z2083,Z2083⟩,⟨Z3378,(R Z7418 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z443 12),(R Z4953 u91 91),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5732,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2401,Z7021,Z2401,Z2401⟩,⟨Z3616,(R Z7528 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z705,(R Z5219 u91 91),Z705,Z705⟩,⟨(R u65 Z1694 65),Z6716,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u59 59),(R Z7130 u28 28),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3824,(R Z7733 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4308,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z910,(R Z5399 u117 117),Z910,Z910⟩,⟨Z1919,Z6856,Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z7269,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4658 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z5626,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6934,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3449,(R (R Z7448 u28 28) u104 104),Z3449,Z3449⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4988,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1358,(R Z5819 u117 117),Z1358,Z1358⟩,⟨(R (R Z2452 u107 107) u127 127),Z7046,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3665,Z7581,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z745 71),Z5261,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1738 u42 42),(R Z6743 u104 104),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2668,(R Z7168 u116 116),Z2668,Z2668⟩,⟨Z3863,(R (R Z7754 u28 28) u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4451,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5439 u91 91) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u118 Z1960 118),(R Z6875 u104 104),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7288 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4702,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1191,(R Z5647 u117 117),Z1191,Z1191⟩,⟨(R u43 Z2247 43),Z6958,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3506,Z7471,Z3506,Z3506⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5030,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5841,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z7070,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3722,(R (R Z7625 u104 104) u116 116),Z3722,Z3722⟩⟩,⟨⟨Z798,Z5296,Z798,Z798⟩,⟨(R u43 Z1773 43),(R Z6762 u116 116),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7201,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3885,(R Z7780 u116 116),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4227,(R Z7818 u104 104),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z5346,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,(R Z6796 u28 28),Z1827,Z1827⟩,⟨Z2857,Z7227,Z2857,Z2857⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4531,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1060 93),(R Z5486 u91 91),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2032,(R Z6896 u104 104),Z2032,Z2032⟩,⟨Z3337,(R Z7359 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z402 1),Z4934,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1225 84),Z5695,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6993 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3568,(R Z7512 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5201,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1649,(R Z6329 u104 104),Z1649,Z1649⟩,⟨Z2584,Z7100,Z2584,Z2584⟩,⟨Z3787,Z7701,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4285,Z7841,(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z5368,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6832,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u118 Z2908 118),(R Z7254 u28 28),(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨Z298,(R Z4635 u117 117),Z298,Z298⟩,⟨(R u118 Z1112 118),Z5590,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6914,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3385,Z7427,Z3385,Z3385⟩⟩,⟨⟨Z472,(R Z4959 u91 91),Z472,Z472⟩,⟨(R (R Z1311 u28 28) u30 30),Z5736,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u43 Z2408 43),Z7026,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3632,(R Z7541 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z714 7),Z5239,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z6723,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,(R (R Z7135 u28 28) u116 116),Z2655,Z2655⟩,⟨Z3828,(R (R Z7739 u28 28) u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4342 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),(R Z5404 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1923 u117 117),Z6860,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7274,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4666,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z5630,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2194 43),Z6940,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3458,(R Z7456 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z548 12),Z4996,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u84 Z1431 84),(R Z5824 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2461,Z7050,Z2461,Z2461⟩,⟨Z3674,(R Z7591 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u71 Z751 71),Z5265,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1746 106),Z6748,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2674,Z7173,Z2674,Z2674⟩,⟨Z3873,(R (R Z7760 u28 28) u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4464,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5446 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1981 7),(R Z6879 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7294,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4711 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1202,Z5656,Z1202,Z1202⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6965,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3522,(R (R Z7481 u104 104) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R Z625 u29 29),Z5036,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u63 Z1562 63),(R Z5848 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u57 Z2515 57),Z7075,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3738,(R Z7632 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R Z805 u76 76),(R Z5308 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1794,(R Z6769 u28 28),Z1794,Z1794⟩,⟨(R u126 (R u118 Z2813 118) 126),Z7206,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩,⟨Z4074,(R (R Z7789 u104 104) u116 116),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4235,(R Z7824 u104 104),(R u65 Z19 65)⟩,⟨Z859,Z5350,Z859,Z859⟩,⟨Z1831,(R Z6804 u116 116),Z1831,Z1831⟩,⟨(R Z2874 u117 117),Z7241,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z269,(R Z4539 u117 117),Z269,Z269⟩,⟨Z1079,(R Z5491 u91 91),Z1079,Z1079⟩,⟨Z2044,Z6900,Z2044,Z2044⟩,⟨Z3352,Z7400,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),Z4941,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1232,Z5700,Z1232,Z1232⟩,⟨Z2334,Z7003,Z2334,Z2334⟩,⟨Z3574,Z7519,Z3574,Z3574⟩⟩,⟨⟨Z680,Z5205,Z680,Z680⟩,⟨(R Z1657 u128 128),(R (R Z6549 u28 28) u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7113 u104 104),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3800,(R Z7723 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z35,Z4291,(R (R Z7846 u104 104) u116 116),Z35⟩,⟨Z899,Z5390,Z899,Z899⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6840 u28 28),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),Z7258,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4644,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1123 u94 94),(R Z5594 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),Z6920,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3433,Z7437,Z3433,Z3433⟩⟩,⟨⟨(R u106 Z484 106),(R Z4963 u91 91),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1317,(R Z5743 u117 117),Z1317,Z1317⟩,⟨(R u63 (R u43 Z2418 43) 63),(R Z7036 u116 116),(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3642,(R Z7550 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z722 7),Z5245,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z6728,Z1712,Z1712⟩,⟨Z2659,(R Z7153 u104 104),Z2659,Z2659⟩,⟨Z3835,(R Z7745 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4359 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,Z5409,Z943,Z943⟩,⟨Z1931,(R Z6864 u104 104),Z1931,Z1931⟩,⟨Z3071,(R Z7278 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R Z4680 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z5635,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2204 43),Z6947,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3472,Z7461,Z3472,Z3472⟩⟩,⟨⟨(R u12 Z555 12),Z5000,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5829,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7055,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3689,(R (R Z7595 u28 28) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u12 Z771 12),Z5287,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1754,(R Z6754 u28 28),Z1754,Z1754⟩,⟨Z2683,(R Z7192 u28 28),Z2683,Z2683⟩,⟨Z3877,(R Z7765 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4486,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5450 u91 91) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1990 7),Z6884,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3318,Z7300,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z344 7),(R Z4716 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),Z5660,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u12 Z2261 12),Z6975,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3530,(R Z7486 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u93 Z631 93),Z5040,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1574 u29 29),(R Z5858 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2525 57),Z7079,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3759,(R Z7648 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R Z810 u76 76),(R Z5316 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1814,(R Z6777 u116 116),Z1814,Z1814⟩,⟨(R u118 (R Z2821 u117 117) 118),Z7211,(R u118 (R Z2821 u117 117) 118),(R u118 (R Z2821 u117 117) 118)⟩,⟨Z4114,(R Z7796 u116 116),Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4246,(R Z7828 u116 116),(R u65 Z23 65)⟩,⟨Z873,Z5357,Z873,Z873⟩,⟨Z1836,Z6811,Z1836,Z1836⟩,⟨Z2878,(R Z7246 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z288,Z4548,Z288,Z288⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5496 u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2053,Z6905,Z2053,Z2053⟩,⟨Z3372,(R Z7409 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z430 65),Z4947,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),Z5725,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7013,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3611,(R Z7524 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5214 u91 91),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R Z6709 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,(R Z7126 u116 116),Z2623,Z2623⟩,⟨Z3806,Z7729,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4302,Z7850,(R u1 Z39 1)⟩,⟨(R u84 Z905 84),Z5394,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1897,(R Z6844 u28 28),Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z7265,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4652,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),Z5602,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2177 106),Z6926,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3443,(R Z7444 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z499 12),Z4984,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5748 u117 117),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7040,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3651,(R Z7564 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z736 71),Z5253,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1731,Z6733,Z1731,Z1731⟩,⟨(R Z2663 u116 116),Z7157,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3859,(R (R Z7749 u28 28) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z88,Z4422,Z88,Z88⟩,⟨(R Z969 u91 91),Z5415,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6868,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3107,(R Z7284 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z332 71),(R Z4695 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5640,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u43 Z2213 43) u59 59),Z6953,(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨Z3498,Z7467,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z564 12),(R Z5008 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u93 Z1490 93),Z5835,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z7061,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3696,(R Z7613 u104 104),Z3696,Z3696⟩⟩,⟨⟨Z782,Z5292,Z782,Z782⟩,⟨Z1761,Z6758,Z1761,Z1761⟩,⟨Z2735,(R Z7197 u104 104),Z2735,Z2735⟩,⟨Z3881,(R Z7774 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z194,Z4495,Z194,Z194⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5457 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1996 7),Z6888,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3323,(R Z7330 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z365 71),Z4724,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1212,(R Z5683 u117 117),Z1212,Z1212⟩,⟨(R u106 Z2282 106),(R Z6980 u116 116),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3545,Z7501,Z3545,Z3545⟩⟩,⟨⟨(R u93 Z644 93),Z5045,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1606,(R Z5869 u117 117),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z7084,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3775,(R Z7673 u104 104),Z3775,Z3775⟩⟩,⟨⟨(R u1 Z819 1),(R Z5322 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1818,Z6786,Z1818,Z1818⟩,⟨(R u63 Z2830 63),(R Z7217 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4203,(R Z7803 u104 104),Z4203,Z4203⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4223,(R Z7813 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z5341,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1824,Z6792,Z1824,Z1824⟩,⟨(R u63 Z2842 63),Z7224,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4506,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u29 29),(R Z5483 u91 91),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2021 71),Z6893,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3331,(R Z7354 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z389 1),Z4931,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1221 84),Z5690,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2313,(R Z6987 u104 104),Z2313,Z2313⟩,⟨Z3563,Z7506,Z3563,Z3563⟩⟩,⟨⟨Z657,(R Z5193 u91 91),Z657,Z657⟩,⟨Z1637,(R Z6081 u104 104),Z1637,Z1637⟩,⟨Z2576,Z7094,Z2576,Z2576⟩,⟨Z3783,(R Z7693 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4267,(R Z7834 u104 104),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),Z5365,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1848,Z6822,Z1848,Z1848⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7251 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z295,Z4631,Z295,Z295⟩,⟨(R u118 Z1106 118),(R (R Z5504 u91 91) u117 117),(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6911,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3380,Z7420,Z3380,Z3380⟩⟩,⟨⟨Z446,(R Z4954 u91 91),Z446,Z446⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5733,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u43 Z2402 43),(R Z7022 u104 104),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3617,(R Z7530 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z707 7),(R Z5220 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z6717,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u59 59),(R (R Z7132 u28 28) u104 104),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3825,(R Z7734 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4318 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,Z5400,Z915,Z915⟩,⟨(R Z1920 u117 117),Z6857,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),(R Z7270 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4659 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z5627,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6936 u28 28),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3452,(R Z7449 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4989,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1363 u28 28) u59 59),Z5820,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7047,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3666,(R Z7588 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z746 71),Z5262,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,Z6744,Z1739,Z1739⟩,⟨Z2669,(R Z7170 u116 116),Z2669,Z2669⟩,⟨Z3864,(R Z7755 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4461,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5440 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u118 Z1969 118),(R (R Z6876 u104 104) u116 116),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7290 u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4703,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,(R Z5648 u117 117),Z1196,Z1196⟩,⟨(R u43 Z2248 43),Z6959,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3517,(R Z7472 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z599,Z5031,Z599,Z599⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5843 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2507,Z7071,Z2507,Z2507⟩,⟨Z3733,(R Z7626 u104 104),Z3733,Z3733⟩⟩,⟨⟨Z799,Z5298,Z799,Z799⟩,⟨(R u43 Z1779 43),Z6763,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7203,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3886,Z7783,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4228,Z7820,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z5347,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,Z6799,Z1828,Z1828⟩,⟨Z2858,(R Z7228 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z247,Z4532,Z247,Z247⟩,⟨(R Z1072 u117 117),(R Z5488 u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2038,Z6897,Z2038,Z2038⟩,⟨Z3339,(R Z7372 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z415 65),Z4935,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1226 84),Z5696,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6995 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3569,Z7513,Z3569,Z3569⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5202,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6337,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2585 u54 54),Z7106,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3789,(R Z7703 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4286,(R Z7843 u104 104),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),(R Z5369 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6834 u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z7255 u28 28) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),Z4639,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1114,Z5591,Z1114,Z1114⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6915 u116 116),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3386,Z7428,Z3386,Z3386⟩⟩,⟨⟨(R u106 Z473 106),(R Z4960 u91 91),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1312 u28 28),Z5738,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u63 Z2409 63),(R Z7028 u104 104),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3633,(R Z7544 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z716 7),Z5240,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z6724,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,(R Z7136 u28 28),Z2656,Z2656⟩,⟨Z3829,(R Z7741 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4350 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),Z5405,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,(R Z6861 u116 116),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7275,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4668,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z5632,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2196 43),(R Z6941 u104 104),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3469,Z7457,Z3469,Z3469⟩⟩,⟨⟨(R u12 Z550 12),Z4997,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1433,Z5825,Z1433,Z1433⟩,⟨Z2463,(R Z7051 u116 116),Z2463,Z2463⟩,⟨Z3675,(R (R Z7592 u28 28) u104 104),Z3675,Z3675⟩⟩,⟨⟨Z758,Z5266,Z758,Z758⟩,⟨(R u106 Z1749 106),Z6749,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2677,Z7175,Z2677,Z2677⟩,⟨Z3874,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z141,Z4470,Z141,Z141⟩,⟨(R u84 Z1010 84),(R Z5447 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1984 7),(R Z6881 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7295,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4712 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),Z5657,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6971,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3524,(R Z7482 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z626,Z5037,Z626,Z626⟩,⟨(R u63 Z1563 63),Z5850,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2516 57),Z7076,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3739,Z7636,Z3739,Z3739⟩⟩,⟨⟨(R Z806 u76 76),Z5310,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1797,Z6771,Z1797,Z1797⟩,⟨(R u126 (R u118 Z2815 118) 126),Z7207,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩,⟨Z4094,(R Z7790 u104 104),Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4239 u117 117),(R (R Z7825 u104 104) u116 116),(R u65 Z20 65)⟩,⟨Z864,Z5352,Z864,Z864⟩,⟨Z1832,Z6805,Z1832,Z1832⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7243 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z270,Z4543,Z270,Z270⟩,⟨Z1082,(R Z5492 u91 91),Z1082,Z1082⟩,⟨Z2045,Z6902,Z2045,Z2045⟩,⟨Z3353,(R Z7401 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),Z4944,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R Z5702 u117 117),Z1235,Z1235⟩,⟨Z2336,Z7005,Z2336,Z2336⟩,⟨Z3575,(R Z7520 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z683,Z5206,Z683,Z683⟩,⟨(R (R Z1658 u94 94) u128 128),Z6661,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2613,(R Z7116 u116 116),Z2613,Z2613⟩,⟨Z3801,(R Z7724 u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4295,(R Z7847 u104 104),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),Z5391,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,(R Z6841 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z7261,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4649,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,Z5595,Z1129,Z1129⟩,⟨(R u106 Z2164 106),(R Z6922 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3434,(R Z7439 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u106 Z485 106),(R Z4964 u91 91),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1322,Z5744,Z1322,Z1322⟩,⟨(R u63 (R u43 Z2420 43) 63),Z7037,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,⟨Z3644,Z7554,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z723 7),Z5247,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1715,(R Z6729 u116 116),Z1715,Z1715⟩,⟨(R Z2660 u116 116),Z7154,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3837,(R (R Z7746 u28 28) u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4362 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z944 84),Z5410,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1937,Z6865,Z1937,Z1937⟩,⟨(R (R Z3092 u59 59) u64 64),Z7279,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4683,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z5636,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2207 43),Z6948,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3475,(R Z7463 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u12 Z557 12),Z5005,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u93 Z1484 93),Z5830,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7056,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3690,(R Z7596 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z774,(R Z5288 u117 117),Z774,Z774⟩,⟨(R u106 Z1755 106),Z6755,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2689 u20 20),Z7193,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3878,(R (R Z7768 u28 28) u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4490,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5451 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6885,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3319,Z7301,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z361 71),Z4721,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1208 u20 20),Z5661,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u12 Z2262 12),Z6976,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3531,(R Z7488 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z632,Z5042,Z632,Z632⟩,⟨(R u93 Z1581 93),Z5860,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2535 121),(R Z7080 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3760,(R Z7649 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z811,(R Z5319 u91 91),Z811,Z811⟩,⟨(R Z1815 u107 107),(R Z6783 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2825,(R Z7213 u116 116),Z2825,Z2825⟩,⟨Z4116,(R Z7798 u104 104),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4247,(R Z7830 u116 116),(R u65 Z24 65)⟩,⟨Z881,Z5358,Z881,Z881⟩,⟨Z1837,Z6812,Z1837,Z1837⟩,⟨Z2884,Z7247,Z2884,Z2884⟩⟩,⟨⟨Z290,Z4621,Z290,Z290⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5497 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2054,Z6906,Z2054,Z2054⟩,⟨Z3373,Z7410,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),(R Z4948 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5728 u117 117),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7016,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3613,(R Z7525 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5215 u91 91),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),Z6713,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2626,Z7127,Z2626,Z2626⟩,⟨Z3808,(R Z7730 u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4303,(R Z7851 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),Z5395,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1899,(R Z6845 u28 28),Z1899,Z1899⟩,⟨(R u121 Z2956 121),Z7266,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4654,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z5604 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6930 u116 116),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3445,(R Z7445 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z4985,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5750,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2449 u107 107),Z7041,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3656,(R Z7566 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z739 71),(R Z5254 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1734 u42 42),(R Z6738 u28 28),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2664 u116 116),(R Z7158 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3860,(R Z7751 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4423,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),(R Z5431 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6869 u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7285 u104 104) u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4696 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),Z5641,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u43 Z2214 43) u59 59),(R Z6954 u104 104),(R (R u43 Z2214 43) u59 59),(R (R u43 Z2214 43) u59 59)⟩,⟨Z3500,Z7468,Z3500,Z3500⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5009,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5838,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7063 u104 104),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3716,Z7615,Z3716,Z3716⟩⟩,⟨⟨Z787,Z5293,Z787,Z787⟩,⟨Z1765,(R Z6759 u104 104),Z1765,Z1765⟩,⟨Z2738,Z7198,Z2738,Z2738⟩,⟨Z3882,(R Z7777 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4498 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5458 u91 91),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6889,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3325,Z7335,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z366 71),Z4924,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1213 84),Z5684,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2285,Z6981,Z2285,Z2285⟩,⟨Z3546,(R Z7502 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z647,Z5048,Z647,Z647⟩,⟨Z1614,Z6017,Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z7085 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3776,Z7675,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5323 u91 91) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1819,(R Z6788 u104 104),Z1819,Z1819⟩,⟨(R u63 Z2833 63),Z7218,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4206,(R Z7806 u116 116),Z4206,Z4206⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34832 ok34832)
