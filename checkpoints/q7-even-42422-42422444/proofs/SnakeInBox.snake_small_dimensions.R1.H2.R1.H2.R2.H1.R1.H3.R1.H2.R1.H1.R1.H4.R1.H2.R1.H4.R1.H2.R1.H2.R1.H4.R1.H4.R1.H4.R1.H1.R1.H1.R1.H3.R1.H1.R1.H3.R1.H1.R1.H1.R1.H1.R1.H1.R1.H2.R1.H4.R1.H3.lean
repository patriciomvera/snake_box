import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s22594 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116998268757737526) (lf 90117) (lf 90117)) (node (lf 101166211170440) (lf 138000118562858) (lf 101166211170440) (lf 101166211170440)) (lf 5704933395) (lf 3309867)) (node (node (lf 80999653353768227677749252) (lf 8412670166292385923136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030849709) (lf 8781325793804024987656) (lf 132503030849709) (lf 132503030849709)) (lf 57731139018789) (lf 8412526029114077249560)) (node (node (lf 7822122132367603810436) (lf 1080983764853407834) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362592311) (lf 7231979450987862016036) (lf 4362592311) (lf 4362592311)) (lf 110620845065368920025317422) (lf 9150422815860589019164)) (node (node (lf 1564831) (lf 137998642167828) (lf 1564831) (lf 1564831)) (lf 15503777987) (lf 2056411) (lf 9150566939844758159404))) (node (node (node (lf 1335443) (lf 1080980466318344246) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 138002266783818) (lf 1417261) (lf 1417261)) (lf 46734747664404) (lf 3277145)) (node (node (lf 1433735) (lf 1035940071326974024) (lf 1433735) (lf 1433735)) (node (lf 12550840499) (lf 882780299661443080) (lf 12550840499) (lf 12550840499)) (lf 57731273252903) (lf 918817891968155672)) (node (node (lf 13745439023113) (lf 1130493675550572552) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389105) (lf 8781505956480817807402) (lf 106115691389105) (lf 106115691389105)) (lf 16175177905) (lf 954848890023739420)) (node (node (lf 3422904355) (lf 1130494776270176282) (lf 3422904355) (lf 3422904355)) (lf 58829040083011) (lf 3219847) (lf 1116991671687888948))) (node (node (node (lf 10000343173) (lf 864793390150582330) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 138001863393348) (lf 1433647) (lf 1433647)) (lf 48933972287513) (lf 4832280583)) (node (node (lf 10403094675) (lf 1117018059967332424) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 7010429357724455305228) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 9076870067985174806694) (lf 9150566928849641881624)) (node (node (lf 50031738740763) (lf 1103463281961631756) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 891817186803892286) (lf 14161600707) (lf 14161600707)) (lf 2023635) (lf 8486313016404165951532)) (node (node (lf 125905692565667) (lf 1130500274499485732) (lf 125905692565667) (lf 125905692565667)) (lf 5167988804) (lf 3293453) (lf 1080962874132201524))) (node (node (node (lf 1630343) (lf 1026922976736215098) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 138004682096728) (lf 12819226795) (lf 12819226795)) (lf 137453651968154) (lf 6641530511643681980440)) (node (node (lf 86321931657363) (lf 8855473095452583051340) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638576050203) (lf 828753600833699860) (lf 34638576050203) (lf 34638576050203)) (lf 60480320978986) (lf 7822230220953321111580)) (node (node (lf 15944663597068) (lf 137998105296908) (lf 15944663597068) (lf 15944663597068)) (lf 117111747289221) (lf 8121147447) (lf 9150449846254446313516)) (node (node (lf 15503515811) (lf 1103490771497566246) (lf 15503515811) (lf 15503515811)) (lf 6375989319) (lf 3195163) (lf 9150611980239078457396)))) (node (node (node (node (lf 286731) (lf 125351037042742) (lf 286731) (lf 286731)) (node (lf 32438747504683) (lf 1130507971886301232) (lf 32438747504683) (lf 32438747504683)) (lf 14295916691) (lf 3309873)) (node (node (lf 112710479093893) (lf 981890278997311552) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686381) (lf 765686709349597192) (lf 16174686381) (lf 16174686381)) (lf 57181383196708) (lf 864774695634255896)) (node (node (lf 7822230220957885309060) (lf 8855473108646722584676) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115691405487) (lf 855785095410728998) (lf 106115691405487) (lf 106115691405487)) (lf 131957436235950) (lf 1026906483658915868)) (node (node (lf 1302685) (lf 1130488178931875862) (lf 1302685) (lf 1302685)) (lf 57729259987013) (lf 16779215084) (lf 9150611975841031946284))) (node (node (node (lf 1089541) (lf 125351439925302) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 134706147819630) (lf 26941055082509) (lf 26941055082509)) (lf 134154714497172) (lf 3318163)) (node (node (lf 1695919) (lf 1026937269984591944) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 909801897425715208) (lf 12550824083) (lf 12550824083)) (lf 61029808136231) (lf 1035911484024619032)) (node (node (lf 10268893333) (lf 1130500272620437512) (lf 10268893333) (lf 10268893333)) (node (lf 106115624272048) (lf 8781560002974881234992) (lf 106115624272048) (lf 106115624272048)) (lf 974899) (lf 8486529180390187106332)) (node (node (lf 12013838499) (lf 1130507970409906202) (lf 12013838499) (lf 12013838499)) (lf 99739700883462732043010058) (lf 3293443) (lf 837768493851426868))) (node (node (node (lf 11074117765) (lf 1035930175722291258) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 1130514570432561222) (lf 7449485359) (lf 7449485359)) (lf 12691900403601361141784) (lf 102261695397895)) (node (node (lf 12013723795) (lf 131948912394312) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 666609716570521612) (lf 34638307680295) (lf 34638307680295)) (lf 66528037642343) (lf 8855473066865280729112)) (node (node (lf 85232590957989897410068490) (lf 1103472078054785036) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 891820485338775620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2056371) (lf 94562832269356)) (node (node (lf 12148056197) (lf 1130514568150859812) (lf 12148056197) (lf 12148056197)) (lf 13758980293) (lf 3260687) (lf 8486421107193269551156))) (node (node (node (lf 9740205138888510980100) (lf 8855473085556978401338) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 138004682096744) (lf 16040583343) (lf 16040583343)) (lf 1576312102422429726) (lf 8412417942723020161048)) (node (node (lf 117108525670547) (lf 8486529211176512684116) (lf 117108525670547) (lf 117108525670547)) (node (lf 34088820228122) (lf 1071938082557329428) (lf 34088820228122) (lf 34088820228122)) (lf 16175177933) (lf 810733701947621404)) (node (node (lf 86322065875085) (lf 1130488178797658132) (lf 86322065875085) (lf 86322065875085)) (lf 954875284410613892) (lf 16712130791) (lf 1080958476085690412)) (node (node (lf 12416508069) (lf 134701315325990) (lf 12416508069) (lf 12416508069)) (lf 1695943) (lf 3195173) (lf 9150666023434607001652)))) (node (node (node (node (lf 548899) (lf 136347495497782) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 138000521166896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14698569923) (lf 3211591)) (node (node (lf 112161729912964) (lf 1035933474525855808) (lf 112161729912964) (lf 112161729912964)) (node (lf 1466419) (lf 8781442887394336833544) (lf 1466419) (lf 1466419)) (lf 1099004218327990436) (lf 1116976278525100056)) (node (node (lf 10256632912558071889926) (lf 9150666049822886068324) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105565935583390) (lf 101166210547750) (lf 105565935583390) (lf 105565935583390)) (lf 1974385) (lf 1116978477548503068)) (node (node (lf 1286297) (lf 1130500273559961622) (lf 1286297) (lf 1286297)) (lf 57729259986953) (lf 7449862207) (lf 1116987273641803820))) (node (node (node (lf 4630585349) (lf 1117019159478976566) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 1130514569895690302) (lf 97318390292621) (lf 97318390292621)) (lf 16577519767) (lf 3285391)) (node (node (lf 3288473609) (lf 1117009263874179144) (lf 3288473609) (lf 3288473609)) (node (lf 3557179428) (lf 1071931485487693832) (lf 3557179428) (lf 3557179428)) (lf 135805726941351) (lf 8486421091800106762264)) (node (node (lf 12416393367) (lf 1103489669972656136) (lf 12416393367) (lf 12416393367)) (node (lf 5033746499) (lf 104465953390654) (lf 5033746499) (lf 5033746499)) (lf 64877763379250) (lf 8855473069064303984668)) (node (node (lf 15235113123) (lf 137999044771866) (lf 15235113123) (lf 15235113123)) (lf 120410282221763) (lf 3227913) (lf 8412580087702768582708))) (node (node (node (lf 13221798021) (lf 8486457139288823463994) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 1103512763877933126) (lf 4228243495) (lf 4228243495)) (lf 52232909905947) (lf 1117009263874179079)) (node (node (lf 29139004465171) (lf 8486457149184428113996) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526453) (lf 828753600296828940) (lf 12953526453) (lf 12953526453)) (lf 62129454227529) (lf 6641602571436743295004)) (node (node (lf 120409073885339) (lf 1130496974353940492) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505183301) (lf 1071965570348154950) (lf 55530505183301) (lf 55530505183301)) (lf 9224480056518695862450) (lf 94565113970732)) (node (node (lf 125905692565637) (lf 1130534359360454692) (lf 125905692565637) (lf 125905692565637)) (lf 15906480325) (lf 3195157) (lf 8412670159695316156468))) (node (node (node (lf 106507) (lf 954868679756546112) (lf 106507) (lf 106507)) (node (lf 35737416605713) (lf 6493920521460625080328) (lf 35737416605713) (lf 35737416605713)) (lf 7181492323) (lf 7822194189957278826520)) (node (node (lf 99516071190661) (lf 8855473099850629562452) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126004372998078634) (lf 855785094336987158) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15906480301) (lf 85766739247132)) (node (node (lf 2080595991) (lf 1103478675661520916) (lf 2080595991) (lf 2080595991)) (lf 1026937276964839556) (lf 66528440295513) (lf 8412670155297269645356)) (node (node (lf 12416508041) (lf 1103478677137915946) (lf 12416508041) (lf 12416508041)) (lf 16040714439) (lf 3227943) (lf 1026922976333217846)))) (node (node (node (node (lf 1597573) (lf 1117004865827602486) (lf 1597573) (lf 1597573)) (node (lf 95669055742114) (lf 138001461477438) (lf 95669055742114) (lf 95669055742114)) (lf 48933972369429) (lf 3342663)) (node (node (lf 385041) (lf 1116998268758081600) (lf 385041) (lf 385041)) (node (lf 3557187603) (lf 7305766411889671651336) (lf 3557187603) (lf 3557187603)) (lf 57731273482279) (lf 9150422813661565763608)) (node (node (lf 10671562903) (lf 1130480481410842632) (lf 10671562903) (lf 10671562903)) (node (lf 1581121) (lf 7231979452087373643814) (lf 1581121) (lf 1581121)) (lf 7584202800) (lf 9150503880653881835548)) (node (node (lf 1335331) (lf 1130514567211335702) (lf 1335331) (lf 1335331)) (lf 57730333745161) (lf 7382745150) (lf 1026919677798301748))) (node (node (node (lf 2483200005) (lf 864793387868880954) (lf 2483200005) (lf 2483200005)) (node (lf 1062946280693907620) (lf 1103490773510832196) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 135254024700054) (lf 3219847)) (node (node (lf 1812127763) (lf 1117012562409111624) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 6124985642184786214924) (lf 101716973740181) (lf 101716973740181)) (lf 1108016365720846502) (lf 8486457120597125791768)) (node (node (lf 828746454143238280) (lf 134699302060040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13624713411) (lf 107764488323140) (lf 13624713411) (lf 13624713411)) (lf 2007251) (lf 810742495758942252)) (node (node (lf 10773132750418740527108) (lf 1130494776941264932) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 119860459299010) (lf 3178765) (lf 981883680853655604))) (node (node (node (lf 581639) (lf 8486484160886587736122) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 138002266128458) (lf 11879702695) (lf 11879702695)) (lf 50033282596890) (lf 1117018059967332363)) (node (node (lf 46732801155093) (lf 9150566957436944203852) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711688377) (lf 6272568606372032331796) (lf 16711688377) (lf 16711688377)) (lf 13282196222757368004680) (lf 8412490002516081475612)) (node (node (lf 981886983818403986) (lf 1130507969470382092) (lf 981886983818403986) (lf 981886983818403986)) (lf 117111747289283) (lf 2007221) (lf 837764095804915756)) (node (node (lf 10846928735012479320070) (lf 138001058676774) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1695823) (lf 3277079) (lf 9150539922645040398388))) (node (node (node (lf 1155085) (lf 105560230395968) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 6272568599774962565128) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15504007363) (lf 9150359763266782461976)) (node (node (lf 117108525670533) (lf 9150666041026793046100) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227823600260169882) (lf 1071939182069088278) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7584211051) (lf 1116978477548355612)) (node (node (lf 6375596055) (lf 1130507970007253012) (lf 6375596055) (lf 6375596055)) (lf 12027736542807803314182) (lf 16712122612) (lf 9150539918246993887276)) (node (node (lf 12416589961) (lf 1130511270018580522) (lf 12416589961) (lf 12416589961)) (lf 1974477) (lf 3162411) (lf 954868679756480566))))) (node (node (node (node (node (lf 155653) (lf 112155286896694) (lf 155653) (lf 155653)) (node (lf 101166882275464) (lf 1130534359763107882) (lf 101166882275464) (lf 101166882275464)) (lf 1745107) (lf 3178801)) (node (node (lf 81000833945388945089052676) (lf 8486457142587358347328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953460911) (lf 828753600028393480) (lf 12953460911) (lf 12953460911)) (lf 57181383442500) (lf 810731502924365848)) (node (node (lf 7822230220957885309074) (lf 1117012562409242714) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362592303) (lf 8781505953182282924068) (lf 4362592303) (lf 4362592303)) (lf 132507192058063) (lf 864776895194464284)) (node (node (lf 10671579287) (lf 134700107366420) (lf 10671579287) (lf 10671579287)) (lf 15503843527) (lf 2056379) (lf 8486529189186280128556))) (node (node (node (lf 1597587) (lf 1117009263874179126) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 16443179096) (lf 26941055131685) (lf 26941055131685)) (lf 48384216432660) (lf 3342681)) (node (node (lf 1695879) (lf 1080976068271767624) (lf 1695879) (lf 1695879)) (node (lf 12148170915) (lf 882780300735184904) (lf 12148170915) (lf 12148170915)) (lf 61029808365607) (lf 954846689523990552)) (node (node (lf 48929945346069) (lf 1103473177297993736) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575609) (lf 8781559999676346351658) (lf 12953575609) (lf 12953575609)) (lf 132507124990128) (lf 8855392004271011168284)) (node (node (lf 6644129827) (lf 1130496975293464602) (lf 6644129827) (lf 6644129827)) (lf 58829979623499) (lf 3227907) (lf 837768491569725492))) (node (node (node (lf 11074084997) (lf 9150449853951027707962) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 134703328591940) (lf 3288719403) (lf 3288719403)) (lf 66526426865689) (lf 4832280587)) (node (node (lf 12013707411) (lf 126450951569480) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 7231790286609372577804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 62129454243941) (lf 8486529178191163850776)) (node (node (lf 85231410240267290920763402) (lf 1130484879725854732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 104460584681534) (lf 15235342531) (lf 15235342531)) (lf 2023603) (lf 810742498040643628)) (node (node (lf 12148121765) (lf 134702523777060) (lf 12148121765) (lf 12148121765)) (lf 5167988748) (lf 3162383) (lf 1116991671688036404))) (node (node (node (lf 1122313) (lf 8855464078357723643962) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 16845176926) (lf 16040452267) (lf 16040452267)) (lf 1126020317460381850) (lf 702645109585575960)) (node (node (lf 99516071190675) (lf 1117004865827848268) (lf 99516071190675) (lf 99516071190675)) (node (lf 32439015923739) (lf 765693306419363860) (lf 32439015923739) (lf 32439015923739)) (lf 60480320782378) (lf 8043591149838238384156)) (node (node (lf 1946320908) (lf 134699570495500) (lf 1946320908) (lf 1946320908)) (lf 125907840311429) (lf 974951) (lf 954857684640268332)) (node (node (lf 15503581351) (lf 1130512369261789222) (lf 15503581351) (lf 15503581351)) (lf 7449731143) (lf 3244315) (lf 8855473082258443518004)))) (node (node (node (node (lf 548875) (lf 126450682888246) (lf 548875) (lf 548875)) (node (lf 58827831877675) (lf 1103490772168654896) (lf 58827831877675) (lf 58827831877675)) (lf 1794259) (lf 3211583)) (node (node (lf 112711552966797) (lf 9150566950839874437184) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607917) (lf 7231916385199915925512) (lf 132504104607917) (lf 132504104607917)) (lf 125909316706469) (lf 83567715991576)) (node (node (lf 1237015) (lf 9150621013826612281444) (lf 1237015) (lf 1237015)) (node (lf 106115691405471) (lf 882806693175001126) (lf 106115691405471) (lf 106115691405471)) (lf 1080995317645164718) (lf 1035913683047874588)) (node (node (lf 1302681) (lf 1130493676490096662) (lf 1302681) (lf 1302681)) (lf 40136939708425) (lf 7986864223) (lf 8855473077860397006892))) (node (node (node (lf 872488965) (lf 1080989262411497526) (lf 872488965) (lf 872488965)) (node (lf 26391299309604) (lf 138004682702958) (lf 26391299309604) (lf 26391299309604)) (lf 1098995421161226388) (lf 3309929)) (node (node (lf 113261375897734) (lf 1035944469373550664) (lf 113261375897734) (lf 113261375897734)) (node (lf 837768498751226002) (lf 8781559980984648679432) (lf 837768498751226002) (lf 837768498751226002)) (lf 4353927054535982596166) (lf 83569997840408)) (node (node (lf 84122774184073) (lf 134702523547656) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 1071953475720249392) (lf 1597507) (lf 1597507)) (lf 811091) (lf 1026906484061798428)) (node (node (lf 15235063971) (lf 1130511268944838682) (lf 15235063971) (lf 15235063971)) (lf 99740291179273090748661770) (lf 3318163) (lf 9150422829054728552500))) (node (node (node (lf 13221601413) (lf 1080966172667084858) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 138001997611078) (lf 3154468903) (lf 3154468903)) (lf 1549304248486395928) (lf 102263641948218)) (node (node (lf 14161207443) (lf 136347495776328) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 666609716973174796) (lf 34638307581975) (lf 34638307581975)) (lf 62129454243913) (lf 9150620972045170425880)) (node (node (lf 102815008792731) (lf 1130493675819008012) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 107759119564868) (lf 1613893) (lf 1613893)) (lf 1859795) (lf 918828887084285996)) (node (node (lf 15369412773) (lf 137999715909668) (lf 15369412773) (lf 15369412773)) (lf 15906480331) (lf 3293455) (lf 918833287144243252))) (node (node (node (lf 9740205143286557491204) (lf 1080966172667363386) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959783715651750) (lf 5460866824533992112136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1859683) (lf 8486204919017992585240)) (node (node (lf 117110136283283) (lf 8855464092651374805076) (lf 117110136283283) (lf 117110136283283)) (node (lf 32438948806682) (lf 1071938082557460500) (lf 32438948806682) (lf 32438948806682)) (lf 16175177901) (lf 9150395794262824747036)) (node (node (lf 10537312397) (lf 1103472078591655956) (lf 10537312397) (lf 10537312397)) (lf 1026932878448541828) (lf 2040055) (lf 1116987273641525292)) (node (node (lf 11208532105) (lf 137999850209318) (lf 11208532105) (lf 11208532105)) (lf 1958095) (lf 3227941) (lf 102259413696566)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954875276826345526) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 138000521216048) (lf 102816082665643) (lf 102816082665643)) (lf 14698569875) (lf 3227975)) (node (node (lf 112161730035853) (lf 8855473088855513284672) (lf 112161730035853) (lf 112161730035853)) (node (lf 3691421747) (lf 855785093397463048) (lf 3691421747) (lf 3691421747)) (lf 9003074083391570215076) (lf 7084387477402337886232)) (node (node (lf 10256632915856673923078) (lf 1117019159479009382) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 864796144299262110) (lf 101166210596902) (lf 864796144299262110) (lf 864796144299262110)) (lf 62129856913457) (lf 8412634117704157593628)) (node (node (lf 1581213) (lf 134702523662358) (lf 1581213) (lf 1581213)) (lf 57730333745221) (lf 7919747166) (lf 9150666019036560490540))) (node (node (node (lf 1409392645) (lf 131948912394294) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577771) (lf 138001460740158) (lf 130304007577771) (lf 130304007577771)) (lf 16510501062) (lf 3342703)) (node (node (lf 1204243) (lf 1026940568519524424) (lf 1204243) (lf 1204243)) (node (lf 3557179412) (lf 5534689831825006821388) (lf 3557179412) (lf 3557179412)) (lf 131407143297191) (lf 9150503878454858579992)) (node (node (lf 10268876937) (lf 1130514566271811592) (lf 10268876937) (lf 10268876937)) (node (lf 5570650179) (lf 1071961177267748926) (lf 5570650179) (lf 5570650179)) (lf 2023669) (lf 9150620974244193681436)) (node (node (lf 8338730055520019054755) (lf 137999044821018) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 981897982156300482) (lf 3260681) (lf 9150449850652492824628))) (node (node (node (lf 73735) (lf 8855392020763685584954) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 1130534361642156102) (lf 7449468967) (lf 7449468967)) (lf 52232909840411) (lf 1035947770123173978)) (node (node (lf 46732801122323) (lf 954875278302806092) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416622745) (lf 7231979437793722482700) (lf 12416622745) (lf 12416622745)) (lf 66527500738633) (lf 774704902646890524)) (node (node (lf 837756402579759250) (lf 1103478675124649996) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 55531042054213) (lf 130849266532440) (lf 55531042054213) (lf 55531042054213)) (lf 2040053) (lf 1080958476085542956)) (node (node (lf 125906229436549) (lf 1130496976098770982) (lf 125906229436549) (lf 125906229436549)) (lf 13758931085) (lf 3162391) (lf 8486457135990288580660))) (node (node (node (lf 221195) (lf 981890277923422272) (lf 221195) (lf 221195)) (node (lf 62126769446957) (lf 828743704423596040) (lf 62126769446957) (lf 62126769446957)) (lf 15504023779) (lf 8486276976612030644248)) (node (node (lf 117108257235077) (lf 9150621005030519259220) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998078618) (lf 101165136805910) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1080994217999302828) (lf 954848888547098652)) (node (node (lf 4228112411) (lf 1130500273425743892) (lf 4228112411) (lf 4228112411)) (lf 1630279) (lf 66528373178456) (lf 8486457131592242069548)) (node (node (lf 12416589989) (lf 1130500274902138922) (lf 12416589989) (lf 12416589989)) (lf 1695949) (lf 3260711) (lf 102261695397942)))) (node (node (node (node (lf 1204359) (lf 1026937269984591926) (lf 1204359) (lf 1204359)) (node (lf 102266259734699) (lf 134703329247300) (lf 102266259734699) (lf 102266259734699)) (lf 48933972254741) (lf 3195211)) (node (node (lf 647185) (lf 9150666030031676768320) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 855758701897170952) (lf 3959873587) (lf 3959873587)) (lf 61029942616135) (lf 864774696171208728)) (node (node (lf 10671546515) (lf 1130485978969063432) (lf 10671546515) (lf 10671546515)) (node (lf 4362584112) (lf 8781559997477323096102) (lf 4362584112) (lf 4362584112)) (lf 7584153648) (lf 8043735265026314502172)) (node (node (lf 2617548835) (lf 137998776385558) (lf 2617548835) (lf 2617548835)) (lf 1663051) (lf 3162371) (lf 1035926877187260468))) (node (node (node (lf 4630683653) (lf 7822284280641524072506) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907596) (lf 1103492972534120516) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 16510402710) (lf 837764092583575559)) (node (node (lf 3422773267) (lf 1035953265466703944) (lf 3422773267) (lf 3422773267)) (node (lf 99517816152213) (lf 6272559594774731063308) (lf 99517816152213) (lf 99517816152213)) (lf 1071983720075411622) (lf 954846691000483864)) (node (node (lf 1269787) (lf 137997836943368) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 7305793463174249873470) (lf 14161584323) (lf 14161584323)) (lf 2007219) (lf 7527082324569524437036)) (node (node (lf 10773348923200854310916) (lf 1103475378200330276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 119860593516738) (lf 3195149) (lf 1026919677798449204))) (node (node (node (lf 1122439) (lf 981886980462428218) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 1130534361910591562) (lf 12819243183) (lf 12819243183)) (lf 120410684874907) (lf 131948912394247)) (node (node (lf 46732801187861) (lf 8486529206778466173004) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622809) (lf 828744804740546580) (lf 16711622809) (lf 16711622809)) (lf 61030076604459) (lf 774704904928591900)) (node (node (lf 981886983952621714) (lf 1103490769752735756) (lf 981886983952621714) (lf 981886983952621714)) (lf 125907840311491) (lf 2023543) (lf 864785691287486508)) (node (node (lf 10847144907794593103878) (lf 1130507971215212582) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5302214727) (lf 3293463) (lf 9150566944242804670516))) (node (node (node (lf 24740152582149) (lf 1080969471201968192) (lf 24740152582149) (lf 24740152582149)) (node (lf 11216124826914795126800) (lf 6493929528659879837704) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15504007331) (lf 810731500642664472)) (node (node (lf 117110136348821) (lf 9150612001129799385178) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 828753601236353050) (lf 1564735) (lf 1564735)) (lf 7584211047) (lf 7084387479601361141788)) (node (node (lf 6375858207) (lf 1103489670777962516) (lf 6375858207) (lf 6375858207)) (lf 12027736546106405347334) (lf 136905708437688) (lf 8412697176895033917484)) (node (node (lf 828759099600830600) (lf 1130512369530224682) (lf 828759099600830600) (lf 828759099600830600)) (lf 16107815116) (lf 3195179) (lf 981890277923356726))))) (node (node (node (node (node (lf 286725) (lf 116553870278710) (lf 286725) (lf 286725)) (node (lf 101166882259080) (lf 134702523875376) (lf 101166882259080) (lf 101166882259080)) (lf 14698586323) (lf 3211569)) (node (node (lf 81000834017446539126980612) (lf 8855392024062220468288) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686383) (lf 747672310840082440) (lf 16174686383) (lf 16174686383)) (lf 57181383442468) (lf 9150395792063801491480)) (node (node (lf 7822230218758660702340) (lf 9150666044325327929434) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341815) (lf 828755801064947750) (lf 4228341815) (lf 4228341815)) (lf 132507192058031) (lf 9150449837458353291292)) (node (node (lf 12819095707) (lf 137998642249748) (lf 12819095707) (lf 12819095707)) (lf 1035941177349128326) (lf 2056429) (lf 1026915280154820652))) (node (node (node (lf 1597603) (lf 1117012562409111606) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 16845832286) (lf 26941055131661) (lf 26941055131661)) (lf 117112149942421) (lf 3211615)) (node (node (lf 1433759) (lf 1117004865827602504) (lf 1433759) (lf 1433759)) (node (lf 12148170899) (lf 891787498916200456) (lf 12148170899) (lf 12148170899)) (lf 56631493189671) (lf 981868287690866712)) (node (node (lf 48929945346057) (lf 1130494775062216712) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575601) (lf 1071950177185366058) (lf 12953575601) (lf 12953575601)) (lf 974947) (lf 9150539909450900865052)) (node (node (lf 11208532131) (lf 1130500273828397082) (lf 11208532131) (lf 11208532131)) (lf 58829979639883) (lf 3252619) (lf 7822257255745224917044))) (node (node (node (lf 13221568645) (lf 954865381221662778) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 1103512763743715396) (lf 3288719399) (lf 3288719399)) (lf 66526426767385) (lf 9060565046)) (node (node (lf 14161191059) (lf 1080990361923141704) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 7305577262904345001996) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 66527500755045) (lf 8855464059666025971736)) (node (node (lf 85232590831888008332066826) (lf 1130485979237498892) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 1071961172301643838) (lf 14161633475) (lf 14161633475)) (lf 2056419) (lf 8855247897879028072492)) (node (node (lf 11611185285) (lf 138001058660388) (lf 11611185285) (lf 11611185285)) (lf 42336164282380) (lf 3211535) (lf 7822338320538517733428))) (node (node (node (lf 9739988966106397196292) (lf 9150611983537613340730) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226791) (lf 138004682096734) (lf 12819226791) (lf 12819226791)) (lf 6376087631) (lf 7822122132363240767512)) (node (node (lf 117108257235091) (lf 9150666036628746534988) (lf 117108257235091) (lf 117108257235091)) (node (lf 34088820293674) (lf 101165002588180) (lf 34088820293674) (lf 34088820293674)) (lf 58830449360938) (lf 8412526031313100505116)) (node (node (lf 10537361557) (lf 1130534357749841932) (lf 10537361557) (lf 10537361557)) (lf 125908377182341) (lf 974903) (lf 1035922479140896812)) (node (node (lf 1035923583015338118) (lf 1130514568285077542) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7449862223) (lf 3277083) (lf 9150620987438333214772)))) (node (node (node (node (lf 286739) (lf 7114129462) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 1130512369932877872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1728707) (lf 3350935)) (node (node (lf 94568470126724) (lf 1026926275271098432) (lf 94568470126724) (lf 94568470126724)) (node (lf 16174817457) (lf 7453277314084833198088) (lf 16174817457) (lf 16174817457)) (lf 1099008066820260036) (lf 954846689523843096)) (node (node (lf 84022336846697872777953286) (lf 1080989262411546724) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864796144299262110) (lf 891813892429758502) (lf 864796144299262110) (lf 864796144299262110)) (lf 131957436039342) (lf 85769021095964)) (node (node (lf 1581215) (lf 1130494776001740822) (lf 1581215) (lf 1581215)) (lf 57730333745223) (lf 7986864191) (lf 9150620983040286703660))) (node (node (node (lf 1409359877) (lf 1117018059967332406) (lf 1409359877) (lf 1409359877)) (node (lf 26391299309580) (lf 1130511271360757822) (lf 26391299309580) (lf 26391299309580)) (lf 134154714382484) (lf 3342697)) (node (node (lf 1140957193) (lf 116555346772040) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 74773770731528) (lf 1482805) (lf 1482805)) (lf 131407143526567) (lf 1080947480969412632)) (node (node (lf 101715094462613) (lf 138001058430984) (lf 101715094462613) (lf 101715094462613)) (node (lf 4765294659) (lf 882809992917844030) (lf 4765294659) (lf 4765294659)) (lf 811059) (lf 9150611967044938924060)) (node (node (lf 11476983971) (lf 1130512368456482842) (lf 11476983971) (lf 11476983971)) (lf 99740291233317385855918090) (lf 3178761) (lf 864790089333997620))) (node (node (node (lf 11074183301) (lf 1116994970222919738) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 134703462809670) (lf 4228243499) (lf 4228243499)) (lf 1794139) (lf 102261695397899)) (node (node (lf 7748434236364146507923) (lf 1117024657037197384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 531458844581576742) (lf 666609717644263436) (lf 531458844581576742) (lf 531458844581576742)) (lf 66527500755017) (lf 1116976278525526040)) (node (node (lf 102814874558611) (lf 1130494775330652172) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412128323) (lf 1071964470836527172) (lf 46734412128323) (lf 46734412128323)) (lf 1859763) (lf 954857684640120876)) (node (node (lf 15369281669) (lf 134701181108260) (lf 15369281669) (lf 15369281669)) (lf 13758980237) (lf 3326223) (lf 9150503893848021368884))) (node (node (node (lf 9740205143287027277830) (lf 1116994970223198266) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450033) (lf 630578720528236552) (lf 1450033) (lf 1450033)) (lf 6913040483) (lf 9150287705672744402968)) (node (node (lf 99516339658901) (lf 9150611997831264501844) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015911211163) (lf 828753600967917590) (lf 105015911211163) (lf 105015911211163)) (lf 15906676941) (lf 837755296490635292)) (node (node (lf 86321998758028) (lf 1130494775867523092) (lf 86321998758028) (lf 86321998758028)) (lf 1026937276495052932) (lf 2023655) (lf 7822338316140471222316)) (node (node (lf 12416589991) (lf 1103512761730449446) (lf 12416589991) (lf 12416589991)) (lf 13893198023) (lf 3162407) (lf 954865381221548086)))) (node (node (node (node (lf 1204357) (lf 1026932871938015286) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 1130534360165761072) (lf 102815948431523) (lf 102815948431523)) (lf 1744981) (lf 3260743)) (node (node (lf 918828892453707908) (lf 9150620994035402981440) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3959857203) (lf 101164197281800) (lf 3959857203) (lf 3959857203)) (lf 1099008066820014244) (lf 837753098406936600)) (node (node (lf 10256632915856606773254) (lf 9150666050922397696102) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935485086) (lf 101166210678822) (lf 105565935485086) (lf 105565935485086)) (lf 7584202856) (lf 8486421093999130017820)) (node (node (lf 1581209) (lf 1130507970141470742) (lf 1581209) (lf 1581209)) (lf 48933166948361) (lf 7919747134) (lf 98960878780468))) (node (node (node (lf 2483134469) (lf 136347495776310) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 138001460822078) (lf 95119232770189) (lf 95119232770189)) (lf 14094483606) (lf 3252619)) (node (node (lf 1543675923) (lf 1035947767908483144) (lf 1543675923) (lf 1543675923)) (node (lf 29140413874196) (lf 5682263784414951669772) (lf 29140413874196) (lf 29140413874196)) (lf 135805189808295) (lf 8043735262827291246616)) (node (node (lf 101715094446217) (lf 134699301928968) (lf 101715094446217) (lf 101715094446217)) (node (lf 6644392003) (lf 891820490707484740) (lf 6644392003) (lf 6644392003)) (lf 2056437) (lf 1116978477548781596)) (node (node (lf 1351717) (lf 137999044902938) (lf 1351717) (lf 1351717)) (lf 113263389532354) (lf 3293449) (lf 918833285130944564))) (node (node (node (lf 188423) (lf 9150539925943575281722) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 138002266046538) (lf 7449600047) (lf 7449600047)) (lf 50033349713947) (lf 119853881704455)) (node (node (lf 29139004497941) (lf 8855392030659290234956) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 8781505939988143390732) (lf 16711622837) (lf 16711622837)) (lf 66528037642313) (lf 7527046286976412385308)) (node (node (lf 981871590655615122) (lf 1130500272888872972) (lf 981871590655615122) (lf 981871590655615122)) (lf 55531042086981) (lf 2007269) (lf 1116987273641377836)) (node (node (lf 8412526040113556504708) (lf 1130500274633703462) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15906480269) (lf 3211543) (lf 954862084163272756))) (node (node (node (lf 352267) (lf 1026926274868215872) (lf 352267) (lf 352267)) (node (lf 62125695672337) (lf 7453151213295266594824) (lf 62125695672337) (lf 62125695672337)) (lf 15369789635) (lf 774702705905336344)) (node (node (lf 117110136316053) (lf 1080980466318524500) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004372998013082) (lf 909809594007109654) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1957999) (lf 1026906483658768412)) (node (node (lf 6375596059) (lf 134702523645972) (lf 6375596059) (lf 6375596059)) (lf 12027628456416746422278) (lf 8121139304) (lf 954857686116761644)) (node (node (lf 11879620745) (lf 138001058709546) (lf 11879620745) (lf 11879620745)) (lf 16174932173) (lf 3309863) (lf 1116994970222805046)))) (node (node (node (node (lf 1335431) (lf 1035944469373550646) (lf 1335431) (lf 1335431)) (node (lf 102266125508770) (lf 134703463465030) (lf 102266125508770) (lf 102266125508770)) (lf 48384216547396) (lf 3293515)) (node (node (lf 647215) (lf 954875276826345544) (lf 647215) (lf 647215)) (node (lf 3959840803) (lf 855758702970912776) (lf 3959840803) (lf 3959840803)) (lf 61029942616103) (lf 8412580072309605793816)) (node (node (lf 711652314142883974) (lf 1130488177992351752) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 532542) (lf 1071957877793341482) (lf 532542) (lf 532542)) (lf 16175194349) (lf 8412670146501176623132)) (node (node (lf 2885984291) (lf 1130534358420930582) (lf 2885984291) (lf 2885984291)) (lf 58829174317131) (lf 3187075) (lf 98963160481844))) (node (node (node (lf 4630814725) (lf 8043645209526441345082) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 1130514570298343492) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 135254024700054) (lf 1116987273641295879)) (node (node (lf 5570256915) (lf 125351439925320) (lf 5570256915) (lf 5570256915)) (node (lf 101716973625493) (lf 6493920523659648335884) (lf 101716973625493) (lf 101716973625493)) (lf 1108012517094375590) (lf 8855392002071987912728)) (node (node (lf 50029725442067) (lf 1103512759717183496) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235326147) (lf 882809986475393086) (lf 15235326147) (lf 15235326147)) (lf 2056439) (lf 7822230229749414133804)) (node (node (lf 12148056227) (lf 1130496975964553252) (lf 12148056227) (lf 12148056227)) (lf 1679437) (lf 3244301) (lf 1035926877187407924))) (node (node (node (lf 1237127) (lf 8855419042361449857082) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 16845095000) (lf 16040468655) (lf 16040468655)) (lf 137453652033738) (lf 136347495776267)) (node (node (lf 83417800140907063963435012) (lf 1026932872340865100) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1116998273120764056) (lf 7453160227091591118868) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 58830516477995) (lf 9150359765465805717532)) (node (node (lf 1286173) (lf 1130512367516958732) (lf 1286173) (lf 1286173)) (lf 125908377182403) (lf 991351) (lf 8412580083304722071596)) (node (node (lf 10847144912193109417990) (lf 1103489671985922086) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 6375989323) (lf 3326231) (lf 8486529193584326639668))) (node (node (node (lf 42333143932933) (lf 1116998268757803072) (lf 42333143932933) (lf 42333143932933)) (node (lf 11216124835161333678096) (lf 828744803935240200) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1876069) (lf 7822230218754297856024)) (node (node (lf 117110136283269) (lf 1035947768177016922) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356244535) (lf 882806692369694746) (lf 35738356244535) (lf 35738356244535)) (lf 7449960551) (lf 837755297430192156)) (node (node (lf 1302683) (lf 1130512368053829652) (lf 1302683) (lf 1302683)) (lf 12027736546106338197510) (lf 136905708437688) (lf 8486484153190006341676)) (node (node (lf 101166882275492) (lf 1130514568553513002) (lf 101166882275492) (lf 101166882275492)) (lf 1728595) (lf 3244331) (lf 1026926274868150326))))) (node (node (node (node (node (lf 548869) (lf 119852807815222) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 138001058758704) (lf 1400875) (lf 1400875)) (lf 14295916739) (lf 3244337)) (node (node (lf 95118293049477) (lf 9150539929242110165056) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460909) (lf 6494019600652427411464) (lf 12953460909) (lf 12953460909)) (lf 55531914428452) (lf 837753097467379736)) (node (node (lf 7822230220957683957892) (lf 1035953265735155812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 96111964126363120197550110) (lf 828759099599880230) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 131957436235982) (lf 954848888547246108)) (node (node (lf 12819095703) (lf 1130534358286712852) (lf 12819095703) (lf 12819095703)) (lf 48933166964805) (lf 2007277) (lf 8855464070661142249516))) (node (node (node (lf 873787397950718084) (lf 1035953265466703926) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 24741897609229) (lf 16443179112) (lf 24741897609229) (lf 24741897609229)) (lf 134154714497220) (lf 3277151)) (node (node (lf 1695903) (lf 981901273039798344) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 891787499989942280) (lf 12550824099) (lf 12550824099)) (lf 65428391780391) (lf 1026904284635660312)) (node (node (lf 48929945329673) (lf 1130496974085505032) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526449) (lf 882802289893998640) (lf 12953526449) (lf 12953526449)) (lf 974931) (lf 9150566931048665137180)) (node (node (lf 11476967587) (lf 138001058578458) (lf 11476967587) (lf 11476967587)) (lf 58829979607107) (lf 3260675) (lf 8043618184630142189620))) (node (node (node (lf 10000375941) (lf 1026922976333332538) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 1130534361507938372) (lf 4228259887) (lf 4228259887)) (lf 1549287205720621080) (lf 981886982408585274)) (node (node (lf 10403111059) (lf 1117019159478976584) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296204436) (lf 7453151215494289850380) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 57731273498697) (lf 9150611964845915668504)) (node (node (lf 85232590957989897477251082) (lf 1130488178260787212) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 891820484265033796) (lf 15235375299) (lf 15235375299)) (lf 2056403) (lf 9150395803058917769260)) (node (node (lf 15369347237) (lf 1130507971080994852) (lf 15369347237) (lf 15369347237)) (lf 5167939596) (lf 3244303) (lf 8412634130898297126964))) (node (node (node (lf 79791760533807327459983364) (lf 1035930175990972474) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 134706147213416) (lf 16040452263) (lf 16040452263)) (lf 6376087583) (lf 8043483061248158040088)) (node (node (lf 99516339626131) (lf 9150566961834990714964) (lf 99516339626131) (lf 99516339626131)) (node (lf 34088820293658) (lf 909808494495481876) (lf 34088820293658) (lf 34088820293658)) (lf 16175177957) (lf 8486313007608072929308)) (node (node (lf 10537361549) (lf 1130485979774369812) (lf 10537361549) (lf 10537361549)) (lf 1026937276964839618) (lf 7986798647) (lf 94565114118188)) (node (node (lf 11879637157) (lf 137999850127398) (lf 11879637157) (lf 11879637157)) (lf 1695947) (lf 3178789) (lf 1116991671688314932)))) (node (node (node (node (lf 548883) (lf 131948912115766) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 1130514568956166192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1728659) (lf 3162439)) (node (node (lf 112160656171140) (lf 9150611986836148224064) (lf 112160656171140) (lf 112160656171140)) (node (lf 1080969475564880044) (lf 792708307113869320) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1099008066820260004) (lf 1035911484024471576)) (node (node (lf 10256524826167014998022) (lf 1117018059967381604) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105565935583406) (lf 909828290939273254) (lf 105565935583406) (lf 105565935583406)) (lf 131407076245678) (lf 1080949679992668188)) (node (node (lf 12953297049) (lf 1130496975025029142) (lf 12953297049) (lf 12953297049)) (lf 48933166964745) (lf 7986733119) (lf 1080958476085968940))) (node (node (node (lf 2483101701) (lf 1080990361923141686) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 1130512370872401982) (lf 97318390292645) (lf 97318390292645)) (lf 14161600663) (lf 3244399)) (node (node (lf 3288473613) (lf 1080980466318344264) (lf 3288473613) (lf 3288473613)) (node (lf 29140480991253) (lf 1071931485487562760) (lf 29140480991253) (lf 29140480991253)) (lf 127008828350631) (lf 1116976278525247512)) (node (node (lf 10268893321) (lf 1130507969201946632) (lf 10268893321) (lf 10268893321)) (node (lf 5033730115) (lf 891817192172601406) (lf 5033730115) (lf 5033730115)) (lf 679987) (lf 1035913683316555804)) (node (node (lf 12013887651) (lf 1130514567479771162) (lf 12013887651) (lf 12013887651)) (lf 99740291233317385788735498) (lf 3211529) (lf 7527136372163099492404))) (node (node (node (lf 13221666949) (lf 8412670162993851039802) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 138001997692998) (lf 7449468971) (lf 7449468971)) (lf 52232909905995) (lf 1116994970222804999)) (node (node (lf 1220629) (lf 8412670172889455689804) (lf 1220629) (lf 1220629)) (node (lf 531458844581576726) (lf 8781316788803793485836) (lf 531458844581576726) (lf 531458844581576726)) (lf 66528037642341) (lf 9150666008041444212760)) (node (node (lf 120407060603027) (lf 1103475376589717516) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 108858631192646) (lf 46734412161093) (lf 46734412161093)) (lf 1728691) (lf 1026915279751790636)) (node (node (lf 125906229502117) (lf 137999715991588) (lf 125906229502117) (lf 125906229502117)) (lf 112713566560397) (lf 3178773) (lf 8043735278220454035508))) (node (node (node (lf 83572078723204) (lf 9150666026733141884986) (lf 83572078723204) (lf 83572078723204)) (node (lf 35737416622125) (lf 6272559592575707807752) (lf 35737416622125) (lf 35737416622125)) (lf 7181475939) (lf 774702703623634968)) (node (node (lf 117108525703317) (lf 1035944469642133588) (lf 117108525703317) (lf 117108525703317)) (node (lf 102816351084699) (lf 765694405930991638) (lf 102816351084699) (lf 102816351084699)) (lf 15906676909) (lf 864776894657511452)) (node (node (lf 1302559) (lf 1130496974890811412) (lf 1302559) (lf 1302559)) (lf 8412670172895966150788) (lf 2039929) (lf 9150503889449974857772)) (node (node (lf 11879637129) (lf 1130534359494672422) (lf 11879637129) (lf 11879637129)) (lf 16040714443) (lf 3211559) (lf 981886979388424246)))) (node (node (node (node (lf 1335429) (lf 1080976068271767606) (lf 1335429) (lf 1335429)) (node (lf 102816082649251) (lf 134702926594110) (lf 102816082649251) (lf 102816082649251)) (lf 48933972369477) (lf 3293511)) (node (node (lf 253969) (lf 1080969471202246720) (lf 253969) (lf 253969)) (node (lf 3557187619) (lf 7231979435594699227144) (lf 3557187619) (lf 3557187619)) (lf 1892455) (lf 8043618169236979400728)) (node (node (lf 10268893331) (lf 1117024657037197418) (lf 10268893331) (lf 10268893331)) (node (lf 105015844126878) (lf 1071957877524906022) (lf 105015844126878) (lf 105015844126878)) (lf 62129789796400) (lf 918820093004709916)) (node (node (lf 105563720745112) (lf 1130512368188047382) (lf 105563720745112) (lf 105563720745112)) (lf 57729259970569) (lf 7919616062) (lf 918833285130797108))) (node (node (node (lf 4630618117) (lf 1117024657037197366) (lf 4630618117) (lf 4630618117)) (node (lf 792728653582860428) (lf 1130534361105285182) (lf 792728653582860428) (lf 792728653582860428)) (lf 16510501014) (lf 3187075)) (node (node (lf 1812111379) (lf 1080983764853276744) (lf 1812111379) (lf 1812111379)) (node (lf 3557064724) (lf 6051198665889813790732) (lf 3557064724) (lf 3557064724)) (lf 1108016365720846534) (lf 8412670144302153367576)) (node (node (lf 12416393353) (lf 137997836861448) (lf 12416393353) (lf 12416393353)) (node (lf 13356277955) (lf 909834889216999492) (lf 13356277955) (lf 13356277955)) (lf 2007267) (lf 9150666010240467468316)) (node (node (lf 55528894341157) (lf 1130534358689366042) (lf 55528894341157) (lf 55528894341157)) (lf 119860593524939) (lf 3326217) (lf 954862082686779444))) (node (node (node (lf 319495) (lf 8412697184591615311930) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 134703731245130) (lf 11879702699) (lf 11879702699)) (lf 51683154018330) (lf 119855827992666)) (node (node (lf 46731190542357) (lf 9150539935839179931724) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526425) (lf 1071933684510949388) (lf 12953526425) (lf 12953526425)) (lf 13282160193960349040712) (lf 7822194192156302082076)) (node (node (lf 981886983952629915) (lf 134702523580428) (lf 981886983952629915) (lf 981886983952629915)) (lf 46734412128261) (lf 2007253) (lf 8043618180232095678508)) (node (node (lf 1368103) (lf 134702523793446) (lf 1368103) (lf 1368103)) (lf 1062962225558880396) (lf 3227927) (lf 8855392017465150701620))) (node (node (node (lf 614411) (lf 1035933474257174592) (lf 614411) (lf 614411)) (node (lf 62126769446929) (lf 8781316786604770230280) (lf 62126769446929) (lf 62126769446929)) (lf 15369789603) (lf 8855211858086892765208)) (node (node (lf 99516339626117) (lf 1117009263874359380) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126002723126591642) (lf 1071939182068957206) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 62129856929895) (lf 1035913683047727132)) (node (node (lf 4228112407) (lf 138001058529300) (lf 4228112407) (lf 4228112407)) (lf 98531217785703672605851654) (lf 8121139288) (lf 8855392013067104190508)) (node (node (lf 12416491657) (lf 1130507971483648042) (lf 12416491657) (lf 12416491657)) (lf 1974479) (lf 3326247) (lf 105557948629046)))) (node (node (node (node (lf 1597575) (lf 116555346772022) (lf 1597575) (lf 1597575)) (node (lf 102266259726498) (lf 134703731900490) (lf 102266259726498) (lf 102266259726498)) (lf 48384216547348) (lf 3178841)) (node (node (lf 81605370723245044590002182) (lf 1026932871938015304) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959840787) (lf 7305793433487435923464) (lf 3959840787) (lf 3959840787)) (lf 65427989127207) (lf 9150449835259330035736)) (node (node (lf 1253401) (lf 1103472077786349576) (lf 1253401) (lf 1253401)) (node (lf 532528) (lf 7231979454286396899370) (lf 532528) (lf 532528)) (lf 16175194289) (lf 8486457122796149047324)) (node (node (lf 2886000675) (lf 1130493676758532122) (lf 2886000675) (lf 2886000675)) (lf 50032947060803) (lf 3195139) (lf 1080962874132054068))) (node (node (node (lf 9463472261) (lf 8412580091001303466042) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 134703328460868) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 66526426865737) (lf 102258474139655)) (node (node (lf 10134659219) (lf 1080989262411497544) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319140) (lf 828743704692031500) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1108016365720617126) (lf 9150539907251877609496)) (node (node (lf 50031738724379) (lf 1130534357481406472) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 882809987549134910) (lf 13624729795) (lf 13624729795)) (lf 2023651) (lf 8412526040109193527340)) (node (node (lf 15369281699) (lf 1103478676735262756) (lf 15369281699) (lf 15369281699)) (lf 42336231399437) (lf 3260685) (lf 98963160629300))) (node (node (node (lf 1368199) (lf 9150566947541339553850) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 16442523736) (lf 11745452199) (lf 11745452199)) (lf 137453652033690) (lf 1117024657037197323)) (node (node (lf 83418980732527781374738436) (lf 9150611993433217990732) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 8781325800401094754324) (lf 1531963) (lf 1531963)) (lf 60480320979018) (lf 810733699665920028)) (node (node (lf 1946370068) (lf 1130514566540247052) (lf 1946370068) (lf 1946370068)) (lf 125908377247941) (lf 8121147495) (lf 864785693569187884)) (node (node (lf 88859811120685952352403462) (lf 1130511269750145062) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7449731147) (lf 3162395) (lf 1026919678201331764))) (node (node (node (lf 42334217805837) (lf 9150503900445091135552) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 7453160220494521352200) (lf 11879702701) (lf 11879702701)) (lf 57731139264549) (lf 8043591147639215128600)) (node (node (lf 6641530511650192507012) (lf 8855473103149164445786) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362592315) (lf 828753601907441700) (lf 4362592315) (lf 4362592315)) (lf 7449960527) (lf 8043618171436002656284)) (node (node (lf 1302679) (lf 1130514567077117972) (lf 1302679) (lf 1302679)) (lf 13893165251) (lf 16712106168) (lf 8855419034664868462636)) (node (node (lf 96768164659336) (lf 138000118513706) (lf 96768164659336) (lf 96768164659336)) (lf 6107603027) (lf 3260715) (lf 105560230330422))))))
set_option maxRecDepth 524288 in
private def p22594 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2eee1348bba989b06142c1826d0b2e09a418b4c4b85360c141734c49852a0b9a623c9a309b626ba622c9371239310e2a2853d188312f42874c3f87d602aa61ec26d0b2e30ee1348bf497cf0f841ee8be6987301740c3811c980718dc2fc494b9806252c4a84c378b0227f45c289fa9867263c4b78927184b04840864c03845208944de4bfd8c6a16c22d0c0570b412fa626d89e497cf27945c289e28b4b01542d24be5852a0ac25d3c5470a7a10f24aec581170a0edc1e6895c8b4b027c2e385a50bae04525bdc26117e9293e2fd8c0304f5165e2cb89c98a7a151c21b494b8446252a444c04116f5168601680648b2f2fa42d08bf70b2e22244e489e493d72e9c13d49c997ee28ac2c08b8513c6126c4f54889945616842cb8581093a22245c28a58911328ac254849d149d16762c089a1135e12a45c289ac8b2f061c5d585a117ee28ac2cb89a1093a26d22cbca2b0b3a16845fb859709b622244f345979456168417d84a70b2e1684515859d09b622262c2858108a613ec29189008b3b061c5d58bf90b4228ac607824917ee160c2c089d31346015c25489fb170a22244fe8a0107be05d404f85c30b3a180c187831909f609f2317c049011916860c38bab1456303c1248bf70b0230c45c2862f17d2274c50089a313fa0f9403b888900ae28042c181750b422f92444c05d016202bc493888912a116860c38a0108a605d403b8057175608842d0809f016202bc4938951184e30aa2d0c22100ee015c2e285c70b4216942f0861b0be2076c0068011028a0ea40ae83bd00fe024c4a8462f830e30c45d58a2b181e09245fb862f1392136c5f889a117ce279a5f8c07500ae067c60b820f0bde18e42fd4be794562fdc6078c31030e18bc4e484db0b02151429e8453139712e447e49c980ea061c2c08b85175601744d789e514aa05d41f28be7016202bc499895f111304bc32ac03f00dd18be03a8581170a2eac124822104460894317851304e609d432a89af13ca29540ba8057182e0f945d9465b97fa17c232ac58107be136c32d888900ae30cc32a488987be136c32d8075184a22242d285f1182e27aa444c5810b8e027c0ba8467133e222402481930119196e03a89611396279c02480570122305c1de83d30bde29042d0832f17e118be5d5824913920f7c26d85010c5e16942f8865b13ce30d602b8c168cb7161429185810cb6240460b8c3388a626824e4c2250446088403a8581170a09244af89e51392295402b8c1700920f942f785f10b4216942f0862f0a02082c2c08b85175626bc046815d14aa05d40a180b717e625fa618c5470a7a10ca612c075129a251c4b08c25182d30be2e186370b7130b6025809093ff0e3c4ff4c2b807e0232614c58309f2219a613c05d182a00fc020816c977b0f9c5de4bfb87be0f8c52445ab8bda17d42ce85ab0b5a185c5fd4c258be205d4611c5a51843171c04f4be9830e2fa260fc09f0b86171c2ce85a50b5a184c5fdcbfb00d1307631a8612983717d431486169833066410f4baf975e289260bc19f03b53056097806e977b16045de4c1386620df25f4c58317d13046010821e981f160c1878323140d30365078b851419302e254837a98132e145254c07935a2e144d74c0580ca000c0864c038c721812600c3e70155224e44b84fd11252ffe2eb8bfd8c6a171a304c5ab0c112fee003837697f301cc03a89a297ef09945fac58303020c5a5f9c16b17452fc630d83aa97df18dc2e94ba580ca027c5d285ac97db18c42f24beb8b0606b410f4bd18b062f425f4c261062d2f9e12280570b062f965d48319061d2f8e132831697872f0c2f64be182e204325e9c16717a52f7e31b85ec97b72f545ed4bdd8c7217825edc5850b0608ec11f8261034e087a307c6370c1d2f6604f8bd78bc218e42e24bd58302160c192c25b064a0c4a5e9c5830b02055a5e8c321061d2f3e2ce85ad00c92f362c1818106460c4a5e5c09f0b8e16942eb810e979302fc08e4bc78bb218c42f94bc5821a01942e98bc38c6e16b25e0c6390ba12efe1de83a8977b0f341db4bbb8b060c5a5dcc5db033e07645dbc5ab0be92ed623784de976717d404f85ab0b952ec62c1830e9757160c2c08baa945728ac5d7c58306460c3a5d6c19f03b12eae063815a975309e45d3c09f0c062e9631b85c29747011c0464ba18b020f841ee8b9f94a62e1452d4b9d8ac616525cdc1cb17052e662c1858102b52e5e2ae85748623151429e84b8861f0c44052830e972b154c2bd4b938352009a077c557080603bc21445798aa615e25c8c1b1171f098c10c4b8d84be08625c5c01500460da25c4c2f305ee069c5c3c26104312db619f8b6c970b0fb419f83ba9707156416882be970309ec2f68b7f8c6e180a17bc58305ed2df6030856d07092dee02d813300dd2de630a8b778c6217625bac2a1057d06ae0518026835306a40d58550886b15b421a806107da0e125b9c56b0af12dc60bf812f032d2dbe29f854b086d15f62b4857c8aff154c2bf4b6d87da0eca21dc43b0a8210d249bc93308a624da5b5c559039612525b4c437086a15b45b34b6386722d8a5b3c3e900c20cdc1c24b6580b601ba5b1c3c907ce0eca5b0c4f10b112d7e1d1845896bb15842bb4b5b880e10240134b598aee14a4158451b84e6146a5abc29b05fa0b925aac1ad04be0792115c2730455) (q (ReplayFast.packedGroup 6 0x2fc62c889f6939f12a460b458b8952273a199c4db10b60ebc171858b06650b2616485309767136c42d43359766076a199c333066a14c2448c5f50c52176c08a483d860222423fdc5810b061fec182883c9373088411282230c5f253431789b897d7014c5f5430785c20c1a036c05300d92fae0178064845f280c11789d097cf014c5d24bd7849a090c504488d80a622325e7c4b30a1d2f1626d8a54975700ac016894d18aa25b25d0c58117cd2dfe12a8a02939f0e2c1bb499580a616d431485f503b200340028bc48b6b014c2da85db1809225e1f28ba08cb7196c0ee48918b02160c17f87ee911b2f3c2e1486b8b020f741f08999170a265a430ca090596264214ec58304b60a722e5c5cb041a18063148600845f069c1174841817e30e230cc60d0c3108c62c18231043520a6617809e8fff0b8404f8bd702851ea64f982e1141108be2c1822f04391936182882e8b7b2ff42de464981720432322c0750419187628185450a7a17e61f484b68b83160c2d845bb8c0218a42e045b1835a097c10f4327871626aa175c51f0a1909c62e5809e84d726a40ac899482af0a5415940dd81ba09ac175832704e205644ca8055141216042c1817d02b6055c5e98021004603040ae895912f201c40578033010216ec2dc86390c6e17142fc85b1043e02a41208263077628dc51883df013e17460bc8a328b6325640388a0913ee090c107819f033a276c4e381e9143109c62c0858304e2174432242718632160c138432785d6160c4d485b1063209c619382708b63037417589a90c3a09ac4d282470b0a191419485b113462fe43268239134207dc0cf891d041e02c42fc8b7f04f116c617589a90b62098c3af46458b0619222d8c2eb04d603743d489a10b62063432247a997d619364d485850c3a08e40f489a68c3b160c30e87588c8b09ac17585b106520b6416b82eb1352193432280ab07d61d7e4db85911365193632682eb060a26a2326c26b134a0bac4d4824701ba16142c187590c961fcc43682cb13120474010821f134608e45f881c7136a131443045b185d626a42c185b105d60c9c4d44649864e2102175cc5117e909ae06e826b181e03741358583061e0c844d3426b85d609ac19382870c3b0c143a84327860a0bfc3ff426b864e09b451a831b0a8a14d40f98585091e18740f6853d0ebe2234144827f112e130c13588908c3b0a1c16c828d0f1e1e142678790864f0bac19382870c3a1d42193c2eb064e1ffc30ec30514310c9e17582ff14310bae2c1875905120a1c13f884117aa2eac2c1886b0a6a151429e858503da07cc24787f310c20c0451a84c310ce09ae25c84bd07e2143206ec0dd17aa09aa06ec26b01ba14d42a485450b0a160c17589a9134e07cc4cf848f10c206dc3d48b830b610bae2c183270fe6187417588408c3b160c2c085d0864f09b429a85450b0a160c0f9848f0fe62184137884105b20b44146886d0f52273c435426f86020c6a135c0dd0b0620a4135826f14120c9c2d8c27110810c9e110820913e605644c88a0918a6160c3f9817d064e0b2c0f489d484df160c2c0826f0ba22102137cc530b0609bc138c3010fe509be138826f044208240ac85830c9a19244ca89f70c3a088c11289db138e25640cf81f718aa084449789790bfa315c09086350b620192629c583065221045d5c7f305d70c0450c426b934e269406e8583044209ac4cf82230452268c4a3821d002e024404683f910d609cc0c9884084d7037441489a9134a2eac2c1822103d207dc48e80b105d6268405489a9134a091c2c1864d0c92268c135819f0c0b08442fe85fb0c6a18e42f88605175a305c1808497189b09f428885069757091c2c180dd0c9a1924110821b1346088c5d5899f123a07a405889a1136a067c10885fd0bf618d431c85f10c0a2eb460b8301092e127413e89b70a221422414cc51181e2f344d3461d83d207b44e3822314110eae51883df146d08262c1820885d7069c10e429d830a0c5a104c21d043600840528b9881bb037410482eb053a0a6c14a83ab05fe187462687fe8c3b14d42c085490b061e74160817d0182056a1d5c2210b02160c4d1821d0436005c01281a7035a02a4120825704c60eec4cf89a1134a26dc4d7822900ae076403b83df128e17d40488629077a18741d5832f07a626aa104c2210412314c18282ff1052269c5d581e903e624744d089b5134a014c0588bad044a17d44a38629009216d404883d3135631661cb803100d120a64cf89a70a6a15142c2848f0ffe20a40db8c4c98a70c1462949cf836e133c4e74327840e0c9c5e9894b12aa089c4e04c5385fe16042c187ff0ba305f40c98156853f13142ba40dd85ce0ba414f829b052a082406e85d1181e24744d38bab83f207dc4d28223133d174611089a9125e17444ac8167185517461138225138e07d450440dd8b02160c62989a902b226540be815b17a603044ac8979015a048406e415983062eaa06ecc5700a6088403285ad0b5e18dc31c85ed0ba22eb44ed80dd12b2089c11289c703ce282206ec5810b0631544bc80dd02ba056400a808c98ab16042c18c5498af16042c1802b005a25644bc8c55818205a40ac4c538b0631446078c5303020c4a629c9a7189b0b443ce4c0f98a2160c0c28c4d181e0c4a628c269189f096c2cb4c0f830a160c6078283062d) (ReplayFast.packedGroup 6 0x14f42c18a4b098212a443341a184ae08c209ec45114aa04f4519814108a216342cb413d8282114453283df00e6014c0b98255013e171431c85fb027a17040d08a00827b05042288a6507be01cc0b9805304aa027c2e286390bf6279c09e8a0109b60b840cf8210827b11444f3814114ca0f7c039817300a6095404f8455027a284c164851314c50b2612a809f0b8e18d42f8858313d6088410e8199066a076425384a3059104f62e286390b3e170c31b85b908a201cc029858304ae08c410d821f12c208840cc802b184602041cf813d002511460a084510932162c5f18c4f015a2fdc62d4c4f89320504228858b17c627e4127889702ea01cc0298581013e170c31b85b918c62fdc5048c4f18b52fd61128bf498c711442c58c09991e096451b4be382ea01cc5f1825919022f8c12c8591112e0934029809f0b8618dc2dc8a150b023024627c22507ce2fd663d8c228b1711440a08bf518c6162c0568c5b04b632022c5c14108a22fd4631858101520eec19c832b0482225c0ba807300a6027c2e386350c26313c0a089f900a6320c4ed858b1459318e2c080a907760ce41958241170a225c0ba807300a6318c04f80ad0b223022631c5910b8e18d4309889700a6318c5294a378b0228da5fac45117c716046478a3787ce328224fc4a114d1126664785830932127c2e08be313ed127e0a0849913f2114444b817500e6160424f8a370152090413082570776320c4ed8a09067212a40588ca5145928de24f84510b02160c64a49f9945628da24fc49913ee2fd40a08a0313a6094c228858101520eec19c849e8933114424c80a9048227e412b8c6d19032ef451e4c6d828216042288b8507760ce444b817500e6014c04f85c30c6e16b42c88c6b80a6294c6358a4693f30504643449988a2050444b817500e6014c2c08c8b093217046408b7f013e2d8c63689f89917323c2c180ad1916087c00e8c008933050417d8c0f08a2225c0ba807300a6027c2e186370b72164424c4c95843e0094634c3e70775308e0158084893301cc2c085831406086c10f8221004a069c1dc89d1077a0f34017808512c91146229849908a2114c0a08c7294b3127452c44998282114c647858318e63252228cc51146105060398c8f00a616040a0845109322e141f78c990776292c5008339148200c41c58bbd12c202b4302824104ba099c50989e7044a067c106806917fa17f2302c3ef19451266228814100e6014c52a83eb0932090412e826704d2098c50989e714662804058819f02e6308c5258c69074a1812634c053013e0cd42e184970c6e2d9c2d68a4118b2298a611c3db066a1284531449987d6114452a814100e6323c2c1850d0a3e284c64e8a631402126412180b10a1e125c02989df14962f3c4f3819f182e0cd42f883a50c6a17f410849df81620f6c632449982e631a2228c07302ea327c120825d04ce09a42288c831412276c6558a3488a3327c131826704ba0904054845108a605d4039858109322e141db8bbd07920eec195849f147a0fe40298507092e277c65489e293bf014c1f08c2313bd28f605880ad12a9277e02986130be20ddc1c58c1713bd127e229817500e6014c6458c3713f202b401583e1194d1266131826704ba0904054805313fa283c4f280b1033e32a42828a59195629245b38a3d00620e5c03485ad0c6e17b460b81d9093e12641644cab81620f842508c649953067c283849708ca0cd2653c38b18f932961c58c1e994716046504c9f991e0fac055805f00c2310a64ec583043e00740554829801e0dd20a0c141105202841348c9d146520a66478583105231a618b8a329053160c1708c9d1402007410f4141827e0504039805318d2327c120825d04d2098c62d89f718722824056802b044a20a40404c9f87d6323c2c08c9f19430eec00f80aa993f31a42298c8f0b06325618b8a3098d3114c2c0858305c2325400e801f0142028c10f8c68993b323c1708a0104c630fa64ac453191e0b8464a8c8104c632645248c9b87d202aa64cc58304c6087c012858107de0eea64bc497066932561708453027e05040398c8f00a616041b983e107d6324c4fe8c8b076e02b401580ab077a020c120882899270fac2a2853d0b82098c6204c9184c6087a506c50d179e147c5064c8f82fe2722646cbbd12c1316e519895908a6316a645ca0112a2114c5de89fc9913267451b80b905c205225e2c5911789321e2c88a028b9b173404f41a185c2136c0d04c859336114c4cc4c7f96fe31fa5cfc581173d320e2c08a2f14662e142298a30990330dc2298a0098ff27dc1278a3698fb027c2e186370b5a01a263dc3bd076d31e6090810e98e3014c6384c7781ba311c4db4c7589b60eba639c59114b531866308a0296ff09345bf4c7198da027a637c373174d31b62e186370b5a014c635c031071601a2634c3bb13f916365e88a2483470f8450941a18422163422a81a3034214c2633c24d05c2003c0088149074e0842632c391183f014c60f4c6386ea0e2c523432786560ce4193837498c316445004c5f970a2952171c2e30a612fee5fd8a5307b6296a62ec5c3013d316e5de8a3098ab2f5c12389f698a72fe44d1819f0669301e2c083dd07c2301a61cc58107ba0f845188c2f970a28ba607cc0f04a609544ed4c0f93de094451b4c09977a2592602cc0914a9))) (q (ReplayFast.packedGroup 6 0x26403980530b02160c41489db13ee27e425488fd066a066427c89ff843a08844f548298c5e20a45f148678b22279a414c0990c5e0c940398053181e027c2e186370c061ea45d9853d0a8a0dcc26080990b0220a42548a4b050120a603987a914ca32ac534462f864a02ec03980531052219c5eb809f0b8618dc2d6862f145e276c0cf845513732d9c5168c59146918be0398053013e171431c85fb0bc20fac3d4809905c205240a3800d02ba08341108225044618bc47fc053013e171c31a85f10b8618dc3018bad08aa0c04626486787d6323c43382c913ed219e192882907d61ea404c807300a6091c04f85c30c6e180c60c8c3713a62ecc0398053013e171431c861b07d60264283845507f600445df4829905202ec5eb87a9013201cc029809f0b8a18e42f085fb10ce276c1708149028e00340ae89b90419219e2e386350be2170c31b860307d6014c60b84970942141c288827d107a28d2414c3730f520fac649886713ee05cc4ff88fe8f5302ec3d4859718761ea605d8a15017628240b983eb0f521704133882914191ea605d83eb141205cc04c8073191e014c2c0858305d6027c2e286390bc2310460682c913e61ea460f8a12988302ec504817306e6324c414c9f310520e3c5084c2f85c20b2c3f74c0d8b0230321d4c2ff04f9001e0398053013e171431c861b0bc202640148007000600ac1d48145185e25941de815d04420252617c07300a6026441e8ba89833323c1644bb38a2220f413e4a4b89f223f250aca0913f728542c88a12905301cc02980bb17ae027c2e386350c26171431c85e1040e02643d4882891ff01cc029809f0b8e18d42f885c50c7217842e186370c0616b404c89d313ee2fdc034849700060014283814903b2144417e827c8503160448084fd11fd02ee647828100be096405d877d87b202aa05dc0bb17aa0c9205dc28104b2323c2c1831701760a0412c85c100be026464780ab0cb70fac26e858f094b1644252458f87d228ba26ec3eb07d2294a117c3e913f502ee1408259191e160c18b828104b202ec02f80bd991e02aa05dc2810b8201cc02980bb07d631fc04f8a330b8a18e430d83eb0502170409e40bb850209642e0809900e6323c02983eb18fe027c2e286390c3602ec4fb89f9146e0eac51840bb80e6014c04f85c50c72178404c85810b0608bc170885b18e205242c8858f148e02f405d8b6318e6137429844a58b02160c5258a0114ca2e141708bb314a904f604c807314ca280409e8a5507570cc463a422f8b2208ba192c17302ea28ca140cc8f0b060c9414043338cb6027a140c099191e1604252833307b208441d58281185d0cce2528a33094a02640398c8f00a616042c181751832084460789f9013e171431c861b050228bc0308b85146202ac12b833313ed0a064fc89db0b02151429e858306e612a4260865311fa216405584f904ae23fc4fb828104161df260cc4a513b601cc02983e707d20fac5188a2f181e27e419884a9013e171c31a861306ee0e4451a44a5894a160460c889714ca0f8c1ef8c5f175d30661ec8210894b30641088be302e601cc0298c190422303c04f80990b02160c2528373170a310462182e1178a216a621c061191e30a2620c17300e6014c04f85c50c72186c2fd85e1013208bc5cf82e1033e319c1d48147041a0ef403f815d0442024c4b244a58132323c2c085450a7a160c2608baf094a12a4329885905c230a62c88c09140112962e286390bc205cc04c80730b02160c532822f05c2052442c858f017a02ec252853098330fac6078c1907d22eba60cc5450a7a0dcc2608be302e601cc029809f0b8e18d42f880a9013216042c18c290952216417083050b22280460c81de985305cc0398053013e171431c85e1013216042c18a65045e0f9c63982e1183f216c0a484dd0b1e02f405d85309817184431c861a905320a40a44c0984ae02aa5fbc053013e170c31b85ad00d2001419a4be393ce16444f74bcf8096023a5d7ca4b0b22294a4a6c9d3034225325bdc959034227da520c3731885219e2a2853d04823102325c581077518162c18c2910d1163602f82590155162e50181a112c9129e13386048947099c5e7449986022eb222ac053192d05060b9807302810126024809488a3047c08e425580a60952117c5c70c6a17c42e186370b5a280c2e089ef05f6303c64780530b0608bc12b819b17d6087c0ec811f003a0084165811d13390e7e165899485d7091c12889d48593098c64e421184ba0baa0a0c0b90596169204cc14108a20264108813d175e28ca12ac4a9066904f612a807302e604f212ac0ad191904f6532824f0b022e1452583e300a6027c2e186370b7204f45098bbd07ce2fd44b0413d8b022e1409e8a6514960f8c1278053013e171c31a86131812299452583e300a6302c4f3421182821144532858101322e1452583e300e628042e089e704a612a412a8b7b146605cc108425588a2280404c80b11916095c5094211827a16045c28c1f149504f62c08b8514960e2c5b18a40813305042288a6500e6323c2a2853d0b06295409e80b1015a284c4b08bd51466068450084db05c2192c04c825901560fa452584b714c6126c43340998162284c05689610342280404c8a6513ce067c10885fd0c6a17c412a849d14c5095604c8053182d08c64f38a650a8a) (q (ReplayFast.packedGroup 6 0x280c4f7817705962ee4329410d8b02160c647815b018202cc0ac800701ba014c03b83df09b6274c4b7898f02420b2c08685d90c62172404f80ad17a6254224fc007191e26b405d80611811095629e821106e6151c2c580070ebd08be2c08583093d02ee0038c768147001c06e8c8f015202ec2e080a3045e1372051c0a9014608442e081a10b02160c647815b004207942a2853d06e612da0d0c00701ba323c4db8a37188d02ee00380a901ba323c2c08583017613740d0815b0042087c117c22f09b628dc1f48a4883430fa44d640bb8152323c51b8007001e084460780a901ba323c2c08583034205640ad80210166030410f80bb015a31842c784db17a6257a0d0c3d90152001c06e8583136e26844d78c4700ee068410f8947033202b412a40bb87b2001c06e8053017601d404f85c70c6a175c32984db13ca266430d897e8ca7014c4ce89870c3627ba05dc3d90152014c03180bb13a6263c03b82cb013e2ffc619464782ee26744cc862f89b6263a30dc2cb1849165e0ac8c6e8b1f2f4c4b2458b82b210f22bdc25113a5129625089b4893f056c00d80aa875b00b41d5c12100c90c4630785ac84230fac1084099800e323c2c08583135202644fb40bb800e323c2c08583135e27f404ccc1102b5003e0bb817b133605644d94007991e001c0078bbb0b2d003e5ea8007800e02c40078a150176323c04c800f0b02151429e831100be096451b83ab13f202ac51883e90b1e136c51a84b7093623f21d5cc8f01320c4412c8a37017616042c182e110b62f146478099001e0c442c185810b1a0fa429a85450a7a16140f381ed091e29a425b857b10ae2164262885e862302ec6478099000e02b400785810a8a14f4188895913f22ef451884db0cae0ea41f480ab050a240427d89ca8753276c4fc85810a8a14f42608a2f095223f2188c0bb040e026400783a906e612942c08c8f000e160c04c80bb05c2191c00780b1040e0c4405582850a3221721d4c5830b02026405d82e1001e216c2a2853d0982216427e89ef093e294a188c5830b02216c2a2853d07d2196c260885909fa04f624f89ee8177001c058800f142a001c056800f0b162dec05d85c117e2280205dc007015a2534007858b191e026405d813d175e0184614413d8b02151429e8373095213043298c288177026400785450a7a0fa42608baf095202ec2c8839114c502ee2c088b4801f001c0588099191e16042c183eb0422003c50482e10c8e02ac13389d5028e1fbc194886105ae1a5c08e80bf1422049c4b9408d97ba1842003c0bb000e165c61d8007800e02642c08583011a04f444b831105c2216c27f8a648623001c09e8897146504f61888007027a30e4519413d827a160c2c08099011a0b8432380bb191e279c3f7814705960ca44cd82d70d2e047405f8a5d024e260209ec0990176001c1ec808d027a0ea417083ab040e16042c2858312ba2ef4112823b0ead0eae04682e10b0602642c0800707ba2e8432380bb191e1fbc0a382cb0652064c0ca82d110d61bfc34b87a7023a035405f897e875304f4046800707c228cc00383e107b602ec04c82e1040e16042c2858314aa2ef411d8961034708943ab413d8176001c09e8c0d07ba284a0a3c83d0ff504f600380bb03450236003808d112e29941f183df0b023012046c007191e023409e8c3707ba280209ec3e1140102361ec82c8801f0b244f940078176001c2cb8c3b000f1ea405d809900e6014c2c08325000e170462a809f0b8a18e42f085fb0c360ea409e83ab011a27e45178b851462136c63a83ad001e00441de8145041e0574110822501262562046cc55064a01cc1708149028e003405b815d041a08841128223094a02321d5c13d07520c9403980530f5202ec00385c118aa027c2e286390c36170c31b85b90132160431789f9075628c45de83e717ea2562317c13d07520c9403980530f5202ec00385c118aa027c2e386350c26171431c85fb0bc202642c0858305c2216c0a48147001e003405b815d041a08841128223011a13f41be408d930e25944e8804d011904f61d480070b8227dc4e780070b8227dc1d48a03064a01cc02987a90176315404f85c50c72186c2c8813c8753001c188c26700be09e66478c3e800f0c943d4809900e6014c2c0862f181e027c2e185c50b8e18dc31c86350b5a180c2f085fb0c3617c4414800704f228bc4ed89f9170a28c460b8c75092e0cbc5b38a2c84f30264103865b181e0c9403985810b060b8442d8149001a0834112895d04f22fa44f74279864a01cc04c82e10292000c05985830b02191c6478053182e01941d4811f023a3222003c829064a01cc029862f181e027c2e186370b5a001c51783111371001e3178be310520c9403980530c5e303c04f85c30c6e180c3d48099149609e424b8007075316042c184fd09f60ea442d40078f5201cc029809f0b8618dc2d68b9f14a6001c5b38069148e0e545304a4b905218bc4e7c099094a280a13cc09f0b8618dc3018583066a066441e821d044209e2414c32500e6014c3178c0f013e171c31a85f10b8a18e42fd85e10b8618dc2d687a906e620a452582e113b6273c4fc4a4b8a7a1514260809900e616042c1885b0292051c42c800d016e057427e820d130e31ac1108225009e28360468964905314f4317854506e6130460783250f52) (ReplayFast.packedGroup 6 0x160c03d8257043e007464d8c3080f701ec192800f135101ee5fc8007017a08bc63b8231027a02ec2c182e100f627944cc8a5b00ae067c05c82cb0fe613f444881de80f70b8405d85810b0601ec135885b0592136c16589ee84d701ec12ac453190a0b2c4f3407b85c216042c1863f0fde1fcc1d282c909b60e9c05c89ef033e050408a85d90bae18c431a85a70bfe178c009820d028600a403d822102ba283209ec13d125d08d637683010df508c61178c77017a02ec003892713ee274c4c7805701720b2c08a85d90c6217cc0fa89bd03360762117c0bd174e084603083f104ba02aa09ec1f91431044600385810b06249448d892f188a30ba086c3f1015502f605e821118ee044409e810d00ba082614180aa83430a14055413d817a08441f4813d146206666398a54827b04f45198a6505c2136c118413d8a7a151426084530cb604f41d484db13f104f62c0858305c2164409e88588223001c2c08583125e24cc49f82e109b6311442d410d984e2dc205ec007124e07e44fa40bb8176093412589da817715ec4fb40a388a6289204cc453028d0216106800d033e05244f2845313cd001e0038c510b06323c18b8007800e323c2c08583010a26a40ad80230222001c042826b135216042c18c8f02b603044bc81210132095462b80dd00ee028c4ed85c113ee068426d89f9017617445f340bb87b20f6c2518a2e8147001c042826b0ba20264042800704d626a42c08583191e056c0608979024209542d085ad0c6e174c0598053021d021604c8007191e021405185c10342129c0078581170a001c29e85470176162c4d640bb8b022e1429e8547087a001c0298159134a2fe44db80b107c6027c2e386350c260f9c193864a8147001c007809905d616040428b850736001c6478583014630344d689e3016205640ad80c10b1d028e04c80850b022e1429e85470b160bac051839b000e014c4db89a5134216741f180b107ce192c19c89ab07162fdc2d5800903b5028e2c08b85000e323c02983ef1932192c0118339173226ac4d289ad1342268c018838b016201a42d686370bda129460b4085800e037405180850b8202ec0ac8647014602142e080bb0b02160c647815b0182026412a8159000e03745bf80bd00a604345cf899912fe27f4016812100ea223427f809e821b028c04285c1017616042c18c8f02b6030404c825502b22dfc0298077021a082404f410d800e03742e082c900a6170c31b85ad021a136c1d6896e821b170c31b85ad00a60eb44c34085800e003c04c80a3017a303c0cc85810b06323c0ad80c104aa056432b80a3181e026405e8199021a0214104c3dd07be2992042c20900ee16042c18c8f02b60304059825502b2014c04f85c30b8e18dc31a85ad0bae194c1178085175626341d5896c810b01dc029809f0b8e18d42f885c30c6e180c2dc8221000e037413d8ba909ee20f419a81dd074600140cd82cb010a262c11a8944845f014c4c889730c362752086c5810b06323c0ad80c10166056408684dc8333001c4db80bb134a26bc4d689a100ee0f7c00780b1000e03740298583013e170c2e386370c6a16b42f8822f13120b2c19981d909ee06644ff422f8162001c11780bf12d2168409389b0845f01840038053045e2fac032899f005200c40d38027066e26aa117cc8f00c2114205ec0a30132001c06e80bd0b8202ec0ac82550c8e2dfc05d85810b06323c0ad80c1016605641b98bfb000e0374029822f00ee027c2e386350bae0b2422a84db18f2261a22ac05318f225ba164c62f133908be02989fd133225fc03a8121179502f60518099181e165c1b98bfb000e26dc4d789a1001e12a403b8007134a02c463289b48147323c1f580a300be127a051c007001e02641f5822f02b2323c12a85810b06056c00d80c1017a098c17580530146274c5d5898d12da279c03a812117422e92051c09907d6028c1178159191e09542c0858302b6006c06080bd04c6008c17582c90b1e0e142cf819f00ea014c24b8455182e0f742fa899b130218a416581210b69163e4cb858f12f90b264b7858f131d08be1758007135e26840038c8f0592268c0cf8077134a02c400789b3180e23fa051c3eb191e16042c1822f02b6006c051849f84ce02aa051c3eb045e056424f809904aa16042c18c8f02b603041758a4104c6028c32bc9e50b3f26644bf858f859604844ca449f800e003a12acc8f17a628f2051c33107b601dc17585810b06323c0ad80c101660564029809f0b8617142e386370c7218d42d6859f0bae17c40518255131a31e44b642558b02160c647815b018202cc0ac8053033e004c016896705962eb2051c5810b06323c0ad80c102b225bc4c780a313a508be1f58099000e26944d7824700ee08bc133850f092e26d400789de845f026400389a5000e268403b8247001e26cc65589b483432f5c62a89f2814704842d04099800e037464785810b06084405189a913f2056c011809909b604466348a308133028c04c825713ed028e1088c8f014604442e08259045e0682088c0a3000e323c2c0858304aa04445c283bb135a008c0ad411184aa084460780a3000e037464780530b02160c24f815902b608bc05980c104ae13742c784db13ca26644bf819f0596048408885d90c6217cc52c81de8b1f05644fe898f02ee043226ec053133a)))) (q (q (ReplayFast.packedGroup 6 0x54a040c24b033e0202107c223033a083a2e2c5c50242049c57a45c595ba049457345c384b60a3a1a1c34306821542126c075049a1ffa2e0cbc30109037616580dd178e07622ddc3e9064d16e620182ea8b6b04c40cb430d86420c3203dc05d00f516ae056802b00c914861fd85210b110c2e18580aa8b53040408480c3057d169e19683748b47151c1b64501848a127428985008b430a54172459f804a0daa173c29b05cd1676122849d0a262e0404240df8836037a2cdc2df061906a60d481d48b2f15642a982dc8087010c5b2415982b2023a2c7c0bf0239162e0b880b9021d0436134810c841f090c527820e8afb0cdc1b5457b866e0db2040c0810b76083a2a3c33d0676154227fc269062912360dc848d0bf9137623a80268983077460d8376894f02e408a433580ae0cd2199c057066512960208b64894701dc4ef449f80b216aa21ac435086d0506128814089330f7460944958aa62dca249c583171112460308c9a891f01c4611406980a601a2032c05300c901ae029806a80cf014c03341d980ae0762107c075041d05160398144829301cc0a4437980b20de21bbc05906ed0206038808086eb01641ba437d80b20df21bdc05906f5077e02b81de83bb015c0ee411580aa0452087c055021d044e02a8112810701c404143af80ee0eba214c6350851123631a85ea88c718dc62e44278c6e109a230c60d0c65117e306862c88bb183431144558c5218aa228c6310c4110b631c85e8802716a4009442b8b4e004a214c5a30025109e2cd801287ab02e402a8be0875b154c2be43ab8aaa123a161c55905850b162ac82c483cb017c0f242f38b060bca1d4c55708510e9e2c0845e874b160423043858b021172193c0610709047602e811c864b155424643078aaa125217cc55509210bd62aa849285e3155c21642eb8aae109a164c55708550b062ac82c0858f156416342bf8ab20afa14ec58305f10a062c182f484f3160c178426b8b02118a051c39b014509562b48578845f15645ba420d80be2d52003c007126507ae003892883b7001c49741a3800e24ea0ccc05d02fe04c408e412982fe01740948bc882b30f542c4414780ba05fc097811c822313c411c40dd82e6015c1658648817b00fc5b240a3801e0a74007825b0b060c5c053830f0b02151429e80bd01460a3428689010972044451540a3817a028c06e40bd801e2f444d3800f04b6160c18b80a7061e151429e80a3051a143405e40a3801e2f44051411189f623f205ec4b9145613e4140409f8c6e177a007c00f02b22722037c007125900760608026801f001c007801d123a07c44d3401d801e001c00e800f0b821614037809f017a07c40f5823914420b842c08583140e289422987570446271205ec09f05c201bc00785c1000e044405e81e9125902f600389290b0216142c18921047202f2088c007126d027e00785c1000e249c0f889f480df003c0f7806e80f705fc055406f800e07b4496401d925e07c450c400f803a26bc03b807b135226cc0078591136d003e4d48111134e26844d283eb1366301c0078007123a016c17585350a8a161409b81f70286267c4da848f13561204037809f015e051a04fc19b00ae0cd44f584970446027c287406f934a0fac2c2851100de143413b827504c608e43ae4111934226944d98c071352003c003891d00ae016c1758319065204dc0fb899f0222051e32a8946813f098c4d1406f80ae0fac286850704c6125c629401d80f60074518809f1466114c50c8007125e016c29a85450b0a160c09b81f7028628b4249814704c6087c00b806e828f271c50485810b0a27dc11c82230ef6120451a4143808a2d9209ec5650a61027e519845313f228242a2853d0b0a148c25c8a350a260a0204cc2630a1d007600e8199013e007403d809913f616444f385450a7a161429184b914c6144c24e889305fe181204cc09914c9027e03d8329003a027c433809f13f6151429e85850a4612e42c88a630a2612743268604822308a40578ba8813f27ec18c82eb02e601cc003893f14ca04dc0fb8897013e259401f800716ca24fa04fc9d1015e08a404f40bd84461d5a04fc9ef00ae2ea2042c05703b500762c1808504c6087c00e8278810b323c03d82eb02e601cc04289e513fa015c0cf82e1013e001c499803f16ca04dc510409f93fa283c2c085850b0608ec4af8225015e1d5c10685fb0c72171404f846514a9021603d826b059204f405e805b007e08bc01f82e105d605cc22989e700ae021431c85ef0c16126402d8173060e305412a408580e617842fd8143010902f603d82eb000e24940888c45033e02f4098814700ba0b840b98073000e14d42a28585023a008400a80b30292179431885ff041a0884111809112420f4c168848d03a904f6170807b05d605cc03985810b0a160c11d81a3027a089405787570c761d6422983a513ce027c0cf85ca8347001c2c08583188a068c48c42c985c2160400385850b0624a4509805b08a602f409b81f7047227043ab82270caa2552135c2eb02e6001c49389f313a6280402d805707ba114c05e81370caa28040398951015e08c604f85c90c62189c2344143844230ac5f9815d130202dc0a1422f817a04dc037413d8b0a08ec2c0858312aa25842298757129607dc05ec329028d01ee29e854700f602ee0bf843680f7) (q (ReplayFast.packedGroup 6 0x27de0e3830693eb0d4c3fd49f389a225524f7c41f13d714bc15949e780ba018421e499f84c61432126c1730499118e1f7846290bb131442e45d982f2176206ec25101b926364cf898c829305d40a44867898a219a24cc25b0eb1016602c84988c5b0b44316448f815a123a4f2c2a104f1278e1f383b493bf11c427249db82a226d24eac07700ea138a4e9c12916d125162b489448bc30a841794379865a0de224fc5e1093d1a060cf868093a30d543fd49cf81b619ec21f868493971994331843f0cd9272626884cb09aa242a4e3c4fb09f2230a4e2c473096d270635784c90d5126f63dd88a901b61c224dcc4c309a2133c46348599182216445d4113978e044a4dbc041017e04ac08049b5880a0e9a4d9c5510a8e26c623d8026835b06b45c645098ada12da0c3c1870629141e28380a90a1126be149853092cf12a44b34645819e18a227fc6450c0213fa4d6c0b5021d26ae0bc810e93530f245b183238c6a0da218fc273063d00ce1918032927f139c49f41d9833607624d3c20b16ad269627d83011739268e1c68393153d26865e6800e931b26345a38399169126361ca898c933f0e2c1c8838f169526760cf8334933706dc15b4999849630d24cbcaa7070e2a8a4cac4eb0b11263e4c78aa49323028c003498f95420e24556498d872e2d3a4c5c529056512fe23983aa897712fc29f84ba931300ac5d2498780160df2318c4030c6125ce0cd897293030ffc20e497f89d20ed22f0c011000a17824bec5ad0c1e0dd24bcc4ef0b1118de31b82be92e7091419a449f893e02124b7c54b0a9e06ca4b6c32d070e0dd24b4c19b12cf094c042496585d604124b0c3f1064d05262298148894f05c425346818496077a334c68112c219a406c871c92c3035406d86b68d031a0437280d70fa125762c1858892b3133c5cb495586a625462378482929b0d442698482929710141d385c70c69251e0c0877a8ae715742b9494585b22e5249fc473064918ee1d5832500a218ea49dc2a501d60b1249bc4f1011608ea499c301063924be0e18236925b070c16345c18b8201a22b3c56708e214c2494c29b124f0c140d84925836e0ad2490c3550839247606c82b29237036c15949198ac215d2483c2931203035415948ff85260aca47ec46f0909225e1d184de91270e8c272489185b615fa435c02b0bc70f6c2f1486188e6154242dc20b09c120a62ac85888f5313f45ce41b184160b920d7c1af036215422e2c55103620bda27fc075048609c21d7c3db06620df460583ae88c7180c1dd429f80ee0f7423140af81e20b1a019c4950302065c27f8181061e181416e85e90b8a057418a80a10152099412d826105ee05940b3814d058a06640da81f7039206f40e181cb004e103442b88290a4613a41b383b7086e156c14f80af121623cc46386cb12260d4c2208033164d02be1b380af0f5223dc4658353098e12223d4c4fd10b6131c3d486ae815f237c48788fb0d8e0e8c27e80af15550a7e1b38861053e2e5c26688a9117a1a9c27e8443015e2aba430c86110d622362698b9690d71aa43d488c290c31b0c48387a9806602bc3d44829905221845cb88671212135445d486789a6133c46248618abe21642ba485d8abe15d242cc4c9099a131445f482990b2158c4144859921624544798859118d215e2b68479097120a6414885710ba230426188cc90af216c42b84fb1199217626584c71221215e42d84fb10ae244242dcb2b15d62b5c57c8ab1164a089409086789053125c41488f70ef2221c47c84fd04e6132c595485989a2215e1a98488907b10fc2bb4829916222ac45784c90ae91e9e02e87a68bd3100c2f444ff830213fa3ffc44516b91fee23784868fe70ffc20f47ef84e60c6a2e2c2a1061d00ce057803314ea2aa40918a7e806702bc2e2803314de136c53b4033824600ca2e2ca7909b62a02057c5c5015e04840938af709b62bba057c0af024a2b6426d8ade815f2b8c26d8ae881032b240928ab2806729b45428aaf15122aa40578033044a136c04047a994f62a1c5488a71151e2a3454584db0246106c35d47a780c210ea2efc5df06f5037e0268104807700ec06f477b84c202aa3afc3950ebb106c2234759830202aa3abc19d044e1912323c3e309360dda189c3ed0c8d0bb60c282ed06251bfe03f83c68df71384376c2fb0d2f081c13c465b85b215fa32bc0ed058104260e182be8207042400a81028cab13e42ca46538a960c92326c2610629192620282ea8c8f0cfc193463f8b0216221b8c52d090d0d9e1b3801906e118ee19c83688c730a4c15846378a9a0bd231ac405075118ce0e782c48c630d7c164462f851a148a316c1cb058d18ae22185768677152c1d5832500a20cec1b4462988060ea2313c35f05e9138e27c84e28c4705441d3462188ee009a30dc55d0aed0c4e13083128c27107c29385768c1b03e416444dd88ee1372305c405070918160a8860388160e9a2ffc189015517f607d82c4845b09cc11645fb81b605822fac5550b1117ce2ab85888be3069c10c45ed80ee01d42f5c46f09c917a607d83a888b30ffc22c45e580ae185c60e8bb71842002404245e386620e442f0c3770bbf0c4403445d980aa12645bc81148baf00c4058839700d1174e01f808e8ba3031c0a341538306031c0a945cb89e20f5a2e4c40b0709171e060817d02ca) (ReplayFast.packedGroup 6 0x6d4162422b8456136c3b84b4989f22caa2e2c5830b8a1cea1b0c36106b20a9a5a3c4d10a292cae23784e0964f0e8c5da4b2586a6260257cc0d911fd2bde0db89d093cb0bec10389e495eb0b4c32b4aef86962bae0e582f895d32f0430848cf804e233c050831513c9074e07b81d305892b9e025816c95c713e4520464d85ee19341794add844e0f12554c25704f12a8613984f90a311e7e5ae879e953f139c25f4a8f89ce0c1a542cb5d0f292a062738adc94f30d3c2934a7787fe2d7a537c4f90a29296600b802506d1149e2bb85270839292e0e6830694430ffc2b3499b8ac2157c40e490d970a10ca1b1c5650b290226276801901120d8c3ef48cf921a233a27bc47109ee13824c5c4bd096e078c286494d89f215942c9490d8142086246ec4d50f79234e15382f2919f0a9c013881f829a1cea153c2a70552009a409cb85076e296421e47df98d20f5a3e5c25704311f1e19c83b48df711c427e86fb1739093e1d1824e8f8b033c4ff47af8aaa13b44ae479989aa2e5a374c2070dd11e5e29682b08f0b13e426f85250b29061e17982f704c2061a3bac47305f11dc613985188edb0ce41dc47518ea2133c26a88bc8ea3243426988c88e9b0d7c3a6874f8a960baa3a6c35f0e9713b419247438f221b6e5518834803b007436d473f904a0c04445473d904a2a8c3c0473b85ee2e1c179472f89d22572395c2eb06962542390c4d30ae91c7623b81bf07551c664c58576880b139c430407d88ee07041d5401d80fa10141d383f900391c5e2b685508e2b0ce400fc04f06d500761f383b5004a007c00c801c8e2723fc37ac0cf07511bce40f8774868f139c1a346e985f60a022b9c4e70ae51b961aa89808dc30dc4158407d80fa1b6e1fc845a8db301441b646d7836e1b5631c88248da30a4413c461381b2184a334c207047915ce1a38c688ad3086413c445b87ce0eda1e1c5430a9a12da03ec07d08b613a4275839b0c0a0f0c46987210f961dd21e1c3c308b6181403e856909ce1c7427586d7036e1bca2b4c5690786116c27584e900fa139c1cd85730cd21f2c0db84e9102519a62748a6d09ce13ac1cd87790bd62ed4571820709ea288425d854d03ae1d3413c82930aca292a2b9c7710f96233a2b4c3c300fa116c27484e70ad20e6c53b456989d6139c274856908de1db44a687628ad30e6c53b87708787116c27584e90c0a01f439e87c50dc201fc27387d109d21f141cd83c506a21eda03ec45b09d229b427384eb0736181403e83c30e561ba436d872f0e2d0f0e27484e709d60f0c3a180db13361d421e1c8dd0fbe29e43c2407d873615cc3688a9108b6139c2748605078601f42b9839b049e1ca436a872d0ad22e5437a829305660b6c33446d5873629b455043c38da215cc03f839b07851b462b9807d08b6181436884e709d21c4c1cd86d5153e095438c46d595021c52368c07d0ae6116c27484e715ae0e6c1278a8f0aba29ba297c52f056915ce2b986d107360f02368c45b09d613a4302807d0daa036c47f874a8ae7116c275860500fa139c36c80db0e9d01f622d84e90c0a139c1cd807d0da21b94548839b0e7613a439f8573128a1f322b9c5730f691cfe27489330f5d1b963e38aa90dc91cee39f8a910e751cfe27484e715091cee273824f0fb91b4603e845b09d2139c1cd879715221e6203ec60508b613ac1cd82df09ce13a4368873f00fa1cea379c6390de5188618383ab06c61882571c77115021dca40fc1b70c72207a56fc28d0651116e1fc845a95bb06d41d54ad981b2198a56bc1b713f90a7617d829c8ae710fc2b94aaf84c609e23cdcb5d0f352ab621f8b5c9557208c55187788e9f23fc3a74aa980fe0f141a787ba94ef1f2c46781b710270ac414988128e5f06dc1aa8a770e6a121c23682550e5d29de24484c514ee1cba553c29302792a9627a8a40954706dc31c4aa1953e2a441278a770e512a7e38981b71336186c20d87fa95230d542f583c5044e27423a8c0db11fe1d42547c8df04aa236a53cc07f14f217ea537c0db0aee0adc21f81b7113d21861a389e2891b15b4430424f88e213f426f407d8bd60d545da824f078a274403f807d033a12343ab47cb80fe0f0a22dca6d0b06180c22d8a6f0b111d0e3a187df0f960d54546c07f078929fe1498a7e95170a2411c4a8989fa2902543c35514e908ee11c823b038a023a542c7c70f922a0627e8bb494ff06d41584a7b840a174c11f4a798276180a53bc40b14790f061aa83c094eb036c4f5c9eb084129c606d861294df14cc219457389a615ca536c33f07da0ed2534c1c70471299618a827894c704fc3844a61829a05b252ec4cf09a61f0252dc0a70629007617583a906720072306c4cf09a2232a1b0c3610c192966053811c94ab046421d4a53804600640824a4f888a15da525c2fb059929262068026948f0a2411f4a418aca0c042ca483d8aba20f251ec56d086528c606d8156868f0d1c5184a3789922e5a51ac55512b928ce0c180c702a928c619c83248f3b2d743ce43ef87de1432517c473144126be1ff89ae945708340fe4a258aa62572510c569096d286627c84fd1189285608e843c9427103c2a84a118142009a507c0db11fd283606d841e941314b41594a078e6e036c47c4a0389f62e72500c17d015527fe0da82b693fb036c15b49fb85fe0c724fcc55f0aed))) (q (ReplayFast.packedGroup 6 0x5f4600442b865e00f42154af580a631f24d6c17913592bce1f0896c86eb0f6c198837495cb023c00c83b4822b05e408a4a9585360bf41664a4b965606d41038238946b13ac1458522942709b41944a118116172a4fbc4ef13ed189e276862680fb13bc03e49cf81ae273a4d7c289038608124d0c04f171604024c7c1c7097d256602783688ceb0a94160412195ca2a540908af28a830294053850c80df1554273806f03962562037c3f900dd143e4c6898e868f0e0c281850883eb15042a180cc834b11d41ae832481430c1c1d5847506d101be2738555034a07d42fa80a10a46140c282834703222d942c489a100dd02860d285f503ea139c38e852307ee0284192854b08ea0b2428780e9142102860fa84e707ee148c0d285f50e3a0d7428780a10ce917d6273830b86ca292a0fac4e7061612fc0fa81f300de17d231dcbd5001d0c2e18581f503e601bc245c4e70be90c2e142828d034a139c18383ab06ca11dc0f2830b05ba2d94100430b81de069627381a5064a15142fa41a589ce18ec1fb852312aa0c2c5c5833b0aaa06440a18193061e0b740078203040a0694133848b0556143c4c8c4b10aa118ee2738555135e122c0fa81e70c7626442c4468785fe1a1a4d7c4e70aaa25661d585450b1125562738a348db70d9436d494d82fa056a490c3b7001d234e013814d11a520ee206834883d730f40f545738ada284a202c4e707550c2e2b984e7067610141c2414f829e0c2a10dc25704350d1e1a383b490670a8416041838306031c08e464b8c96003a3bfc2690a1d1bce3bf87608827103c06641ab88260e141d383b5029e06aa20bc4170de520a612c84b88ff30bfc3f5478f866e1caa3bfc801108624a444c47718f56082c3f347678756153415f47538756153423a8477058a1d1607380268e570a8c15280268db70d7436d472184ce079236dc0fb0db51bce421830510011b6e49d82c50546009a33bc0fb058d19d65ad802701d20ea2076c0ed058d139641d83050ff1105e18082ff0fe9030e06180c50aa10c2e20983a686130c24185436183260fe409e86db06c2139420b8767088a19d220bc94d082d139636d836109ca19dc3a88b968cef19dc5cb8aa309a6133c407467794ba105e201872a86c31b6c09e83610cee181420b89590f1d105e23787710aba1bcc39084cf087e11bc4a8841712a91c863bf89af0ea51bce4ac87448cef0d8436d813d0cee1bcc21f87bf1546256441946778cee2e1c21f8b710f8119de2ae867714ba2e5a33bc7210ced19f633e84450f6d19de551880486c30a8457a83608ce319c421f84430cdd19c63b184450ce10d861b086db027a1dc422189590ced1dc64ac877686c30a8436d813d15ea0d8435dc6bb087e110c35546bb915a111435d436186c210fc221892086c30d842228bbf0d791b6e41484950db62f1436d8771154620dc5df881087970f2c2c44955954e1d22414c5e9177620a457b89550f212bde5dd8af7106a245c5d9889895ef0a8409e85e9177620a457a8af7119a11043674af789f22dfc268887d15c6204256ec56d09712486356868b15c61a6a1b0c871115e2b8c402413d8326248409e854f075203e4175854306c227461b58981866e10ca1b0c7a706c1253626984cf0ed1248609e8629119f06240b2864c903f1e9c15347718fd21d1c5df87c28db71b6c3c847438f6606dc3b0472f87ee02aa372cba50fd11b5e101804303f9188e263891489cb0a8407d82c50926052c40f88cf0751113e12d8314827b186c09e422b971a0afa09ec22b09ca113c09e457986aa2eba227c53b0e5e0a842bc8b89089e1d0c237862307fe1b5c55387548daf26041aa8b808c471e0457b88d8827b08ac272813c889f1f343f3874716961f6a09ec2a10522181409e8bb90c0a1b5a09ec8f7104623e4473846f027a13e45da844f129915e62a7862289cb150c2bc422b8456125430284e50dca240c1ff89208dcb08ac24a84e50c0a1dc43728b2511491dc63c088d913a206dc3b887da89cb08ac24a877911ae23dc30288e7074611bc458835109ca2b743fd422b892a08aa36bcbc307fe2c9423787c3154e2042115c1930c0a20a45dc83f910522554302882904562dcc36b83ff083a0d4c46684f9169d1b5e30286d70fb508ae1158bc58ec21e4c27c8a410ea92f0e48289f3117108ae5b98bc307fe10741a9841f019e0b140da84930276116411588cc97871cfc412890516f7159432a4b7396f6226a414c8f70ef2160c4588bbf11f213a44148b72977f134427c8b7e977b06440194bbb85aa15fa5dcc903164a232a5a7cb4f083a12045bf4bb386021fba5d7c3531149248647b892111c52eb61f980aa86c3153c1b04bab88061c4a379c6f30fa92ea626987ac974f0e0425b4ba589a21f0a5d0c56d0aa226c623c89b096e306dc5b848cf880e233a5cfc15105e52e660678b988ceb03bc33a4b8789f22e1a5ccc34b05e1233e0de81c9119d2e360de81c9004d2e2655587d8970f133c5bf495592aa1e4a36dc6db0fcd2e0655188188ee30d543b84b7b96f6134443e4955970225543b54b8189a21daa5bfc8fd0a2e088c5954b7b92aa21f25bac1c9058913fe0cf824309fd2dce3ec81b70c72208a5b8c7fb08360ada5abc64505652d562208980969f08ac5da481f8042207a5a5c3a315211dc621189d1019e) (q (ReplayFast.packedGroup 6 0xde424b81dc894f094c000427d835e087a123c16f001205f40c08a6b156a2b2c560827d00e62b3c55f81ed03d22b3455e8ab70162091c01784a715ea0f841ee8ac5158e12cc18944a7872e0e445618ac509662d9a230c0b107ab0024535410d849204321cfc39915910de6035839707222b0c5b38ac4866b05fc0be8ab307aa2ad2196c17f010109f60c081d99582164456541bb957a067e0f68abe821b144c13e405b80c202ac3bd824104ca096c55d8ab9157a067c0868085016217dc230850109b60e7c5634009801200a60f88abe80132b240048ab9159a016c19a8ac307260fac0148ac5065a06ec55d894704c62b0403d8acb15660f8416584c083772ae45668029158a128419a8ac307260de44cc4029957200240ec8abb033e2b3419a87fd00862d9455b867d003200a44b08497133217bc2168abf037607e44c9400980120cd63fe814280132b3455c8acf1586129c564839300120cd2253cacd0a26170219acab70cfa0cd21f8c39704a30c9c19b8ac283b30fc402d894704c62b04055807b04a205f45598ab50596129c2ed8bb703b2185a086c4a1093a2b140868ace83bf090412c825b15722b040cf82cb03be2f1c253430d861a2afa4cec49d1599185e0048ab6801b185430b8b77176e043c0068084826304c455f424b848a092c55e8c09157520fe2508acc8ffb04dc55f45c1957a07e455f427b844609ea1d7c49b09b60eba2cec0751339151e1e485468003127400089ec873f0fb4030849d0ef62aec0cf89990b3a2f7c11185ad156e29b41e48ac30bae29ac004c1f7157d000600080090b8106665598081073d05ce0f48abe8067066409880c7156a05cc0198ac0853313ac14482988fe31fc43fe8305107d1fc618082ff0fe12fa6443870501b61eca526ca67149a12a44f44bd780a20dba5eac047020d2946027810693db094c5fb49e193c212742508a5093c327b424d89e08d130bdc0c282788d0f1a1c3444bcd88360e1c35147f986021fe2161cb8d0585225e238889696ff100c38b4b7389ce072c3b349e788fe14c24e7c2fd03611c6606a8718939713ac14485229327088c55e467d956e1204561408d80b202340a4462189da18822dec543057d104620883848533070c11c40d185320344159448f8b7a123a330c5550ab219843dd84c50f7919862aa855909a613343ee461f8c1e187a05dc6610176279c20d867d01b22e5c4c9431180d60c441ba49938aa6155436389510d991c9627e86cc8d1b0f341f383fa8cfb2f542ac8665887e110c33d466193ce02ec33085530aae2e5c35f46618cc2279c0678123024e19f405e86648cfb154c2ac819302da0b740c189928ccb154c2ac8b7f125519864f385570aa6199433e866101b6272a330c67d0ab2154c4e786608cfb154c2ac844301b2035c375466593ce155c2ac87250cca1a3433e46658e4a155c33284450e0d1a364f387250aae02ec06a89190d1928ee1ca8a4293cf279c299853916e5279e05d8a268e6f0f4c5e7472d874628ea05dc0bb0e5a1cdc1c98bcc8e6f02ec39b872d13ce15542ab8bcd083622a426288ab07ee161c0c58be8979b155429985570a720fe41b38a1b16e704c421b40bb8e6e2fac39685550aae15645b9841b0d4622a43db84c501aa22ac38383f713ce161c05d8bcd17ae17fa5b9c73717d61cb42aa855707f20d9c50d8bf1088622a42628b7311552fc639b85570aaa1cb41fc836714362fac35384c50d522dce4f385370a66161c05d8bcd16e6148a5f5c5550aae2f2e21f8bea8e6f1cb44f385550aae161c39b838d07320e4c5e583f707f20d9c51c893116ca00642dd80bb17d32f345eb80aa97c715542ab857a97af0a142914bcb8aaa14cc2ab853907f20d9c498812f086d1cde2a985570ab222c43e180db01b21c440c886ae8e5b154c2ac8bd717962f8c39687c301b60644388472d97962f8c5eb85550aa6156439b87e101b60644396473797c6154c2ac84d10fd2036c0c8873697c715542a9855717c52f2e2aa855717962fa426984d511d52f2e5eb811f087e2f2c2ac8a5d099e036c0c8870e97af15545eb8bf1087e2fce22186ad099e1a9a5f8c5550aae2fa45f5c44509a61ada5f4c5550aae2f8645484cf115d2f5e2aa85530aae2f5c5f08be391da23e426888b097c303645ea4bd78aaa154c36386cf09a21aba5eac5530ab21a1422087c2817714cc29c80ba97a71a140db86c68e4b154c2ab85590fb21afc06a872497a31c9406c86ea93cf14cc29c89e6979b141461f4bcb8aaa155c2ac86a7032226f25e4c565060a16525e2c2d115bd292e1368a4a9787085417b459f802e167a5dfc1c709de0eaa5ddc35f05d50a5e14b82b2977318a402782ea975f13e4270498f89de263a5d2c4ed060d077612881dc86f3306c1bc44c189420944260496984d2143205cc0b90289019e19883db06ed00ae01580668f8f029c1fd454787ce1f1a26bc01500460daa155c02500460aac2a3445f89de0c9219ac49d12d217dc22f84d68017002c0088334971313ac11c4b8785ae2b7a5c0c0f5058d2dfe0c982dc96e70a140f680ab0a0612e25a7c2d503960afc2a18b94867b0b4c19e4b258e56009c07182c0867b139c0e5871d16d60eac161833d009e038c01346258a9e150c21b446988d205145ee86249427195417d8a12949711bc525848495ef) (ReplayFast.packedGroup 6 0x49c53e4031824a048c539402f89d613c41fd40298746115a00dc34b07362842008c2690eb100361e7876c80131a1c18083050d25001642c886713722332001c2a105890006008801b158a0184001800d157209140048a6b08c2014c00283e900022b340558263157601d40148c210b3a2ff424b85d716ce2b0a014c00100362b1403083e9000a02ac1348ac102f62b2a000c00d00062b3c0148ac100222ae4122800914d611845648acb02f62b341cc80008053006c56283e900220024535800500b62b32008cacb0006003455c824508c20024535805900222b0400d8ac500c200141f283dd159e2b1c1348c00803701cc0048a6b000611840068ab9048a20fc0638acc801b003412f8abb04ce2b3c0018461001229ac566851302e62adc107801b09b6181c5638bfd0a8e175c561400d80be00146008ac700520034562402980be0762006cacb00be2b34001800914d6001405583eb159e126c12484a3001a2afa00dc24304f5003601981791565000e0018abc80172d841fd4003959a015c0018005093a128456782111589000e0048a6b0016017402f806100062ae45628391157e07cc55b819b005e01a42d6860f17be021404e837a80170234567800914d600140058ab9013630240558abb003626645ef85ad001a01b408f802901010036004839f14d5002e018808d159e0024535800b000a16341c18ac507220f9c5638331001a18642db81e7156e00bc065806b012e000a018c03100ad032e0048a6b072200bc1ec85de80630234567800914d60014129809b181202ac55d801b13322f7c2d68031158a0f8c0634031801229ac1f8800914d601a401882508137094c0048a6b000a02a41ec809b018e124456240c78722127a04dc00914d601640014097823e0472046c00503b9004655981770331000e565808115660014031801b09222b141c8809b000600441bd805f09422ae2001c3910c2a18645bb85b71356000c035401b94d6006c02cc1310053002c002811c80372acc0408461157a096455c825b15820974567849d012e0372008c00508c22af40ee8acf092202ac56283e7001a0cc4563400d8722191a005c0cb158a01cc565800b157200a4559817901962b140dd819f157a2afc23081f103d200345358ab7005e01a42db810d15ea186424b8986801b07c4566839114d5002e0058abd01962b140468acf095200440148ab3000a003412682cb061a2b02008c029156602cc12b825b15762b0416580c7022900360468acf00162af40088ab5029a003412d8591158100360058abd01962b140468acf095200a4559817900222ad40dd801b000a09341658af715822afc563832100b2065c08f800c811b002c55e825d0659002e2308029156605e40658ac5037620fc2f2800b06f900460668ac100222af4046801b000a00a409d8023002a0c5c1538412819b00440668abc80230044567801b000a0974055801107d62b3a066c08d08c2033455c802915660cd40a0408d88c2004456780cd157200a455980cb158a09a456082cb03ea01ce1f08aca8023033455c8029156605c40658ac5037612a41f1801100e62af423082e10596044c56040738022032c56280cd157212a40148ab304ae077c55d401181962b140668ab9095200a455980b3003600140088461049a02ac55e82cb07ce2b0455f8acb158e0c842cd808c8023032c56283e3019a2ae42548029156605c40398055037609c42e68bb70c320042170c0cb158a0f8c0148ab302e206ec03980cd157212a4199424d81962b140148ab30166006c00280ab07ce2b2c2ec8ac6819b0084066824d08c22af4135c25903c90936066824d00522acc0b8807301962b140dd826b159e2afc0f88acd14d6126c632426b819a0084390424d81962b1401083e30e422b3a0fac029156601cc0b880b303761692066c029019604ec0668267065903360fa83c3096e152c06641d9800a326a089c25b04c22af455d84610b3904360dd820d157601d457a40cb87d2008c2078b7d005210da063cbc70d01015e0cf8ab8805306ec0598023018e2ad4039802901960434567825d04d2098c1338abd15822aec55c846105c2015c5658463158e05241ee8bd8821b00a40868abd04b60762086c10d158a044c55c80290152008c0f18326821b044c55c800914d6014c0638ab500520994560825f157611840658073037602cc00283e304e20934304815d021a0c642da8abe821b11840868acc8227118406580c7156a01cc56583e5022629ac4ce846112e6185a008c01112cd044e0658113073e2b32089c4a71599032e0638ab502ea2b2a014c01b000a00a4055401180220df2014c0291572031c55a80cb065a2b3c1f483e7158a2b2c1358ac70952114c0048a6b15920e3c08988b4866b006c002877c865b006c0028c3e8053032c0648021128625040f28029158a091e25784b50aa100a64a089430196032401081e504962b3c24b80c7156a0cb40148a6b07c602cc01083e7158e2b2c566833108a60e441bb83af0c222aec5ee814905be087a0ddc247066a2b3c12481ba866b0fac120832d80360014055424b895a2642123cab90036094c567800507d6092a0eec25d187d044e27a837309750376165811303b900161ea8acd048e2ae40bf817d03022acc55a8ac105960cb419a80dd0bb62ddc0028bb70b66))))) (q (q (q (ReplayFast.packedGroup 6 0x37407580e3096519f606587168a3710342ec44b385422e0c16881c9092620cc23cc0c102010aa65cb80051012104c13484790cfa186c25985570b0606542018629049a16e42b682a90a360084060873a8cfb064c20944798c3612cc23c8bab0f7512ce0ca867e893f0a841688108883b0a4c33e4413882621d420e8b96882724cc24f40f185a620cc11780f101c606f42bc80cb059f0e0451e42cd85260b2e180867c84d312cc09f8811109a075c1348bc909ea28d2134c8cb12521daa0ebc13f02a721f44998810827f07d409f84130596054c34086930d060a6c182856104d20cb445382cd10ba16540eb88ab09ea215c161426988860a6c1828561059e0b3442e82688d071a0c6254693908a110c0ca86948d031c2437e83050536217433e870a82a72d7409fc4b30596104c09f8195031a18a42c7830c827f1bc440287eb02a60fe4403880307fe04fc5af880c88270b2c20986930c461a0418e870312960cb443946938fd627ec3fb44138826188c340829b0d260c745cb84c50cfa21da349c31d10e91a0e09d86030d051a0618e88388827186c1658623061e12cc40487eb100a1a1c0a983f906ce200c1aa8413165a0b4c3ca42cb832607d416542e389d62a2a165c623059615840c8831d0d3618ac43842cb896620243f581f505c61e540c8880505961a2a209c295100a157440383ff172e279c5f242e38ab2201440682e30b02265403587491006104c54842e3900a201c17183f91005127e24f8808896712cc4668811109a2f2427c88ca896712cc340830505362e5c33e80048d031a0424fc49f172d1a0640484b3117e28dc45d83050d0112ce3f584b31231054e30185c90586054c19f843a894713e42514687900a110c345468394c622ca340c29b0cf919fe5f98be08cfb159416682cf0b2a075c08584f506ed19ee24f88088c8f0c7443e4627915e21c45d987628c471fe43fb87f9060a20e2310c1af0439185e3de8aa30ec9183e16b80108c1b09fc055460984ce2d940ff460790ea0ccc40445ff814e065a2fec94d02d917de0f0896e896712cc42645ef89b62b622f2c10d0589177e3d38a0087ab1e9c1ea43798f4e0de2124c7a704910d863d3836081cb1e9c07242438f4e090a008c7a7002106863d381a0813b1e9c04e40ed8f4e03b2065c7a70195176e3d389b08bb31e9c5d040dd8f4e03720eec7a703b913763d384dc84131e9c104433d8f4e0cf22ebc7a7164917363d388d28b831e9c3a943098f4e0c222dac7a70e5516963d386da8b3b1e9c5d6459b8f4e1cba2bcc7a7171915463d386208a371e9c4d944998f4e126228ac7a70bfd02ae3d380aa804f1e9c01345138f4e2d6a280c9950279136e06d80d70cf5130615082d3021112d62ac806a826306dc098447985a20a1c0e184788967211c267884a895315645b044a789e2022c11e44a39496145a17ec29b05fa158454a8b5d059e110c134449f901e133c408441d90f6133c43e42e388de0e8c1ff8355083a25445af85eb0ae20b8a23cc92d11120812231c8b10af22302154c2a9054203fa230c0e304571e9c115435986b20baa22bc7a701ee1d120e7c1cf09de1d9a21ac0fb0591104e1cd85c887eb03644f540578116015a1f8c2a1173d0f8e0278ae687b3066c5a243d78a9e0ea21eac3f501550f0e2c38522875f21bc268884c873f1d44487860d122d0df61b6836906f713b425f437981ca0b221bbcb6f15b90a9e205843684870c3c153864c80eb01d41218c2086c3153c2038409171a17f219acbbb0a96189a199c2fd06390cb609f8c4a864f071c1448a8f0e6e08fa190c7a5087e1e8a18bc0230032041a11ac23505fe0c14377403380661ad406d867e861b100c5b482ea85cf0b9c5e880d701aa1f62173c6bf0cda036c34242e58a9a2b72170ca5d0dc90b2e14a891c8587102c1c2840b0c06054c21a427b838e2a3a138c2ff189109a617382e50b162f1c4cc40f38a9a150c2a4854f035e16c464884b881cb0394079802684bf155c5bf425b87621042036c0b100d906ae01081aa84b311f41b0413d88fa04f202cc56d00b100ae056802a84a3048c4d6408d82ca0232126c403177106ae00a81aa849301345c94135826a1292122c4c51185083e265820e8023004451a41a7834e3242108c4d10a35083e27d851483f715544bc41d983b21f9c3df879d087e1f540fac62903bf100c4e982ea83b30764448868283b31efc24a87e7088a1e720e2c34b0dfd06ee277828714d1067e0bb820d04f1066e0cd891509fa245a0cdc4f909f6244a0ccc4ed07620d6c1eb405380e2014c056898880230fac0088ade830b151c2e4417d83f605de13281e482e7061418a4141880618a4175804f13a104c63cb848482430d4c21141159152110c353406180c21e3a089c04f14a60db2086c01700420402076c021004a2964310836c81bb03dc07389b0819b013c2d140cb818a2922063c3e90875027616980f50752153c20384090585026e04c877f04f1025e0608154811b03040be81548103011c0474005800a272404084d3099a2422040c9c901022442042c5330a7a2d82040c47d1392188a039c2d301d901ae274858880d313ac0e28a4680bf03dc001405d85f21534162405b840e0b9202cc479174d015e278823e806700cc38d80d50f9d00ce06b80d90dc500c6090803115b6) (q (ReplayFast.packedGroup 6 0x15c419080e3055e22ac262895511510abe15786ef0dea283c384437b8642038c26984d5099a0dec21f88e912aa23c21bdc0e306f61354266841996ba20ba1bdc4cd09a60c842c180e309160dea190c0e30a0614bc20c81d907521ef439c832107f2082c3da89df07360e8c2e487b88833038c20c85bd0c260a4c2c2891b083a064c31684c90dc623242d2887a8c5b230c3b285a510ed107638584c90e1d10662b8856f027e01bc1578763108a201449488ac855f10740da8a8f080a0d2c23589eb08320abc298462796ba16f2297c5030a5d184e37284c9109116f640584c9101d140e07184d5099a140c21f8393088a1f4c35a8851103a23c447786b907f2234437f871f0b4a063c44145a58526273a297cb5d0a5d161645584c9115d14be07189f91015140e26680e30a061e6c26684d501c62d7440e882f16b2149c0da834b151d140e26684d306f72d7441342fd87060fea165c1cb0b4a0de2039c1cb00e504561bc862d17360d7415182e081c707d407140f18aba293a071c0e3131e045407882cb100a189c0c9837b01e20b2c071847315d6072c25f84ed113a0d2c17e876286f703c416588050f6e29fc07882cb022a22bc0718775097e13b41bd8871063e1d8a1bdc34b0ec6064c44e82fd8dfe1c1a165c0e301e2045426a82cb039620842b0877705fa01cc52786bc85fb13540e584bf09da23542398aeb06961bfc39142cb81e2045426a88210fae29fc071811501e2135441087770eea12fc1a584ed11aa1bfc3918b5d088a064435e40f181c60b2c0e5850301e20dec16580e308e6155424b8775097e0d2c2c284ed0a5e149c22180730d0e1a5417e869a8a5f296400182a100be19f2281c2cb01c6072c1bd80f1022a0b2c0718775097e0d2c27685030a5e149c22182d30c5e1a1a297c0e30eea0afc16385bd0a9e013c03084328a071da4387845b11450dee0c982cb01c6072c16582d101c61dd425f84ed17160dea267c0d70001116e4648a8d07360e8c2e488b681e30b2c07181cb01c610fc078437b8eea0b1c027819502010b360e5837a8597045416584cf0a5e116c22180e3022a0b2c2678503059a184c0c8862f8ce22ecc34d4613901a1d2455087f6859b203c166887a88b7133c22d8a848a07140c297c7390f5a1e545d987c08a0710740da8775069629d4381870f0da62ecc37844cf899e045426a843f0f3d133e21f845b81c62d640da80f08677040c00042cb83260b2c071833b032a199219dc43f067606d420ec9fd0c721bc219dc43f0eea0d2c4f581950bdd0b2e165833b083a2a145ae8613031e1a2a20ec1b5150a2d7437880db0a5e283219dc11509aa038c239852706960d3c3a58b5d102d0b2e07180f181e21dd208ac56d01c62a7c49f805109ce0fe41b4833b130103c61a5852681c7038c078861b083a0b2c08a88a908861a9c0ca89330a05045626a8681087e0454475441d8ab215bc26982a9027e0c26275895c822b15640e184c105a60a6407982be81e303c4071861b022a1aec2b784cf09a60aa409f868709d60fe4149836706122274144852309ea00742e48b27114d0c262c184431236198c3508605132a0d5422d872d0d4903c6071856f0c3603c418482a909aa10fc475430981e20b2c307850306020c2420e87ba86130c0421f83088a07220421f88748597202421f881a81e315bc26982a9051213ac29185030a0a062c05540e381e20b2c30d8bcb0ade04fc34380e30c5e24cc438462f888624cc33f45f98af2000a182c1e30dad03c62b782cb01e204fc26a84d305a617e41c9843f103623ac427862f07f20c141b38b2c8bf30b2c07885f90c5f065418745f98ade04fc26a84d30c5e1fc42fc8b5d0ade04fc269881b07f20d9c40a834f167918be2b7813f09aa134c5e2839f10561e1c494886285970b2c30d862f022b1a0408a462f8ce2133c2698aa30d0d0b2e33d82fb0c360b2c31787bb083a2022317c2fb087e206c184c41d0fa10b2e2b784d305960aa4184813e8bf32d744154309831e15b418485030bf20e0c02c862f0a96153429b84e913c610f42e285c9146519ee33d86b70c36133c33886871546045237ac6ef15461d8c50786d28d6f19ec269861b0d03111421f86b68cf715bc30d86f505522e1c16587bb10120b3443a42cb8dfa0b2c499867a85970a4c16586810eb62dc443c46fd8f2a20144068b710e911bd626984d5087e206c3e888eb05262e1c16586808ddf1e543788809100a2b5c3a446e590d2133442546e3899a13243b446db93821ab235ac763099a1dca329c35b0e95030e0618100860f13b418344098992135443b43a98752132446e43a98f8213343f1437983960de20e6c3a905d6101c20481bf839a06fc01343a98e9e0be21bcc2f900ba11d423b82e081cb03941d44325834a0c942a5847706f115461af865317750c1e183835b0aa112d62c184b48d3b2a445a5839b0b9222d22afc471052a157c29882b307fa1bd20d0c1a103fd17e628185f88d270ea4170c0fd05c11a0e2a584af0879133e33284ce8d0321c426988808cff1a74269869a86d709341b585b88cf72ea43d844cf8f6e134c3e844b38736182a170c0eb004d0aa62098b970cf60aa4134800501c60b8414984cf032a1ab40c989010e1d127e2b6814081c70b4441982a1170606f40e4849f0ab2160c065867d0bb2) (ReplayFast.packedGroup 6 0x2c440928aec899b0fec3e3849107d612ea264c04f06d905f615f82a302f913160118019020111a6276835b0c6d11860cd850716a505de1018177065105f60be832888b707ac1944455931a265a221c34f0dfd102620482c684af015c253825704f9090e2e68027029a06041214239931e071c2778a2b047110d626d85ef0dbd074e27381d30b810d861b0843483fb0a840fe42a98ade0aa2215c53f0d0503ce29d80f28357008c0d5442388ea194a0a0c56b028110760ba846881db005c076441980ee10aa204c04f0b51101627585f2830b039c06e85830cfa06142ec43a98d1229921c5cb41153a0e2c59f437b847e08f413f821e815f0724057435f8ab2100c314824d01d61762066c559019a2dd42d1420d841a2082030c55900c2176208ac38102290cf627c8a130a2d0c960398b96848b0b4c2da82448643150450a430b83c219f2122c5d7004208aa106c8f50eee24a442941fd85a6118441941cf88aa004a0d2c513030b08542fb417395e20494549413f87d61432071c14d004d021e06e867c80d3021c034401d803a0e92050c0e3039206f405041158a9e10ca071c2bf058e03dc2da40a188ae16d4160409d854208bc04e817309250276150822f0be209e204dc2a30bc902662a7838480e715bc07180990142001404e807309de01f40e78bbf16d60b4c2a6847506961b6c31980cf05c21614221842280e7038c050809d013215bc002809b00e61b6c16585850886189a04dc0a1013a038c20e811509921b8c050809d01c6026404d88a300fe23242de856f000a072c09f887b134e184c00180cf02c504fe04e809901c615bc050800517361534577845a813716f42b0856f000a072c2768ba5060e0d7c1d585850c56026a08ac0e3013a02842de85610ade001404c88c511861d9409f86db0c5622ac08a89c71482102209fc5bd0ade00140e582d3045e184c4d3819510ed027626a80a1099a038c4178099027e23c404e87ff0d9104fe26a80a1099a038c04c856f000a04fc470843f14f104fe26a84cd105e072c5d2835f155a23c2050c09907f20284273871d039610142a5847516d61a4c23a854d12b20b12050c0a101c60264072856f027e09141fc818511761d94450869d03ea22aa0c2c47109fa1ea44f284e08143038c04c80e50142061427381cb0b8210142a681d2830b134c07184cd0132039441380a1032215c2072c4eb0532070c144820d047e07fc0fe82d30179028605080990642139c0d2871d05c218a2050c4cd0132038c05084e703962dac202834b0a9a0cf40c280e4855f01fc2674185887e111435c40e58aee149c4cd40a187f2133426980e311d21ca43c188db069e0aba04dc52f0db50266050830b0132038c2de8bab0751026604c809b061602843da80e30f7a13143dd81d9039a061412787b881370c2c04c80e30f7a13143dd84e70aa2028204cc30b0132026c18580a101ca155c273895d01c60c94406880b0abe1faa072c0a10616038c1228503098a159a04cc09901c90916071824511790c96389854b022f2a0431c40e581ca0a4c18580a10b4a139c0d283250e1a24042fa871d0d56009c08b863916de2a02192c0e50526028420c832481cb0c2c1bd80a10b4a139c0d28557101a1d2437888030bea1c7403f8095004e144c072868b01aa000406089b5100e0ee41d1895f0b110dee1bd85a5864a131418580a1117a159e40482930833159c1fe8712864b0c2c05080e31016230c3b2870b0526140c273841911420acc06780d50c6a1aa445a832507460d2c546441981c60c2c1bd85028617038c2b784d3099a0c2c1d487dd00de134c26687dd064e1334373874107f21f2403f841907260f1a20cc4cd0f350c2e26684d50142038c185882f0ac210642bb844501de1b2220cc0e3099a1354185882f09a624240508419177e152c389441981c6133426a830b0e62134c48480a10f1610641c981cd0dfe0d7c470441989aa133418580e308310c2e185856f00de0c2c0c884cd09a6038c41385718ffe1b0a185c0a106160c9c26684d301c62eac413430b8142038c19084e707f215c418581a5099a0e4c222871d0a26039433586b10dfe19ca2b8c0e301420c845ae84e70616069426686f70e3a144c072868f088a1c621bdc74d01410c8626684d301c61e0c394861b07260fe4157c6ff11b50286071856f055e0c841bd82a9075216f42c281c70ae21074050826d050e169426488c910f6286452045a581c616f41378876814313bc050457181c6283c2de452f822e2dba1bdc321055e0dec04dc4eb01c615bc037813f12ba0a2429d852307ee026a1bdc099055d0c9e2758326813313ac071828907f2148c1fb809904750c8607184d5099a0c84478843f08310c8615780e306f620f4190437b89d61334269852f06f60c9c474452f89d6133426983270fb90dee2758327087e13342698a710e510c8627584cd09a623a414481c70143015c11f808701410abe071832106f60abc33083a90f7a257426284e70f750abe19082af06f6038c29785bd0b0a0a4c0c98571099223243028a21116d15c64628765176621da297c0e30642160c157848b06f60fe43028503098a22f444f824f1165140e405861711750abe30d837b01c60abc0ec87bd0f6e1e54332819515121eb2157c37b01c60abc2de8585141e1072157c37b0c36))) (q (ReplayFast.packedGroup 6 0xbc16985590542010c00181bd0386072424981830b062dbc2864097814224443f7888e80870a84003802f05aa0b4c19282cf0ab2010c2b6820d0ada079408684c50b0611541538383077608741798479012e011c2e587c6843b06e42e5804716de19f2106c10d0e760794153808c8143134405042058d9a1b1c4a886c706a61afa0dcc0a307f504861928460821304d400140d785c217e2057c02304f9028618e889a813b0e2c04e8a9707222cea04ec39707122a62021c4c5099100c62838325061e00c2004c23505a200240904031882e0832004c0d7001100be0038559005e04240188309013a0a841178285037a06440218304806304241fc80070afe00c40e581d7005e0c9420b85e9061e0d9c07a8b2c806300bc08482bf0a92122c2a1855900d6153c0c880af07720afc2a782a30a9a19dc1b381b900620e04050410982120a84419802f03fb001c46741098afe04242838007064a0c3c1bf41b9808609aa0bec0a912d22aba084c02f02120afc32b82c1037a072407380a101970e040654109805e064401780a10ada153c152805907020c82057c5c901420cfc21940a38152296a04ac8f709fa23ca01ac46d095500c61a480a0805f00bc150803103fa02541a0803500461304003809d014a0e1413e4095806a00bc01881fd00460a8400385c914aa09f201ac035005e00c40fe802309820a8400383b1013a029413e4035806200bc0fe8023000e00d419f82a10b92062c13e4035806200bc4198035025610ea01ac02f006207f401282a10982025401a819f0b0615641fb8521040500d600380350976078c04e4095806200bc0fe80230542001c3e383fb04fa0f9c20840358a0a0272017c095021215345df80950212150c5ca809502121524003830f0ab200bc0358325082e00d40cd8507000a2d1201ac031012a15640848549005e01ac057824500b2153c051402f812a070c017828909d629ea017c095125a033c01881c31702001c187836703ae048419280f5005e00140cd8507169900be08482a30a8615242a781c3015e047c2ac82ad092e00bc01a8b00805f29ec017820502f900be054802e806b088413f808f043e2b4c58f8035033a06e42f3842d17be16bc4cc85ab163207bc54b42058ba60812106c00507b104863f882d1087a048207ac409069e23b204ac20d0afe2dcc10683f9000e00c407a845b06ce075c0038325082e00c4057809501ea0c3c2048b3f15a60914012832b043a2c7c11581b50ff61e44471807f0e6908ae1928071082e0c3c15682bf16020a4423f8035044e0674115863d0eaa06e42b285e70a621004213420d806202bc215820d039611a4122420d8afe001c018842b064a105c1a180f5064a105c0eb82c7036a0834196825b0585083647e89f509a20832163c2c7057e033c148822b06a610842958483073e12bc1d7442b806203d4003830f015e02542158b4f03960b1c15f85430a9a0a8c192821d082e1224283819b15aa2c845818227173a1e32244c77512b20cdc4e283eb131510ae2bf80070856116e3f88325068510ae003842b0afe10fe192819b082e2e74209443d882e10fc168442b806202bc04a80f5000e0eb41928417061e075c1b3840915a610ac0da84890ff60e7a215ca2d0ab20b1c15f8b01019e153c14885430c4208ac58f8421044e14ac0f5848285a3139417f83010fd903d607a82d084d70814135820088270c940cd8895148220c21a1c865105a243c14d8342869f0d3c1a988de88130d441a988d6868721940d88788845710f43bc417382e62cc2018c0430061077e1a184ce806300c4150883303ca160c0ef84c504550b3e1678646860b080c182819e859f104c43e8301102100c60ef80310212070c49689af0c4a16a402384c50812060c2c78603014e00bc3ef83fa8063116c1608543172a001c22d82c1052210ac01882ce88b7001c0ef84c5061e17fc215864b045715643128b6f087608ac2b985ba887b23dc0d8885488732cf454d8397168510ae0bf850e87af0c9420b437f882e066c599434389aa134c36241df83be0b461eb82c0822b150c08a42cf864a002433c869903621b3215dc0a5051d09f60aa864c83cb060c42082f28197032c2b6832100b1068e215850c800f001c16881950087010c5b28041058d05f613e823682ef0d0c21c40a3859e141a003c2d102ee152415f81cb05a205dc2a482bf08b6001c0bb82d10afe028c2c08b850a8a14f414183ef034612dc002417782fa0b440f28195031a143c15d82c10a9e150c15282a3087a0b442bc838102ed0aee0f2817d009a0b440ca818d0a1e06f406581770ada0aea0f2c1e505a20b04141817d054a15e42a1854f032a0634055850f06fe10f20f2c28302520634248843a82fb0b440f282bf0a86153c163817d02520aee15d843c895f06c40f5c78909a21e4a0f2c28305a20b1c15f85430a9e04a40c6843d01560e0c0f240a3851a07ac5e24007801e001c0f581e701450aee2ac8205009a0aec0de850d095e080a196c32d1069079615f820105460792287c1290cea04721dcc81300460ee2157c711114a22c435782af0ed51156287898d13461152286c5730a36009a281c67109b71de4220867888af008c1b6405d85f2017423b847508ad11ee23d84bb0366098c09f432d8e6a21b41968902899f1b3c26886c6824b) (q (ReplayFast.packedGroup 6 0x37406b80731199037606b8b971199035e06b88910d59035e40780030f822be447f8645115d004616c8010819b0b6c1d640cb83a2070401340c389f21e142cc845304e102be2a28bbe814306dc05040a9861e003a050c0030f41027601685e28137005422b409797a619e2010c021002a075204acb0d07c22c4a043c07d004e074418340698ef2036c36e406189f22d1a00dc9510036137a02fc0f907c60b2202ec40706b1016e12e86088093000c0d4403382ba00ca021c0330ccd00d61438238806329bc406402f891e16aa004c0f508c5000e003802f0006002416a83d680130c740018009005e0b5400383251002210c14d803100b60a62018c007005e0b5404e80038006002401880e480070a8400480430006072c0e94003808617a40218605000e0c9401782d50012010c25a85590b0600c4024850105a60a84050836700ba000c05781bd092610340bb80a9027614fc2ad83b710760dcc5de8279040e017c0758035098e22c445c88a514ee232a02fc325012a017c06584410e49017602182a103f90126192890f121620b4544888e808700c41508009005e001c03080430396139c38e8068808700bc00480610062001c16982a105aa12d404382bd037a012402e80430c520c94157836708a9021e00484b500620a8401782d3000e01a404d859f0b7101a60cf80a900ba0682030c1f70211017e46584fd118d00c615085830012156402f8031038601a406e8087000500c6004855912ba1474018405f80120a842c1802f05a6156402f806103860a24275823f000602f402381ff0962092c25681a50185018600382a10012017c28283a9005e0b4c2c185f104322e4412f809a80bf001c004802f05a60a8405085830ab200c40e1828909d60374001823f017a011c0d181fe80bb029410c868880630a840038031005e0b4c0508376801300bc16a800700120c9402e8917113620dc02f806110de20dc4c789290f25017e02f802f05aa001c192805d113620dc030c19b1481017e02f806080bb001c02e802f05aa10fc0048007005e0b54192805d082e263c04e80970fde0d8c3aa409789f21fbc3c8405d800e00bc16a8009039603b404b82cb00be01741a5832505a6104c50182fb06020fc4408869110462d54412405f8012072c00180e70596017c15085830ab203cc3ba409781da00240e580030542001c192802f05a60b540308097009e03dc1ae893b01ae0374066841281bb085406e40f788f20bcc17d8a030825025e0048379005e0184150800903960b4c04d819f005e0b4c00481cb0136000c15080070ab22bac5b5854b0a7e13bc2e284790082025a030c0090396000c150802f05a6001c16684730eea263c4d080311276018456e40ed800e0c9401782d5113203b444a84711002159427c82a10b2a0bec13c8207175d03b600481cb00060a842ac8775009e03b416580e70b0603ce28d837c81db001c192802f05aa00244c7876103961dd4166832510fe071438240eb9656244a06ec1c300060a8400383a905ee09fc088823702d20202066c9a5063e1d52065c895126620c2057c003039206f415080070af217340a681810c9902860c18186813b0c94379409783fe1f2c2e1827880c305f42a083ef0c1609f2018c1e3035a0ea2004c02f05aa002400282d3000e0c9428380310336018455881f7094a000a030c007001200bc16a8325012e066c283800500c22d34090838f16ce2d42030c3950241010e18985bb0b9202ba004c02f05a6002405e81f700861294001816d058a06242e88543054a0a9c0ad4043800e00bc169800903ee07c402182c505ca15040cb4043805e04d4004c5590012010c04e81c300c2000c162854f0a92150c12b849f06cd027600485e900c2010c004802f05aa001c19280a1082e0c3c0ed809d0ada033204ec0090086018401780a105a60a942a1811506da0f8c0258183054e17f2030c043001200bc16982bd01f603dc07384c901da032a021c009005e0b5400385590086070c0308003058a0c3c0eb854f0a92150c1928257082e0bf404e40618086070c004802f05aa001c2ac82b901ee0c94030830f03ae105c0ed80dd013a0fa433e81e10366267c56e4061805e002402181c301ee0ae42ac8184808700241b0802f05a60b54003832500860184050c0070ab2160c1508003037a07242498243029a146a021c009000e0c941b0802f05a60b540218061861e075c20b80a103d610e2021c00901ee00bc15c82bd000e15642c180dd00860c2c0ff40438b862aa41474009805e010c39b80eb03860814004800301e60b12004c02f00861cdc07582050386002449d832505aa001c15c80fd084a0434187841703be076c0304205838608f449783d103da09fc26641df8b6207fc23d823306f50436004802f0572160c1af40eb80860c94004802f05aa001c2b686290806093421982bd057203ac08640a98152028c2b4410d821a0c3c20b81db06bd043619b80070ab2160c06b82470bb606cc10b828f03fd025e466887d10222b8c46540438b720026192802f05a60b54003804303be0d9c39b83d10012070c076837a80130b3c050810d00120c3c04b8b4283bf001c021830f005e0b541698325059e00240ef41eb89b6110447688f90422221a04bc09703d5077e0508439021b110444389fb10a902860ef82048087) (ReplayFast.packedGroup 6 0xc94460407b8c0e196c16f826880ef0aa424a88c080e312cc26f40698cf21d1c06c877880cb1f6c3938907104900ae015875480c713e40ec4055864a1254342404d8556007a024c7470ef201a44f540478d82239c22088b8808713f40ec404181ce1e8201dc4e707f2218427385550b1200ec61d863b0a4500fe5988b2f071e2a4a01dc55509ce18fc1fc83f701e900de2aa848c805b162429d827880570284416401b89f2006a012c2e706750066012801903a9008e057848a801b00fc541800d161604340068b0b007e00ec0118ae101162c44178841b0d4604e42188b95006d003601f8a830076275c4ec8b15001a2bb40168ad100560e64588402b80462b8405a803f1506022c01585ad17de011a016c3d300960102006c03b07d2008c570803f150600b40068b0f00ee022c0bf807b162609041ee8043161205ec02481dd160e02c45f340499612018c589404380760fa4090803f8076008c4eb89d9007e2d9c0228143066e04bc31483690af60f445b7871d0c4a143201dc00d161e008c570808b161a0f6c024804302ba0134097814316162c444b68611178200ec0598146809b2c3454180fd00462b84016800d161e2c34045831080870124586800d161e008c570808b16222c4c021812f150603fc1c78ad106ea1cdc30a8b0b08a21d72021c17f001a2c3c0118ae1011604740c186290b92032457d82c108a6010a024caed001a2c3c586804901220dd2024c02315c202d4045861516ee011e4d58b1280830fa4041403f9616008c5708b1108360bc4023857f006f0c94458400d804601245688041007e003401b8b0b079e013201bc03702ba003419f83ed00aa2bec589817500462b8405b804915a22c44045803b0b9e027c0a2844d079a0eca01bc04915a2010401f8036801b01245688041007e003401bc3cd011d00365898b11161a008c570805515f602dc0248ad10116057401b800d16150106589805515f601245688b11150601c4586838f00ca0574020406580462b840458737064a2c2c20d812715e501560248ad1079a0f9c572804902ce2b42024c39b00aa01940118049161a2c44046808115d90236588802315c2022c0978b65008a2c2c1788bcc81032c340118ae1162609445bc8af280cb27644eb83cb00c9015654180ad00a9019619f83ed16da01941fd407193ae0f345b6833f07da1a34032c97f0c7d015602a8b0e80c7164458b40559622008c5708a83005a022c03285b308a2151c3af8b0a809b0ce41918b6c801b008c314804b079e0ce41b78bcf185a0034277814f019613741d5404996160ce402289a88083008c57080b707c2022c20e844d16c62c2c01bcaf315d200ea011c095161a0fa40118aed017e012401b89d713b201345be85b9085e26dc020404d812a2c34024803706820bac031404184920802011c041018a008c0858095161a0fa45be8436808f0e4c58a404180922c2c5888037008e0e540208a82808f011c57d8b11006e022c2c585dd16ee11742d98447082a013454181330229013601b808b13b200ac5688ba3010212a45ea404780aa2c4c0bc80370b8e01240468649017204cc54182df089a0254586808b13ae27641f485df0482011c0ac8ad1005602b42d6829f161e0cfc1e583b4808f09040458047009a2b4457f8071005602b42d6823118060f943ab814d162d010602085b9020d02e60818101009a08ba04ac373012a2c440248b0b070e022c2d3861508a20c942254049962200dc0458049161a1cdc5688547161e2224091409182222c42031c003062d01260248a83009e2d940958091006e0c340ad404981722b44048804f006e022c4eb89d900c62d9c2b6815b084a03041de8bbb005e0884024820081830fa402789d90afa122c1fd40b9806e1cda048c03701221cdc5684091817e2bb40608afb02e202cc588808b021e2ddc2d98889150603dc0154083812226541fd4037806e05ac5684037806e2c2c0ae816515f605b404581711626162c2ea8bdd017211342298b63161d00de01b80ad11122a0a01bcb1102da00dc0ae817d0c2a16fc0bb8083161a0ef41df8a6d161d05f60458b770b16059457d417795e62c4a0b6c12915d9041605f8041025604120b4c8ff0f85056e0018a50824f187c224412580e603ca091c0ff150504461c68b1481ff0e3c19883db12fa00aa045c08b15062c4409281270221022e08f81430246022c1788041000603fa045c1231622047c2528ae10006022c222857f05cd048e588811f0312056c570812315da2d9400a811c82b7047c252414d84c62c1207fc10301fe031417541218932080a08ac003020504160018104822304a457041078006041a086c397162903f61c88b1481ef0e6458a40e1930a260c2c4401b88de006a06ac057034e24da061c423037e0c1a045c4350d461c1c06a87b6810f0bfc061407d81ee03f404584ef038e01f4043837b01c2298207ec35b08ea117a07bc08b09de155400180f7004600641ad8199142216241a2858312ca17f207bc08b09de15541f9858917b6192a079c0fd01e603dc44a410987461e1207ec0f3063a225207ccbe5036a0c6c2d0826d040e2e2207bc301106103d6490858881e7000c3f281930e6620c448381950d9503b650484e081d70c9417340e78df2036c41140e5932a1f1a06ec325106d01a6034874681af)))) (q (q (ReplayFast.packedGroup 6 0x126c51483eb04ce142a00eca1b00a22f8c50e8391001a281405885550aae161c2ac801d17ae0ce450f809d00ce01c430c8a530b6e047c036401d801a28140588a1b079200744358a1e805b003410140219256289c1cb8006803b286c1e9895680330e6451d400f947e0e5c52f400d8032003400e8283001e00840c6858c804314dc1c1813f0a11003e00685370a66003c00c8209001a007429b854115b900761468019801a14dc00c801d03da008200ec325001a006414482850a6e0d1c0558053138609b42aa8553005600740168499142d00762a98559003a1d0a029c00d003214dc0f380218a3e2b7200ec01d00a6062c2a980210015014e2a985571555008600385550aae161c2ac80d906a601c40898a1a803b154c2ac826f0f41006600c800d057614dc29981dd10520a3a00cc019030209fc18a40198032003429b853303da2b7425e83830a82183200cc019142e14ec2a98325082e0bcc010801d005b15542a98301111d00862a985570602221a00ec5550aae1564003835314360d9c04d802114a20072010c27f0296167200cc3250aa6285c2aa85350b0e20dc20b882d005a20d41038b48801f0e0c25e400d8032003400785530a0e066c5334019972e003e00685550aa60012006c00f0032017c2a9828503f212445138a1d001a1284092400f814a00642a985570b0e15640fc80210232041408d800f01d601c2010c5330a7210da00cc05f00320a3414485970aaa155c2ac82010042037c00e40198a3e017c1448285003207cc003811f00ee27a449c8a6704a6014c521839514bd014e2aa855706ce0f241e983d514ae258c0b783df00a501de003855300f601dc5b389e1002101ee2aa855307260e5c48f8923127a120424e882716ba03ca03bc553148a277424e80108033001c2aa85570ab20804513892b00320e5c1c885bb0db22cd202fc1ef03da001c4958a27072e0e4450d8b671439003e08e80a70a29001e24a832502a6064c38880070f86017c45880db000e003a02fc0070f862eac408405580aa221443884950f32221a02ac495110e00ec440888d10e100fe41286390fb5007e05781fa8027007c009401d803a288a018c031044e08a44f84031937608944df401d817625d2005c00b0d3e064c001805500f600fa005c0310d9e002c1fc86b280171b3403b86c700be007436083190746002c1e086be80170ef4005407b8006033c31482e680ef00c4367806f00be00c419386ce80bf007402f86b30d9a19e401886cf0d82000c02a803b0d8e025c2378b4b056e121c5cc86be80bf00c41fc86ce80bb14a4148852d009b2ebc3768654807f23fc348401d803a1b3c018c6cd15c61a4200ec03b13f600c41fc86b30b02000c02a86c7007e19e400e866d150e101435f401d8006054400e403f8d8e000c02a81b70c721a42013c7cd0dd601fc3a3401f803e009c2ae801e804f01cc2ba801f892a19742f686590076275432f4011864a03ca005c5b9001618a402d812d003e10ea005c629001616e426b801f0e2a0c9401381b9007e0044134403f8b92033c3e381550bc2193414882b30f4207640258ae30f65004618784170021009e2ab8405061202a2008c011007d007e19b801e8023129409580c707f5003e0b48810801718a4040807b01de222424a800b00b60c94187841715262cc400780110d9a1b3c1cc8a6e801f0c3c20b812902e5002e03d80ef001e03a42ab802700ba0394005811d018d009e040807708060bac00780fb01d2017c2ab8027010609240d7825703760132041c00f03f602141b54081880603a403b805f00ea100c17580ef066e10cc2a181e5087501ee202800f81de100c2c0853d121a003c420843680ef05943144075804e207c5e1407192ea25dc2c4406b8006012a02dc00305b900c6192869880231aac001805500e21a6c008847d0062016c57180d680b7016c008847d0006015401880710d36139c52084f509fa148c35481f3153d016e008847d0006015401880710d36016c57180d7172a14fc08b401180b601ac03a807705b2251400886a901ae158c261833c80ef1a6c03b80d715c61a2a03bc69b00ea272c552868a80eb01ac00180550cde06dc31c868a80e3196c02dc3250d5d012e19287e88073038c39d403180d600c401d80d6806301ac03d805b0062200c276807d144a00e2018c06b00b601ec1de8031101a020c40381ab0096276c01cc749101a13e428887eb052a082c0d882fb0c46251416c85070652086c58e403180f600c4402880d0ade190c32084f900e21494294856309c2137c15882b309b206741d0803901a6073a038c4f90caa0bec03882b301b2224434540718a5a0a4414a84e10d2e1faa02dc6430c821bc403b880301a2203427c805b100a036c48d8a7501da0a5c296852906960d5c1a684df0caa164c4fb84290a320e740bd874904ea01d202dc07b0102203427c8077100614440418807101a01c4305846b08e229b417c880b145e0d94066805b07dd020e12782551015020637881b513fa0adc322880480f700c4039881080972efc0e3898f09de27dc26e880b101a012c33484f680ef1bc403b88050c621f1419a407781b627f44f581b506962e92035c06b115201dc43a80070f76202414982b315f226f40c786a680ef24cc404406b8102155c03d88470b0601ac03b40818282) (q (ReplayFast.packedGroup 6 0x158c270820703ea025c5ce83ff05f61b4429840278086009c01a80090a960d140194017802e145a019c4ef00ea032c1f182f4804f010c01940258132196c01f819300a2009c01280b702c5024e09d8032804b00fc013819301260092013c65b0326000c003865b007e02cc04c80a8804b064c01f865b0006009c0fa8024816f23fc03fc06100fe0252028c65b00a100fe001865b002a026401f88ff056602dc026c0dd0a5a0a44294804d007102a615b82b300561ebc054400f801e00c205bc0a905650146001809900a223fc02740b391fe026632d80030c8a064c0ca80ea811713e404540818ff600e2003c04b010a06540fa800b00a201ec0758007083e1fcc0af83fd016500de00a803700a6014401d83f90062023c00d86fe806f02042b280370b29012e00a8053016e012c04c87ee816f005401d8031016e009c047801b078d02de05b83f9009502de28880af806e02ba05ac01f001102ce09d8008800f110400340b18726001a02cc44d076d00261d3800880870544004401f8816002200ac01f0086004400f84f5002a012c01f84eb0032016430e8bb10c9502661808080803f0054025803f016100562888037003e00c401c8bb5073611bc00a80810aca2f2404180990099005601c801f001200c427c8bb50746023c2788015094502c604280af94820202056c8ff012902ae001808e81530a5414980668123023c0db809080f30c74046403f89d6064c1458a3507f208ec1fb8263031a02aa01cc03900f224cc01f4031864a00c2013c325004d0106192804080170c94005402b864a00aa012c325004901261928048814f0c9450340a5864a066a050c32517d1027e1928770813b0c94421409b864a226a04bc32511ad0256192881881230c943b7408f864a1f32046c32510fd022e19288e481130c9436e4085864a1eca041c3250f55020619287a080f70c943ec4079864a226203bc325100101ce192882280e30c943bc406d864a1d82034c32510dd019e19287f480cb0c9442a4063864a193a030c3250ea9017e192870480af0c943804053864a1d1a028c3250dd5013e19286f8808f0c9447c4045864a194201fc325106900e6001832500721cd441a81d9031e002c57c88ff0c8a23da01cc325106a07641928907032a002a01bc063009500d60a7800880670e94004403180061f84018800b105a2be41498b5711d900c60188195111d00c6499882c805f2ce459b845315f900060008308805b00044ca40218002257200cc0010b11005e2658006801b0bfc07c4009892a0c9400c8007001a002447d80171209003600688d9001223ec1a881b5004213ac144823f00f20f1a010c0030fb6003446c800911f61e040db82b10a5a006c243401d836e1b8200dc351000d002600d89050012240c5bd8824801300240c9873e803701bc004400d8036217c412800d0666222a006c01b10be209400689050012240c00e89290f01007614580d51469006e004800d120a01bc47d825900060a2402b81b5007d0036004800d11f601f4276808900360d6c00e881f0e3a00e200ec9030f02217c00187db052a249c412401b920613e4004800d11f6022403e8781003611ac2a6847508ee00e442d885e803700343a588fa80331b5400c400d801a00562688006801b002400680148033000c3ed400d8036240a004c00d11220024192893310490026004800d064a2244445400d801a0c9424a800a801f0d4c003400d800e07d424a8003001a03c43ed400d823e00340018033092a03c402389ef11cd003624a80f10e4d0026003800d0012196c00788fb002f0184481401580061f6c0988780801f196c004801711b20034007878100061f6c41280070846030c00a885f0526249c4814015802a160c40f820f081e00dc07940178012196c00787810e4e1bfc1a58017039a239a00bc443000d003e32d80090006019400582d700690026004800d8cb600341928904801b0c94007800d0cb623ec00b80030cb60194307800a802f196c39e400f8cb60c9401d8904801b000c32d83250fb500263cc8006800b0d542434001801a006400080090aaa14dc2998553001e005c002400f8032002409a800f0b0e008200bc1f10971003e00080090aaa14dc2998553001a297c00284b903e2288a006c00f00030c9400c8009001a154c2ab85870ab204dc0fb888916ca02f400b8045047e00040348b8f005d00062c3800d047e15542a980e112d625c44bd8001090208a43c440198012001c5138019143601145f18a1d071a288a00cca27000e0e4c511400f801a0f0a004c007001200642aa855707f20d9c0074009803215542a9855707f20d9c498800900e624e200cc019003a003400381ff009e00b402883d3006101464988399147d013e2aa80070aae0d9c22a83e907f500c62c3800d047e01cc0d6804f005f003401889531292088c4a74019803a24e44e68a5f003200ba027c5550aa6155c3c887930ef227cc3c4402f800e00342aa85530aae161c1ca838f1472282c1b383d3077a08fc4ad8229005e047c28140198b0e001c00c8be3009e008605d80e0803b007401081e90a6614dc0288be3097a154c19280f30a0e27845264021800e008449c800f8032003a010c021000e00b61cb8393126900864988007003228fa00ec0211256286c028802d144e2f8c50e801d092e) (ReplayFast.packedGroup 5 0xd2c1aa827b0061003e03e800e802b06d40db8a8f00610046008801513f600140324015800200444fd8064802300ec007400b8142055a004c0a111fe01da000c001000f000c003803903ea011c02a8ae300e5001e00c8015008a036c47f804d056500160028193000a0024003800b0036008401c84ed002e02ac1ff8b5f0276004200bc01b0042139c03540118746042437484e28017001c0fa800300f5001e0fa800700e60014008800a8013007c02180088023036401c801b05660fd415b8291069606d437d87750021001e002801b0042139c0fa800700aa2be4005c1910015001e01c81f50322002c5718af9008d001600b800509d20082002c017007600c400382ad03ea00140118027008201cc015835506e20ad2013c29312660ab403680a11249008e1568026800b005c00382ad013200dc01d81f5005a00c40fa81b7004614b4149800500e5008e01881b701320ad200bc01701ba07d400380a711fd005e01f80170046018200bc1f5000e0ab401f80450096010403b804f002e01fc1168161040e04ec15987ef05220a72027c1f500e62b5c0184017855a01044ff807704e6005a025c2ad03ea24cc05088fe802f13b425f801109f6005a022c04f1266017a01fc0990072017415980078006001a01bc0ad011d00be00a8053007600bc01880370036020c01c809f16962a4417480358736024a017c03b005e0214012c195004900be02582ff0036020a016c08900e2283c030402980de006a013c0910c72025200dc01b00320964018401b8032006c021802109e6009c2a78008804f010c17982f704c206242cd401b803602ac0138019006204f400d81b7056e1b84067841b0c52025a00dc0390062006409e8027074617ac014822700360f12014c46f090a02c43fd40278032018400c8193004724cc0364019807200640c9802305da010c0a5813b0b0600b40518315089e25a4132893700b2009c0fa822105be00bc27c83a3005211645948b231636119c2328055008a09dc27f40278326160c016809b12660372011c1f5004e09e41038213004600c42c1802d0032010c01a8039029604ec5af8b2b0b3a022a01ac03907fe2d2402340278032010c0c9802707fe00ce02a893300e500be045808d14820252013c0230542005400c82ef0522010c09d8031007211bc1588b5f036a129c55380948033160c0168023006202d40178281040e00e42378019004d00be0fa8583005e00662788018805f0bec0c9802f00660c7402a40338046064c018835500f100be0c98191016a008c051805b00b20d9c017402789c2224c0454023931e009c011803900fa0044052889708e2))) (q (ReplayFast.packedGroup 3 0x40038004801b003400c8004801b0f5c000800d013601dc2b2859509f200e2006c9fb002a0272005c001000602ba000c00f0006004403d800b00e20004006806480170044001807b007600c4005801c8023000c008802f07f2023a008c00f13f6003c01d8031002200ec00d80159266019a008c00b000629d43708057036e0004024400f807600c40018085001e027400583d70b42081c040803b006206d40db82e300d9003e00080048017000c0088085002a01b4000809d0016004400a806d00aa003c00b808c802b004400180850696007c014809d002a2f9200fc00300220214110805500be28c4002809c802f) (q (ReplayFast.packedGroup 2 0x29c0ab800700d10016000800d000601ac0538157000a01a2001c00d0016000c004808480170034019800f001600e400884f901b60adc00a82ff0606018c48d8a7501a20a5c076852d007a137c197841900262fb430087570a5217ec0a48592802b1654294891a802300e402b82ff04e2021c01a8784801f) (ReplayFast.packedGroup 0 0x49503ea0094000800300d6001400680010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22594 : (runProg 6 (evenMask 217) (s22594,get4 s22594 0) p22594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h94 h100 h104 h107 h110 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u48 := (R u112 Z2454 112)
  have u111 := (R u112 (R u104 (R u80 Z2489 80) 104) 112)
  have u108 := (R u112 (R u104 (R u80 Z2498 80) 104) 112)
  have u128 := (R u112 (R u104 (R u80 Z2500 80) 104) 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s22594 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5441 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z6484 u111 111),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u57 Z2093 57),Z3524⟩,⟨⟨Z268,Z5611,Z268,Z268⟩,⟨Z1212,Z6763,Z1212,Z1212⟩,Z2576,Z4793⟩,⟨⟨Z488,(R Z5832 u117 117),Z488,Z488⟩,⟨(R u63 Z1560 63),Z7531,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2848,Z4977⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z6160 u111 111),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,(R u107 Z1805 107),(R u126 (R u121 Z3156 121) 126),Z5290⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5470 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z6548 u28 28),Z1076,Z1076⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3729⟩,⟨⟨(R u71 Z328 71),(R Z5658 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1268 121),(R Z6859 u108 108),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2623,(R Z4838 u100 100)⟩,⟨⟨Z548,Z5976,Z548,Z548⟩,⟨Z1637,Z7659,Z1637,Z1637⟩,(R u104 Z2920 104),(R Z5017 u117 117)⟩,⟨⟨(R u1 Z828 1),Z6244,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1877,Z3320,(R Z5325 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5517 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R Z6620 u111 111),Z1129,Z1129⟩,Z2257,(R (R Z4321 u91 91) u100 100)⟩,⟨⟨(R u65 Z418 65),(R Z5696 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1337 u94 94),Z6892,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2665,Z4881⟩,⟨⟨Z615,Z6030,Z615,Z615⟩,⟨(R u65 Z1700 65),(R Z7780 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2956 121),Z5203⟩,⟨⟨Z897,Z6360,Z897,Z897⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z3378,(R Z5360 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5573 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),(R Z6700 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2345 u110 110) u111 111),Z4735⟩,⟨⟨Z467,Z5744,Z467,Z467⟩,⟨Z1461,(R Z7097 u28 28),Z1461,Z1461⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4942⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z6092 u111 111),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1756,(R u57 Z3022 57),Z5245⟩,⟨⟨(R u84 Z947 84),Z6422,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1995 7),Z3443,Z5406⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5448 u91 91) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1025,Z6500,Z1025,Z1025⟩,(R u121 Z2119 121),Z3550⟩,⟨⟨Z291,(R Z5628 u117 117),Z291,Z291⟩,⟨(R u84 Z1221 84),(R Z6825 u108 108),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4800 u91 91)⟩,⟨⟨Z492,Z5854,Z492,Z492⟩,⟨Z1581,(R Z7588 u28 28),Z1581,Z1581⟩,(R (R Z2873 u117 117) u127 127),(R Z4996 u100 100)⟩,⟨⟨(R u112 (R u80 Z788 80) 112),Z6172,(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,Z1821,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z5301⟩⟩,⟨⟨⟨Z35,(R (R Z5495 u91 91) u117 117),Z35,Z35⟩,⟨Z1088,(R Z6566 u28 28),Z1088,Z1088⟩,(R (R Z2185 u108 108) u110 110),Z3756⟩,⟨⟨(R u71 Z332 71),(R Z5666 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z6870 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2632,(R Z4844 u100 100)⟩,⟨⟨(R u80 Z573 80),Z5988,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7722,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u57 Z2941 57),Z5042⟩,⟨⟨(R u65 Z845 65),Z6260,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1893,Z3325,(R Z5336 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5527 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),Z6632,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2266 u43 43),(R Z4405 u117 117)⟩,⟨⟨(R u65 Z427 65),(R (R Z5702 u100 100) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1352,(R Z6897 u108 108),Z1352,Z1352⟩,Z2671,Z4895⟩,⟨⟨Z625,Z6046,Z625,Z625⟩,⟨Z1706,(R Z7801 u116 116),Z1706,Z1706⟩,(R u121 Z2960 121),(R (R Z5210 u91 91) u100 100)⟩,⟨⟨(R u84 Z904 84),Z6380,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u104 Z1951 104),Z3386,Z5368⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5578,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1175 71),(R Z6712 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2423 u43 43) u48 48),Z4745⟩,⟨⟨Z473,Z5774,Z473,Z473⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7169 u108 108),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u126 Z2812 126),(R Z4948 u117 117)⟩,⟨⟨Z683,Z6108,Z683,Z683⟩,(R Z1760 u100 100),(R u121 Z3046 121),(R Z5255 u100 100)⟩,⟨⟨(R u84 Z998 84),(R Z6442 u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u104 (R u71 Z2010 71) 104),Z3489,Z5415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5452 u91 91) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,(R Z6520 u108 108),Z1049,Z1049⟩,(R u121 Z2126 121),Z3644⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5643 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1235,Z6838,Z1235,Z1235⟩,(R Z2610 u116 116),(R Z4811 u91 91)⟩,⟨⟨(R Z517 u43 43),Z5860,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z7593 u28 28) u108 108),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,Z2878,(R Z5000 u100 100)⟩,⟨⟨(R u112 (R u80 Z797 80) 112),Z6192,(R u112 (R u80 Z797 80) 112),(R u112 (R u80 Z797 80) 112)⟩,Z1828,(R u63 Z3231 63),(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5501 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,Z6580,Z1105,Z1105⟩,(R u107 Z2235 107),Z3823⟩,⟨⟨(R u7 Z340 7),(R Z5670 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6883 u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2657,Z4854⟩,⟨⟨(R u80 Z578 80),Z5998,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u1 Z1672 1),(R (R Z7737 u28 28) u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5048⟩,⟨⟨(R u65 Z856 65),(R Z6280 u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1902,Z3353,Z5346⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5546,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),Z6650,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2308,Z4581⟩,⟨⟨Z446,Z5712,Z446,Z446⟩,⟨(R u84 Z1431 84),(R Z6961 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2678,Z4921⟩,⟨⟨Z635,Z6056,Z635,Z635⟩,⟨Z1724,(R Z7832 u116 116),Z1724,Z1724⟩,(R u121 Z2964 121),(R (R Z5218 u91 91) u117 117)⟩,⟨⟨Z909,Z6400,Z909,Z909⟩,(R u104 Z1962 104),Z3413,Z5376⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5588 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1196,Z6737,Z1196,Z1196⟩,(R u57 Z2518 57),Z4774⟩,⟨⟨Z480,Z5780,Z480,Z480⟩,⟨(R Z1495 u94 94),(R Z7248 u28 28),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u126 Z2818 126),(R (R Z4954 u91 91) u100 100)⟩,⟨⟨(R u7 Z716 7),Z6126,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1764 u100 100),Z3079,Z5271⟩,⟨⟨(R u84 Z1004 84),Z6450,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u71 Z2022 71),Z3501,(R Z5425 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5462 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z6536 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2140,Z3651⟩,⟨⟨(R u7 Z305 7),(R Z5648 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1245 57),Z6849,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2617,Z4824⟩,⟨⟨(R u107 Z526 107),Z5956,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1606,Z7597,Z1606,Z1606⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z5010⟩,⟨⟨Z811,Z6212,Z811,Z811⟩,Z1838,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z5321 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5509 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1124 u94 94),Z6602,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R u107 Z2239 107) u108 108),Z3868⟩,⟨⟨(R u1 Z398 1),(R Z5685 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,Z6888,Z1317,Z1317⟩,(R Z2661 u116 116),Z4863⟩,⟨⟨(R Z596 u108 108),(R Z6022 u116 116),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1692 65),(R (R Z7745 u28 28) u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2952 121),(R Z5196 u100 100)⟩,⟨⟨(R Z885 u20 20),Z6352,(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R Z1922 u69 69) u117 117),Z3372,(R Z5355 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5561,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6668 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4687⟩,⟨⟨Z456,Z5730,Z456,Z456⟩,⟨(R u84 Z1438 84),Z7041,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2690 u20 20),Z4931⟩,⟨⟨(R Z650 u69 69),Z6068,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1743,(R u126 (R u121 Z2998 121) 126),(R Z5231 u117 117)⟩,⟨⟨(R Z938 u20 20),(R Z6412 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,Z1977,Z3427,Z5380⟩⟩,⟨⟨⟨Z247,(R (R Z5594 u100 100) u117 117),Z247,Z247⟩,⟨(R Z1203 u20 20),Z6752,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 Z2547 121),Z4782⟩,⟨⟨Z484,Z5786,Z484,Z484⟩,⟨Z1499,(R Z7292 u116 116),Z1499,Z1499⟩,(R u63 Z2827 63),(R Z4964 u91 91)⟩,⟨⟨(R u7 Z723 7),Z6136,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1789 u43 43),(R (R (R Z3118 u108 108) u116 116) u128 128),Z5275⟩,⟨⟨(R u84 Z1013 84),Z6464,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u112 (R u104 Z2070 104) 112),Z3517,(R Z5433 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5443 u91 91) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6492,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u121 (R u107 Z2112 107) 121),Z3545⟩,⟨⟨Z269,Z5612,Z269,Z269⟩,⟨(R u84 Z1213 84),(R Z6808 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4795 u117 117)⟩,⟨⟨Z489,(R Z5833 u117 117),Z489,Z489⟩,⟨(R u63 Z1562 63),Z7538,(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2857,(R Z4979 u100 100)⟩,⟨⟨(R u71 Z742 71),(R Z6162 u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u107 Z1808 107),(R u126 (R u121 Z3157 121) 126),Z5298⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5471 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R (R Z6554 u28 28) u108 108),Z1077,Z1077⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3732⟩,⟨⟨(R u71 Z329 71),(R Z5660 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1270 121),(R Z6861 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2626,(R Z4839 u100 100)⟩,⟨⟨Z550,Z5978,Z550,Z550⟩,⟨(R u80 Z1638 80),Z7677,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R (R Z2926 u116 116) u128 128),Z5018⟩,⟨⟨(R u1 Z830 1),Z6248,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1879,Z3321,(R Z5328 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5519,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),(R Z6622 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2258,(R (R Z4323 u91 91) u100 100)⟩,⟨⟨(R u65 Z421 65),(R (R Z5698 u100 100) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1338,Z6893,Z1338,Z1338⟩,Z2667,Z4889⟩,⟨⟨Z620,Z6032,Z620,Z620⟩,⟨(R u65 Z1701 65),(R (R Z7792 u108 108) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2957 121),(R Z5204 u117 117)⟩,⟨⟨(R u84 Z901 84),(R Z6362 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z3382,(R Z5361 u100 100)⟩⟩,⟨⟨⟨Z141,Z5574,Z141,Z141⟩,⟨(R u71 Z1171 71),(R (R Z6704 u111 111) u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2347 u111 111),(R Z4739 u100 100)⟩,⟨⟨Z469,(R Z5748 u117 117),Z469,Z469⟩,⟨Z1464,(R Z7114 u108 108),Z1464,Z1464⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4944⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z6094 u116 116),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,Z1757,(R u63 (R u57 Z3029 57) 63),(R Z5248 u100 100)⟩,⟨⟨(R u84 Z950 84),Z6424,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1996 7),Z3445,Z5409⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5449 u91 91) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1032,Z6506,Z1032,Z1032⟩,(R u121 (R u107 Z2121 107) 121),Z3608⟩,⟨⟨Z293,Z5630,Z293,Z293⟩,⟨Z1223,Z6831,Z1223,Z1223⟩,Z2596,(R (R Z4801 u91 91) u100 100)⟩,⟨⟨Z493,Z5855,Z493,Z493⟩,⟨Z1582,(R Z7589 u28 28),Z1582,Z1582⟩,(R Z2874 u117 117),(R Z4997 u100 100)⟩,⟨⟨(R u112 (R u80 Z791 80) 112),Z6180,(R u112 (R u80 Z791 80) 112),(R u112 (R u80 Z791 80) 112)⟩,Z1822,(R u63 Z3228 63),Z5304⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5496 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6568 u28 28),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R Z2187 u110 110),Z3799⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u72 72),(R Z5667 u100 100),(R (R u71 (R Z333 u69 69) 71) u72 72),(R (R u71 (R Z333 u69 69) 71) u72 72)⟩,⟨(R Z1282 u91 91),Z6873,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R Z2634 u179 179),(R (R Z4845 u100 100) u117 117)⟩,⟨⟨Z574,(R Z5990 u28 28),Z574,Z574⟩,⟨Z1659,(R Z7732 u116 116),Z1659,Z1659⟩,(R u57 Z2945 57),(R Z5043 u117 117)⟩,⟨⟨(R u65 Z847 65),Z6264,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1894,Z3326,Z5338⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5529 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R Z6644 u111 111),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2267 u43 43) u48 48),(R Z4406 u117 117)⟩,⟨⟨(R u65 Z428 65),(R (R Z5703 u100 100) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z6898 u111 111),Z1358,Z1358⟩,Z2672,Z4896⟩,⟨⟨Z628,Z6048,Z628,Z628⟩,⟨Z1712,(R (R Z7813 u108 108) u116 116),Z1712,Z1712⟩,(R u121 Z2961 121),(R Z5211 u91 91)⟩,⟨⟨(R u84 Z905 84),(R Z6392 u111 111),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u104 Z1953 104),Z3388,(R Z5369 u117 117)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5581 u117 117),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1177,Z6713,Z1177,Z1177⟩,Z2507,Z4746⟩,⟨⟨Z476,Z5776,Z476,Z476⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7172 u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u126 Z2813 126),Z4950⟩,⟨⟨(R u80 Z689 80),Z6114,(R u80 Z689 80),(R u80 Z689 80)⟩,(R Z1761 u100 100),(R u121 (R u107 Z3047 107) 121),(R Z5256 u100 100)⟩,⟨⟨(R u84 Z999 84),(R Z6444 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u104 (R u71 Z2013 71) 104),Z3491,(R (R Z5419 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5454 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,(R Z6524 u111 111),Z1051,Z1051⟩,(R u121 Z2128 121),Z3645⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5644,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u57 Z1239 57),(R Z6839 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2611,Z4813⟩,⟨⟨(R Z518 u43 43),(R Z5864 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1603 u127 127),(R (R Z7594 u28 28) u111 111),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2885,Z5006⟩,⟨⟨(R u112 (R u80 Z800 80) 112),(R Z6194 u28 28),(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,Z1832,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z5310⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5503 u91 91) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,(R Z6592 u111 111),Z1106,Z1106⟩,(R (R (R u107 Z2236 107) u108 108) u111 111),Z3825⟩,⟨⟨Z387,(R Z5681 u100 100),Z387,Z387⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6884,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2658,Z4857⟩,⟨⟨(R u80 Z583 80),Z6008,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u1 Z1677 1),(R Z7740 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u121 Z2949 121),Z5049⟩,⟨⟨Z859,(R Z6284 u111 111),Z859,Z859⟩,(R Z1919 u69 69),Z3355,Z5350⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5548,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),Z6652,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2310,Z4630⟩,⟨⟨Z450,(R Z5713 u117 117),Z450,Z450⟩,⟨(R u84 Z1434 84),Z7001,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2680,(R Z4925 u100 100)⟩,⟨⟨(R Z646 u69 69),Z6058,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1726,(R (R Z7851 u108 108) u116 116),Z1726,Z1726⟩,(R u126 (R u121 Z2992 121) 126),(R Z5219 u91 91)⟩,⟨⟨Z910,Z6404,Z910,Z910⟩,(R u104 Z1963 104),Z3422,Z5377⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5590 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,(R Z6738 u28 28),Z1197,Z1197⟩,(R u121 Z2535 121),Z4779⟩,⟨⟨Z481,Z5781,Z481,Z481⟩,⟨(R Z1496 u94 94),(R (R Z7253 u28 28) u108 108),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z2821 u117 117),(R Z4956 u91 91)⟩,⟨⟨(R u7 Z719 7),Z6128,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1765,(R (R (R Z3092 u58 58) u64 64) u188 188),Z5272⟩,⟨⟨(R u84 Z1007 84),Z6452,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u112 (R u104 Z2058 104) 112),Z3503,(R (R Z5427 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5467 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z6538 u28 28),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,Z2151,Z3663⟩,⟨⟨(R u7 Z306 7),Z5650,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R Z6852 u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2619,(R Z4826 u100 100)⟩,⟨⟨(R u107 Z532 107),Z5964,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7622,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z5013⟩,⟨⟨(R u1 Z814 1),(R Z6224 u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1871,Z3317,(R Z5322 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5511,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),Z6606,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R (R u107 Z2240 107) u108 108) u111 111),Z4197⟩,⟨⟨(R u1 Z404 1),(R Z5693 u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1322,Z6889,Z1322,Z1322⟩,(R Z2662 u116 116),(R Z4864 u117 117)⟩,⟨⟨Z599,(R Z6024 u116 116),Z599,Z599⟩,⟨(R u65 Z1694 65),Z7769,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2953 121),Z5197⟩,⟨⟨(R Z887 u20 20),Z6354,(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z1923 u69 69) u117 117),Z3373,(R Z5357 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5562 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),Z6672,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2339,(R Z4709 u117 117)⟩,⟨⟨Z459,Z5738,Z459,Z459⟩,⟨(R u84 Z1440 84),(R Z7043 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2735,(R Z4933 u117 117)⟩,⟨⟨(R Z651 u69 69),Z6074,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1744,Z3018,(R Z5235 u100 100)⟩,⟨⟨(R Z940 u20 20),Z6416,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1990 7),Z3428,Z5395⟩⟩,⟨⟨⟨Z259,(R Z5595 u100 100),Z259,Z259⟩,⟨(R Z1205 u20 20),Z6753,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2548 121),(R Z4787 u100 100)⟩,⟨⟨Z485,Z5826,Z485,Z485⟩,⟨Z1553,(R Z7322 u28 28),Z1553,Z1553⟩,(R u63 Z2830 63),Z4966⟩,⟨⟨(R u7 Z725 7),Z6138,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1790 u43 43),(R (R Z3119 u116 116) u128 128),Z5286⟩,⟨⟨(R u84 Z1017 84),Z6468,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u104 (R (R Z2079 u72 72) u100 100) 104),Z3519,(R Z5435 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5444 u91 91) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6494 u28 28),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u121 Z2115 121),Z3546⟩,⟨⟨Z270,Z5614,Z270,Z270⟩,⟨(R u84 Z1215 84),(R Z6814 u108 108),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4797⟩,⟨⟨Z490,Z5835,Z490,Z490⟩,⟨(R u63 Z1566 63),(R Z7568 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2858,Z4989⟩,⟨⟨(R u71 Z745 71),(R Z6164 u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1814 u100 100),(R u126 Z3197 126),(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5486 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R (R Z6560 u28 28) u111 111),Z1079,Z1079⟩,Z2171,Z3752⟩,⟨⟨(R u71 Z330 71),(R Z5661 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1271 121),(R Z6865 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2629,(R Z4841 u100 100)⟩,⟨⟨Z555,Z5980,Z555,Z555⟩,⟨(R u80 Z1640 80),(R Z7687 u116 116),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u57 Z2939 57),Z5019⟩,⟨⟨(R u65 Z840 65),Z6252,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1885,Z3322,Z5330⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5522 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),Z6626,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2262,(R (R Z4354 u91 91) u117 117)⟩,⟨⟨(R u65 Z422 65),(R Z5699 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1339 u94 94),Z6894,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2668,Z4891⟩,⟨⟨Z621,Z6036,Z621,Z621⟩,⟨(R u65 Z1703 65),(R Z7796 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2958 121),Z5205⟩,⟨⟨(R u84 Z902 84),(R Z6364 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3384,Z5363⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5575,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1172 71),(R Z6708 u111 111),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u63 Z2415 63),Z4741⟩,⟨⟨Z470,Z5750,Z470,Z470⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z7133 u28 28) u108 108),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4946⟩,⟨⟨(R u80 Z679 80),Z6100,(R u80 Z679 80),(R u80 Z679 80)⟩,Z1758,(R u63 (R u57 Z3031 57) 63),(R Z5253 u100 100)⟩,⟨⟨(R Z969 u91 91),Z6428,(R Z969 u91 91),(R Z969 u91 91)⟩,(R u7 Z1997 7),Z3446,Z5410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5450 u91 91) u100 100) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1044,Z6508,Z1044,Z1044⟩,(R u121 (R u107 Z2123 107) 121),Z3613⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z5639 u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u84 Z1226 84),Z6833,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R Z2607 u116 116),(R Z4803 u91 91)⟩,⟨⟨Z514,(R Z5857 u117 117),Z514,Z514⟩,⟨(R Z1600 u91 91),(R Z7590 u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R (R Z2875 u117 117) u127 127),(R (R Z4998 u100 100) u117 117)⟩,⟨⟨(R u112 (R u80 Z794 80) 112),Z6184,(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,Z1826,(R u63 Z3229 63),Z5305⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5497 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6572,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R (R Z2188 u108 108) u110 110),Z3800⟩,⟨⟨(R u7 Z335 7),(R (R Z5668 u100 100) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1288,(R (R Z6879 u108 108) u116 116),Z1288,Z1288⟩,Z2652,(R Z4846 u100 100)⟩,⟨⟨Z575,(R Z5992 u28 28),Z575,Z575⟩,⟨(R u1 Z1663 1),(R Z7733 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2946 57),Z5045⟩,⟨⟨(R u65 Z849 65),Z6268,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1895,Z3351,(R Z5340 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5530 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R Z6646 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2295,(R Z4407 u117 117)⟩,⟨⟨Z436,(R Z5705 u100 100),Z436,Z436⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6899 u116 116),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2674,(R Z4899 u117 117)⟩,⟨⟨Z631,Z6052,Z631,Z631⟩,⟨Z1717,(R Z7817 u116 116),Z1717,Z1717⟩,(R u121 Z2962 121),(R Z5212 u91 91)⟩,⟨⟨(R u84 Z906 84),(R Z6394 u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u104 Z1954 104),Z3390,Z5371⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5582 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1182,(R Z6727 u108 108),Z1182,Z1182⟩,(R u57 Z2509 57),Z4749⟩,⟨⟨Z478,Z5777,Z478,Z478⟩,⟨Z1487,(R Z7217 u28 28),Z1487,Z1487⟩,(R u126 Z2815 126),(R Z4952 u91 91)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6120,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R Z1762 u100 100),(R u121 (R u107 Z3058 107) 121),Z5258⟩,⟨⟨(R u84 Z1001 84),Z6446,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u71 Z2016 71),Z3498,(R Z5421 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5458 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,Z6532,Z1054,Z1054⟩,Z2136,Z3647⟩,⟨⟨(R Z298 u69 69),Z5645,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1242 57),(R (R Z6844 u28 28) u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2612 u116 116),(R Z4814 u100 100)⟩,⟨⟨(R Z519 u43 43),Z5866,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z7595 u28 28) u116 116),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z5007⟩,⟨⟨(R u112 (R u80 Z803 80) 112),Z6200,(R u112 (R u80 Z803 80) 112),(R u112 (R u80 Z803 80) 112)⟩,Z1833,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z5315 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5504 u91 91) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R Z6596 u116 116),Z1108,Z1108⟩,(R (R (R u107 Z2237 107) u108 108) u111 111),Z3854⟩,⟨⟨(R u1 Z389 1),(R Z5682 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6885,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2659,Z4860⟩,⟨⟨Z586,(R Z6014 u108 108),Z586,Z586⟩,⟨(R u1 Z1678 1),(R Z7741 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u121 Z2950 121),(R Z5052 u117 117)⟩,⟨⟨Z864,(R Z6288 u116 116),Z864,Z864⟩,(R (R Z1920 u69 69) u117 117),Z3357,(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5549,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6664 u111 111),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2313,(R Z4633 u117 117)⟩,⟨⟨Z452,Z5714,Z452,Z452⟩,⟨(R u84 Z1435 84),Z7008,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2683,Z4926⟩,⟨⟨(R Z647 u69 69),Z6060,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1729,(R u126 (R u121 Z2996 121) 126),(R Z5220 u91 91)⟩,⟨⟨Z915,Z6408,Z915,Z915⟩,(R u104 Z1966 104),Z3424,(R Z5378 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5592 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1198,Z6742,Z1198,Z1198⟩,(R u121 Z2541 121),(R Z4780 u117 117)⟩,⟨⟨Z482,(R Z5783 u117 117),Z482,Z482⟩,⟨(R Z1497 u94 94),(R Z7279 u108 108),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2825,(R Z4960 u91 91)⟩,⟨⟨(R u7 Z720 7),(R Z6130 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1787 u43 43),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5273 u117 117)⟩,⟨⟨(R u84 Z1008 84),(R Z6456 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u104 Z2059 104),Z3505,(R Z5429 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5468 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z6542 u28 28),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3668⟩,⟨⟨(R u7 Z316 7),(R Z5653 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1253 57),(R Z6854 u116 116),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2620,Z4832⟩,⟨⟨(R Z540 u91 91),Z5968,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z7651 u28 28),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u104 Z2907 104),Z5015⟩,⟨⟨(R u1 Z817 1),Z6232,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1874,Z3318,(R (R Z5323 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5513,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1127 u94 94),Z6608,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R u107 Z2241 107) u111 111),Z4245⟩,⟨⟨(R u1 Z405 1),(R (R Z5694 u100 100) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1328,Z6890,Z1328,Z1328⟩,(R Z2663 u116 116),Z4865⟩,⟨⟨Z606,Z6026,Z606,Z606⟩,⟨(R u65 Z1695 65),(R Z7772 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2954 121),Z5198⟩,⟨⟨(R u84 Z892 84),Z6356,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1924,Z3375,(R Z5358 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5563,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z6692 u108 108) u111 111),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2342 u110 110) u111 111),(R Z4715 u117 117)⟩,⟨⟨Z461,(R Z5739 u117 117),Z461,Z461⟩,⟨(R Z1443 u91 91),Z7047,(R Z1443 u91 91),(R Z1443 u91 91)⟩,Z2738,Z4935⟩,⟨⟨Z652,Z6076,Z652,Z652⟩,Z1746,(R u63 (R u57 Z3019 57) 63),Z5241⟩,⟨⟨(R Z942 u20 20),Z6418,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u7 Z1992 7),Z3430,Z5403⟩⟩,⟨⟨⟨Z265,(R Z5596 u100 100),Z265,Z265⟩,⟨(R Z1207 u20 20),(R Z6754 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2560,Z4789⟩,⟨⟨Z486,(R Z5828 u117 117),Z486,Z486⟩,⟨Z1554,(R Z7354 u28 28),Z1554,Z1554⟩,(R u63 Z2836 63),(R Z4967 u100 100)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6144,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R Z1791 u43 43),(R (R Z3121 u108 108) u116 116),Z5287⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6472,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2083,Z3521,(R Z5437 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5446 u91 91) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R Z6496 u28 28),Z1023,Z1023⟩,(R u121 Z2117 121),Z3547⟩,⟨⟨Z290,Z5615,Z290,Z290⟩,⟨(R u84 Z1219 84),Z6818,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4799 u91 91)⟩,⟨⟨Z491,(R Z5853 u117 117),Z491,Z491⟩,⟨Z1574,(R Z7578 u28 28),Z1574,Z1574⟩,(R (R Z2872 u117 117) u127 127),(R Z4992 u100 100)⟩,⟨⟨(R u71 Z748 71),Z6168,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1820,(R u126 Z3204 126),Z5300⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5494 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1082,(R (R Z6562 u28 28) u116 116),Z1082,Z1082⟩,(R (R Z2183 u108 108) u110 110),Z3754⟩,⟨⟨(R u71 Z331 71),(R Z5664 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R Z6867 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2631,(R Z4843 u100 100)⟩,⟨⟨Z561,Z5984,Z561,Z561⟩,⟨(R u80 Z1649 80),(R Z7708 u108 108),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u57 Z2940 57),Z5034⟩,⟨⟨(R u65 Z843 65),(R Z6256 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1888,Z3323,Z5332⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5526 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),Z6628,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2264 u43 43) u48 48),Z4390⟩,⟨⟨(R u65 Z424 65),(R Z5700 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1340 u94 94),Z6895,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2669,Z4892⟩,⟨⟨Z623,Z6040,Z623,Z623⟩,⟨(R u65 Z1704 65),(R Z7799 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2959 121),Z5206⟩,⟨⟨(R u84 Z903 84),Z6368,(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z3385,Z5367⟩⟩,⟨⟨⟨Z163,(R Z5577 u117 117),Z163,Z163⟩,⟨(R u71 Z1174 71),(R Z6710 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u63 Z2417 63),Z4743⟩,⟨⟨Z472,Z5766,Z472,Z472⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7159 u108 108),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u126 Z2809 126),Z4947⟩,⟨⟨(R u80 Z680 80),Z6104,(R u80 Z680 80),(R u80 Z680 80)⟩,(R Z1759 u100 100),(R u57 Z3033 57),(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R u84 Z997 84),(R Z6440 u111 111),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u104 (R u71 Z2007 71) 104),Z3488,(R Z5413 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5451 u91 91) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1046,Z6512,Z1046,Z1046⟩,(R u121 (R u107 Z2125 107) 121),Z3642⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5641,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1232 u72 72),(R Z6835 u108 108),(R Z1232 u72 72),(R Z1232 u72 72)⟩,(R Z2608 u116 116),(R Z4808 u91 91)⟩,⟨⟨(R Z515 u43 43),(R Z5858 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z7591 u28 28),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R (R Z2877 u117 117) u127 127),(R Z4999 u100 100)⟩,⟨⟨(R u80 Z796 80),Z6188,(R u80 Z796 80),(R u80 Z796 80)⟩,Z1827,(R u63 Z3230 63),(R Z5307 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5500 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,Z6576,Z1103,Z1103⟩,(R u107 Z2230 107),Z3821⟩,⟨⟨(R u7 Z337 7),(R Z5669 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1296,(R Z6880 u108 108),Z1296,Z1296⟩,Z2655,(R Z4847 u100 100)⟩,⟨⟨(R u80 Z577 80),Z5996,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u1 Z1666 1),(R Z7734 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2947 57),(R Z5047 u117 117)⟩,⟨⟨(R u65 Z854 65),Z6272,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1897,Z3352,Z5341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5545,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R Z6648 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2306,Z4413⟩,⟨⟨Z440,Z5711,Z440,Z440⟩,⟨(R (R Z1364 u28 28) u155 155),Z6900,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,Z2677,Z4901⟩,⟨⟨Z632,Z6054,Z632,Z632⟩,⟨Z1723,(R (R Z7828 u108 108) u116 116),Z1723,Z1723⟩,(R u121 Z2963 121),(R Z5216 u91 91)⟩,⟨⟨Z908,(R Z6396 u116 116),Z908,Z908⟩,Z1957,Z3412,Z5374⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z5584,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1184,Z6736,Z1184,Z1184⟩,(R u57 Z2512 57),(R Z4772 u100 100)⟩,⟨⟨Z479,(R Z5779 u117 117),Z479,Z479⟩,⟨Z1490,(R Z7234 u108 108),Z1490,Z1490⟩,(R u126 Z2816 126),(R Z4953 u91 91)⟩,⟨⟨Z705,Z6124,Z705,Z705⟩,Z1763,Z3071,Z5266⟩,⟨⟨(R u84 Z1002 84),Z6448,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u71 Z2019 71),Z3500,(R Z5423 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5461 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1060,(R Z6534 u28 28),Z1060,Z1060⟩,Z2138,Z3649⟩,⟨⟨(R u7 Z304 7),(R Z5647 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1244 57),Z6848,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2613,Z4818⟩,⟨⟨(R u107 Z523 107),(R Z5869 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z7596 u28 28),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5008 u117 117)⟩,⟨⟨(R u80 (R Z805 u72 72) 80),Z6208,(R u80 (R Z805 u72 72) 80),(R u80 (R Z805 u72 72) 80)⟩,Z1834,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z5316 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5506 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1123 u94 94),Z6600,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R u107 Z2238 107) u108 108) u111 111),Z3866⟩,⟨⟨(R u1 Z392 1),(R Z5684 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6887,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2660 u116 116),Z4862⟩,⟨⟨(R u80 Z589 80),(R Z6020 u111 111),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u65 Z1689 65),(R Z7742 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2951 121),Z5054⟩,⟨⟨Z882,Z6292,Z882,Z882⟩,(R (R Z1921 u69 69) u117 117),Z3359,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5560,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R Z6666 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4634 u117 117)⟩,⟨⟨Z453,Z5715,Z453,Z453⟩,⟨(R u84 Z1437 84),(R Z7036 u116 116),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R Z2689 u20 20),Z4927⟩,⟨⟨(R Z649 u69 69),(R Z6062 u28 28),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1730,(R u126 (R u121 Z2997 121) 126),Z5227⟩,⟨⟨Z917,(R Z6410 u28 28),Z917,Z917⟩,(R Z1975 u110 110),Z3425,Z5379⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5593 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1202,Z6747,Z1202,Z1202⟩,(R u121 Z2542 121),Z4781⟩,⟨⟨Z483,(R Z5784 u117 117),Z483,Z483⟩,⟨(R Z1498 u94 94),(R Z7289 u108 108),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2826,(R Z4961 u91 91)⟩,⟨⟨(R u7 Z722 7),(R Z6132 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1788,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5274⟩,⟨⟨(R u84 Z1010 84),Z6460,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u112 (R u104 Z2064 104) 112),Z3506,(R (R Z5431 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5469 u91 91) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z6546 u28 28),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3725⟩,⟨⟨(R u7 Z317 7),(R Z5657 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1254 57),Z6856,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2622,Z4836⟩,⟨⟨Z546,Z5974,Z546,Z546⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z7652,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u104 Z2914 104),Z5016⟩,⟨⟨(R u1 Z823 1),Z6240,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1876,Z3319,(R Z5324 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5515,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),(R Z6614 u108 108),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2256,(R Z4313 u91 91)⟩,⟨⟨(R u65 Z415 65),(R Z5695 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1336 u94 94),(R Z6891 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R Z2664 u116 116),Z4866⟩,⟨⟨Z609,Z6028,Z609,Z609⟩,⟨(R u65 Z1698 65),(R Z7774 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2955 121),Z5202⟩,⟨⟨(R u84 Z894 84),Z6358,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1931,Z3376,(R (R Z5359 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5564,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z6694 u108 108) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2344 u110 110) u111 111),Z4723⟩,⟨⟨Z462,Z5741,Z462,Z462⟩,⟨Z1447,Z7052,Z1447,Z1447⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4940 u100 100)⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z6080,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,Z1755,(R u57 Z3020 57),(R Z5243 u117 117)⟩,⟨⟨Z943,Z6420,Z943,Z943⟩,(R u7 Z1993 7),Z3441,(R Z5404 u117 117)⟩⟩,⟨⟨⟨Z267,Z5606,Z267,Z267⟩,⟨(R u84 Z1209 84),Z6758,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2564,Z4791⟩,⟨⟨Z487,Z5829,Z487,Z487⟩,⟨(R u63 Z1557 63),(R Z7491 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u63 Z2839 63),Z4971⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6148,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R u107 Z1802 107),(R (R (R Z3123 u108 108) u116 116) u128 128),Z5289⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z6480 u108 108),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u57 Z2089 57),Z3522,(R (R Z5439 u91 91) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22594 ok22594)
