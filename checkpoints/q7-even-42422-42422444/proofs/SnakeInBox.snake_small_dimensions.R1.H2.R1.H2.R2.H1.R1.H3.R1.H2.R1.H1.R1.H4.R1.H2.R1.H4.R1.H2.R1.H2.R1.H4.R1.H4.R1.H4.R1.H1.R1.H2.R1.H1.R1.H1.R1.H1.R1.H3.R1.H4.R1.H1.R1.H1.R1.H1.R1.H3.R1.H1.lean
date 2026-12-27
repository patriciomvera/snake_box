import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s39210 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035920282332479528) (lf 7453250300183650320406) (lf 155653)) (node (lf 88253503491431971867082756) (lf 810742498040643628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436383241) (lf 116554944135252) (lf 5436383241) (lf 5436383241)) (node (lf 679987) (lf 134705745100848) (lf 679987) (lf 679987))) (node (node (lf 614411) (lf 1080976070084001868) (lf 7231979450987862016036) (lf 614411)) (node (lf 837765199746654346) (lf 837768493851426868) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7584096337) (lf 9150666047623862812768) (lf 7584096337) (lf 7584096337)) (node (lf 3293443) (lf 1130534363252768862) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 98966515908636) (lf 7674737340853250474026) (lf 12013723795)) (node (lf 106114751766673) (lf 126456722931776) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101304989) (lf 1130512367516958732) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 8781442887394336833544) (lf 3391797) (lf 3391797))) (node (node (lf 10537361549) (lf 105564391079976) (lf 1044949476047454278) (lf 10537361549)) (node (lf 864796144299262110) (lf 1008908577555562554) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 132506789404841) (lf 1103489671851704356) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424613) (lf 7453250294686092181516) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204359) (lf 98965106901044) (lf 1044946174291296278) (lf 1204359)) (node (lf 10847144907794660253702) (lf 8486340038001930223660) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13691871370) (lf 1080980466318475348) (lf 13691871370) (lf 13691871370)) (node (lf 2007157) (lf 1103512763341062206) (lf 2007157) (lf 2007157))) (node (node (lf 7527046280383705464964) (lf 9060565078) (lf 8191291207615796346916) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 954862083760619572) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 1103458883646619656) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 6124994647185017716744) (lf 3211535) (lf 3211535))) (node (node (lf 14295408773) (lf 837755299309240348) (lf 7674737344151785357360) (lf 14295408773)) (node (lf 3959840803) (lf 14227898452) (lf 3959840803) (lf 3959840803)) (node (lf 15034212510) (lf 1103489670777962516) (lf 15034212510) (lf 15034212510)) (node (lf 3244351) (lf 7969885227341442498568) (lf 3244351) (lf 3244351))) (node (node (lf 1302679) (lf 7527136365566029725736) (lf 1302679) (lf 1302679)) (node (lf 6644359235) (lf 1116994970223198266) (lf 6644359235) (lf 6644359235)) (node (lf 16175177933) (lf 1103489671985922086) (lf 16175177933) (lf 16175177933)) (node (lf 3375473) (lf 7453376395475658784780) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2483134469) (lf 1106006) (lf 7453277323980437848090) (lf 2483134469)) (node (lf 26940786647049) (lf 94564711579692) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 123152416637014) (lf 112713566560397) (lf 112713566560397)) (node (lf 16645021926) (lf 1130517868967493702) (lf 16645021926) (lf 16645021926))) (node (node (lf 1302667) (lf 136348770959450) (lf 7453340380972290916390) (lf 1302667)) (node (lf 7449468967) (lf 1080962874132348980) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 1130507969201946632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244315) (lf 6493992579054663139336) (lf 3244315) (lf 3244315))) (node (node (lf 1237129) (lf 1116978477548650524) (lf 1044942878440718398) (lf 1237129)) (node (lf 134152566636692) (lf 16107044954) (lf 134152566636692) (lf 134152566636692)) (node (lf 6913040483) (lf 1130512368188047382) (lf 6913040483) (lf 6913040483)) (node (lf 3260747) (lf 5534689831825006821388) (lf 3260747) (lf 3260747))) (node (node (lf 1581213) (lf 8855392010868080934952) (lf 1581213) (lf 1581213)) (node (lf 55531042021443) (lf 1080969471202082880) (lf 55531042021443) (lf 55531042021443)) (node (lf 131957436235950) (lf 855777395541000234) (lf 131957436235950) (lf 131957436235950)) (node (lf 3449251) (lf 7305649324896429572116) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 16107044875) (lf 1044949473094664218) (lf 319495)) (node (lf 1044928033423917192) (lf 9150620983040286703660) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465227) (lf 126450683117658) (lf 5436465227) (lf 5436465227)) (node (lf 137455329968348) (lf 1103500669920936016) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14026940557) (lf 1117019159478976523) (lf 8191291208715307974694) (lf 14026940557)) (node (lf 62125695672337) (lf 112162668904506) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901717) (lf 1103512759717183496) (lf 8120901717) (lf 8120901717)) (node (lf 3326247) (lf 1044926382142177288) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957989897477251082) (lf 7822194198753371848744) (lf 1044953873557159998) (lf 85232590957989897477251082)) (node (lf 1414164371814563866) (lf 136355548954736) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 13208400238163494748198) (lf 1103490770692259866) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473751) (lf 7453160222693544607756) (lf 3473751) (lf 3473751))) (node (node (lf 11476967587) (lf 1008898682622050344) (lf 11476967587) (lf 11476967587)) (node (lf 47834057990211) (lf 1116998268758081600) (lf 47834057990211) (lf 47834057990211)) (node (lf 132507057856721) (lf 1130534359763107882) (lf 132507057856721) (lf 132507057856721)) (node (lf 3473791) (lf 8781532965983954173972) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 155659) (lf 11543863340) (lf 8191147084731138834454) (lf 155659)) (node (lf 99517413531813) (lf 116559775957036) (lf 99517413531813) (lf 99517413531813)) (node (lf 1477229060987322376) (lf 1117009263874195540) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 2007267) (lf 1130511271360757822) (lf 2007267) (lf 2007267))) (node (node (lf 1663115) (lf 116554273030155) (lf 7305793448880598712356) (lf 1663115)) (node (lf 26941055131685) (lf 864790091615698996) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178579089) (lf 131948912394340) (lf 132505178579089) (lf 132505178579089)) (node (lf 3383707) (lf 5534653800828964536328) (lf 3383707) (lf 3383707))) (node (node (lf 46732801187861) (lf 8486313007608072929308) (lf 8191264189316566958122) (lf 46732801187861)) (node (lf 132504104607913) (lf 116561923440716) (lf 132504104607913) (lf 132504104607913)) (node (lf 1008927826794610844) (lf 1103500665357533196) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3178809) (lf 7674701293364533772296) (lf 3178809) (lf 3178809))) (node (node (lf 10537312397) (lf 11275026472) (lf 8191291228506517274698) (lf 10537312397)) (node (lf 105565935485086) (lf 1080966172667232314) (lf 105565935485086) (lf 105565935485086)) (node (lf 1117024664621465768) (lf 1130514568150859812) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3408231) (lf 8781415867995595816972) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335435) (lf 1116991671687872519) (lf 7453223280784909303834) (lf 1335435)) (node (lf 8486285992611741450374) (lf 7822338316140471222316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921925) (lf 9150621005030519259220) (lf 44535388921925) (lf 44535388921925)) (node (lf 958517) (lf 1130514570298343492) (lf 958517) (lf 958517))) (node (node (lf 139271) (lf 136347495612427) (lf 7453250308979743342630) (lf 139271)) (node (lf 1062946280693907596) (lf 9150539922645040398388) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972254741) (lf 1103464381204840456) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326223) (lf 7453160220494521352200) (lf 3326223) (lf 3326223))) (node (node (lf 117110136283269) (lf 9150449837458353291292) (lf 8191264192615101841456) (lf 117110136283269)) (node (lf 12148170899) (lf 136353669906516) (lf 12148170899) (lf 12148170899)) (node (lf 1843297) (lf 1103496267847827476) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 7969903241739952013320) (lf 3408193) (lf 3408193))) (node (node (lf 12819095707) (lf 864783494545932328) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 8265060184905422045248) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 909818392046288934) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 7674755338759085572108) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 15033491552) (lf 7969849208440028119066) (lf 9463472261)) (node (lf 92919941079177) (lf 1116987273641639980) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 7114358870) (lf 130306155323589) (lf 130306155323589)) (node (lf 1121531563521933528) (lf 1130525565549002822) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1433759) (lf 1117015861950873696) (lf 7674728331454972461094) (lf 1433759)) (node (lf 12819243183) (lf 8855446060660679245876) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 1130512367248523272) (lf 48934106488855) (lf 48934106488855)) (node (lf 3391773) (lf 7674584199774221926408) (lf 3391773) (lf 3391773))) (node (node (lf 1777813) (lf 9150593952646429409308) (lf 7969885257028256448574) (lf 1777813)) (node (lf 8120705065) (lf 15033253984) (lf 8120705065) (lf 8120705065)) (node (lf 1603345245797105732) (lf 1130517865746268182) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3457357) (lf 6272559594774731063308) (lf 3457357) (lf 3457357))) (node (node (lf 1581201) (lf 92365688324136) (lf 1581201) (lf 1581201)) (node (lf 55531042086981) (lf 105560230543424) (lf 55531042086981) (lf 55531042086981)) (node (lf 1974385) (lf 1103490771766001706) (lf 1974385) (lf 1974385)) (node (lf 3219847) (lf 7453232284685629177876) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1368199) (lf 16644137080) (lf 8781650062872800903194) (lf 1368199)) (node (lf 32438747504683) (lf 105565196386356) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 126450951569498) (lf 5302214727) (lf 5302214727)) (node (lf 7449862207) (lf 134705745363024) (lf 7449862207) (lf 7449862207))) (node (node (lf 1450129) (lf 6346436651858344083484) (lf 1044957170481479718) (lf 1450129)) (node (lf 91882494582086001678942224) (lf 123157785346106) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711885013) (lf 1130484879725854732) (lf 16711885013) (lf 16711885013)) (node (lf 3260715) (lf 7305676339897124077576) (lf 3260715) (lf 3260715))) (node (node (lf 6862900449933387776138) (lf 8486276985408123666472) (lf 7969885260326791331908) (lf 6862900449933387776138)) (node (lf 105015911211163) (lf 864793390150582330) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407277777095) (lf 1130517866014703642) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 7674539165976971395084) (lf 3440987) (lf 3440987))) (node (node (lf 12013854883) (lf 92366091092008) (lf 12013854883) (lf 12013854883)) (node (lf 13356253318) (lf 1008918473160212556) (lf 13356253318) (lf 13356253318)) (node (lf 1085498367919587536) (lf 1103490772168654896) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 10469212171) (lf 7969903248337021779988) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 548899) (lf 94567328825388) (lf 7969849206241004863510) (lf 548899)) (node (lf 810742502202319010) (lf 11543543852) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 58829979623499) (lf 1117009263874228308) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 1103492972131467326) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 1035944469373550603) (lf 7453376408669798318116) (lf 81000833945388945089052676)) (node (lf 1351106279510458404) (lf 918833286741590068) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1080987069898653840) (lf 1117019159479009382) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3260681) (lf 7231754255613330292744) (lf 3260681) (lf 3260681))) (node (node (lf 12147925139) (lf 10469687324) (lf 7453340386469849055280) (lf 12147925139)) (node (lf 8855301943827497320616) (lf 13691027532) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510338135) (lf 138004279689228) (lf 6510338135) (lf 6510338135)) (node (lf 3309881) (lf 7453367386077380771848) (lf 3309881) (lf 3309881))) (node (node (lf 1302559) (lf 11275157544) (lf 1044957173836922968) (lf 1302559)) (node (lf 175926223028272) (lf 1035930175722520634) (lf 175926223028272) (lf 175926223028272)) (node (lf 136355549880488) (lf 1130525563267301412) (lf 136355549880488) (lf 136355549880488)) (node (lf 3391851) (lf 7231979437793722482700) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597603) (lf 12483387450) (lf 7305658335394219212826) (lf 1597603)) (node (lf 1384489) (lf 8855355984270085161004) (lf 1384489) (lf 1384489)) (node (lf 1495239061920104516) (lf 123151745499222) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023543) (lf 1103503967650562116) (lf 2023543) (lf 2023543))) (node (node (lf 253963) (lf 126452897726554) (lf 7305703377987562766374) (lf 253963)) (node (lf 3288719403) (lf 1035926877187522612) (lf 3288719403) (lf 3288719403)) (node (lf 12544308434414017740820) (lf 1130493675550572552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293461) (lf 6272586614173472079880) (lf 3293461) (lf 3293461))) (node (node (lf 10256777031044682629126) (lf 8855392004271011168284) (lf 8191327243009885143088) (lf 10256777031044682629126)) (node (lf 3557187621) (lf 15435874390) (lf 3557187621) (lf 3557187621)) (node (lf 123710025179345) (lf 1130488178931875862) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227975) (lf 7969930263337716285448) (lf 3227975) (lf 3227975))) (node (node (lf 14966841503) (lf 8265060171711282511912) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 8265096213702441074752) (lf 14161600707) (lf 14161600707)) (node (lf 62129856897103) (lf 1130517866820010022) (lf 62129856897103) (lf 62129856897103)) (node (lf 3391859) (lf 8781559983183671934988) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 819211) (lf 7674728324857902694426) (lf 10000375941)) (node (lf 128104447402121) (lf 1008900881242652716) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793800333) (lf 1080990361923141718) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905574121688) (lf 1130534361642156102) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 3288473613) (lf 126450683117579) (lf 7969885243834116915238) (lf 3288473613)) (node (lf 16040452267) (lf 1080962874132430900) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 1103496267042521096) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195173) (lf 6272640657369000624136) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 1116978477548732444) (lf 7674755366246876266558) (lf 1269787)) (node (lf 171531867521064) (lf 868452) (lf 171531867521064) (lf 171531867521064)) (node (lf 1603345245796859940) (lf 138004279771158) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3391829) (lf 7305577262904345001996) (lf 3391829) (lf 3391829))) (node (node (lf 1008911880251736208) (lf 1116985074618384424) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 954875284410613892) (lf 1008911876761583680) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1657386792661942320) (lf 1130514568553513002) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3441021) (lf 7453250299084138692628) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740061023700435124228) (lf 105562176667712) (lf 1044926384021225508) (lf 9740061023700435124228)) (node (lf 90068884532267570048622602) (lf 12080332852) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 1117024657037197402) (lf 7449731143) (lf 7449731143)) (node (lf 210014103650366) (lf 1130534362313244752) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1543675923) (lf 756690506016423964) (lf 7453340383171314171946) (lf 1543675923)) (node (lf 106114751783085) (lf 131953878499386) (lf 106114751783085) (lf 106114751783085)) (node (lf 50033349713947) (lf 1130493675819008012) (lf 50033349713947) (lf 50033349713947)) (node (lf 3506477) (lf 1044928581165465608) (lf 3506477) (lf 3506477))) (node (node (lf 837756402512576650) (lf 7527082322370501181480) (lf 8191291225207982391364) (lf 837756402512576650)) (node (lf 1126002723126591642) (lf 8265096210403906191418) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 131407143297191) (lf 138004279803930) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 7969732107153134878732) (lf 3318163) (lf 3318163))) (node (node (lf 8338730055520019054755) (lf 8855473075661373751336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457193447558) (lf 9150593979034708475980) (lf 126457193447558) (lf 126457193447558)) (node (lf 1085497268139327664) (lf 1130514568956166192) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 774711504212951080) (lf 1044957169273520148) (lf 774711504212951080) (lf 774711504212951080))))) (node (node (node (node (lf 1204357) (lf 94565113888779) (lf 7674728322658879438870) (lf 1204357)) (node (lf 810742502202318980) (lf 136350985551916) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99740291179273090748661770) (lf 8855446078252865290324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 1130522266477199422) (lf 2056371) (lf 2056371))) (node (node (lf 112710479093893) (lf 123154362794070) (lf 7674755351953225105444) (lf 112710479093893)) (node (lf 97318390292621) (lf 9150503893848021368884) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 138000521404464) (lf 6107603027) (lf 6107603027)) (node (lf 3244301) (lf 7969624018563054534664) (lf 3244301) (lf 3244301))) (node (node (lf 10537312389) (lf 126454307012636) (lf 7453367408067613327408) (lf 10537312389)) (node (lf 8855301943827363070096) (lf 136353133035596) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6376087639) (lf 1130494775867523092) (lf 6376087639) (lf 6376087639)) (node (lf 3506491) (lf 1044942874816839688) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 8486340035802906968104) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 1035930175990972474) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098570) (lf 1130496976098770982) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3211631) (lf 8191210129628363997196) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1409359877) (lf 13690830859) (lf 1044926383350136858) (lf 1409359877)) (node (lf 3288670247) (lf 8855392013067104190508) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920055308) (lf 131948912263254) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974951) (lf 1103512763743715396) (lf 974951) (lf 974951))) (node (node (lf 1187979) (lf 9060565082) (lf 8191147093527231856678) (lf 1187979)) (node (lf 3154468903) (lf 1008905279020679220) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 1130496974085505032) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277079) (lf 7674539163777948139528) (lf 3277079) (lf 3277079))) (node (node (lf 86871553228934) (lf 1116978477548617756) (lf 7305793463174249873470) (lf 86871553228934)) (node (lf 99517816152213) (lf 15033172058) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305041) (lf 1130500273559961622) (lf 15101305041) (lf 15101305041)) (node (lf 3457353) (lf 8191327221019652587528) (lf 3457353) (lf 3457353))) (node (node (lf 1581215) (lf 8265096200508301541416) (lf 1581215) (lf 1581215)) (node (lf 8338874188302428700867) (lf 105559156768832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449960495) (lf 138004279902246) (lf 7449960495) (lf 7449960495)) (node (lf 3252619) (lf 1044957168736649228) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 1106026) (lf 7969903251635556663322) (lf 13221666949)) (node (lf 128104984289417) (lf 1035922479141126188) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707800064226900869260) (lf 1035951066443415642) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056413) (lf 1130525565817438282) (lf 2056413) (lf 2056413))) (node (node (lf 5436219409) (lf 136347495727115) (lf 8191264187117543702566) (lf 5436219409)) (node (lf 1450033) (lf 1080962874132480052) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 1103503963624030216) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211559) (lf 7453232278088559411208) (lf 3211559) (lf 3211559))) (node (node (lf 32437673615379) (lf 1116978477548781596) (lf 7969930293024530235454) (lf 32437673615379)) (node (lf 34638576050203) (lf 131956831289446) (lf 34638576050203) (lf 34638576050203)) (node (lf 65428391780391) (lf 1130496975293464602) (lf 65428391780391) (lf 65428391780391)) (node (lf 3539285) (lf 8191020978444014092300) (lf 3539285) (lf 3539285))) (node (node (lf 2886000675) (lf 1080956277062582312) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366468) (lf 1080969471202197568) (lf 116561924366468) (lf 116561924366468)) (node (lf 132507192107185) (lf 1130522265135022122) (lf 132507192107185) (lf 132507192107185)) (node (lf 3359103) (lf 8191210134026410508308) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1138699) (lf 1008918476045942860) (lf 7453277329477995986980) (lf 1138699)) (node (lf 102815948431523) (lf 12080463924) (lf 102815948431523) (lf 102815948431523)) (node (lf 62127843434573) (lf 1117015860944076896) (lf 62127843434573) (lf 62127843434573)) (node (lf 3219847) (lf 1103512765085892696) (lf 3219847) (lf 3219847))) (node (node (lf 5570256915) (lf 94568469331996) (lf 8781505956480817807402) (lf 5570256915)) (node (lf 132504104607919) (lf 12885606464) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558295504352788506) (lf 1130500272888872972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 7674638242969750470664) (lf 3244337) (lf 3244337))) (node (node (lf 156132597514252) (lf 810740298614734888) (lf 8781623064364780814404) (lf 156132597514252)) (node (lf 4228341791) (lf 9150539925943575281722) (lf 4228341791) (lf 4228341791)) (node (lf 9076843046387410583718) (lf 1130496975964553252) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490145) (lf 8191102043237306908684) (lf 3490145) (lf 3490145))) (node (node (lf 55528357437477) (lf 9150666016837537234984) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973352519) (lf 1117004865827848268) (lf 5973352519) (lf 5973352519)) (node (lf 974931) (lf 1103500667773452336) (lf 974931) (lf 974931)) (node (lf 92368037134376) (lf 7453223278585886048278) (lf 92368037134376) (lf 92368037134376)))))) (node (node (node (node (node (lf 286725) (lf 1035920282600914984) (lf 7305703369191469744150) (lf 286725)) (node (lf 88255274414891845003001860) (lf 9150395803058917769260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973254153) (lf 1035944469373567060) (lf 5973254153) (lf 5973254153)) (node (lf 13651122103079349665842) (lf 138004279984176) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1155211) (lf 1117004867103031372) (lf 7453340379872779288612) (lf 1155211)) (node (lf 837764100167843978) (lf 864790090541957172) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 101553901350691461298487312) (lf 126450951569508) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3318163) (lf 134706148212846) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 810733700873879580) (lf 8781541985277836836906) (lf 14161207443)) (node (lf 132504104607917) (lf 12885770304) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832804045) (lf 1130514566540247052) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 7231979435594699227144) (lf 3424565) (lf 3424565))) (node (node (lf 14832345243) (lf 112161460944936) (lf 8191327255104513048646) (lf 14832345243)) (node (lf 105565935583406) (lf 102261293006906) (lf 105565935583406) (lf 105565935583406)) (node (lf 136904835915945) (lf 1130511269615927332) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457381) (lf 7674611223571009454092) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335431) (lf 98962757812235) (lf 8191291199919214952470) (lf 1335431)) (node (lf 10847144907794593103878) (lf 837764095804915756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112163810721930) (lf 1117009263874310228) (lf 112163810721930) (lf 112163810721930)) (node (lf 991349) (lf 1130534361105285182) (lf 991349) (lf 991349))) (node (node (lf 7527046286980976582794) (lf 7114244107) (lf 8191327236412815376420) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 8486457135990288580660) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 1130480481410842632) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 6272568599774962565128) (lf 3244303) (lf 3244303))) (node (node (lf 14295670933) (lf 837755299711893532) (lf 7969885249331675054128) (lf 14295670933)) (node (lf 3959840787) (lf 126458065109076) (lf 3959840787) (lf 3959840787)) (node (lf 15034212510) (lf 1103490770289606676) (lf 15034212510) (lf 15034212510)) (node (lf 3277119) (lf 8191246156226359771144) (lf 3277119) (lf 3277119))) (node (node (lf 1564831) (lf 864783493203755048) (lf 1564831) (lf 1564831)) (node (lf 5570650179) (lf 9150666026733141884986) (lf 5570650179) (lf 5570650179)) (node (lf 16175177901) (lf 1130511269750145062) (lf 16175177901) (lf 16175177901)) (node (lf 3408241) (lf 7674737324360576057356) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630618117) (lf 1138774) (lf 8191147086930162090010) (lf 4630618117)) (node (lf 2751766537) (lf 1035922479141011500) (lf 2751766537) (lf 2751766537)) (node (lf 121509793849485) (lf 1080987063388209238) (lf 121509793849485) (lf 121509793849485)) (node (lf 2039929) (lf 1103500669249847366) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 123152013983755) (lf 7969849215037097885734) (lf 1433739)) (node (lf 7449600047) (lf 1116991671688183860) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 1103489669972656136) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277083) (lf 7231862342004387381256) (lf 3277083) (lf 3277083))) (node (node (lf 1777815) (lf 1008892085149630492) (lf 8781532989073698357310) (lf 1777815)) (node (lf 4362510377) (lf 16643981402) (lf 4362510377) (lf 4362510377)) (node (lf 7181475939) (lf 1103492969447112726) (lf 7181475939) (lf 7181475939)) (node (lf 3293515) (lf 5682263784414951669772) (lf 3293515) (lf 3293515))) (node (node (lf 1843357) (lf 9150539916047970631720) (lf 1843357) (lf 1843357)) (node (lf 5704884293) (lf 1116998268757917760) (lf 5704884293) (lf 5704884293)) (node (lf 16108085422) (lf 1130507971483648042) (lf 16108085422) (lf 16108085422)) (node (lf 3473785) (lf 7453223277486374420500) (lf 3473785) (lf 3473785)))) (node (node (node (lf 581639) (lf 16107266160) (lf 8191327230915257237530) (lf 581639)) (node (lf 1044931881915957384) (lf 1080958476085968940) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465223) (lf 7114358874) (lf 5436465223) (lf 5436465223)) (node (lf 7986864223) (lf 1130522267685158992) (lf 7986864223) (lf 7986864223))) (node (node (lf 1187977) (lf 131948912394247) (lf 8191327237512327004198) (lf 1187977)) (node (lf 62126769446953) (lf 116560715481146) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967257) (lf 1130534357481406472) (lf 8120967257) (lf 8120967257)) (node (lf 3162411) (lf 8781397851398063046664) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957988797898440714) (lf 774711500656181288) (lf 8781623061066245931070) (lf 85232590957988797898440714)) (node (lf 1414162721943142426) (lf 864793388808405050) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407277777123) (lf 1130512368456482842) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490135) (lf 6272586616372495335436) (lf 3490135) (lf 3490135))) (node (node (lf 12013838499) (lf 8855446054063609479208) (lf 12013838499) (lf 12013838499)) (node (lf 56630151012419) (lf 9150539935839179931724) (lf 56630151012419) (lf 56630151012419)) (node (lf 132507057856689) (lf 1130507971886301232) (lf 132507057856689) (lf 132507057856689)) (node (lf 3506559) (lf 7453376399873705295892) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286731) (lf 837764092583575559) (lf 8781442895090918227990) (lf 286731)) (node (lf 99517145063557) (lf 11543429164) (lf 99517145063557) (lf 99517145063557)) (node (lf 1477229061658411016) (lf 116554944168020) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 2007219) (lf 1103490773108179006) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 1008922873824018516) (lf 7453367401470543560740) (lf 1155085)) (node (lf 26941055131661) (lf 918833285802065972) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429430988) (lf 136347495776356) (lf 131956429430988) (lf 131956429430988)) (node (lf 3178761) (lf 5682227753418909384712) (lf 3178761) (lf 3178761))) (node (node (lf 10182836931262867980292) (lf 810733701947621404) (lf 1044946175633473578) (lf 10182836931262867980292)) (node (lf 132503030800529) (lf 13690912844) (lf 132503030800529) (lf 132503030800529)) (node (lf 1826911) (lf 1130522263121756172) (lf 1826911) (lf 1826911)) (node (lf 3211577) (lf 7969849198544423469064) (lf 3211577) (lf 3211577))) (node (node (lf 14832345229) (lf 123156577386536) (lf 8191327260602071187536) (lf 14832345229)) (node (lf 105015844126878) (lf 1008908577824047162) (lf 105015844126878) (lf 105015844126878)) (node (lf 131957033582760) (lf 1103496268921569316) (lf 131957033582760) (lf 131957033582760)) (node (lf 3424615) (lf 7453277316283856453644) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597579) (lf 1116991671687872523) (lf 6494001596149522546714) (lf 1597579)) (node (lf 1035920284480454790) (lf 918828887755554860) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921869) (lf 1080980466318524500) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040053) (lf 1103496271069052996) (lf 2040053) (lf 2040053))) (node (node (lf 253969) (lf 123151745499147) (lf 8191120071929467584550) (lf 253969)) (node (lf 1062944631225090188) (lf 98962087002164) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623812) (lf 1130485978969063432) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178773) (lf 7969669054559328321544) (lf 3178773) (lf 3178773))) (node (node (lf 7822230220957683957892) (lf 9150503880653881835548) (lf 8781560002974881234992) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 737366) (lf 12550824099) (lf 12550824099)) (node (lf 1585320401457315920) (lf 1103500665894404116) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522881) (lf 8191264170624869285896) (lf 3522881) (lf 3522881))) (node (node (lf 14966579355) (lf 9150449844055423057960) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 918839884214009920) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929895) (lf 1103492970520854566) (lf 62129856929895) (lf 62129856929895)) (node (lf 3506545) (lf 7969903243938975268876) (lf 3506545) (lf 3506545)))) (node (node (node (lf 10000343173) (lf 15033171979) (lf 8191210137324945391642) (lf 10000343173)) (node (lf 128104447402149) (lf 1035922479141044268) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 131948912345174) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905708437736) (lf 134705745281094) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 783713206245867654) (lf 1117015860944044043) (lf 7969876236634862157862) (lf 783713206245867654)) (node (lf 16040468655) (lf 9150593965840568942644) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 1103492968507588616) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440925) (lf 7969732104954111623176) (lf 3440925) (lf 3440925))) (node (node (lf 14563844233) (lf 1035913683048103964) (lf 8191246185913173721150) (lf 14563844233)) (node (lf 171528109326376) (lf 131956428636256) (lf 171528109326376) (lf 171528109326376)) (node (lf 1603345245797105700) (lf 1103500666028621846) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3490125) (lf 6493920523659648335884) (lf 3490125) (lf 3490125))) (node (node (lf 1843345) (lf 1035920280117755944) (lf 1843345) (lf 1843345)) (node (lf 117111747289283) (lf 1080969471202115648) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856716849) (lf 1130512369530224682) (lf 62129856716849) (lf 62129856716849)) (node (lf 3375485) (lf 7674593213570546450452) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1630343) (lf 102260353220619) (lf 6494001601647080685604) (lf 1630343)) (node (lf 58827831877675) (lf 112162266251316) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1080990361923141722) (lf 6375989323) (lf 6375989323)) (node (lf 210014640652382) (lf 138004280246352) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1712273) (lf 6641584557038233780252) (lf 7453277332776530870314) (lf 1712273)) (node (lf 91882494649641645491191824) (lf 12483067962) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16711950553) (lf 1130485979237498892) (lf 16711950553) (lf 16711950553)) (node (lf 3309867) (lf 7453250292487068925960) (lf 3309867) (lf 3309867))) (node (node (lf 711654513434574986) (lf 774711501998358568) (lf 8191246189211708604484) (lf 711654513434574986)) (node (lf 1126004372998078634) (lf 918836584605384762) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 131407277777063) (lf 1130522264061280282) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 8191048000041778364428) (lf 3473755) (lf 3473755))) (node (node (lf 15235080355) (lf 1080956277062664232) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 112157300310092) (lf 126457193447558) (lf 126457193447558)) (node (lf 1085498367919587504) (lf 1130512369932877872) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 10470121500) (lf 1044949472692011028) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94564711235595) (lf 8191210135125922136086) (lf 77978150488493595035746308)) (node (lf 774711505958748292) (lf 126455380754476) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 58829979639883) (lf 1008922871475208276) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 1130514569895690302) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 1117009264881107028) (lf 7674737337554715590692) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 8486421107193269551156) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 131956429430928) (lf 9150666050922397696102) (lf 131956429430928) (lf 131956429430928)) (node (lf 3293449) (lf 7305541231908302716936) (lf 3293449) (lf 3293449))) (node (node (lf 14295408787) (lf 10469720092) (lf 7674701315354766327856) (lf 14295408787)) (node (lf 8855234388183685070992) (lf 126457528238156) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332690001951) (lf 1130534357749841932) (lf 53332690001951) (lf 53332690001951)) (node (lf 3359035) (lf 7674728314962298044424) (lf 3359035) (lf 3359035))) (node (node (lf 2080595991) (lf 131952670539816) (lf 1071984269159415896) (lf 2080595991)) (node (lf 12953575601) (lf 102261695742010) (lf 12953575601) (lf 12953575601)) (node (lf 61030076801099) (lf 134705745002532) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441003) (lf 7453340366678639755276) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7158066364012550996100) (lf 12886007872) (lf 7453232287984164061210) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 9150503889449974857772) (lf 26940786663461) (lf 26940786663461)) (node (lf 12248998395249496195084) (lf 6711623766) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 991351) (lf 1130525565414785092) (lf 991351) (lf 991351))) (node (node (lf 385035) (lf 126450683035659) (lf 7453277330577507614758) (lf 385035)) (node (lf 3288719399) (lf 98963160743988) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486509076) (lf 1103473177297993736) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162391) (lf 6493947543058389352456) (lf 3162391) (lf 3162391))) (node (node (lf 1252047976952643590) (lf 85767947468828) (lf 1044953872617635888) (lf 1252047976952643590)) (node (lf 3557187605) (lf 868438) (lf 3557187605) (lf 3557187605)) (node (lf 15101321433) (lf 1130493676490096662) (lf 15101321433) (lf 15101321433)) (node (lf 3260743) (lf 8191291192222633558024) (lf 3260743) (lf 3260743))) (node (node (lf 1302685) (lf 918826689671823400) (lf 1302685) (lf 1302685)) (node (lf 15235342531) (lf 954868680830386240) (lf 15235342531) (lf 15235342531)) (node (lf 7584211023) (lf 1103500667102363686) (lf 7584211023) (lf 7584211023)) (node (lf 3424627) (lf 7969930265536739541004) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074117765) (lf 1138788) (lf 7453376403172240179226) (lf 11074117765)) (node (lf 97318121808009) (lf 8486511174787770613804) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886822541) (lf 131948912394326) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056379) (lf 1103496271471706186) (lf 2056379) (lf 2056379))) (node (node (lf 5435957261) (lf 7114358795) (lf 8191246172719034187814) (lf 5435957261)) (node (lf 12819226791) (lf 1116991671688265780) (lf 12819226791) (lf 12819226791)) (node (lf 5973401685) (lf 1130517864806744072) (lf 5973401685) (lf 5973401685)) (node (lf 3227941) (lf 6494001586253917896712) (lf 3227941) (lf 3227941))) (node (node (lf 32437673631771) (lf 1035913683316555804) (lf 7969903271426765963326) (lf 32437673631771)) (node (lf 1405189058732654632) (lf 16107044964) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 7453151215494289850380) (lf 3424597) (lf 3424597))) (node (node (lf 1335331) (lf 92365688356904) (lf 1335331) (lf 1335331)) (node (lf 112163408068740) (lf 9150593972437638709312) (lf 112163408068740) (lf 112163408068740)) (node (lf 1657386792661942320) (lf 1103496269324222506) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3473789) (lf 7453277320681902964756) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11342520453) (lf 105558888153099) (lf 7453250307880231714852) (lf 11342520453)) (node (lf 90068884532267569981440010) (lf 123157382692916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 1035951066443448416) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 1103503968992739416) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 756690506419077148) (lf 7674701312056231444522) (lf 1812111379)) (node (lf 132503030849709) (lf 136351925076026) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275530) (lf 1103473177566429196) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522861) (lf 7231916385199915925512) (lf 3522861) (lf 3522861))) (node (node (lf 1286173) (lf 810740297675210792) (lf 1044949475913236548) (lf 1286173)) (node (lf 1564735) (lf 954865382295502906) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394310) (lf 1130534358689366042) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375457) (lf 6494001588452941152268) (lf 3375457) (lf 3375457))) (node (node (lf 1351717) (lf 9150620980841263448104) (lf 1351717) (lf 1351717)) (node (lf 5436399685) (lf 112157300392012) (lf 5436399685) (lf 5436399685)) (node (lf 958563) (lf 936845487368699952) (lf 958563) (lf 958563)) (node (lf 11275395112) (lf 8781650059574266019860) (lf 11275395112) (lf 11275395112))))) (node (node (node (node (lf 1335429) (lf 94567328989228) (lf 7453376400973216923670) (lf 1335429)) (node (lf 10846892702916925472774) (lf 7527109346167288709164) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 99740291233317385855918090) (lf 9150593983432754987092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 999903578733396030) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 123151745466379) (lf 1044946175230820388) (lf 112711552966797)) (node (lf 95119232770189) (lf 954862082821095476) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933443) (lf 138001460928574) (lf 5704933443) (lf 5704933443)) (node (lf 3293453) (lf 7305577260705321746440) (lf 3293453) (lf 3293453))) (node (node (lf 12147990677) (lf 10469851164) (lf 7674728336952530599984) (lf 12147990677)) (node (lf 1466419) (lf 14227783764) (lf 1466419) (lf 1466419)) (node (lf 6376087631) (lf 1130496974890811412) (lf 6376087631) (lf 6376087631)) (node (lf 3522875) (lf 8781532959386884407304) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 837761896781660200) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 8855473085556978401338) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098538) (lf 1103478676869480486) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3244399) (lf 7305793435686459179020) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2483101701) (lf 13691347020) (lf 7453250302382673575962) (lf 2483101701)) (node (lf 26940786663433) (lf 9150539918246993887276) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 136347495645270) (lf 114912724082885) (lf 114912724082885)) (node (lf 974935) (lf 1130534361507938372) (lf 974935) (lf 974935))) (node (node (lf 1187975) (lf 7114276875) (lf 1044931881713664038) (lf 1187975)) (node (lf 4228243499) (lf 98962758123572) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 1103478674856214536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293463) (lf 7969687068957837836296) (lf 3293463) (lf 3293463))) (node (node (lf 1237141) (lf 85768618590236) (lf 7453367415764194721854) (lf 1237141)) (node (lf 134152566751396) (lf 819290) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101272273) (lf 1130507970141470742) (lf 15101272273) (lf 15101272273)) (node (lf 3490121) (lf 1044953869933281288) (lf 3490121) (lf 3490121))) (node (node (lf 1843359) (lf 954855486690852904) (lf 1843359) (lf 1843359)) (node (lf 1613893) (lf 1008911876090413120) (lf 1613893) (lf 1613893)) (node (lf 110620845065368920025317422) (lf 1103512761730449446) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3375481) (lf 7453160227091591118868) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 868363) (lf 8191264180520473935898) (lf 13221798021)) (node (lf 792726454291169416) (lf 1116987273641754668) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854109071898132620) (lf 123152416637018) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007277) (lf 138004280197194) (lf 2007277) (lf 2007277))) (node (node (lf 9731940489) (lf 126450951569415) (lf 1044946175365038118) (lf 9731940489)) (node (lf 35737416605737) (lf 1116991671688314932) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120901719) (lf 1130525561388253192) (lf 8120901719) (lf 8120901719)) (node (lf 3227943) (lf 7674593206973476683784) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 9150666010240467468316) (lf 1044949475510583358) (lf 50031738740763)) (node (lf 32439015923739) (lf 136354877866086) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029808136231) (lf 1130500273828397082) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 1044916486805815308) (lf 3359063) (lf 3359063))) (node (node (lf 3422904355) (lf 1116985074618417192) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 1116998268758032448) (lf 1630279) (lf 1630279)) (node (lf 132507192074449) (lf 1130525563669954602) (lf 132507192074449) (lf 132507192074449)) (node (lf 3383707) (lf 7453367392674450538516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106507) (lf 112156897542155) (lf 7969786163542802956324) (lf 106507)) (node (lf 102816082649251) (lf 131953475846196) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510223437) (lf 1035951066711900256) (lf 6510223437) (lf 6510223437)) (node (lf 3227907) (lf 1130534362850115672) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 774704903854850076) (lf 7453367404769078444074) (lf 10134659219)) (node (lf 106114751766697) (lf 12885639232) (lf 106114751766697) (lf 106114751766697)) (node (lf 12765570287405265141786) (lf 1130507969470382092) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260721) (lf 7969786148149640167432) (lf 3260721) (lf 3260721))) (node (node (lf 1279038238836817932) (lf 8486313014205142695976) (lf 1071984267817238596) (lf 1279038238836817932)) (node (lf 11732417495893935505438) (lf 102260621885498) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9076870068535266164902) (lf 1103478676735262756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3514795) (lf 7010528436916257636364) (lf 3514795) (lf 3514795))) (node (node (lf 55528894308389) (lf 98967589650476) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436399625) (lf 9150666036628746534988) (lf 5436399625) (lf 5436399625)) (node (lf 974899) (lf 1130522265537675312) (lf 974899) (lf 974899)) (node (lf 1008898684568207400) (lf 7453232285785140805654) (lf 1008898684568207400) (lf 1008898684568207400)))))) (node (node (node (node (node (lf 286727) (lf 92368305733672) (lf 7453277321781414592534) (lf 286727)) (node (lf 99517145063587) (lf 102266124582956) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973352457) (lf 116555346788436) (lf 5973352457) (lf 5973352457)) (node (lf 2023669) (lf 1103512762401538096) (lf 2023669) (lf 2023669))) (node (node (lf 1269899) (lf 116557292945492) (lf 7969849213937586257956) (lf 1269899)) (node (lf 837765199679471754) (lf 8265006135112823734324) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132506252353741) (lf 1080990361923141732) (lf 132506252353741) (lf 132506252353741)) (node (lf 3416479) (lf 138004683096174) (lf 3416479) (lf 3416479))) (node (node (lf 12013756563) (lf 8264952078723155656732) (lf 7674755355251759988778) (lf 12013756563)) (node (lf 132503030833297) (lf 131954281152576) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832803997) (lf 1103496267310956556) (lf 14832803997) (lf 14832803997)) (node (lf 3473717) (lf 7305766411889671651336) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 116559507521576) (lf 1044953874094030918) (lf 86322065875085)) (node (lf 105565935583390) (lf 1035930175722438714) (lf 105565935583390) (lf 105565935583390)) (node (lf 136905372803241) (lf 1103490771363348516) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506533) (lf 7969759128750899150860) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597575) (lf 1035926877187244043) (lf 8191327228716233981974) (lf 1597575)) (node (lf 127005338443943) (lf 864785692227010604) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624688778) (lf 1035944469642133588) (lf 13624688778) (lf 13624688778)) (node (lf 958565) (lf 1103490773510832196) (lf 958565) (lf 958565))) (node (node (lf 7527046286980775231620) (lf 131950455947350) (lf 1044953871812329508) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 954862084163272756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 1103463281693196296) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 6493929528659879837704) (lf 3260687) (lf 3260687))) (node (node (lf 99516339626117) (lf 9150422815860589019164) (lf 8191246178216592326704) (lf 99516339626117)) (node (lf 12550840499) (lf 14227947604) (lf 12550840499) (lf 12550840499)) (node (lf 15034212510) (lf 1103492969312894996) (lf 15034212510) (lf 15034212510)) (node (lf 3309887) (lf 1044943974328483848) (lf 3309887) (lf 3309887))) (node (node (lf 1826975) (lf 864783493472190504) (lf 1826975) (lf 1826975)) (node (lf 6644392003) (lf 7822338327135587500096) (lf 6644392003) (lf 6644392003)) (node (lf 15906480301) (lf 1103490771497566246) (lf 15906480301) (lf 15906480301)) (node (lf 3441009) (lf 7969885229540465754124) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483200005) (lf 737291) (lf 7305766421785276301338) (lf 2483200005)) (node (lf 3288670217) (lf 94565114232876) (lf 3288670217) (lf 3288670217)) (node (lf 130305886871693) (lf 1117015860944044118) (lf 130305886871693) (lf 130305886871693)) (node (lf 1693419988264583256) (lf 1130522267014070342) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302663) (lf 1035951066443415563) (lf 7305793449980110340134) (lf 1302663)) (node (lf 11879702699) (lf 1008905279289163828) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 1130511267736879112) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293467) (lf 7305649318299359805448) (lf 3293467) (lf 3293467))) (node (node (lf 14563860617) (lf 8486511165991677591580) (lf 7453376422963449479230) (lf 14563860617)) (node (lf 8120705077) (lf 15033204832) (lf 8120705077) (lf 8120705077)) (node (lf 7181492323) (lf 1130514567211335702) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 6051198665889813790732) (lf 3342667) (lf 3342667))) (node (node (lf 15100780689) (lf 92365017235496) (lf 15100780689) (lf 15100780689)) (node (lf 6778626117) (lf 1008911876090445888) (lf 6778626117) (lf 6778626117)) (node (lf 131957436235950) (lf 1103489672254357546) (lf 131957436235950) (lf 131957436235950)) (node (lf 3506553) (lf 7674584206371291693076) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122439) (lf 16644104312) (lf 1044953871141240858) (lf 1122439)) (node (lf 1044931881915941000) (lf 1116987273641803820) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6376005711) (lf 131948912345178) (lf 6376005711) (lf 6376005711)) (node (lf 7986864191) (lf 1103503968455868496) (lf 7986864191) (lf 7986864191))) (node (node (lf 11879456905) (lf 131948912394251) (lf 1044953871946547238) (lf 11879456905)) (node (lf 91880723694654925561987088) (lf 12482953274) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136904298930389) (lf 666609718516678668) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195179) (lf 6494019600652427411464) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897410068490) (lf 774711500924616744) (lf 1071984267414585406) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 864793389076840506) (lf 105015911276715) (lf 105015911276715)) (node (lf 128108608643271) (lf 1103492969715548186) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359067) (lf 7010456379322219577356) (lf 3359067) (lf 3359067))) (node (node (lf 15235063971) (lf 9150593959243499175976) (lf 15235063971) (lf 15235063971)) (node (lf 56630687948871) (lf 1008918473160179788) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507057660081) (lf 1103489672657010736) (lf 132507057660081) (lf 132507057660081)) (node (lf 3539327) (lf 7969885233938512265236) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286739) (lf 954857684640038923) (lf 7305766419586253045782) (lf 286739)) (node (lf 99517413499013) (lf 11543461932) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 116555346821204) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 1130512370872401982) (lf 2056439) (lf 2056439))) (node (node (lf 42334217805837) (lf 116554944118795) (lf 7674728330355460833316) (lf 42334217805837)) (node (lf 24741897609229) (lf 918833286070501428) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329734800) (lf 1117024657037197412) (lf 123159329734800) (lf 123159329734800)) (node (lf 3211529) (lf 6124949611188743929864) (lf 3211529) (lf 3211529))) (node (node (lf 10182981046450943836164) (lf 112160655638556) (lf 8781559999676346351658) (lf 10182981046450943836164)) (node (lf 132504104607889) (lf 13690945612) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332690034775) (lf 1130525561656688652) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227961) (lf 8781505937789120135176) (lf 3227961) (lf 3227961))) (node (node (lf 121506572181645) (lf 11275108392) (lf 1044953874765119568) (lf 121506572181645)) (node (lf 1581121) (lf 1008908578226700346) (lf 1581121) (lf 1581121)) (node (lf 136355080093864) (lf 1130517866685792292) (lf 136355080093864) (lf 136355080093864)) (node (lf 3457383) (lf 7674638245168773726220) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335443) (lf 12483354682) (lf 7010510430214329516058) (lf 1335443)) (node (lf 1035923583082487942) (lf 918828888695078956) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 42336231399437) (lf 1117009263874359380) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 1130517868833275972) (lf 2007253) (lf 2007253))) (node (node (lf 385041) (lf 9060515930) (lf 1044928583178731558) (lf 385041)) (node (lf 1062946280693858444) (lf 1008905279020646452) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308436063486623764) (lf 1130488177992351752) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195157) (lf 8191029983444245594120) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 954848889621086236) (lf 7969930285327948841008) (lf 1237015)) (node (lf 12550824083) (lf 15033172054) (lf 12550824083) (lf 12550824083)) (node (lf 193520556818520) (lf 1130525562193559572) (lf 193520556818520) (lf 193520556818520)) (node (lf 3547567) (lf 1044946173351772168) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 7822338313941447966760) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 8855355995265201438784) (lf 15235326147) (lf 15235326147)) (node (lf 7584211051) (lf 1130514568285077542) (lf 7584211051) (lf 7584211051)) (node (lf 3539313) (lf 8191264172823892541452) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11074084997) (lf 15033524320) (lf 8781505947684724785178) (lf 11074084997)) (node (lf 97318121824393) (lf 94565114265644) (lf 97318121824393) (lf 97318121824393)) (node (lf 121510062301325) (lf 136347495727190) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905708437720) (lf 138004280164422) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1187857) (lf 1117015862219309152) (lf 7453376409769309945894) (lf 1187857)) (node (lf 11745452199) (lf 1035926877187637300) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 1130514566271811592) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3522845) (lf 8191093033839028895752) (lf 3522845) (lf 3522845))) (node (node (lf 1777801) (lf 85769021325340) (lf 1044943977952362558) (lf 1777801)) (node (lf 171531867521076) (lf 136354475212896) (lf 171531867521076) (lf 171531867521076)) (node (lf 1603336999258325028) (lf 1130522263792844822) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 7010429357724455305228) (lf 3342673) (lf 3342673))) (node (node (lf 1843393) (lf 92366090977320) (lf 1843393) (lf 1843393)) (node (lf 117111747289221) (lf 1116998268757950528) (lf 117111747289221) (lf 117111747289221)) (node (lf 202317723713616) (lf 909820591069544490) (lf 202317723713616) (lf 202317723713616)) (node (lf 3391869) (lf 8191102047635353419796) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1122313) (lf 102263910252602) (lf 7453232293481722200100) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 116560312827956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 131948912394330) (lf 7449731147) (lf 7449731147)) (node (lf 210014640652350) (lf 1071971068376105040) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14027202705) (lf 92369446043676) (lf 7969786166841337839658) (lf 14027202705)) (node (lf 91882494649641645491159056) (lf 126456320278586) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136354476007636) (lf 1130488178260787212) (lf 136354476007636) (lf 136354476007636)) (node (lf 3375405) (lf 7674611221371986198536) (lf 3375405) (lf 3375405))) (node (node (lf 837756402579759242) (lf 9150359772062875484200) (lf 1044943978355015748) (lf 837756402579759242)) (node (lf 1126004372998078618) (lf 918836585276473402) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135805324288199) (lf 999883787524096026) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490139) (lf 8781343810401557757964) (lf 3490139) (lf 3490139))) (node (node (lf 12013887651) (lf 1116985074618499112) (lf 12013887651) (lf 12013887651)) (node (lf 126457193447558) (lf 1080976068271882316) (lf 126457193447558) (lf 126457193447558)) (node (lf 1085498367919390896) (lf 909823889604427824) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 1116978477548142603) (lf 8781587009179482718228) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 1106053) (lf 94567328940076) (lf 7305793441184017317910) (lf 1106053)) (node (lf 810740302977712260) (lf 11543593004) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 58829979607107) (lf 8486511196778003169364) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 1130517868430622782) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017453136196747268) (lf 1117009263874179083) (lf 7969885242734605287460) (lf 81000834017453136196747268)) (node (lf 1351106279510409228) (lf 918833287144243252) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728595) (lf 1117024657037197418) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 7453115184498247565320) (lf 3178765) (lf 3178765))) (node (node (lf 99516339626131) (lf 123155772080156) (lf 7969849220534656024624) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 13691076684) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510338079) (lf 1130485979774369812) (lf 6510338079) (lf 6510338079)) (node (lf 3391803) (lf 7969876220142187741192) (lf 3391803) (lf 3391803))) (node (node (lf 4228112411) (lf 136350717116456) (lf 1071984269562069086) (lf 4228112411)) (node (lf 12953567408) (lf 1080966172667314234) (lf 12953567408) (lf 12953567408)) (node (lf 61030076604459) (lf 138004279885860) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 7674701295563557027852) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1089541) (lf 12885426187) (lf 7969741122048971030554) (lf 1089541)) (node (lf 2751782949) (lf 8265096202707324796972) (lf 2751782949) (lf 2751782949)) (node (lf 1495239061920104460) (lf 126450683035734) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147495) (lf 134705745264708) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 126453166162010) (lf 7674638259462424887334) (lf 647215)) (node (lf 4228259887) (lf 1080962874132316212) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 1130494775062216712) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211543) (lf 7305604282303086018568) (lf 3211543) (lf 3211543))) (node (node (lf 1252047977422446598) (lf 85769021210652) (lf 1044957171152568368) (lf 1252047977422446598)) (node (lf 3557072917) (lf 16107044950) (lf 3557072917) (lf 3557072917)) (node (lf 15101321425) (lf 1130494776001740822) (lf 15101321425) (lf 15101321425)) (node (lf 3342663) (lf 1044949471886704648) (lf 3342663) (lf 3342663))) (node (node (lf 12953313437) (lf 9150503887250951602216) (lf 12953313437) (lf 12953313437)) (node (lf 14161633475) (lf 954868681233039424) (lf 14161633475) (lf 14161633475)) (node (lf 7449960551) (lf 1130525563401519142) (lf 7449960551) (lf 7449960551)) (node (lf 3473779) (lf 8191327223218675843084) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221601413) (lf 15436144742) (lf 8191246166121964421146) (lf 13221601413)) (node (lf 128104984289445) (lf 1008900881645305900) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707854109071898132676) (lf 136347495776342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3113076) (lf 1130517869235929162) (lf 3113076) (lf 3113076))) (node (node (lf 3288473609) (lf 131948912345099) (lf 7674755353052736733222) (lf 3288473609)) (node (lf 16040452263) (lf 1035926877456089140) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 1103500665089097736) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309861) (lf 7231871349203642138632) (lf 3309861) (lf 3309861))) (node (node (lf 50029725442067) (lf 8855473069064303984668) (lf 1044946176975650878) (lf 50029725442067)) (node (lf 1531963) (lf 16643981412) (lf 1531963) (lf 1531963)) (node (lf 61029808365607) (lf 1130493676758532122) (lf 61029808365607) (lf 61029808365607)) (node (lf 3473749) (lf 7674512144379207122956) (lf 3473749) (lf 3473749))) (node (node (lf 2617548835) (lf 1035920280117788712) (lf 2617548835) (lf 2617548835)) (node (lf 116561454579844) (lf 1035933474257403968) (lf 116561454579844) (lf 116561454579844)) (node (lf 202317723467824) (lf 1130517867088445482) (lf 202317723467824) (lf 202317723467824)) (node (lf 3506557) (lf 8781442893991406600212) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11342585993) (lf 1008911876090232843) (lf 7969759141945038684196) (lf 11342585993)) (node (lf 96218878664867) (lf 12080414772) (lf 96218878664867) (lf 96218878664867)) (node (lf 1712209) (lf 123152416669792) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 1130525566756962392) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 9150341751067296202780) (lf 7969849217236121141290) (lf 1812127763)) (node (lf 106114751783081) (lf 112163071557696) (lf 106114751783081) (lf 106114751783081)) (node (lf 1558297154224275482) (lf 1130494775330652172) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 7305703361494888349704) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 810740297943646248) (lf 8191327254005001420868) (lf 15944730714125)) (node (lf 4362592315) (lf 954865382698156090) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266394278) (lf 1103473179177041956) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408225) (lf 7453232280287582666764) (lf 3408225) (lf 3408225))) (node (node (lf 55528357404707) (lf 1080956277062713384) (lf 55528357404707) (lf 55528357404707)) (node (lf 5973270597) (lf 1117004865827799116) (lf 5973270597) (lf 5973270597)) (node (lf 958547) (lf 1103496269726875696) (lf 958547) (lf 958547)) (node (lf 11274616843) (lf 6493947550754970746902) (lf 11274616843) (lf 11274616843))))) (node (node (node (node (lf 1597573) (lf 12080701492) (lf 7674755344256643710998) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 837764094731173932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 1035944469373681748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 1130525565012131902) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 126452897726550) (lf 8781559996377811468324) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 954862083089530932) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 138003608412254) (lf 5704933395) (lf 5704933395)) (node (lf 3326221) (lf 7453151213295266594824) (lf 3326221) (lf 3326221))) (node (node (lf 14295474325) (lf 131951865233436) (lf 7969876242132420296752) (lf 14295474325)) (node (lf 3959857203) (lf 14227816532) (lf 3959857203) (lf 3959857203)) (node (lf 6376087583) (lf 1130500273425743892) (lf 6376087583) (lf 6376087583)) (node (lf 3162431) (lf 7453376393276635529224) (lf 3162431) (lf 3162431))) (node (node (lf 6375858207) (lf 8855274917277769089064) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 9150620990736868098106) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545428901930) (lf 1130500274633703462) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3285391) (lf 7453367388276404027404) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 14228185172) (lf 8191120065332397817882) (lf 4630585349)) (node (lf 2751782921) (lf 94564040491052) (lf 2751782921) (lf 2751782921)) (node (lf 121510062301387) (lf 123152013983830) (lf 121510062301387) (lf 121510062301387)) (node (lf 7986798679) (lf 1130514570432561222) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 9329000538) (lf 7231979452087373643814) (lf 1302673)) (node (lf 7449468971) (lf 1035926877187555380) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 1130500272620437512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162395) (lf 1044919785072312328) (lf 3162395) (lf 3162395))) (node (node (lf 10134659209) (lf 1035913683048022044) (lf 7674728344649111994430) (lf 10134659209)) (node (lf 134152566751380) (lf 15435874394) (lf 134152566751380) (lf 134152566751380)) (node (lf 1013431976714764496) (lf 1103489670912180246) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162443) (lf 8781623031379431981064) (lf 3162443) (lf 3162443))) (node (node (lf 15101075615) (lf 8486457129393218813992) (lf 15101075615) (lf 15101075615)) (node (lf 6778560579) (lf 105559827857472) (lf 6778560579) (lf 6778560579)) (node (lf 132507192058031) (lf 1130534359494672422) (lf 132507192058031) (lf 132507192058031)) (node (lf 3408249) (lf 7453178241490100633620) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 1138794) (lf 1044946174559731738) (lf 73735)) (node (lf 1044931881915957412) (lf 1035922479409578028) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854107422429315212) (lf 1080987063388209242) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007261) (lf 1130534361910591562) (lf 2007261) (lf 2007261))) (node (node (lf 1187981) (lf 126450951569419) (lf 8781559997477323096102) (lf 1187981)) (node (lf 62125695672361) (lf 9150666023434607001652) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510288981) (lf 134705744773128) (lf 6510288981) (lf 6510288981)) (node (lf 3260711) (lf 7969741112153366380552) (lf 3260711) (lf 3260711))) (node (node (lf 85231410240267290920763402) (lf 94569274638376) (lf 8781587032269226901566) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 16107044970) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13208400242012121219142) (lf 1130507970409906202) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408215) (lf 8781316788803793485836) (lf 3408215) (lf 3408215))) (node (node (lf 6644129827) (lf 1008898682219397160) (lf 6644129827) (lf 6644129827)) (node (lf 6912860231) (lf 1035933474525855808) (lf 6912860231) (lf 6912860231)) (node (lf 132507192074417) (lf 134705745051690) (lf 132507192074417) (lf 132507192074417)) (node (lf 3408255) (lf 7674728321559367811092) (lf 3408255) (lf 3408255)))) (node (node (node (lf 221195) (lf 1035940071326973963) (lf 8191147092427720228900) (lf 221195)) (node (lf 6862972516324592599178) (lf 136351522422836) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965261) (lf 1080987063388291168) (lf 7583965261) (lf 7583965261)) (node (lf 3252619) (lf 138004280361054) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 774704904525938716) (lf 7674728333653995716650) (lf 10403094675)) (node (lf 97318390276241) (lf 123158187999296) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101305045) (lf 1103489670241091596) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 8191147077034557440008) (lf 3309873) (lf 3309873))) (node (node (lf 156132597465100) (lf 9150395800859894513704) (lf 7969930297422576746566) (lf 156132597465100)) (node (lf 106115691405487) (lf 102261292974138) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076870067985174806694) (lf 1130500274499485732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375461) (lf 7231889365801174908940) (lf 3375461) (lf 3375461))) (node (node (lf 55528894341157) (lf 8264952087519248678956) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973270537) (lf 116554273046612) (lf 5973270537) (lf 5973270537)) (node (lf 811091) (lf 999895882152001584) (lf 811091) (lf 811091)) (node (lf 92368037249064) (lf 7969741119849947774998) (lf 92368037249064) (lf 92368037249064)))))) (node (node (node (node (node (lf 548871) (lf 1080956278606266408) (lf 7969786155846221561878) (lf 548871)) (node (lf 99517413499043) (lf 105564659515436) (lf 99517413499043) (lf 99517413499043)) (node (lf 1477229061658427460) (lf 1080980466318360660) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 2056437) (lf 1130534360165761072) (lf 2056437) (lf 2056437))) (node (node (lf 1400971) (lf 116554004594699) (lf 8191210142822503530532) (lf 1400971)) (node (lf 1417261) (lf 864790091213045812) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 1117019159478976612) (lf 123709085556881) (lf 123709085556881)) (node (lf 3482023) (lf 5460866824533992112136) (lf 3482023) (lf 3482023))) (node (node (lf 1220629) (lf 810733701544968220) (lf 7969903260431649685546) (lf 1220629)) (node (lf 106114751733905) (lf 136352327729216) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832738461) (lf 1130517865075179532) (lf 14832738461) (lf 14832738461)) (node (lf 3522869) (lf 7453340364479616499720) (lf 3522869) (lf 3522869))) (node (node (lf 121506572230797) (lf 11274993704) (lf 1044957172628963398) (lf 121506572230797)) (node (lf 864796144299262110) (lf 102261695660090) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136355549880550) (lf 1130512369127571492) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359079) (lf 8191120057635816423436) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1204363) (lf 98963160465419) (lf 1044953870872805398) (lf 1204363)) (node (lf 783718705347707014) (lf 8265006130714777223212) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1679437) (lf 8855473099850629562452) (lf 1679437) (lf 1679437)) (node (lf 958549) (lf 1130512371275055172) (lf 958549) (lf 958549))) (node (node (lf 139275) (lf 136348502523990) (lf 1044957170347261988) (lf 139275)) (node (lf 1062946280693907620) (lf 8855392017465150701620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 46734814781461) (lf 1130484879457419272) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293455) (lf 7231799291609604079624) (lf 3293455) (lf 3293455))) (node (node (lf 117110136348821) (lf 864776897476165660) (lf 7674755358550294872112) (lf 117110136348821)) (node (lf 12148170915) (lf 131955623329876) (lf 12148170915) (lf 12148170915)) (node (lf 1826974) (lf 1130514567077117972) (lf 1826974) (lf 1826974)) (node (lf 3350935) (lf 7674755336560062316552) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 8265006128515753967656) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 918839883140268096) (lf 13356277955) (lf 13356277955)) (node (lf 131957301805228) (lf 1130512369261789222) (lf 131957301805228) (lf 131957301805228)) (node (lf 3457393) (lf 8191246158425383026700) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630683653) (lf 1138778) (lf 7453340374375221149722) (lf 4630683653)) (node (lf 97318121824421) (lf 1080958476085805100) (lf 97318121824421) (lf 97318121824421)) (node (lf 121510062301381) (lf 126450683117654) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905775456473) (lf 1103503967784779846) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1433735) (lf 123152416636939) (lf 7453367402570055188518) (lf 1433735)) (node (lf 11879702695) (lf 1008905279691817012) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 1103490769484300296) (lf 52232775720983) (lf 52232775720983)) (node (lf 3375389) (lf 7453223270889304653832) (lf 3375389) (lf 3375389))) (node (node (lf 1220745) (lf 1008892085552283676) (lf 7674737351848366751806) (lf 1220745)) (node (lf 8120606761) (lf 126458870415456) (lf 8120606761) (lf 8120606761)) (node (lf 15504007363) (lf 1103496267982045206) (lf 15504007363) (lf 15504007363)) (node (lf 3375437) (lf 6124985642184786214924) (lf 3375437) (lf 3375437))) (node (node (lf 15101075613) (lf 1008898681950879784) (lf 15101075613) (lf 15101075613)) (node (lf 6778691653) (lf 105559827890240) (lf 6778691653) (lf 6778691653)) (node (lf 16040902830) (lf 1130511270018580522) (lf 16040902830) (lf 16040902830)) (node (lf 3187075) (lf 7969732111551181389844) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 16643981323) (lf 1044957169676173338) (lf 1237127)) (node (lf 1400875) (lf 9150666019036560490540) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 136347495727194) (lf 7449747535) (lf 7449747535)) (node (lf 7986733119) (lf 1130525566220091472) (lf 7986733119) (lf 7986733119))) (node (node (lf 14026940553) (lf 136348770959466) (lf 8781623047872106397734) (lf 14026940553)) (node (lf 91882494649641645491191848) (lf 12482986042) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 15101272277) (lf 1103463281961631756) (lf 15101272277) (lf 15101272277)) (node (lf 3244331) (lf 7231889363602151653384) (lf 3244331) (lf 3244331))) (node (node (lf 102815008792731) (lf 8264916056523206393896) (lf 7674737355146901635140) (lf 102815008792731)) (node (lf 105015911276699) (lf 864793389747929146) (lf 105015911276699) (lf 105015911276699)) (node (lf 135805726957799) (lf 1130514567479771162) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391835) (lf 7453178237092054122508) (lf 3391835) (lf 3391835))) (node (node (lf 11476983971) (lf 1035920280117870632) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 1117004865827684428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789224625) (lf 1130511270421233712) (lf 132506789224625) (lf 132506789224625)) (node (lf 10470088732) (lf 7674755343157132083220) (lf 10470088732) (lf 10470088732))))) (node (node (node (node (lf 548883) (lf 954857688331354156) (lf 7453340372176197894166) (lf 548883)) (node (lf 6641602578041397330052) (lf 123156845821996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 50032947060803) (lf 1080980466318393428) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 909831586185822270) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 1035944471588290644) (lf 7969876235535350530084) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 8265060178308352278580) (lf 26941055082509) (lf 26941055082509)) (node (lf 131955422757008) (lf 1080990361923174502) (lf 131955422757008) (lf 131955422757008)) (node (lf 3227913) (lf 6493884492663606050824) (lf 3227913) (lf 3227913))) (node (node (lf 10182981059645083369476) (lf 116558702215196) (lf 1044953872214982698) (lf 10182981059645083369476)) (node (lf 7084346957107568115856) (lf 123158993305676) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6510338139) (lf 134705744805900) (lf 6510338139) (lf 6510338139)) (node (lf 3277113) (lf 7305793433487435923464) (lf 3277113) (lf 3277113))) (node (node (lf 990878240020267148) (lf 126455112319016) (lf 8781650092559614853200) (lf 990878240020267148)) (node (lf 4362592305) (lf 9150593969139103825978) (lf 4362592305) (lf 4362592305)) (node (lf 1117024664621465768) (lf 1103500666968145956) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359083) (lf 7969786150348663422988) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597587) (lf 12482723851) (lf 7231871359099246788634) (lf 1597587)) (node (lf 1035923583015338118) (lf 918828889097732140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 9150666041026793046100) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007221) (lf 1103500669115629636) (lf 2007221) (lf 2007221))) (node (node (lf 647185) (lf 6711623691) (lf 7231916401692590342182) (lf 647185)) (node (lf 1433647) (lf 98962758090804) (lf 1433647) (lf 1433647)) (node (lf 102762974708232082422267924) (lf 1103472077786349576) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3227925) (lf 6125012661583527231496) (lf 3227925) (lf 3227925))) (node (node (lf 1252017190627065862) (lf 954848890023739420) (lf 8191291214212866113584) (lf 1252017190627065862)) (node (lf 1482805) (lf 819286) (lf 1482805) (lf 1482805)) (node (lf 193520556769360) (lf 1130534358286712852) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211591) (lf 8781559980984648679432) (lf 3211591) (lf 3211591))) (node (node (lf 14966579351) (lf 918826688732299304) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 954868679890862144) (lf 13624729795) (lf 13624729795)) (node (lf 7584211047) (lf 1103496269055787046) (lf 7584211047) (lf 7584211047)) (node (lf 3359091) (lf 1044946173620207628) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221568645) (lf 1106020) (lf 7453367395972985421850) (lf 13221568645)) (node (lf 128104984289447) (lf 1116987273641672748) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323533) (lf 126450951569494) (lf 130306155323533) (lf 130306155323533)) (node (lf 1121531563521933528) (lf 1103512763877933126) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1140957193) (lf 126452897726564) (lf 7674737338654227218470) (lf 1140957193)) (node (lf 12819226795) (lf 98963160858676) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 936823497136144392) (lf 1777753) (lf 1777753)) (node (lf 3178789) (lf 1044925282630533128) (lf 3178789) (lf 3178789))) (node (node (lf 118757323341960) (lf 1080949679992897564) (lf 8781541996272953114686) (lf 118757323341960)) (node (lf 171531867422760) (lf 15435874404) (lf 171531867422760) (lf 171531867422760)) (node (lf 13134604253569890156580) (lf 1130525562327777302) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375445) (lf 7231790286609372577804) (lf 3375445) (lf 3375445))) (node (node (lf 15101075601) (lf 1080956277062549544) (lf 15101075601) (lf 15101075601)) (node (lf 116561924366530) (lf 1008911876358930496) (lf 116561924366530) (lf 116561924366530)) (node (lf 202317723713584) (lf 1103492970789290026) (lf 202317723713584) (lf 202317723713584)) (node (lf 3416479) (lf 6494019607249497178132) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2751602697) (lf 102263641899066) (lf 7969741127546529169444) (lf 2751602697)) (node (lf 90068884478223274941366282) (lf 12080300084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 136347495776346) (lf 6375989319) (lf 6375989319)) (node (lf 210014640521278) (lf 1103512764549021776) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1204243) (lf 756690505345335324) (lf 7231979454286396899370) (lf 1204243)) (node (lf 97318524526761) (lf 12483117114) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232909840411) (lf 1103472078054785036) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 7969759126551875895304) (lf 3457325) (lf 3457325))) (node (node (lf 837755303000948874) (lf 98967321215016) (lf 7969930296323065118788) (lf 837755303000948874)) (node (lf 1126004372998013082) (lf 9150503897146556252218) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 128108608413863) (lf 1130525562596212762) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539291) (lf 7453223273088327909388) (lf 3539291) (lf 3539291))) (node (node (lf 15235113123) (lf 1035920280386322472) (lf 15235113123) (lf 15235113123)) (node (lf 15436669062) (lf 1117004865827717196) (lf 15436669062) (lf 15436669062)) (node (lf 1085498367650955440) (lf 1103492971191943216) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 774711497837576203) (lf 8191327227616722354196) (lf 774711497837576203) (lf 774711497837576203))))) (node (node (node (node (lf 1138821) (lf 1035922479140667403) (lf 7453367393773962166294) (lf 1138821)) (node (lf 810742502000967812) (lf 131952938975276) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99739700883462732043010058) (lf 1008922871877861460) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 972881980969123902) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 1117009265149542484) (lf 8191246171619522560036) (lf 112711552868493)) (node (lf 97318390292645) (lf 8855355988668131672116) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 137999045009434) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 7674476113383164837896) (lf 3195149) (lf 3195149))) (node (node (lf 117110136283283) (lf 10469802012) (lf 7305793455477668479024) (lf 117110136283283)) (node (lf 8855301943827497287824) (lf 131955086458956) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 52232909938767) (lf 1130488178797658132) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473723) (lf 8191237149027105013768) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 837761895707918376) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1116994970223149114) (lf 1597507) (lf 1597507)) (node (lf 58830516477995) (lf 1130534359360454692) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506539) (lf 7969849200743446724620) (lf 3506539) (lf 3506539)))) (node (node (node (lf 872488965) (lf 12886040640) (lf 8191102050933888303130) (lf 872488965)) (node (lf 22542605918217) (lf 954857685714108460) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495237412451287052) (lf 7114276950) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147479) (lf 138004280148036) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723245044590002182) (lf 7114276871) (lf 7969786164642314584102) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1116991671688151092) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 1103475376321282056) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227927) (lf 7453178234893030866952) (lf 3227927) (lf 3227927))) (node (node (lf 10256777031044682629126) (lf 1080949679992782876) (lf 8781650074967428808752) (lf 10256777031044682629126)) (node (lf 11363716796102272647188) (lf 16643981398) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709890961617) (lf 1130496975025029142) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408201) (lf 8781587002582412951560) (lf 3408201) (lf 3408201))) (node (node (lf 15100797085) (lf 954855485751328808) (lf 15100797085) (lf 15100797085)) (node (lf 15235375299) (lf 9150539929242110165056) (lf 15235375299) (lf 15235375299)) (node (lf 7449960527) (lf 134705745018918) (lf 7449960527) (lf 7449960527)) (node (lf 3506547) (lf 1044953870201716748) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074183301) (lf 15436177510) (lf 7674755346455666966554) (lf 11074183301)) (node (lf 128104447385737) (lf 9150593961442522431532) (lf 128104447385737) (lf 128104447385737)) (node (lf 8117504253868195217548) (lf 123152013983834) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056429) (lf 999910175803162698) (lf 2056429) (lf 2056429))) (node (node (lf 5435957257) (lf 136348502524004) (lf 7969903258232626429990) (lf 5435957257)) (node (lf 16040583343) (lf 8855473082258443518004) (lf 16040583343) (lf 16040583343)) (node (lf 6510288983) (lf 1130522262853320712) (lf 6510288983) (lf 6510288983)) (node (lf 3162407) (lf 7305658325498614562824) (lf 3162407) (lf 3162407))) (node (node (lf 50031738724379) (lf 1080949679992946716) (lf 8781560010671462629438) (lf 50031738724379)) (node (lf 34638576115739) (lf 15435907174) (lf 34638576115739) (lf 34638576115739)) (node (lf 56631493189671) (lf 1130494776270176282) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490133) (lf 7969660049559096819724) (lf 3490133) (lf 3490133))) (node (node (lf 2885984291) (lf 92366091010088) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 105560230625344) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192107241) (lf 1103500667370799146) (lf 132507192107241) (lf 132507192107241)) (node (lf 3539325) (lf 7453340371076686266388) (lf 3539325) (lf 3539325)))) (node (node (node (lf 756683911430455428) (lf 112159514902604) (lf 8191120070829955956772) (lf 756683911430455428)) (node (lf 102816082665643) (lf 126455917625396) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465229) (lf 1080987063388242016) (lf 5436465229) (lf 5436465229)) (node (lf 3195139) (lf 134705745428568) (lf 3195139) (lf 3195139))) (node (node (lf 3422773267) (lf 6641602571436743295004) (lf 1044939578563608618) (lf 3422773267)) (node (lf 132503030849705) (lf 116561118134336) (lf 132503030849705) (lf 132503030849705)) (node (lf 1558297154224209946) (lf 1130496974353940492) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211569) (lf 7453277314084833198088) (lf 3211569) (lf 3211569))) (node (node (lf 156132597514260) (lf 8264952085320225423400) (lf 1044953873959813188) (lf 156132597514260)) (node (lf 4362592287) (lf 8855392020763685584954) (lf 4362592287) (lf 4362592287)) (node (lf 8781695141208057757862) (lf 1130494776941264932) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440993) (lf 7969741114352389636108) (lf 3440993) (lf 3440993))) (node (node (lf 29140078370853) (lf 1116985074618548264) (lf 29140078370853) (lf 29140078370853)) (node (lf 4765294601) (lf 1035940071595622476) (lf 4765294601) (lf 4765294601)) (node (lf 974947) (lf 1130517867491098672) (lf 974947) (lf 974947)) (node (lf 954855489039663144) (lf 7453178242589612261398) (lf 954855489039663144) (lf 954855489039663144))))) (node (node (node (node (lf 1138823) (lf 12080021515) (lf 7969903249436533407766) (lf 1138823)) (node (lf 10847144904496058220550) (lf 837764095402262572) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112163810721930) (lf 116555346903124) (lf 112163810721930) (lf 112163810721930)) (node (lf 9224480056518695862450) (lf 138004280098878) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7526974222789667537028) (lf 126450683002891) (lf 7969930278730879074340) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 8265096207105371308084) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 138004682154094) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 7674512142180183867400) (lf 3162383) (lf 3162383))) (node (node (lf 12147925125) (lf 136349911810076) (lf 7453376415266868084784) (lf 12147925125)) (node (lf 3557187603) (lf 123159530176596) (lf 3557187603) (lf 3557187603)) (node (lf 1835231) (lf 1130507970007253012) (lf 1835231) (lf 1835231)) (node (lf 3211583) (lf 7674737322161552801800) (lf 3211583) (lf 3211583))) (node (node (lf 1302683) (lf 9150422822457658785832) (lf 1302683) (lf 1302683)) (node (lf 5570617411) (lf 1080966172667363386) (lf 5570617411) (lf 5570617411)) (node (lf 1630361895557480490) (lf 1130507971215212582) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3342703) (lf 7969876222341210996748) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1409392645) (lf 14227767307) (lf 7305703371390492999706) (lf 1409392645)) (node (lf 3288670245) (lf 1008900880974135340) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 1035951066443415638) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 1103496271203270726) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 136347495645195) (lf 7305766428382346068006) (lf 1433745)) (node (lf 4228243495) (lf 98963160776756) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 1103486371437723656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195163) (lf 6125057697579801018376) (lf 3195163) (lf 3195163))) (node (node (lf 14563860629) (lf 85769021243420) (lf 7969876249829001691198) (lf 14563860629)) (node (lf 1098977826827436180) (lf 868442) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1859683) (lf 1103490770423824406) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 1044957168468213768) (lf 3195211) (lf 3195211))) (node (node (lf 1286289) (lf 954855487093506088) (lf 1286289) (lf 1286289)) (node (lf 46734412128323) (lf 105560230510656) (lf 46734412128323) (lf 46734412128323)) (node (lf 16108085478) (lf 1130500274902138922) (lf 16108085478) (lf 16108085478)) (node (lf 3424633) (lf 7231862348601457147924) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 16107233392) (lf 8781559990880253329434) (lf 188423)) (node (lf 8560081976655523119240) (lf 8855473077860397006892) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854109071898083468) (lf 1117015860944044122) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941725) (lf 972891876573773904) (lf 1941725) (lf 1941725))) (node (node (lf 11879456909) (lf 1080990361923141643) (lf 7969930279830390702118) (lf 11879456909)) (node (lf 62126769446957) (lf 105565599039546) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769429) (lf 138004279656456) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309863) (lf 8191102041038283653128) (lf 3309863) (lf 3309863))) (node (node (lf 85232590831888008332066826) (lf 7527046293573482151976) (lf 8191327250706466537534) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 16643981418) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13208400242012121219110) (lf 1130511268944838682) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424599) (lf 6272568601973985820684) (lf 3424599) (lf 3424599))) (node (node (lf 11208532131) (lf 8486511172588747358248) (lf 11208532131) (lf 11208532131)) (node (lf 6912925767) (lf 1080969471202246720) (lf 6912925767) (lf 6912925767)) (node (lf 132507191877809) (lf 138004279935018) (lf 132507191877809) (lf 132507191877809)) (node (lf 3441023) (lf 8191237155624174780436) (lf 3441023) (lf 3441023)))) (node (node (node (lf 352267) (lf 112157300195339) (lf 1044931881579446308) (lf 352267)) (node (lf 783720904639398026) (lf 837768493448773684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192781) (lf 1117015860944126048) (lf 62128917192781) (lf 62128917192781)) (node (lf 3285391) (lf 1071978764957499486) (lf 3285391) (lf 3285391))) (node (node (lf 10403111059) (lf 9150359765465805717532) (lf 7453376411968333201450) (lf 10403111059)) (node (lf 132503030833321) (lf 12885721152) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101305037) (lf 1103490769752735756) (lf 15101305037) (lf 15101305037)) (node (lf 3375413) (lf 1044931879700398088) (lf 3375413) (lf 3375413))) (node (node (lf 10537361557) (lf 102265856147496) (lf 8191291226307494019142) (lf 10537361557)) (node (lf 106115691405471) (lf 1116994970223034426) (lf 106115691405471) (lf 106115691405471)) (node (lf 136905372803303) (lf 1130507971080994852) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391845) (lf 7305676342096147333132) (lf 3391845) (lf 3391845))) (node (node (lf 55528894275589) (lf 810742497637990444) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973352517) (lf 1008922871206690900) (lf 5973352517) (lf 5973352517)) (node (lf 811059) (lf 1130525564072607792) (lf 811059) (lf 811059)) (node (lf 92365687947275) (lf 6494019608349008805910) (lf 92365687947275) (lf 92365687947275)))))))
set_option maxRecDepth 524288 in
private def p39210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9149658ce2a5a7064c09752d183024afa966d2c3000e0a7470392cd19c6035402e829b1bc20ac4143865303d60e2c1c682d31b7a09140ec82e50dea19d436b821aa59f00e403852cd8ca607ac0a081c1029a07346a98e7b0a463a042638910a5974b0c02980650e824b261248076a58f1f1c36b52c3800e4ab69629278a5471f2435f52798cae194c15482ad010e0b3c0544741800e195c32980b9017a02fc1c3830101ba0aa410cc2ad015307841424007a526378410c92c51c0e0a2c68980dd252637849628e0704320a2c68980830512365c029809d030235cc0b98219252637849628e070516344c04182891b2e014c04e81891a5e0284158807f01e602a40038d5300be064c09786b70cfa1a8c05b874124da3974903ce8108c24a8a003c0a904324a4c6f092c51c0e0a2c68980830512365c029809d0142068c00387411cba13bc74081a30a4d1d069088441087e394471d83f31ce1001e703828b1a26062469780f3056201fc0038e5d242210fc7288e7100c6118c9428e81032e057c05b86bf0cff1f2435040079c0e0a2c68981891a5e03cc21382b1010601fc9568e7108c2001c93c8e810386481a003c15f0d7e1b0c33c867f0d421d0405b8007082d4ab621391d508963a0471d926d032e4b0a054d2c51c0e036473891d51d0202a49568d52a58b068c94552ada55a381a054c0ab0152068c10c92931bc201fc92c812f0d6a19e435f815d02be09ac2778e5d2422394426589350386143c62052c38736057c20b86c30f3a1d02960c04900ed4afe32992bd810a05b295dc1a907094ae6097821b256f1ae43ce86dca56b04bc03892b38d664ac63e3868aa55f1f2435642198346194c1c5821905a60b246de82391c0d4aa621384168433283494982191bc14a963ed87aea527194c943c087250d086694c838d0346086403f92931d024a8415782d3059236f4703806125494a4e03f9299071a4a4c0d182190ca64aa41c552ad81aa050467152a9a4da030c15782d3059203fc6de8e071ae6018493b84ef24e203449548e5ca55710fc21052a9884239c421f8d12a54f18e4910529383464a4c93d525981de03d492c52a5a4e24a8e8ea8e70a543194c1c5529f8112109294dc05f025d4a4e6a9805f0346194c9369293010213bc6b99299071a4a6c1c5529d866a0114100529b810a194c0b68219055e0b24703927701a2060468952998ca607aa94bc6bb03b2086c94ac6830dbd4a4e28c8a11193e2914948c5430b324a3e344878ea51b1f743c8c7cf0f214a2e32982c907154a2636f80b70d061a9a07fc65301fd4a1e1678280a50b070c291527da3aa3a0210cc653032249f41c542118422006c10c5283810a03fa940c1d9043549fe93c85231d0149f60c880c324f249ee2938e80a4f3194c0cd81971aa635cc07fc0ff02e149de1729275816e1bd4939c7c70d3d49c606c82e50dea19d434f80b708c2118c935526f80a20272936c46f08d649ae72892111cb949a632980c5018e0e2a4b2c9650a32258a933c65324cb02f405f838aa4c701a4930c2d324bf077c11347a78b9e1a1e34387a6a36346c4322525d803a00c4107525b809e475a92ccd73070b194c1c1c08502e107ae1c280c9070507a60f481eb0c3d495e2749234a39b18b433046358c6a19123e6c6330cdd1a1634287cd23994956322862324a749143de47018f9e1c02344c68924a31f2c32a524fa48e14aa926c63d07be1332925c1b10a49492629692478eea491634287cd0ca948ee91d852c8c9318ac32452438c6619120f2c1e50065490608d923f8c560c9419e523d8a5648ee3a887cf0ee948e6316832502460cf291bc499095948d6315864c8f671ecc30147538f821d4a3b2c7650fb61b1a919c62b0afe18fc32552318eda1dec38c522f8e9e48b63ed8764a4571d943ed87ba8c9315fc3245229899a489e3a7875b8fb61d6a381c7c10e050c3618682f901954896167827ca4470b3413f52218cd617343ec87db0f41487e322852b243b1efc3e08776a437189c2698497095548667cf828f2239078e0f181e106e1485e1b68371242b021c0f082cf04fd484e1d7841ea42302241d78424a41f18bc19d520d85d2482e36b92098f8e1bd21b8c65306e1481e0d785208e3b1f1c38e520587f23c92399c73324071e7435c520187d615942b6861ea3ff0c9419d51fd8c4a15448fdc6550f021f043e841e583c6079430f51f980d60fa28fbc2cb019547d627f845aa3e7069429051f18c7e193a8f7d1d523b547b627f845ea3d7169433046518c5619428f4c5350925479e18b91e5819207428f1c06501ca094c03b51e180ca095c03b51df8596171220fc089083d477629c8660a3b733342778cdaa39f02241d491cea3b301ac1d383eaa3af01940738076a3ab06948e9c5350a45474603283eaa39f10ec20f51cd8c4619528e5c5070cc1472620891c789e6471632a876523871f6c3e551c185a20a028dfc1e704f946f63de877f8f9e1dfa8ddc2912373195437787a90fa546de2d291b589fe19828d9c41109f146c63dd91af8fb61f628d6c4a1094600ca8d5c2df0ba946a60f382cd045d469e286849f09e5469626b847b232d468e26d84e3165946868ce8349233f262c26c8986a33b2be426c8afc97872f0c26b8bd2a3370b7c14846458c4619128ccc47d09022fc28cbc3df080d) (ReplayFast.packedGroup 6 0x4bb423893430db528863299329191d25565218dd900fe4b0c99a860d0c2a15f40d680ff000e284c15b82310cae25546ab81d925da1b5c36c86750cf21bd4372826f0b2a359c95585ed1ad203642e5933692ab195c6ec826714420a9c0f98a4300fe4b0c99a860d0c2a15f40038a13056e08c49a785ed17ee4d444aa85cb1b62076497686d90cf21b942d6826e92ab020c4aa809b08414d4603f86531caa4d146d680d90b964b54635815b17354d3e32b8dd904ce288415381f3148601fc96193350c1a18542be800714260adc11892ab17ee36b40ec92ed0db219e4372826f0b5a05045304bf78ca616545cc8c691906055c8fe8953078a026c5fb520d8f9a298e34487d894c336b466692ed01aa4832510ca431bb201fc961860d0c2a15f40d680ff142608c400386570ca6292c5108a5d14c216542db85ed255636b46b3815b25aa03540a091ee9487284c0038a631486119c23984711c8247547244a6381aa03445314a43a4f23764961860d0c2a15f45098231000e195c52185ed14c20a2c6808d0707f6298e0a08ca294c329742d68a6294874cd40d680ff056e183430391d526820a2c52581430c9a2984521851909b639d29a0c07f19ea33b4686934125d9376696181412676372c65c83fd028637629a6c69f0f8e1a5299dc653010e0b3c140933b24f14d2e068828f05d14d26041804901394d1e32985ad173125563298c6b1736055c4aa534588da11c471e53438cfa056c99e53418db6065c99fc67d267b1a8c05b533b8106194c16782810536096a99cc7b90e614cde3298c8f173609ac174533580c2018c6d3532f83a60a12976c1d90439284e961800714264bb499781411b3a06b49988dbf03b203fc6ad8067019a029c1608061046232f406b8df723aa096c6ff8053266a19e436c821d0aa6156c1f78deaa66b020c98f86e50e7e4aac6f8859509de09bc20d82872667109c05052ab81064aaa995d32b04354be697c86dca65f4b0c6ce80071426068c9988dbf03b234e497680ab0582018411892d10436356c995c6dd01ea4be2994c26b17354c961ce84cb07cd4bb65098083000e4c7c9618d9d0582018411892ed032206a46ad807d26514bb6509808325863674003932f266236fc95080c7264a4bb4995532583b24c7c1608061046203fc6ad9333043a154c2ad8deb24224c946f880b70b2a1a8433c873f0a4e37fc277841d072e0faa999c0ff1ab64c7c16080610db619f43519323a64602da998c65325b54cbe329807d00fe356c6df8385059e4cb60168284a6574c7c160806104624ca605b86a30cfa1b6c030865304364a040e98dbf26430b3c14252eda5a24bb2509c007263e4b0c6ce82c100c2194c93c8cf9252601ec6df81eb14264c840d180b7264a34e4976819b257e37fc993c1c70a454c9607f8d5b2647065c2938dfea643076403d82c100c208c434f86a10d4619d433c867d0d161b9436d821d0ab6380c6f592111be21654137828d1afa095c65e803700e1284e933865303d649e49498dbf19f24b0c6ce800701a6033c6fb8cbd2642284c12b8e02942733e46be828d264637ac2ad8a12a64733e432c8657242247646f88de708ba16542168a2ea643185430685750b020734249531f88da11c498ecdf1242237aa98dc595073a13bc20e40ff810a03fa531ca5f0b6a298a939c05f006e033c939400580fe0a2c0688004a633484472452fb80be4bea98bc0ef01ea4aec6ac53159ac648446b3531380be035412280b70d3e1a8c33a867d0d161adc988c071000204ba987c04d23c14bde06c846725ed4bd697a80b6a61b013403b530b8d2e4c263e486f6a60f070495f53058112032a981d2ff016d4bee97d80b6a6031ee435b52ff8d6e4bf63dc86a2a5f71a9497cd203025d4bde05b85cb25eb1a9c17586838d061bf2979d2f31ade066c69852f38326065c6a74005856e0b9493b86f5000a017c03186751a6e3504371921104de16546a252f180fa01fc6ac52ef81b2035466952ed9ab6064c69c52eb9ab2064c69b526f8106062493752e980be0cd41a5812f25ca1c22973c73f08314b963e386b2a4e701c405b92730d154b8e06e92e18382027296fc1c1070d360e6c18cb107ee361a4ccc65304d616d44cc52c385a649fe329874183460e2a003c6570ca6001c961808324fe49641698741054e079c1424741a4b20b4c03492c30106001c329874103d60e2c17d81b10352089c7408d730062109472e84ef13114b762a983e68e8349fc92c80691b2e4b0c3a0823104864b046715259a4fe365c6de823524fe001c32b865324b2064496282a725b70b3c1c552d9816e1a8c96bc67d0db64a0292cd259258a381a92cd27f1b2e36f40ea92c30106001c14386570ca60b6415982a7059e0a1401692bb1ae601f496b92d501aa338c0d19258a5af194c16792c301060a14011874124da032c0d88e80a5ab0acc0308653259949fe0d1927ea59b49dc965c38d03d54ae61188226a4ff194c93f92b185a60e2a93fd2c3000e0a7470392b919c6035414d8de11b7a018496582b100fe020c143865303d60e340e6927f24e149f695886d6a4e349c493b8e7124da49f295cd2c3000e0a6c6f08dbd03b24b2c9668173257e35cc14e8e070562496603081411aa649640c992b8a5974b0c003829d1c0e4b2c11c8dbca5974b0c003829d1c0e)) (q (ReplayFast.packedGroup 6 0x2fdc65a52f38c1a1854908857d04ce08c432b93270bda11d48ea92f326124bbc724847300094c262ad8b56a5fb195c2f59326a5df022490884211a0210fc72052cb8dca4c241745273a4e6001c23682e1142608c432981eb24ce49fc1c680c3059e4bbc69b92cb000a33ac97e8287051234cc970c05325c14bf62ca8081056e08c497e8a20a597001c170927f059e4bbc69b85950346194c0f58a1325964afc96881c724f233ac291828b1a9e147452652cb8156001c170927f059e4bbc69b859524e611b40408a13056e08c432b8d3125e647542f692cb1a914bbe170927f059e068c32981eb1426001c32b92ef03264c1c97592f30b2a47542f68d690b962d7298bc4c7186d4b2e2e592caa5df4b0c170927f059e194c0f5838d034649cc030800708da10340408a13056e08c49899343262e32e42ca800525022cfc65186db25a219f465686a323de4bbc05b5317a4fe0b3c32981eb071a499c23682310cae095c153934f028e4c5c2ca8005142a33c61448cf0a62f4c5c6bc92e91a354d3e0e09348a687195c30a860d0bd615d499385951bbd4c9e5ae85af16ad49ce003846d01020b8450982b704624b0c3298d350aaa36642ca81eb24ce068c1c685590f362fdc65a82571b712fde02f80d5016e49dc939869f050e33d433a926f0d164b3c68c479b8326066c6ab8db5264e4afa2accd990cae186430382a71aee096c19d828914020cd40a38d188aab0b3c93f42e1a5861e6c17045159b5a156c71e42e185c206b407f800725864bc45fb8555116e14546d685b50ab14d063e48696a4eb49d41744559a586284c99b80071b7216bc2ac533781b203446d892ab19e9156600392c32422369c238933514260adc1188657266e0ba437a86750ab229346369279255617b299bd2111b4e0a241458d7719ea095c9558cb507f636c228ac007258606b407f82e10aaa22dc5fb92f1142608c4329933724221454143828905163624681808300a607ac93392e0a66f001c2ad81d914260adc11886531c7a4cdc9a0826f0dc619d437a81eb071a0b9c17285cb01a239049558d00a68316d40035337800e156c7268a13056e08c432b82890516361c6808257255617b472092ef08ce172c2da92cb83b201843298c6d266e19d437a92cb05d922de6ab8d670ab648446b14555835a03fc17085532586001c2aa8d570ab6358c03383ee8aab001c5fb81ad05c2284c961855501fe4bc42ca88b72677149c6da48b788da154c03382b7032e13bc45b83ef1b4d22de45b839d083a1cfc33c86a1016e03540a08cb48ab31a7c371826f04e2075c0ad8d77016e095c06a8cb48aab001c0d682e106e615642aa93330a4e32728e1c6030caa470c3d753378d3e1b8c05b815b04e54cce531866ea41b188c9065329a35e1df297ec1d90b2a0adc118865304de1b8c33a86f503d60e342d782e6a54b180c952877c8aab0b84003855517ee07640308595035a03fc9788a13056e08c432b84ef0b5e31b42f5858518de318c31192fd04de1b9433c86d904354bf614492e7a3f6152a3e8c7d10ca92fde0d680ff25e20b840038a13056e08c496186531b323564030855b1b9648442938bf71ba2376c2368197016e1a7c33a86f5259b07ac1c685af05d938a6070879980a60272170c1ad01fe001c50982b704624b0c3cc92110a4e0b843cd8d991bb635646e884731bb302045fb8061035a149c6ed8653032e4b340d685271bb613bc0cb808100c2290c05b8bf781aa050465c4a43850e020403086530d421a8c33c867d0d7e1cfc36d821d001a0044933838b02be105c0618173084e02340518cf68f37050499d42e1835a1e6429380ff000e284c15b823125860b8428a85951442355c3cd8db4944301fc03081d925da09bc36c89558f921b923cdc007258608c45098799035a0b8428a859509de2cfa28ac07f035a149c90880ff1ace36b472c819708e64b5406a814119990b8603f8527242203fc15b8231050e0a24145879b0b92172c16f82e10a2a359c6d68e59032e018497684732511236e97e86da8a2b08c4236859511b614540308a21116d1456118846d0b2a236c03f93410106145433e86db25da36c46ab8d7701c213bc029849312aa2f2228ac0830d4602dc0cb85150a3a35546b48c5b1792014c0708955838e027246dc07f1a1a36446da8e670106014c03080e101424bb4213844b0db238cc33c839b25cd1e6e29380ff056e08c44aa846d0b2a16ec3cd867d0db6236c6da88e380c24bb246dc2310cae238c2f5858111b6290c63448e391c631b4521d2ed144313bc6ab495585160a24143807f0a4e484407f82b71a06359c6d68d891cb20184976805308e6065c36c86db0cf219f435f86a30f3602dc2dd80d904d63954041921101fe359c070809d0a4e05cc72c819702ba03cc9378d268f3306b407f800714260adc11892c30cae1854306857d1bb2290c0418955050e0a245fb8a210bd617b407092ab0f32165471e8d8900a6095c0508ccd08960fdc7144799a68a01fc99a85bb19061e643cd86790cfa1cfc36d92ed1b4e36b41ce8419191f0f148fe4bf785120a1c03f9335056e08c42e5934705c209ac6348bf70b6603849558c8f016e056c28e91d51add323e041807f266a1a8435186790cfa1cfc36d92ed1b4e36b46bb839d0832014c9994bf780fe4cd46d88e411ad2) (q (ReplayFast.packedGroup 6 0x181c30c86530fca29e419d833d257649849af8d571ab608f41648cad0716052c09e81b11ad634c46b784c716651f96134831d06be1c6c39687e5068e2d7c303860d0c9a13ac5998c9716914b7e42e93731606194c96f8d5ca70f13d49c2c7dd0ecf1f3c3b35373a6e609a29c1d3010dcd4dce329838d03d6181c306834916be2cfc32684eb1666147c28c8e1c8f7f1f043df426984d2264296bc6a7016d29166ae80ff1a751d463e7875084d309a43898a4525ae4dca9c0c4251c254dbe32b80cb0b86171c07085810be14b5e96b936f01fe34ec02f8de30ca6067c0b8816d25a200b401780fd02e633ec68f807b01a200fc04786970f921a8437b9381050a0abc168842505d2388c70985cb08da385405b91d5033638729c0c657055228529bfc2851b854dbe9b7874f871a194c3a75373948a194c6ae9373071a1d3e3a78aeea6e729146ae871326df0e5499752098dc64824172532f8ca64cba9a9c5cb173d4cbe3a78b68a5af195c04380830552206a91bc0610ca64a0410d932f1ab12916389937326a6356a389c2690e264dcc134871326de194c0f5838b05f606c45268d6f0a322912389d2d70e26357450a82fb0e9f0dd45814713810a194c96f8b0325ae0dd496b871304aa387a389cb3f1936181c30c860d067635fc53c833506620d141af8b5f0e26193427487db099e2c943a7923684d309a496bc65315dd1f2e24285ec864309cc96b86e684d309a49b983208e8716bc644432186421c4c3ed87cb0e85325e31d85110cdd1d0e64b865484d31d0c6ae80ff1a76017c1438d171b8609a49bf8d9f25021b7c3b886bb167e4e041c281910356387428c8134a7031d0c6ae80ff1a76017c1438d171b8609a49bf8d9f25021b7c3b886bb06421c6c39687e501de04bc099819b0c7619ba9bfc2871a2e370c9bf8de305161ab467d537f8c0e18641238d7f067629e40fe8b509aab384c2368e229a2f02143298283050200b406483848e87345c32983750e8602149bf4743850e194c6ac8743010e0c8e0e9828286430c8c68b836306420c743a180850c0e18643298a79067a067c07e81708e870a1c3298d59010e0a0c140801b006207840f380bf055e0b1416884251aaa355c6ad8d731ace0a3c030821b010211b467686df01421dc421386a70e8610641cd8d5f089635a406c8379016d345e1b9938106ea345c9c1839516054e0e12a8d709a2f0a1c30386191aaa0a34676833b14f20cd49b58d16a7030dd4042865326ff2c0c96fc19f038205b2356c19f25a10c8e1af836106460c7413486ad26fe4dcc65680e326de0a1c9628d5b051633b49a4865303464b7a9bfc2871aba33049bb8cfb01b606049a45377851a0a2c6bf82531bc51ab69bb8d5d033e4b4467d80cf0d5903fe0d380fe8d5b4df402e828700e21a2c34687c70f921b5c35692811b3e4dfc67d828d051635fc1238de2a6ff0214329937b1a3e042c0b9816d02de02f400c809ca6f70214329937aa6fb02143298037007233ec68f937b81fa06140b753778ca64dbc9b9937726f3068c1c3537787260a1c6ad828b051233b46aa937580a64b8e04192e2a6e74dbc3299371810a06a496f816ca6df0b5c1648004a6db0b5c1c5536b81ba49ba344c6890e254da616b85db0b851f663ed87d90f994d9e35687c90d194d8e9a9936312b94d966ac85951acd4d8e961935324d208e411f82451aee32d402680e300ed4d8611c8daca6bf08e46ab535da3b632b228ec15b0a3a35ba9adc65723aa17c42e153598c2a18342e385c30b0215e29abc33504014d561fd8dd4a6a70b6400282d724fd4d46237846b0f354d3e1208d76a59b036c9a452bb81fa4aea33fc0b70cfe1b926bcc7c70dc533c66bc8cf119ed19f66e892111b9519d603082b7016e1a8c33e86db0d3e19d437a8653259a4bb296ac087059e194c140828725a94d0e03092810442156c6e5533b8f721b6a99bc0d501a2328a984c233047632c26bcc28f051635e297fc7b90d1d4b3e6669211199149ce030823b259d499e2ca8dac942711b4238879b9b5a48446d3455580be0b8605b92ff026d001696180070462284c17092730aaa00146d6467989964cea002d2111b4e11c469a805f266e0adc32981eb034649fc1c682cf0f363664002807f19ea02dc955869f1b6219d42e586f505d915562aa800714264b0c32986150c1a07ac93f80c3059e19e490884250afa00bc95d9266a5fb036405b5267a4220e34118865324ce372c6ac855b167a2bb40ab92f383822462933c061056e194c94086d70cea1bd497980d901a24bbc2ad8aed0b5a09ac1734679a4fe0b3c32981eb071a499c030855524e6001c50982b70462195c33c81d904361b5c33a86f51cb64bcc06a80d1199a340c12b82a7269d4bce15b92e18b5a0bb25fbc7db0e2515662ad8e4c8aab194c0f582e10ab22fdc2aa8d3697ef156493992c3000e18543068679242215f45fb85551b312fde9088bf7059e4c246e54bf7a4220224329838b0362109401882851b96376c2ad84cb189d19e62aa8dd08ab349cc170800714260adc11892c300fe499c93f80c30ab235146d6805f03b24a0436c86790dca09bc1438289051636249708d028ab34b0c170927f0186068c306926704ce01fc1c6800714260adc1188615242210942be802f25764bf49798d350ab2369c3cd825708e2) (ReplayFast.packedGroup 6 0x4efc0d28e8124da02dc352879d0e460dea1d2c05d033e2d8c96193ad282e0e3c1d253e981824fa2a10c47308e2069498c52dda42239621d2d3ad25e206441d1c1a51aba326c7118dc31c3a0684a078d3b016e03d435087c90d7e1cfc96e859509de10741d18165074a198c1ad91c2a5bb0644a0780b70d461ee439892dca83f16549c05345a68a39442348e5ca83b38740d78d3aa8371a7c05b5419a556384aa0bd3eb056a370a5b1c1a116c5505694c8e7ca62b11ac2379314a827380c2b48deaa8234a646b8540f88d611bc709940da4223832a03d2991c3d500ea0182c10586367aa01cdbd057e388a9eac3f71c754c6698c8e58a79f13bc6f853cd87520fdc6af53518cd2370a995c595170e107497ac35b252f198c97a527f8b2a2e1a5b1c1a516c6067c0c880c9018201743298d311a6a353c03e9297279a4cac69b828500620784699823724fe354c16093512512035406793cf1a714d4606285530ab60fac6a0527f96c6067c69881a51a9e030432980c9265634dc1428d3503c234cc11b93cd252e01f40c8805d0b8e170c2a993b725120afc93f5289a5120872995cb63034a353c9e68d35252e067c698807d0322032402e82b92656354c2e385c30aa64d4410e86df0ee21a9c05b93b781aa035c69c85df1a914d4611d8d3925323542995cb63034a353c064866924ff49fc69d52f587460e948e1529981924eda94bc0c90182194c0e981d9050a34da5b1cb6325324cac11e93512806501c06781a5057e0644064805d25ea37fc68693b9274e4a5c6ed52f581ea0afc06480c100ba194c97a83592816088410d855303a6171c14293d4a817064436f87710d7604dc288851915f606f459c5407847a0afc0c892b4a8072d8c94c932b047a4d4415f805d01aa501ca0581a51d0201f415f8653281a376c1ac8ae715de500c4bf540d832203240608653050a0a040188287084a49dc2368e58a817017415f823d01aa501c9a8807d033e064406480c125ea19a43299271277e0a1c14054078192171c2e185530b92501c1105351857e067c06480c127f648dc36b87c70dea19a46b985c30b924d446ad80d505d94d4606485c3033e17746b852f58ca64bd4573532b96c608f40cf93511aba4cac5b154098b2a370aa03d20b05d94d46064927ea533067c0649351253249fc6ae529996c608f49a8838d16c64a6499553ff8f9e1ec63d88602a6574dfc0c8805d2656032406086590cae194c15982b90582378c6e18e23050a0a049dc85c3006233ec2ef82ff084a385422d8e130856260a9a8c38d16c6067c3a7935127f606949ff540581aa4ad2a01c1910192500c11086df0ee21a9c05b84130b6e3964740921126b1500e0649404a7ff4ffc15f819101920174a0187710dbe0884a02c5530b6a171c740540380ba1aec9d35391811e4e4436f540186ea25fa9ffc07d057e064405e80c900ba08c411d82371bfe364473e830f062e4eac9c785dd050e179c6ed8d0d1d02399c0ec8359019e119c33f826ca7fb179c18b53fb834a35ba9a8d3d706ea4bd6329850f03762ba25b1c19f019203043298d5724fe06946cf8db516c64f5c2778dad242210946d3803109960a146cc835915c92d8e0d28db526a2032493f8d9f033e355c03e81910182017432993fb1b7a170c2e48b631b320a141408031050e10946d684ef15f60c0c6ce80d5056a4bd25b1c1a51b6a032493f8d9f033e355c329835903722d9428c8b62a7f706946da80c924fe19a46cf53f9847a4ad29fbc05d046e4fd601d8070a7e70d641bd53f1a5fe1be29bfc0c90182194c0e981d926fd4fbe1d383e8a7db37849d58d96a7d70aec1588de2a7d33964719d211084a39241d483f71c654f9e064846908da392474093e58ae2171a9f1c5951cb14dee2b48db89a3300dc01c8cf526f634629f0c3f71b454f7e1618de09b0703040368d89242210941d48d82a5bb032406280c11c2648442128e0d00620e5c26592dd045d4f76064856b0b8d4f6e15f92b580ba4c443b886df0436003400192b4a623017434986bb26214be697c9280a7b311cc93648db91b608829ebc65306ea2b9a9eac6691bc14f4e3ce8722a7a3179c18953cfa77233aa9e6c46b08de35149088d40a797194c1649370a79303d49e3c19300fe0d640ae93a726021b029e2c74f16d14f0e353826d1afb1dc437545c18bba1702054c6531afa36fc04380a8a7830b2c2e153bfa77e35ca9d5c1e127554efe1ac8de0a76b065403e93b4a77b08549ddc1e105511cd63938734a773020c329829905014ede2ee85c2a76b0dec0ae87250ee21b129a6d34d016d4ece35080b6a7630b2c2f45367a6ce042a9d7cdbf06b2378a9d6c08725bd4eae3298087052e0a0a9d4d2ff0d314e9e07a812ea74b127c28684f4a74701a413453a180fe09b29cfc6570ca60ab4155939d858a0a1296fc65325bd1c563ee87cf0e294e6e3ce86e8a7330194025939781ca01da9cac5310e9b0fec6b4469d8e9a1c9c34e53938dd64e463b8869aa71f037c14e830ea71b15bc1f7538b8106037c14e8798a7134b146ad53738a322aca96fc1e7059a0a12930c6eb00261dc4340525f9a9e19a46a9416d858e089a09ec13d0e9e4cbc3298b3f10ba07040dc81cd02da2d2428785231add21662ef85c28fcb16a42be4269858e497a09ec65315de4b7c42c82690462)))) (q (q (ReplayFast.packedGroup 6 0x7746ad8ced1ad24aac42c942e83bb04b406b80cf01aa2d8c06486530346069439892ef19d6497c9db81dd1c3a3964740835924fd07769db8ceb025a033c06b873125de068c3298e19170e2dec33481dc96f733ac3298e1901922d8c09680d501ae1cc492f81a11aa639c45bd84c70a2239ec29d8b809c334edc0648b63025a035406b873124be33ac06792ef034606841ac8d3b1c46384c2ca9419262e3862a0cc1a316c604b406a80d7276e0d6470a93ad275e02f429d84930bce387a9dbc0c916c604b406a80d70e62497c0d281a325e34eb4a13525f8b864f946f585df1c8133ae09680cf01ae1cc497781a5034603545b180c91aa233aca0e94250e6206940648b63025a035406780d719d650749d68d33034635441ac86530b2a06e49e24ceb8b864f9492f8e408e6306940d181a1025a035c0678b63275a194c3988ceb284e4edc1ac8b8716f64f3c2ca92f124c14f3e74084cb1aa54ede70e8d3b1c46385467d84cb2556077461b4ceb8e6206940d1812d01ae033c06a8d4925e249842778ceb1bfd4bc694b86691a1a4aac73352979a264aac7385261a84a3972675cb63275a04b406780d7034a398c0d18d4906b2068467580f50e6202b40cf92f101920e742778e811a1a16541d18d91048e4e2c0da938e9a93387470a8cfb09de5062675d42119d64aac6a44e639bb633dc6ea84ef25563742398c1a50342068c09680d701aa2d8c9d680c90ca6170c9db8e630e624a5c2ef93af24c237fa94bc6531c2a399c1ac926189962dea398c12d01aa03242e181a5019e1cc492fc5df19f237fc95593ce9cc736fc2ef8dd48747017401d81d724c209ca096cb63033e032409683a31ac648449f2942e874704b41d1819f16c64eb497881910192017473181a1034606949f3925f016e1a843e486bf0dca1cfca1d93e528764844a139437286a03d40b2835906b6326c70e8e13252e1072a1bcd53286e388aa1dcd411b963834a1bc0f506b20592a1acd3b1a8a105420e53e38cd24f8aa13d4331b851aa635480b69cc704b41d1819f16c64eb49788191019201740d181a51aa24f9c699925f016e1a843e486e51cc64fa4908941d03b650963348e5883b70d642ca84ef09e209cc64e866503b550866a784ef1a89507674084ef24d54fa672886691c914f9e9f382bb057a38349f28e22a7cf4eb46e18dcb27ca4f7a9eec39707d14f363dc867aa63719f42368de09b074f7c6c1525f8192497c9ec8e4927ce4b7292fc5c327ca177c72484651c81398e0968b6301924f749f28e4c9aa3383470e921109de384a699c67d09de376a096c12d279907762ca8e12825b04b40ee8d5116c64eb40d187231b86388c6998d3b0996384c2ca84ef186d360e6e182bd1c4504b60ee94211aa2067c5b193ad25e2064402e812d035a50746e18e23057a02dc35087c90e7e34cc98d8e129a67077406084251a2b0fdc1d48e0884d3132c09841dda84235441d1819f16c64eb49788191018a01749ef80b70d421f2435f86e5279a06840d28d8303ba398c0ae9433001a03cc07a826d1a2a0a1c134936b1a660a346754e6396c64eb40cf93bf06b2509a6c1d2f11b06059407a925e9b074efc1ac942483bb05cc0cf8b63275a4bc4a10819100ba35449ef80b7279a06940d093e90d421f2437286bf0746055ca198e63286a50dc0ee9439050e360aa1cc0bd0182196432b809d0146007402a842508a950de9c581dd83ba19a46895435811605d40ee86691a5d360e0cf8b63275a4bc4136827103ae365c2ca8d829cc74fa41fe83fb0292398aa19d4251bc109a61238268a79b35440cf80c1285e4f342125431884e1082a14c7b927eb1adc9d353e9833e2d8c9d692f12842064402e8d5127be02dc35187b90d6e4fa4a148de0a7d335449f4942f033e2d8c9d692f12842064402e93df016e1a843e486e506b24fd4136828728614fd66a8819f16c64eb49789421032201749ef80b70d3e1f1c34583a3019203140e993f5044d50c66a8819f16c64eb49789421032201749ef80b70d3e1f1c34583db074602f406480c50c2a18349fa8313045a179c2b953f580ba08c4123824f27ea36520eecd4f1a5a343407a817502b9076e0ee81db238550be5b193ad033e50b609e93651ae510762ca841ca85719a472e542996c64eb40cf8d59032201743348ddb035e4e9c69b5427834a50963348ddaa7bf0aec9ef53e981821034210843b27d1508e1fb8dc6a7d335449f483f70cd238ea9f4c1a527d150866a8847108de0694740526d884a37426a8c3a30192170c2ef873196c64f741fd8e6a8e4706940d18e1c87472d8c1d187232586378a391cb6307461c8c98f8e0727ba380a20ac2bb06b2003c0088165082a09ca391c19f16c64eb497883a31b7e0aec0c8805d016e380c35187b90d6e067c1d18d5b16c6064402e93dd1c0e19a46ff81af274e34e21d2c6691bfd0e8e0cf8b63275a4bc40c880c9018201741d185c727ba154c2b883a5056a06840d28723016e1a8c3dc87311c9a39f46a893250996396c1f3839708491c8e726846f1cf90e961d18b6327ba068c70f43a3833e2d8c9d692f103220174961941707460e945b193ad2586505c936872308da5082391c1a516c64b0c9d69417074a49b40cf92f10322017405b86a50f3a1c8c33493fb27e6376a936c19f16c64eb4978819100ba) (q (ReplayFast.packedGroup 6 0x146c2e485cb1cce345405f848f084e11b405b86a10f921cfc2d685af083200449444d15825a2e0228dc087058602dc35187b90db6194c93a840f850e0a0c0e9821a82ab021c35087c90cee1a7c3e38695084601f402e8653058a4ee414082851a1a0a1c0e9803716f6023c20781550025108e00f851b1a2a108c6d18de7019e035c9618d489bcf345400f851b0846368c71182bd01124f640cb807d00ba02dc34f87c70d2a379c9618de31aa20fec71b8d489bcf007c68a851b0846368c0968653058e38b4a1193d49b47065c03e8da3058e4cfc6d182c7252d368e6d18de7252f19a49ec82bb00ba02dc34f87c70d2a48447288e0707f6022494b8e37851650c45bd4de78cd24a82211c51b003e108c71b8de701aa033c06b8d4905924b626f3c01f0a3634542118e371c46022421283a9055e48449ec819700fa4dbc164943b1bce156c9f0536fa6de35426d1c0cf01ae19a494b44238a36108c6d180d5019e035c6a492c525b1368e68a801f0846388c15e851b24224f640cb807d00ba02dc35187b9285650ec15e8089025a143c1fd9421239e50d42108425004a032c6d184870b6a16bc63e543b9c4638346d38b631bd550ae211851b025a38b4a109423a4220fec9628e0c9c5b02247165421825a194c9eac38b1c29108e00f851b1a2a065c03e83590cd2108a9dbc3a901be117a211c423019e035c94b44239b7a076415d921101124f6402e80b70d421f24372826d2542381c675828b0752344c2208422a54348447288089025a0fec7388e2d81da3866a1084249a2b4a8428d80891c5a386416784251a2a35429b7c3f71c113866716851b0112194c70c4e23800e388a716c51b011210941d48e2ca67f035406b92d999f24aac6fb52a1803e146c71bd211011210941d4866919d74f547284b7b806e024a28dc4ef003e4f640cb807d1cba33ac28d8dd11c6e384c16982c91c662dea71bc4ef003e50aa28dcceb003e13bc28d4e3381aa4eda675c01f09de04b4329942b28752dee6d68df116c708ec33a451b9cba0b3c3348e12803f146c00f8321811238ca00fc51b003e01f402e8e5916c633ac15782cb05aa0b5c1688dff1b6a38746ed80d503b208ec0ca8b7b08260c825bdc05d2512154c5bd85be99d72d8c28d85c316f7176c73e4b638a36396403e805d1cce035c2308b63055e0b2c16a82d705a237fc6da8e1d1bb608ec0ca92d896c7146c73385c70a360fec72485691cf9146e5b18b7b05a20b5416582af018613bc0cb807d19d6484421092ab087638b467c851b0bb639341fb8e368a3701742df85531bce369c6f5823b0a35379e02e846f267e368a67cc0d5019e33e26d1c05d0db60fdc6d18de703b208ec10e4e2d89de508c33e4ceb85a20b5416582af00ba37446f88dad01aa08ec675851b83b216fc2a9851b25112d8e5bd82d505960abc06184ef032e01f45b192a1242210941d48e2d07f610047134e2d9c5a39029aac1d904764a22950c05d1caa37c46d680d708ca49b60ec823b1b0f02dc35187b90db6086a5b1cb7b05a2031c2778b6296f713bc096926d16f604b432c865726aa4a840449211084210940188025003a0ea4065845f012e037c9b782131b0e0fec716c3f71c594a865bd84ef1c2604b4950543b8716384a9dbd2c51be14d56277819700fa170c9db931726a94ede09686531c2639546e8838701ae119404392df050236b41818df104764b525bdc4ef025a2dec936c5c3286a170c675c5db1cb52e063298087050a008c6754b7b825a196432b8b7b0112108421280250752032c06e845e96f72dec15d84ef032e01f402e8e5501ae119405b86a30f721b6c2e3855307f638f49f28dad03b2088a5bdc4ef032e01f45bd8b811b1b0224012842499d7195c329808705020a1406581e1276d2e06277819700fa2dec98b8b6396c619f25bdc6531ba2021c96f828503a60784675401f82b62dec00f80c705ae2e0470e401f825a194c00f838b1c39007e32983591702376c011801f05092dee0ab815b00fa01745bd8d8d08ea49b415782cb05ae0b446a48dc3281e378c067803705164d34047526d9b1a04b42e1926d286b022421084250912508601280caa4db36342e185db09de396a6c6cb7b0cb2195c9368089084210941d4845f0116363416b8d4907f635426c6c65724da02242108659084a0ea422f801d004a00c498b921116f613bc09680cb012e037c9b7821326aa361c1fd8d8d1c2a50646fb4d879aa2361c6f5941985124d8a9aad3550cf949b65bd84ef28412dee277865306b22dec011801f004a031c142926c970301f409686570ca60d646ed808725be0b441409317050a36d472c81d303c20afc6c88237170250647334b8180ba035c2308b80a85f194c9b65421825a194c9b68e1296f713bc0ad807d025a195c329835916f634cc04392df05a20a0414281d303c24c5c67594198b86032c2ef93b781c20ab298bc6531cc7021c1688e19850a00c42124ceb80ba39546d68d8901ae119415f82371703171c2a9928896f70d64277815702b601f4096805d07b611bc5b1847501d61cc46e88e630112108406780370196109c04882af26992d8e277812d0cb2195c0ee8089084210941d4845f01ba0fec06582d11ba91cc630a860d010e4b7c16885c30b8e176c2bc41dd87f63952096c0c9033e04b406a80cf01ae) (ReplayFast.packedGroup 6 0x4f6497a8e2308da49fc07680cb0b6e22f297ad3d925e94d466ca82c707b611a4237927f1c5a21649a2527f9cce39549ea85229b2b118c23384611cf649ac29193b927aa38f264dcc9b1b2a065496294311aa936562ab82c7025a194c1c58d951936155c16393ad00d20b6400f812d24be4f9c9b7935124fd4f9e70a8e2301da38b49f380caa6a3194ca06527fa6a23782735c66924fd36562ab82c7025a194c1c58c9b0aae0b1c9d6801f00fa04b402e8e6b1b0602dc35087c90e7e50246ca8b9f0641365603e805d0aae4eb41638c9b1cd6360c05b8069003e04b43298d95281b0d644368669019603b473854099b8638547118e2d25ba384a64dc12d19364b14726c5271aa9326e2ab82c7025a194c1c58557025a0fec64d8e4d26de4caa9f3ce451c254dbe9d692f5803e04b4945c52724ff194c7248ddb1d0248441ac927f1cb1326e03e805d0aae0b1c1fd93e7016e1a843e4873f275a007c329936f25ea326c6e18e231c1a48449458e12a6df4dbc2ab4321803e01f47408ddb06424b7472c52f58aae0b1c9d68069003e0544096865301d2032c4368669277d21de2158876a5bb0e7420e529798b6144461b528b8b2a512497a8b869b2b19a494b4d55832a065c70e4557825a4a2c2ab48db91b602da45ac2b92501155e00f812d1b2a155c70a80ed25ba21646aa88b528194b762ab812d25ba4cae2938e1ca5bb36542ab8e1501da326c00f807d025a0174329819710b2500c71180b70d421f2439f88b51c1a01ac9088e131c8a032c162932b1b8539160439409117922d67118d9f0c2a183432983db0ab615f445888b518d22e1406585ad058a31ac6e182f304d6292a42cc2cb10b1155e6ca812d0aae149c96e4e27825a148c9a28e41239e14c471384031c894b76a2293d91d0211c423692dd27d1511696c82cb0b8648442ef8e6708d639522abcb9f0aad199e18182808aaf3654a2a9445032a01f402e8d9528aa500c05b801f0ca6155c1ed92110cce513c1ac93e3170d513e035812d193f19a47338ddb01da50da333c19500fa017405b86a10f921cfc37286bf003e194c738929724d603b41ac81d9082a105c436816104da109c0468173050e028c6894557803e04b430a860d0ca615f49f485570ab622c46348b8506b219a42d68ddb289e31aa2abc6a10f921afc0ca801f00fa194c7408c9f252e0d640b28b850cce03e407b8557238551561658e6aa8a72e1c0b285970cce03e407b91c2a88f1f2439f4d95973e3652a1bc087058a032a9eec0890841365600f807d00ba0fec73d8d951c3a38340cb806b2422384ca1b94031c4602dc35087c90e7e4f74a2454378596170ca12c5dd1c3d39ee2328461263136561fd8d9528064fa4a22921100fa065402e80b70d421f2439f801f080a514ca239425032a01f400f86a10f921afca1b81431cf5514e035807d032a017405b86a30f721b6c1cb801128a30fac2a98222a88f1a843e4873f003e01f4a239296a89f0b14a264d95825a4b6416585c30b8e01ac90885dd0aa651346ca8db9032a007c03e812d00ba194c15f80b70d421f2439f8e5b1bbe105c21583591a2221b406f80ca9b2b36546dc544d8ca6021c140944b860a032a6cac011032a01f402e82bf016e4a2435082370f92396c6ca86bf0dca10549d58ddea893107420b8dc30856147467d5425883a5092a23c6691cb2376c20b851d08563432a22cdb50cd236f2a21cd990a3a33d2a20ccfb0a3a370aa1fc195003e01f4007839d02ca0d640ee543d88ea195c2f686150c1a369c6f5857d0476172c4f8543b8c2a183415785c30b8e15e42ed8db1056637daa1ad1d51c29007e5cf801ea86347549628e14a4d349a406549f193e216d44fa534793de16b44f84b9b8ca64d1c5cd542b856e0b046ce542380d20b1c0655421a3aa37da9f2d1d51a0f341c28e8dd4a7c3378428e8d12a5b3185430692d8a5bf0b5496f85c2a7ab022421283a9004a108432b82c71c5a032c06f91eca7730b549f24e4d85aa4f942e3856b1c994dbe16393e50b861774726533f80ba154c944823b28254cc60ca807d084539ae2e185df0bba39aa96fc5c70ad617c296cc2cb0b86171c2ee8578a543000c03852978d3e1f1c3458de1010e4b7c6de93f727d9379e2e3856b1bbd368e11d92b49b230ad415f8d9c9a93195c16885c30b8e15a45c085f09a2b01743298da71b9637ac04382d1050a08ec0e9821c973f04b429341dd87b6374439881dc884703d42aa4155850e084a00fc4230642007c2118e8100fa39640aa80cd01aa033c06b8dff1a1a399c9628e1d0a3a376c2ca8359173e39f41638653049e179c4cd831304860a746c84b9f8ca603546ff80cf1a1a14746ed80d71cce02b47408db503b209cc37387b90db634542d78b9f0bce39f268ac0ad00ba01bc97646759b6a3a0430a860d0ca639242be855b1731147616293b882ab007c2118e811cb211b4096865302aa38740ed8ddb0b2a14749588db48a3b007c2118e8103b6376c03e81510ca6146c6ff8005047619d428e899a8a3704b494541db825a4cc20aac01f08463a04236807d00ba065416180b70d421f243728155275a076c6ed4155803e108c740846d00fa065402e82c3016e1a843e486e51b6a05546ed859506b207641394155884636d400f8e8108da01f40ca805d058602dc0aa8dff0476))) (q (ReplayFast.packedGroup 6 0x1ac9088b810476384c05f83ef010e02dc35087c90e7e194c2a9928903a600441418417050e109c93a85c9091d04fe0ee83a501f203dc398807d00ba0774a0180b70d3e1f1c37a80a9003e08ec5c4813f0f36031c2a98c690ca616d42d78b8706ea0bb2634c3ef1ca12e2607c81dd003e37845cf8e6a8f37021c05b869f0f8e1bd4329928903a64f5c141828705c904fe04380a90ca604fa07cc0f70e6201f402e81dd280602dc35187b90db61a843e486e50d7e02a42ab801f07b61e6c07c8b8906b2367c711823b0ab64bb25c4c60d0c2a15f400f807d0ca62e1c436816502c22e1400680f302e616d41368d2f19d60a1c14580591a262766070809c81f318340ee861507b615f4a0180f70e6202a400f807d00ba194c07c8d9f1b86388c11d80870ab631a494481d30b5a1536141828724e903e60ee80f9074b36f45cf8d1481f3007c2ab80f703ba1e6c398807d00ba500c05b86a30f721b6c34f87c70dea02a4096823b13b22e0405f80f90c1a18541ed857d003e0e9400f855701ee1e6c1ed807d00ba02dc35087c90e7e33ac8e78e5d073a15324ecc3db2686378209fc13f05011e6e306861507b615f432b8db10bda39c41d2c55b26de31aa0eec0f70e62155c03e81dd074a4fac3cd89d91b3e076499f85bf0bb6387a4ecc07d00ba02dc35087c90dca1afc054801f0ca60d64436816502c200340b9826d050e0a2c14489d91497017493647b184764a023cdc0f70e6201f402e8557074a4fac05b869f0f8e1bd40ee80a9003e36c470a823b03b24cfc07c85be874b03dc39881dd0aae04b41d28e0d1a92370a1d2c3a501ee1cc40ee80a90aae007c03e805d056a02dc34f86a30f8e1ee437a86db0f3619f46cc823b01f201f402e80b70d421f2439f8557003e170c2df80bf267e123c00892a88e630654a1a8d5483bb0774398855727d602a400f807d00ba194c05b86a10f921afc37287b11b3e0d64436816502c200340b9826d050e0a2c14489d999ea38a46bb47b18d461ee436d869f0f8e1bd402e823b25da154c2df85c90bb60bb49eb8e1e8e63155c07b801f0ca638541ac839527ae2d920eec3db01ee155c00f807d00ba0e94398943b1b86065405b86a107ee1f246ef8dc70d7e1cfc2ed91cf287e170c0ee80bf0a9b105c213848e874b02a407b86531b62375470a82bf010e0b441408195027f0a1c3d840a981ee155c00f812d1bee04fc1d28e07258600146ce80a9263a10546df8595047a275a20ac2cf170102a69618d9d000a381c30a860d0cae194c1ed855b0afa31a45c289d5046e02a4133859504d637c452592ab055102a66df82cf01510e9609f80f70aae37dc9b48e02827f155c1d2855701ee37dc09f82d50b86176c701413f8aae378c0ca8c99003e01f4096805d0ca6364405b86a10f921afc09f8deb263a35245cf8dbf275e514c6ff413f8aae378c0ca80f71bee007c03e83db0e624ebc0b283fd01e603d409f40f781ee118c5cf8e7a86470d6457340f788ea155c00f865701ee17b419192c324b200144ec83fb0aae03dc19192c324b20014a1e88bd08ea195c2f6807d025a0174991812d0ca61a843e4873f082a4b6c6df4415a42237c400f807d0b2a106c23e8c6c864711d42ab865701ee17b41fd801f025a153419193ad24d610542cbc6692515105607b8323275a360c03e805d003e0fec23a85570cae17b42a6926b032a02dc35087c90e7e1b9435f81510ca61052191c12d1c9a03dca01854d08ea155c32b85ed07f6007c03e805d0ca6165c7118d9f24d6172c64d823b010e154c93a9289050e0c8a2cbc0f7280601f402e80b70d3e1f1c37a854d08ea155c32b85ed003e194c2cb85cb0cd22e241ba82ed04762e7c6da459781ee007c1fd84750aae195c2f6854d0b2e01ac20093ef1c7549ae7118e0d1b86172c90892f49a2b19a46da47b180fa017400f823b27ae49da20ad26b1bc24efc20a8b8908fa105a2cbc6150c1a39442be8c9a8a9b155c07b83a59bc6381c5cf83a481ef04b4329936d08ea155c96f812d1c9a0fec07b8557003e01f4096805d0a9a38346cf92111a9208ec1598e131b8602dc0ec86a1267e1f242e385bf0d7e1cfc06180bf0b9249d4143828b051233ec6bf8053014202742138173083609ac0b0454d88ea0fec07b85a90aae007c03e805d0cae194c15a80b70d421f2435f86e50b2e17c43d88359170e0594200800d04da0a2468a8b850a8a18e42ae87870fb61df42a68b829a2b15a499f8da68f63155c23a86570b2e17c403e805d07f603dc15a80b70d461ee436d879b1b9601ac2b4840107d60e9c6e3479b825a0b446a485c70aa634522cbc07d00ba0fec07b82b5016e1a843e4873f0d7e155c00f86530b7e165c1ac81651712003c006847d267e105c3cd459787f616fc2a985c305a201f402e80b70d461ee436d85571a2a15a46ef40f98b924f5c17640f78b52155c00f807d025a01743298de31bd632640ca92111a9237c49dc8dbf275e36746c881d9170e4cfc05b8597170a1a8431c87c90aba1afc3c481650f9e03e407b87b0a6df16b46344c9b8b96326a9a8cde3074a381a96fc65725bd4bd6709859518d9497e2d68b889b2b37fc2658d38993731b42da8c6a93b3172c12289d8917b500ca159258827f34e46fd813f1a39155e00f812d05b2155c03493ad058e326c6ca935124be) (q (ReplayFast.packedGroup 6 0x359c6ab8527002204b46b18d491ab202046ad80d5003e35bc98a8a4a81ef01bc096865301ee02140b8802105ee4b7c16a842181d6032a17bc0f701fe22e4037873f1b220bdc16884211be222f66d68da31a8922e6008812d0f63149c00f473f825a4b4467c4421873a11a40408d910ca60214096817101de03fc02e80b70d3e1a8435187c70f921ee434586770d6e1b6c20a84210cf334d433c81308843194c042812d02e203f4077805d03b2004c01c87b11a3910563298085025a05c407e8dbf1a3649cc6cc42f78ca602140968171004200b407f83db0c2a18342e385c326b2032c14285530af203342ed85271b22004400f82f71be236b46a28e590476132c4c342f780ba020423483fb1baa36c49aa8df681ef00446b380f703bb0b542e3856b1ae103de03780111ab604b407b852307fa4e546b540f78022355c11d80f705a235640ec846901020ad406a805d003e361a07bc3db0022185430685c70b8615e42ed874c816b4faca0b8dbe80df004409e812d0ca602d407b8d5d1c4602140b8802f283e03dc03782c51b8503de05a812d0cb2195c0ee93ad058e03dc39f87ad08ea02242108425276e508a0eec2f7016a500c09681dd01ee149c20a48b180ba354c6f08dbd1ca206640ec867d0d721e7436e9450882b0b14008801f082a1cc420ec653010a04b40b880ef01fe004409e805d010211b42ca8d37025e1ae43ce86a5016e033c9688cf6882b004400f8653010a04b40b880ef01fe01746f08e810cfa01fc9ec86b90f3a1a9420e80b683bb00440968d730a4e077217bc12d0a4e02d4008812d082a0224212802f070a0bda20ac0b507b6500c008813d025a4d1420a80f7058a50cc03f93e310db194c042812d02e203bc07f8011003e354c9e78555083b033c20e40f78ca603da3d6c01128591e6e03f85548e7f004409e812d1ad235cc71693648e6319a498c467d80ba04bc6a945978332354c6a285578b2a34da20ed2d11a25105600882f79ae607763348d6e83b7196432b808501060224676845b10ee359a07cc2bf1b3102d642c82cb002204b432980b51ad203de0428171004203da05ac011025a0fec07c93b9016a358a07cc2cb0b86177400880f9010a35c207cd2d900d60b2c09680f781d2032a05ac08501d2508a037c011025a194c6ae8dc3010a4cb40b8401f833206746a780ff1add0046096801f0022033406a80d7016a03dc67c8df701064aac71980f9000e001420a8dbf0b2a01bc4eb40f985ae49a207bc51b016b004406b80d501f210740ee812d003e004406a80cf01ae03e40ed80cd01ee33ec71180832556384c2ca88b9019602d44eb82ef05ee0bd45268c6d17920e44395872d0f5a46aa07bc01f01ee077600880d501ae03e40ee841da8424d420eec011019e035c07c93e528824bc400880cf2886035c9f280f927c204b400f81dd27d201ac64f41dd8c2a18341ed855b0afa22c464f41db8c2a18343298df71c2a39c468383590cd22e1c2ca85b51caa2e14908927f0af903e607c88590022035400f81611bc503e600880d7019e035400f8df71c2a341c07bc359015102d603780108153194c5734011803e04b42ab8011016a077407c80072586001405480f708e2284c20a931b0476076a07cc0f903b90c866f8846b1bfd0776008812d03ba503c99541dd803e155c0b0c395027f4f5c57d40f780224f6407b8e711cce11c42368e2724223952054d31f1c0d00462ab801f0152004409f80072586001445e8161048a076e02e806d0c2a1834329899713ae16d413585950b5a275453092110af905862ab8011027e4b0c45e8005000e02a407b801f00fa0544096805d0c2a18340b084151b3208ec4eb85b50b5a27542be83db0cfa376497580b7148649d20b0c1db1ba904fe00880f9825a50ba008c0a901ee155c00f807d025a017439880f9275a505c05b86a10f921afc372873f027e077419081611c2a388c70692111c2639142ca841d0836003c008842702be09bc0b98287051633ec07080a282c3505c398807d0ca60d64436816502c21e6c00680f302e609b4143828b0512165c4ec432183ba04fc07b873100fa0174054855701f24eb4a0b80b70d421f2439f869f0f8e1a5400f83211c2a388c96e8e1301124aac71b8cfa8643077409f80f70e6201f402e80a90aae03e49d69417016e1a843e4873f0dca1afc00f812d0ca60d64436816502c20034079817304da0a1c14582890f3627643348527064127666978d131b2e015c4ec479b8ca62e1c32b85ed24be39c20eec13f01ee1cc403e805d0152155c07c93ad282e02dc34f87c70dea007c0ee8de0874b01a49c641dd9b86505c1ca838f048a4b845e4413f81ee1cc403e805d0152155c07c93ad282e02dc35087c90dca1afc16a813f03ba171c2b58e1e83bb0b540348557003e01f4096865306b221b40b2800d04da0a2c96f85c7019615ac0708d10827f0b549d68de681f303dc39880a9003e01f402e81dd280602dc34f86a10d461f1c3e487b90d161afc372873f0db603e409f83a51c1a367c71192110476384c976841d0aa60e6c8ec8e08874b007c07b94030e6201f43298359170e0594006826d05164bbc1d292671b790e9607b873100fa007c1ac81650002017411d8070827f03e407b873100fa01740ee94030152155c00f812d027e38547068d9f1b86) (ReplayFast.packedGroup 6 0x10ac2da8b148b2f2d5c2088b1287db01f46a98e7127c24fb472880f507d9153632980b5010e0b141428023275614741408287082a01f40ca854d0ab3039406545578c1a18542be8db90aae2cf45958559279e39422abc65309de13c47408c9d0ab22d5c576859306af0d5c33291c28a9b4d1499a8007199a076c28dc0ed019510960038ce3083b19a466d4415816a194c04382c5050a008ca2685c287db0e74020842b01a6024c00993cd0d310b862158b0c83b7001c65a8cd31962328c15f80410856034c0b2d34d012502d60ed942d016a0b840b28e131c4616541ed8b3f0a4e3542191c23100ed0596191816487d71dc435d813686470d643298ae715de13bc2ca927a85c302d40ed860d0c2a15f41708e131b3e3834711855b0b2a2d5a170c60d03b618542be80b5285a194c1ac82e11cba145457642e1816a076ca168527015104b612c807681530d6405484ef025a3a0205ac1db016909a603b82590ae9076e00386590cae0b2c42c82e1027a359c6568d6900ca0394065808304d2076a170c2e125b201ac1ed852710b20b2c32c865705ee0394065808308b60c8c7098d511c2a21dc67d43238ca60d6441842f7800e194c660935d06450b8642c82cb000e196432b8cb91ba2019407280cb01062174423826988b6104441d41659cba19a41f6412d8b2a19d207cc25901ef179c2c540b58a4e509a037c06f05760ae46cf406f81f2370a008c26d001a07640b28dad09de36d2003c653025a01bc958812d0ca603dc04482e100de00440968653000e4b6c6ac4007816a00446ad8d57047603dc9088d63081a01bc09e86150c1a0fac00380050afa22dc4cc896924f24aac3a640f780de04b432980f7010a05c401693210ca603dc042812d02e2006401680b500de004409e83eb000e00141bc92d124f24d8c678820f065e09a42ca828b1a0509a63298085025a05c407792bf02e601bc95d80b504d202ac68d841500724d9a07bc06f025a194c96d806f025a194c07b426984d201bc0968653256201bc17b841d27961cfa20ec0d500de00449c442f780de04b432982f7055e0e2a17bc2f700de004409e83eb0b6e001a1f5c653025a4db403742f780de0fac16782f700fe02046e842f7802204f405a806f05ee0fac16782d706f2001c02e80b70d3e1f1c34584150b2a2d8c6d643eb8ca604b41c5806e85ef02d40088d5b1ace355c17b846b08c235bc8ea8d6885ef08ec0088d67010201bc096865325aa03de9b687ac816b146c037c011025a194c07b8d5d010a05c40179381002203dc5228d5d0ca602140968171004200b4037873f26fa04f404082f71b3e4eb46e180b50b2a388c16a841d07d6066c70e91d525bd0fae02e83eb016d107623493b91c190fae02e869f0f8e1a2c95c807085ef020400880f7148a35743298085025a05c407e8d1f257e05cc037873f26fa378c939868d0f921a5c17b819b1c3a50d49688cfb0856024217bc06f01ee378c0088d5d0ca60214096817101fa347c39f92730d161f1c34f82b30102017405b846b265503de13480f685c305c4017842484d34844008812d253e00bc1d483851abe0fdc6b140f781ee0b849d687ad0ca602140968171005e09a417b83eb1c790fb62938e5887d701a41f442f781ee0b849d687ad0ca602140968171005e09a4008813d275a01a417b859507d2372a17bc0691ca23a142b783ec85c303dc0378011025a500c17092bf05ee4a1400f42f780de03dc134940305c21cfc07f82f7117a4c7217bc0f7280601bc13482e105ee0fac235846d240d0fae68b82870102194c042812d02e203bc95f81730e7e03fc02e80b70d3e1a8c3e387b90d2a1a2c35b867d07d6107468c808f19ea01c414d934e883b020402e80b70d461ee436d869f0f8e1bd41438011027a08ec17485ab04410fae02e812f1a710bde3298085025a05c4077802f004203fc20e88b085c300440968d730f5a356c6b38d57010211b43d8823b01aa021c008813d00ba194c05b86a30f721b6c46d821b0b56074c2a6426981ee01bc008813d05ee4eb43d680ff0e7e165c9ef8b9f0f5a194c042812d02e203bc07f83db268a004409e805d05c2020405b86a30f721adc1f582690b2a4f3c098426980ba09a46ed43eb8aae354a170c05d1ba2351472c807f09960b821bccdf11b7e165470342f7917204b429380f7280601bc17b808501fe1cfc329812d02e203bc1ed934500ba21b405b86a30f721adc33c80f700de500c17b80ff10da194c042812d02e203bc39f83db268a0fac1bc486d8c1a0f6c30a857d010239746a28e590a2a132c44f43eb84760174436855b11b50de66f88d391b2a02042aa42f787b6183430a857d268a004432b8d731ace355c2ad82f7003e47542f6837917350bde2ad80810022356c11d80d500ba236a07bc06f002204b407b82f700d24b7c16a93b91ac60c86042842085ef22e4096852700de03dc17b8085025a194c0b88021005e0c846d3937b07d50c8603780f705ee021407f812d0e7e194c0b8802113aa0b440178d91064208ec4cb8a1307d6276495a8d4494274ad46a049d983b201fc02e8553267e4bb423586df1a9e1dc4988432180de37c46f5808106420fc24eacd91025a195c2e385c3019603ac2f885692826369c45c8da31a81265e95a8d36864336fc19081d9267d0bde6c88011025a))))) (q (q (q (ReplayFast.packedGroup 6 0xbde00391ef25bd09a60038cbd199a195c67182f723aa17b413442e180224eb40038cb905c2001c00893ad197209b46df86070c3218341ca838f029a051c326833d160e26041a38a6884db0044034841d275a09b4126840f0cae10941558049272d109612680e9058e1094187426d800e338c13682f6884b09340748069037205b40149422883b004410c83ec882b0684065440f849a4e8a1f6c00719be0b1c2b585c086af001c66082511c3d0cee0ef821285c309446ef421981ca093403483ed02d905860038cde815319fc13940118cae02a40088d5d1ace356c0b091d505c235cc2f6839504310b866ad91d51ad2001c6568d5700c202046ae8d91072a0b8428e8199028234c2170c6a30f721b6c1704161802202a46b78d5b1aba0e540b0838f0a322be2170cd5700c235749af838f106e48dc94082d11ab106d604391c08023004470981b504db069429341b5800e330407186070c3238742778e1f261e051c6bf833b1a3e0cd4538412d85a2171a008c07d0152001c0ca8d91002204b48ea81b5199a36b46f88e5d1caa018423380d9016e1a8c3dc86b702824e9c6a241b5802202a432b812d23aa17b41ca826d036a08661c78b050b5a4cba0dac3950cae47542f68653193206d43a78375043103e61ba80f884db36440ca807d0ca6381c6de8e7100c2118406c80b70d421a8c3e487b90d7e1b9436d826d010e0e3c11c840f24e109b60038ce301c6065403e8de1277e076413682870516344c9a4936b02e61054697428189e2470a134c0070ca632e466983590b2a4d4a096c01124c20b8400880a9025a155c1348c9d05010bde003841c85c302a41ca4281871e06d210cc5ad15e106d609f84f10ca606d499741db8ca60de49d793c4836b164c1ab8ade825b09a474040b5810e195c32982190501004605486570ca6004404382d105020a1401181e1055a037406586570152004404382d10ca60a0414281e1055a03740e980310046364430a860d0b8e170c2a980b5036a109409641b5834a06840038cb526ba336c9848cab00c24f5c10e80f5281502d601880230036001c30a860d197a02d4096c3e90af100460ca80110192171c2a9812d1b5a37440d081a51a8a076c72c412d802203242e185c70c1a194c0d2812d036a0d6417b814d0c9206e409f84ef1cea2bcc26d8ae4836b02f40628007197210946ef412d815206d417085b70259109602480b58b0201da008c0a90ca600446f8854d1ba1004605480b523aa165c2db82e10cca05842db835901d647546c8819509de00443e4871f071e06549f9401180fa1afc3728425002119968ea80a9000e4d740b042e186b202a46c8819500fa195c32982a905c20a2c0688a1d1016288c27784131b6a02dc0ec93c28b6f47542ab4597a3aa06d22acc6a5016d155e1348dfe816b02a432980b51b3236742a6c359072a14561c78ade816b02a405a85270a29147623092fc8a2b01846c88195025a06d41ac81d904d2399c23080e300fa37fc06c80b70d421f2435f86e504da1096143934926d605cc696841581e605720dac2691bb504b632c86570ca60aa422d812d06b20b840da8df71cce0a2c2778a1c85c33434134c4ef02c106d6329842b14362dac14584ef1bfd04b667b8ddb1baa13bc17040b59b22065403e8007196a334c65c8cbd00c20364230835903b202dc35087c90d7e1b94136828705160a246518cb10106014c9b580dd194e0274079817302b902a605a80a91aba50446b9866927f502a605a80c90182001c329812d198202a46e18269050902a609681b51c4602d470980a907b616540d28d51167d0fb600d8076836b04b4a0380b4825b02d40da812d1cba19a40d28e58825b02d40d2812c87d701849e4412d8c1a06d405483db016a032406086150ca60fac1428031084a04b42ba91d087d750cc1ac865315de2b9c2ca941c836b02d494c81b51cb5076e07a82bf00c2194c1ac81d915ce088c28c83eb0dbd06d605a80c90b86030432981b505020c0c09f81a509de50520dac0b5034a216405483db016a031432c865703b606d409f8d3306b203e49f78454836b03242e18859036a0c0ca1c41db8cb2195c22d81db06b203e20edcdd519ee34cc17040f98ca62bbc573841115c102a603e80b5266a4b649a280a91c26367c7118e0d26fe0e742ad81a11a7603d407c85951b8651049d58d7f0082004c33b87c90e5e4c9439140f98c1a367c96c8e231c1a156c30a857d16ad02a630680b525b218542be80c90182194c1f680b5034a18340ed80a925b218542be842501f2155a054c60d016a4b6430a857d0192030432980a907db397428a8aed16ae0d641ba85ad1ba22c043338b58815302d40d2860d03b602d496c86150afa4cd406480c10cb2195c32980a9284e1474140828508b60a1c0e983ec83b7068405ac0b5010e194c16282850046001c0ed85591959076e32980b5010e0b14142800703b63304134c12d1c3d076e03e84150ca602d404382c5050a008c00d8281050e14749d58267032a15341ed85270a36076c134812d0b2e1cc472e45978cae17a432c845b0b6e165c2da9326825b0394011801b025909a607286150c1a09a22dbce7127c2507417041db800e33340038ce308da32d403081da87db0fb428e82670b2e1994a2185b71b61165e2cb8b3c8ccb156c7208d010b6f) (ReplayFast.packedGroup 6 0x65403e82b502760de47e892730d161a3c3e387b90d3e1b5c37c80b704420bb42a985b10b9216fc88646798f521bba333c2730dce1ee433346658dca1f2438f837a8b6f01fc15a859703b616dc0ec813b0cea1ee4373827306b23adc7de864d24fa199233ac2b50ccf1b6c332c06104d24a02326c0d524e5181e22791dc8b6f037403f82b50b2e076c76c903300ba03540ca835902763f24122803901e601c434587c70d7a1b8c0ae81730aad165e0a081da89e341cc12b910a881f169415343e180fe06541ac84f102b9076e0ed83e121824444878900f208e0fa607a81930566018411c92f887c30f8482090b321d6401403e8359057e076413986e70f721adc2c943e1881e19342cb903b2002038c303413781a2018403281d50466010410d86df0ee21a9c34086bb016e004c09b839707c20fa487f459783b201fc03082b50b6e3d9c145826f0b2e1b9a326c2b5215240cc7fd8f7500fe06541ac80f5051609c437587710d8a05740ba85c1828e3f22207c40f0b8240ec80080db0c0f164c35c879d0dba018415a823904360754839930f2215170615a85b71fee066409745978f721b6c2cb412f83b201fc03080db04724a0436f86db0ee21ee435d86e7025e09bc078828724de3ef22dbc1d900fe0ad41ac82730dce1ee436d8061056a165e11c92808b27065403093a6881f40cc7fd805f032a42a41ac80db056a103c0b9855728521b9a207cffb01ea017c9e341db83b6103c823454d8062085a0edc1db216642a476c90330a9a3fea2abc07f010609cc13881d7050e1e64836454d832a035402e835900fe0ad49d386b30d721adc3e3879d0f721a2c2a686e90e4209c416d93f28a9b017403f93110ee21bac950827285ef14ec24941db857e0bdc75b90411fee035411d81da85ef0afc030807d032a15341ac81d904e61b9c37287b90f921b6c38f928105ee4fca2a6c54d21d50fc603583f08a9b0afc0ca90011dd6147611d940489e309cc212d39b0d851076075848e88271dc43924357857e01840ca93f306ae4a02134c23904d1103e86091111e0e403c15980d504760fb60c992b486f30e3c87543578db61ee439042f7871e09a611e8ef683b7066495a4171a58a004207fc511147903e6393874480df1a5400fc7c70d79004600386570ca600440a8806f072a04f400f8ccd1c2637c4032838f15be03e49d68dd104d60de415482a70092036c96440f9802203fc03783950ca6007c6a28df11c260e3c0cc8007199a02146d6936106ae067c95f817102fe03bc69392e91b12095c72d401f8022054409e8085000e194c0cf81710042007c66080e301f24eb46e18595027e388a07cc011033e4b4400f8cfb257e05fc68f803f02a2291402f806f1bc6001c6608653010a05c401681730102367c11c80f903b6370c68b939f04ae387a0edc2b301a24a04145939081f3007c0378de3047200440a880071982194c042819f02e20064968813d05ee26242088982803f00440cf92d100de0e5432b80f9003e4eb415481db04d2092467883798ca6281c1ba8a0484d300440378395033e4b440a8813d01f2194c042817100320bdc13441db802201bc0cf8151027a007c9d680f901c6194c042817100420de409fc2d50195007e00881510c1a03fc09e806f072a04fc20980f90ca602140cf817101de4afc96880810cb2181c32b81db1b2209a422d91d5029a007c32681c3081e04bc35c879d0d4a02dc20e80d107da342a20ecdff1bf6131c8d18b36881f1834303864d1a7235341f6c38f23462f0a1abc23913010bde32c865723ae116a07cc081033e4afc0bf817325a203fc0038cbd19564cdc6518ca7056a017c0cc803f01f2023c34b87c90d42147405b8cd308d6475466d40f9800e0a1c1458d17197101be008815100de0bdc1188713049a03e217bc06f00d200440428653033e05c4016816c81f301bc9d68007199a32e41f6859519c501be0088085000e181c30c8653033e4b4495f817102fe00b420e806f081e03e46608cfb1a3e370c1299377067a35fc9cf842481f30214329819f02e200b420e80ef257e05fc07492d102a204f407f86590c0e195c30b80f909e20bdc1ab91d5029a12f428a845d04d2498228ac02f00320f52278c19f260d109619a89fa883b194c9ce440f8022067c95f80e902a204f42078e131b8616540e08e230596509418b440f8ca602140cf81710032008495f80e925a2054409e807701f10d5e0ed86590cae116c1348dd11cba351472a8d0300fe0664097846701a64c0a17bc653010a05c401091f681f3070409f80070cb2195c6668cb90822165407c8ce310b2116a170c0e504db019403b4269827e104407cc0f915e9077602691e283b7017c0308d34802300449d681db03ba50b20edc01103b60d5c0ed801104d2378c9d68dc31c26195c1368e230b2a0b846bf82a7051208fc4b542e1800e33040718069261909b66f193ad1b8601a432b82d5044e08b40ef856b1afe0a9c9ad8289047e259470e4269800e3304207824d00d2038c32b93ad084a4b0415541db802209b4170835903b609a4128839509e2380a0edc2e106b209b400893ad05ee10740ed84f18ca6145220ec2d500d2194c09f822d0ad64d6c20e85151be110762778e7c85ef09b41ca426985c20d641368011275a001c3298cbd04d20e5417b838f16c9)) (q (ReplayFast.packedGroup 6 0x22da45acf7501a20a2c45a8fc902ea00fc047869925fe22e40388ed891733dd47e4803f01a205d445bc08f0d324c040a086fd1ff522d67ba80d1028e3b6401b813b0a2e3fea458c2451db121de06e8607813e181c0e8486d854619821d6c3ad0756187a151c0530546114c050480b8546198228bc07125661bf203bc0771db2091403b8ed901aa03740ed885920da014c28b8fc90312027c436814900e2435c01e8405218e112c86a4517a0da014c06a80dd1b5a36ac079803900e21a2c3468d79255e21b40b9818b0382043428b8ffb0286435c25490c710160a1c05084530cc1202e158880b04e121b6349868300a603740d18dad1b560ac404e809f050e0a8c172838d236a074228bc03901aa01c434692af01e60434345801f25ca01746d482b100fe064c098873d02be125c28b91c690b30354158803b0512075c41bc26f0dce0c8e97f807080ef36b403b823f0282436c8368ffb0d860c8c06c90d480ef076c6d681471f9203cc03b817302823fec0c9832301b243540a690d7038220dc09884c723aa436241bc6b525460574405c35503d51f6e15882890faf01143ea40779b5a36ac02480dd259a027c14381410b4a3fec03b80d921aa113433047d583ae0cd413782010da61b9a3e9ca630cd51f3e0ba87b08f931de429547c7a52a1a4c03847c181d612323dcc74b0e611ede99d87128f6b0a1c10747b38926181c24747b181e60f822cbc2b10b2d153600e854c82cb01ec0b247af80c24a223d6c06b24010e8e03f83a287c30aec1f047a9857e4cc23cfc46b26491e7632992168f3303a48f3451b80d6146a3cac07b16f51e3e15c8a208f1b001c9ae478b880a48123c3c00723b501c602e80708a9f18942a7415d80fa057210dc0610435024e03d8092812b01ec04a426f80fe09ba0afc07d02bd023e03d808e8833020420c43e780c60f9a10fc061043d088e0308222843b018410e422180c20882098c05f026104ce02f8132826b017c09a44178102105a20dc0810835024603d8090866f18a419b44af8c4e12ba259c627096512c631384b0895b189c256427380fe09ca255c627095509c603f827082c701f40b145518c4a15422a4c6250a91152e312854a8f071f043d947818f821e2a3afc7c10ebd1dee3e087808d931f3c364467b8f7219ea386c7b90e191b4e3dc86d28d5f1ee4357473d8f8e506a339c7c70ce51cb63e3873c8e571cb4395471b8e5a1c6a383c72d0e0d1bce39686f28d9b1cb436647798ef61de23b6c77b0ed91d8e3bd87628eaf1dec3ab474b8ef61d2a39dc77b0e751dc63d487948e9f1ea43c647498f521d2239cc7a90e711d363d487828d031f6c34047458fb61e3a39fc7db0f0d1c9e393879e8e231dc438846d58ee21b52387c79d0e1d19de3e486768da31f2436846558fae1952398c7d50ca91cbe3e986548c071edc30147258f6a180a340c7af0c05004e34080128cf719ec00946778cee004a339c67300251c8e1ac819505760dea389c06111691bf607a805f25a505b6034816c8deb021c91146ef810e4892375c53323e51ba631591f08dcb016c8f046e381d647a2052c0830149028604180a0867f18bc19f422780d2089a117c069045d08ae034822a845301a4114422d80d208b2142c087050909f6043827c84ff021c13f46df810e46fa141c08705050db6329836c897b18b425e413980ce04e204fc083013d0276041809c8147020c05144c38c5a130a25fc62d097d12ee31684ba898318b4260433d8c5e0cf21a0c62f0681192e315864a8c9f18ac327436f8ca60dba1b5c65306d505ae042816a82d302140b4416f810a05ba1f7c06b07dd05c620681708db7001c96746498c7e192236bc62f23fd1b0e073930e8d7f01a48d446bd800e338a35cc00719b51ade0038cd68d67001c66946a7800e3332352c00719911a8e0038cc48d43001c65e469f800e32e234bc00719691a3e0038cb08cff001c6554667800e328a2d8c007195911e60038cc08647012406d80650646076c819804901b642cc85480770512199a05bc44f0cc101de0d180db0326017c85982b100fe01dc1c68479038619fc13883550b620e043dc82d70d461be486e80b705d2119c2e4849321a919fe37386758f7216c2333d06d23c2436a23cc1a30092036c0418dab2692027c8db81d080ef053486b81a30092036c032808301ea064c02f90b3056201fc2cb82e508f2075c37c817320da1ee406580772692095c35b82d7054604c486e84c725ee436486a85eb23d116de16b80ca8b63064c02f93f488f3068c07a819300be0b9493b86f90dfa1ee43b880cb0d6e1b1416b813102be437428b92f706f343648ea90d483b7076c1bc84792181165e904826e88f304ec7eb90f122220acc03081411e0e035411d92730d161f1c36b928086f3076c2cb85b10b6e199c81d8f8102763f440ba90a91dd608ec06a8061032a01f401c82b524e61a2c346868f0f8e1f243dc869f0d2e1be405b809108f20de41764479884e172423c841d2209199e09d82b500fe199c7de90331d6e3d9c0ec828b04de1b9c3dc868f0c99199e03f813b056a06541ac866703b209cc37387b90ce919f674e81751d29199e03f8f751f920a2c079817504e210940ae45b18b2e16c42dbd041216643ac03e8359057e076433345b18b2e076c2db903b1dd642a411d80d500c2) (q (ReplayFast.packedGroup 6 0x76c836825306de25fa0edc1d70f9e1702057d033218206548548359002605040a38ffb1f9203d494d80af0d6a41b4951938b02e60572057c1d7057603cc02283e1116a1f52009c013208242cc0ed8cb11dee09a4057435b81f604e2057d0eb143640140ec807d057201846f685b7019a02bc06b80cf224e3e2c0418cc122561ecc88f855b0f1e238c14386d90dc24dac4aa87271fa609cc2dd80f300720d6c2e486770dc60e841cf91290baa198c34387248f67020c660912b21d60ae46f78df107de154c47186e10e4e16ec2e487b28b6f076403e82b900c216dc7c5803700e21a2c3468d7926824abc137828d027641e47e980f302ea19cc0868091072e129421383bf2232332602d83d08b6f06b4033808301ba33242a985b707de44ac2ad911e99930ae43c788e3050e4a549b586931fa6331601c8070998306b403385b6997b154c1f74cb1802642cc0718cb1046208d483c8cb9809a09b2658c01321d642cc8208a1b028240124d4c28d0fa911960228335021504de1d683d480ef1a241ae401380ee004c11c903b056604dc06c80d5220a3bac09786fd0d764a5410d81d5078332c4839413780ee004c11c903b056604dc77583ed20020f047c0803700e21a3495781430276441c7e880f302ea043425490fb1dd62e6c1fe90fe8783004c03b82b3207608e409b8eeb07da400403381db0346020c06e85b7221a04ec7e8864d0d164b1c11085530ab643fc1f8802f027100d603e8061006a0144029805500e23f4483990fb0d1a03cc0ea8335255e1b4433b810f0782080a09bc013207611947c08cb9135204da65cc035009601347e8907301e605d41478cb5866a13c6047810b0d5e1a6209bc01308ca3e0403b8239207601f41598141028e40047e880f50dfa05d401f84f1026e1ad435d907326824abc94a808f0216086c143832f03a6083a656c6fd256e0882278c0f300fa0acc09b84f088cb076c03b8013047240ec15984651353064c0974465828e3f44079808301c601f40308cad043607548398465267a4c044d4446588ca4414658c6c3221532b636e920313534a6c097c1412001004e03b81d90566004c145826f0dce4cec11c8712802701dc00982391ece0764159812f13524daa097c0131ece01dc11c81db025e3adc6568fbc825f04bc6518239009203740ec82b303361c4c82d86d912aa09bc143809d0386492a097c239056604bc0a38eb70276035495a8ff6825f3ef411c812f1d6e32b63268cab8d16329e9638712825f04bc651c1411fed04be159812e993f1a2c6bc827306aa0e2a5b1cb630e2522de14688b6993b0c741ae4c9b885e024264cc503097901de8198077215131ae63487b381ba1eca634c5e10cc11196232846300d643fa5e1c0e1031a113404f4b9f8fb61a2a5cdc3a723f12e2601883d2970b18ac3304b65899604c2232c46516ca06c48844b6588ce032c16b910c90b306c42db401380ee08e40094837a726023a3edc1d91af20e06139832386aa0e02009c3230026035403b81d905621f6c09d8ae7051600dc41b47db8646004c03b81d90562286c3ed828b170a3d4a3edc1d905621e3c13785530dce4bfc5c44607835a04e2212c15d084a09ca191c01300ee076c06e81a301aa001c42c80530fb64dac0c4813b02920a1c191838d1436350c80f8607080a010a3edc85900a603740ec82b117361b6494a89550d2609bc3268b65050e028450d844b1f763f9c0a187da97370764158821a971319345c481431f752e263268b651fd20ff48ec8fe290b321640ec82b114363fe409d8fc3170b19345c0c68b16f74b1c10d4b6581aa1934038803d1fb51f6e2028fe88f6f1edc373401380ee004c06887db1d2a2b7e0a08ae6944704ec7a9444f889e02821f2c44d1436288a021ca1b2039004e03b87db03b20184158807f15be3a54145878f04de154c3738d7d26021a6c5b2813b1d52064c07a813125ae0f9478e83f1072e0e9c00980431e212d9674a867d14963a72395c72b0ca92b7e0a38ade96c71b74578c70f06952b7e0a08ae705162b7a573ca1b1ec12b7e0ec82b104de35f434d8a1b1f763d84530c03f02ea023a525c03f011d1f6e03b87db1487051c510c13b140b286c75449d985624b2c13749a9850e27523edc07703b603744d486a719963a7450d87db1d523b1c02989d9050e0274050818b140a050c3308f291d3a0a8c2d08f11098612a46154a059d3a1f6c763805301ba286c75489d9050e028404e818b00ce068c04182df26ea050c7948a051e4e112c78884c309522ed2502c5cb0b6e3cba4d4c0dd00ee0ac40248a05050e0a2496680a102e6062c51080f3028205340e08a1b1ff2407c4d48a4b2042095c5214a4b83b2018403f844b202e011c254810d0d564b1c33988e3072e0e642a991d1203529168fd854e93530b7c4d4902094871b9422a85a113e926a612b89a8944735146a180b7203928860a08a1d9f76286e38992b70df9284e16b8380940b01dc4ecc1d90562275613786e72676086a4ccc1411f75180e3b18602932f4b9437e459781b609b2191c2b100fe0b942cb86f900060c8a4b2c0e10896028246dc40507f6435c86684b7117b0e9c1ea48b983ae00ec41b48b78082075c047939304dd22d61438173259922c603f828903ae165a03bc0771eea0a2c06888b51162051c7e48175007e) (ReplayFast.packedGroup 6 0xe064aa838083b7255423393b2835b076c16483930ab23aa40d6838889530e4c0d682c9057205cc09d81431d3a19f479480f327163b1c11a8045066a1f6c3ea86ab050e043c04e84a900aa3c422acc2c90572076403f806103261bf450d86b5240608c479689550ab209bc14383130bba179c79784671e4d076e34a81da93ab286c7fc469582820e4c16482b903b21a541188147061e0a1c13786e71afa4c0434d8a61116f1bf47dd469583460e4c16482b90fb61a5446d88b706463fe41298147061e3eec1438a4a91b705d40a38a1c8faf08d47fc41db8282068c1c992c505920ae40ed817306463d846a181890b6e3eec7fc80f308ca1f6c355432383460e4c16482b903b2064c07a83230849076e0d1839305920ae40a381db1ec23eec9c592cd1ff20a1c11a87d683b70ae40ec81db15ce1bf411886b5061e2554143826e83b701940ed40a9802603a405780130152411c75b89d511b632d6651804903123ef40c58173057207640cc80f125361ad435d92af12aa4a54232826f0e2640a4143823101424174577c1c10dca1b0c18c85a108a927561f088db9ece328c0cc83e387c61c760a38fbc87c70ae40ec807f00c200fc078929b0d6a1aec9018677252a15641cb822307c6154c1f8905287c30ae40ec938b259a40a4143823513a902a605780a903b21c7c1f08f070f9e0fac38e43e1857222dc1f09083009a236a1f0c1d90f9e0fac1f0471f81160ae40ec81750cca3c1c33e835904e61b9c980859302763aa2332c665028e3f5a332c2b903b20d6413986e72602164c1f0c141028e3eea054c665015e07640548f0707c20fac079871d9d5204ec74e40a98cca02bc0548f9307d61c7a054c665015e0ae40ec801301521c740c487230f6a1b9c13782871332020c0328a1b04620c3c0dc80ca8153012433280af0152062439188db91b626660a0900e91b7286c118826c8f6b4c040a086d28e4707641f083eb01e62662332c66502e602bc15c81d90e3a3c1c74a8359010609cc37393010b263aa420ac06708291c7605782b903b2004c38e8f9306b209cc37393010b261c7e0a08f608e3b0ae40ec938b259a0a1c13786e726024cec0a086d30b263fe411a87128da71bf4807466582e602bc054c0130596032415c81d900fe018433281d10da614d438e8f071e5e3cac1ac819508e602a238ec013059603240e8853502821c8c7c98fb11f5a3d8459f84730a321ea2369c013059601fc38f871d0e463c1c3698f2e8e474b3402482ef04d91c7e8a8835906de2bba332c2b903b20e34178871f1f260d640ca866504e51c7e9c592cd1d8e3c1c11a83568e3b01fc7c98fb10da70d640ca8467015111de1d383a38ad20fc21bcc0ed0bce123a057c0130d8a02ba138c5e50cc1055600f87b4815f02bc76c90a921820aec1d18f75019e055445b906d006e40cc369800104621a54048808f050e09c47e4837921aa109c6d68dab002603a4246848f0bca47721bcc0570802236c86342718da61aac07987cf021604340e9832f0786083c02d90c682ab40cc860819521520d6415d80af1db20e8c7ba80cf006e017403e8dad1b56004c0b981751f9203a438e80710462090c836837902aa0c3c143829f04e225546be93b30d361e54213847721aa47742464155a0663dd40ba8fc900ae08c485490c106b20aec391871f12aa09cc13881d302a90de607490c100ba032416590dd06f21c8c0e8814921ae101486a86690a6a43621bcd0c1032a0aec03e93d306f2156238ec0e9218206541ac82bb019e017403e868b1af21c7439e827304e2075c143906d06f21c8c65a830e996314d40e84723871a1c8a1bcc2cb21ba119c23983788ceb179c24943a399820e8c118801301be02bc76c8dad215240cc6d58ccd0312062c7e480391962430416483930cea0c3a658c0f30da60f8435581d303ae042c836832f196133061d18013015e3b640b98cc0999b02bc76c83a3002633069c5824320d90a8e151818d0cc126a603381ad019522d6281866080031b4c34580710002000c1f046d386b20aec00f8d791352003413943a3802602bc8549033116a0e8c36945b787260b2406f938b00a60a742db43a187420c521d1ced9074606247e480f300720f844d481d303ae1b0483686af00a60a74085832f041e32d612a90da9963014c14e820e93530d640ca815c916b004c05790a9206605cc1d186d3a1821b1616483930aaf068c1c443a39db24e2c836803b01be36b46d582bb06b2155c37392ff00e2035c86a83a31f924dac0288bc30ceb0a8433043a38aae1b9c369803b03ae03cc19a87d50746080c14383bd013a015486340af802602bc45a90331eea08c485481471f9203cc0ba86c521820b241c981a302823fec0c986750d821ed6191815c8d8b05d401f80f305760d640ca87cf02ba074c0eb86c10d8a41b43578d7d009a042c138832f0f6922d605782310026198e072804904d917061bf80ca873f012416480e504a64e2c14e8313014216848e540af802642a481980af07260e7c7ba8141028e3fec7e48663015a17043d9c03f1351198e0ba80f50592039433182bd21ba1ecc8368253062e177486d47b3807e0a3465a4663916e17060ee906c873f0b24072839e8b6f028418a818b07431684330439f80ca068c0edc083019502be8549033002643041ac80af1eea)))) (q (q (ReplayFast.packedGroup 6 0xa1c04e80a102e6112c232913b04071aac35886730daa0ef4101418d82c63844003806d04c205761ee938a821707640858fd6812b07640859150803f000405580af0026007c75b8095208e0b240ae8f6701a6415c1c983bf031a1c721dfc231070241720aec09502ba411a04ac14701563ef404a8f6701a6415c0c6823520521b0c82e418d8e261b7490181411fee03c494d4095819a32d41f0401f800202bc009801f059202541df81471d2a034c7938393031a290c04a43bf812a05743538ccb144208d42db8ec686bb2f0c191c66102c70a8422740958592076405580ad02c6025474e867d01e610941aa829187264de20c6c23107023cb204ac14107260b240ec80a7015a0334030818d04620c3c143826f0dce35f435793010d3622dc079829101a605d401f8323021a19ec04a901d077e496c80b42918dfa3d820c6c0ad15ce236c1918fbb0f6607747fc4163815a03340ae8e9d19961a9c1648393034616dc76382350fb6286c3558ea9095202a20aec0cd00ca020c16481598346032a07dc25904d9007e00f80af000202b40a3813b02b1007e05781d90026000406680ad003e05740b1814101f5054e0ec810a81f703ec0a980d3201e454450d823522aa1b0c841416383b2012439187b50dce09bc14392cd0142062c0b18a1b1331058e118823522aa2bbc841415d9e0e1ec474e415383b20fac0a940fb9f260fac7b0401f803e05cc38f80fb02ba050474a415da716050411a8ec681f707640ac80fb03b24e2c966828704de1b9c98086d30b261f5a07dcf9301f63d820acc1d91e0e3aa407dc3590b264e0c139401f82e6056438f801f27162b7a00fc15902e61c7c00f814101f505660ec8f0702170d643db827281f727545028ae7008a4b3401ac2870fa9007e3328e9c8003000400980af02b20f8c00f8fd1207608f407d801f1fa208f4164903b1ba2373c04180df006a063408593f700e241cc01e886d21f5042e34592e50dfa26a480040fb9f0200dc038868b25ca04ec3494035803e3f4411e903b1ba2373c06f80352716027404f9073050e0a840ea803b27ee1a2c34692e50da21bf41009001065e03ec45a812a803f08f41b9903b05b203cc01c80710d161a3400f9341255e1564054810b021a0ccc3318f81011e0a443768bf7245a0d740ae8163032e12642794663a07608f401c80710d1a4abc2ac80a920e637446e785b68ab308f401c80710d1a1b440b981751f02037c01a938b013a41cc14381d526ad0f8e0ac8001207602bc00990f1057e08f41f683e3200241cc88582550cc60afc11e83e320e6373416c803900e21a2c34692c72682086c0e986951f0205d42ac4695847a00e4038868d255e03cc01a829d2716083c0b9832f0215198e09d8fd08ab346ec04743e383aa2e049fb41598002004c0ac82c91dd603942ac83e307260c3c0a3903b1f02198c1438fd1007e023c34c814126021a4e37e90008cc705d40a38fd08ab315643318eea8ab33bac1f1c2592215056600980011dd602bc0ac823503590566000801302b202ba151c25313210566878903b1dd605640d6c1dd20e5056677582bf03aa086c36e92030b2604ba054c0f308c900060578013015200040ac82a303590e0607693fc854708f406f81591aca001c653868b27ee01c4814803d00724e2c82782a31f79076e82f855b20a5056611e81db02b2064c16480070106037c1c089a913aa350c2db438183220b2415c81d9193e4fda0acc23d02b2076e16482b90726068c3ed868b00e200dc01c8a2315cd056616482b90726068c5cf81a30726037c04182c9000e4fdc0ac80710072032c03389d50b6e4e2c0c48d2482b3037c15c81d900fe0184118938f061e0c5c84d82870bce1774137909903b64272000c0a9000202bc0ac81ad847a1a547b341598572076411e87130db24a544aa869304de01c4143803926d63ef2000c01301d20002048d3a90121000605480af047a00020a9cf610f9e3eea000c0a9015e0ae40ec807f00c2004c1c08001032a06b47c9803700e21a2c3468d7926824abc139826f02a60564146813b012219cc8418fd7084e0e5c08684a5077e332489d41ad832a0ae40d6936b0ab23f5a1eec18b0cc1000605780a90572076400083dd04e60d6435a43dd857201fc03086e712aa4bfc99d93b300e2238c01e803707ba154c7ce91d91f41000600980af01520e041f18007057201fc03080011c2206b42ac8fd700a20274050818d1172287434592c70e7a238c2a983a122ae11c41f7914487430b2c1d04a1d9c22001c038803d10da44ea45cc013015e02a4000908319564fda2acc0390ab1000615c81d900fe01841ac800104e605cc373895527164bfc99d93b327ee01c4471803d07ba154c84591d921210f8e1c683e306ae1ad67c98695806e1566655807087c706841c6806705720f8c34a83570ab2420c9b5828711711a560e0938a8ab30e341a083571fae420c0798039066a4fdc346869102860734957870f22a625dc08784df06a50f8e04182f501950e0615c81d907c6403c1ac800104e605cc37392ff27ee01c47fc803707010f8e15c83ec87034e2c7b041ad850e0a7445c9082815302bc00980a9035a3adc6518381046a07748144381857207641f1819107261c4c16483810db10f8e07280650592068c065808307c63d9a0d6c0e90359) (q (ReplayFast.packedGroup 6 0x16547e74cc981d603747aa4cc18b2a1062047d3a9011d32d604382cf019532c60eb828d274132ae05f85c2994f025c1544ca38562075c144826e993f172c17646ef86d21bba635c37304ce0daa18cc76d0fc61dac3b885ad0b3217dc3354311863202fc1884bc3a35e19aa5cfc4eb0ca12e0623f922095df14449264ae78a82152a56fc49709a212b2525c5410b5e152c2af8a438e7e1df246dc49711b5287624b84d10a2248ec25649a98fba15043bf854a91c3144464b88df8a5a23763bc87e291b7134464b84ad0ea61f7a468c11b0679231628286629173184c45bc123067922ce309833c913f13f4330489189fa12ea43ec0fd02d1185e2d6866c838b21f40e287790ec61d5c45b88e1099e227c46284e90c2e224244fc8b709d6238230bc89f0a22125c90d86170a5521f646888178c4a1cc230bc4cf0c760fcc26645938ee21c72219c2cf07110e7e1d783f0838b01f4040807b038a23141cf85931122140c43e88b911650e7e52588b711c22b7c46d88b2838b0e7c0e28816873f234457388b711c218ac040807b0c2e19842d285a310fa237c46e83c5086507165738a4b11a218940e28891078e26a20e2c07b00fe12ec30e81c50ed619e450e839f0525185e5258617148612ec1e3889095cf13f42c9889095bf2244530c4bb0c2248d2525c8d10776290e46e854307d6288e2a4877b0f25236e03e808111b60d724d4c9d51351288631389d50965287603d807f052607cc907443388fa10ca1ecc6ed086d0f3e1e7801d07b1286e2408a058e5e1a1c2ea443388661bb41f549d981c20282220c44107520f424eac7570e6126661e3854891b7236c4ea87688b272664462859309fe1da443e8753078626a24ccc07d010226641ae88b293ab1d4c4d4d21b113d266645987690ea6137424c84ab11b70f1c46848b988f61b4c3b584358e9210d245bc68509b6227a45ac749086d21b6287852c8d0b1a14412c7bd24851f6e19283708faf1d443bf85490bfa12aa3eac51909f51f3e3a884aa8f6f0dd41b047b5864a0cfa33ec09b0cf91ece192833c8f6349443a2859c8f3f0c242f54747a3720a4a39ec72f0e671dc42cf4723899e14f238fc4ad0eae1f14322471d8b5a1672376c7450e8d1b9e3a885110dab1dd429546d38a1e13da0e2c07d010212540e246c589321ad63b486b18ea612b2355c4df24851a6e16783868d2b1b3432a469389be12ac1dd867d88be11d4297467b85e6512a339c6050cc1071627c88b2836f07140db80ca8ccb049c19f4663823a12f22f2c10902f516de37982928b2701f404084fd11660d744484559a4a20c745fb83628953494c3224465864a0daa227c3030bd9109618e83628843078413f43eb810201fc1d943e5824e0d021f1c7bf0f250f8617d8394878311fc21a43bf80fa01ec0bc43bd8eea14b21d9c5430b3d0e7e0fe882486bb126427c434f810211b439e43238106037406542a380aa027a150d3dd253e0ea48f6429d81d632c2101c0d7019e03547c641ad834a10820c6c05f09961e7c3998130831718bc10a416382c6448c201911682c70fdc1fe911c82bb3ec42ad8fa082ab012404f41538b4a1172097c25527a1043e082832502d103ee072804f01f502de07e819f02fe05a2057c21104260c9c19e40a98512075c4ec401f8a064732009c5050cc1001e1d983b10c3d000600980af0002033405680ab000e373c6e8801f1dd6035c06791051f02054c81d8dd11b9e02a405b907281533f446e88dcf021e0b241c981a32216179c18a82a1015247740b981d0821f08dc0ea8fd1007203cc878810b20020cd410d86d90dba4abc387810f069e13840a191068217164c95b821a806b08d40ea821a803f051c0578001000e007c7c080d3220a042c81d80ab00263f440ba803505920e4c0d181ad015303cc05481550d55042e11a83c0806b001c81d8001015a02bc009812f21e2164c35d9295043607541519072803f051c00980af00020334003801f207637446e780ad1fa2042c1cf9073008a0cd401a817301521aac97286fd025d00d60ea8141259a400414380350df9007e0248dd11b9e08c411a907322164e2c14e801f0dca062c0e083190142178c22a410ba1e23f440858173054641cc0ea80a904364b1c355410b82824e2c966900120e60a1c2c981d5008a0cd401ac2010daa1aea00fc04902c60572003c001015602b406680af0026007c00380d7019e00d46b290571ece042c7de815380a20d72085c23d000e07640538ff70e261b644aa826f050e042c0c58d6518d64172085c09d0286015482c8403209d02de9c5805303160c8a053c0f10e26010e95b929a806b000400f80cf01ae02b406680af002600d40218fa8812b08f4389404380863e4c1648393012a08c41c08fae812b010c7c98ae707260b240a18fab1f5e100c1fe85e71f3a3e8418a91d9050e154c3c74043847a054a01ac001003e035c06680af006a08f402881890276027c1f28042806b004c362801f015e08f4000801f01ae001c05380ad019a02bc0098095021603cc01c81531c22063401a805321061f5414380b707ba17940e08318806b384405680cd02c60f749c5809d006a420a0c6c03903b201840c6805300aa420c89d83350faa0a1c05b81730406119205bce11000e028c22680b6831b00e40ec8061031a095484183350faa) (ReplayFast.packedGroup 6 0x21fe32f8a60904f18a4722887e8e8f18a403d807f03fa1d1a411c823104e1894722d28f07d539061f587970e971d2c1e284369c7b15046c84e3b8b06211a71bc2c7045938ce0ef822a9c5b186c2bc47c78f8e0882714c32506d9389e12393a29b4f07646d34de18792334a400c4fd09791abe1fd86ae8f17200479a878b1e7520066f088009c3f042446d408f806e023a70ac1d5057e086a0aac0db02a9373612a829711fb078410948f78c6646c433548eb86e20e2a37ac1e70de9023e067808f00e123a647488eb11ee07ec47e48eb83ee07e448348e991d223c40fe88ea8a0314046e64e13807203540384e1183be08ba44cc0550139222e00e91f8910b226444584d91109226626f84d51131383628184c09c0f0fcc7994e038302027a6ffc49909551f3e24c87ce832f07540cb4dfb8f7a1d4490d4df7a48e14ba6f8c62d09d914de29b866096cb01ec0408f748d83066c5b246afa2da10048c0410d807e05d4086406f8d5e1b02023c04700dd1aa603d82b301a21aa26f7c28f012537b62d7855c9bd745b420191849bcf0fdc1fe91769bc738fc2008e249bc30ff41fd918c8f5f07643d748e38572238a6edc6d10ded375679283f51e3137461fa8ef4801f003c1f34dcd8b4619820cbc233032d371e31683d4919f506434f480782e21a9a216cf27085a3a5a400d181080a46123fecdc71dc115ee31791ca8aef15ec30785768ff7169404d845e8847064c21147f783fa154233ac8cf0cea1fdc2c287f99baa21223fbcdcd09d21fdc6e684e9119e19d4035806900ca009400a8849107a2104240885f0afe215442783d507be0f1c6ed8f0e8fef233c6e684cf0cea1fec3fb88070ffa1fe44008dbf878e125c6df924c919f19d44678dd09bbf15042a44ddb847a43126ecc63b2665201e2c1857f100d3756240885e9ba301ac032918707f63cfa6e6cdcd0cea01ac03288cf1e720fec8c148078902201a6e7c4970955373633a88cf108210143b0c06b00ce019479c8ead09923c8a33ac76100d6019c03288cf0cea3ce47568f230992210233ac761246a1d84467863f0ca219d43f985851b9e215233ac0bb00d208f412290e10cea42e2467c0c50a49223e11192b70261202687491870ab646523b0cdcd119e0314035806900ca14946e785850ec2438476f90d30bce42e4122888e8ec3233c6e680c50a4a373c2c28553099e374440485e709d21d826e8c06b00ca3ccc8bf823d111d373e2a980c7017601ac03484930b8a43848bf855b231d373646780c5017601ac0328025002a13a42928dcd09263ccc8bf83d507ee45c26e6c57f10a9233e27484cf108e233c42a4dcb8cde1f263e487e29b8f08cc77f4dc3852e0c3a6dfd2270955233e42488411b7e20f2447c3df0ff11d86012801507aa01943b0888f119e20041e38239047a3bca3b0c0650ec2156c1ef87f9047208f478047619b861fe43fb87fd092e0f1c92684070e721d826e1c06b00ca08e411e8ef48dab360c36a46038c7a180c9264dbf892e4934295875b0ee5326e1ef83c722cd202605d88088317062c155419785661eba037c0d3032e05d42778c9b00de057a6dec1d5058208726dcc5050975057e079817502bd07a60f482269b6302748e580a09b5b064c07a81309b57017c0cd92d69b5303740c0809c9b4f0ae41114da3820604e26cfc62f23d536763b8876a9b33194c3304d97878e36562a185489b230f142a44d89834632d26c3c50f1b0e17f42fc8599251a19aa6c3c50f0632218a6c1c4dd078e1f5a253c5fd094e153a6bfc74b0f0935de046872f0e9210e2511c5ad0a86288c2cc48638a1e13ca42bc5a501360aa2429c055014920ee290885710a6218c2a08083010e2b9c2a481f3055616941e2883a90c7148443188571aee1dfc3d180c301820e2c6bec39505b2173a431cd3310c535e63bd87a49aef16ac42e4d718a864b9a6b7c083010e0bec10482a48a4314844184d6d8a6a12326b4c1470681266629f89989a9f11f42e6484d8a8218948e148478c7e192a404c5db09251fae23d852a8a431fac4238d4f02ae213406080850a42210c9d2850d0eda35b439847eb908e071c3f58d69101135ae27592349ad3055c0608087010a210c2938519207a09ac42e4d4189fe35026b2d1af0cd9357e2fe8341020e12c26aec3c90a91356e0f991fc9aab1d5c2554d538a0e116a6a8c3090be1353e0e087ea9a9b0c241c583949a930f1c2554d418b423502382c74d0e0934ce0418087060634ca6a2c107031d350e32a86cd02f535060448083090a116a69dc41109e534e624c84ac8eb310442cf47078e0e1d6269bc03700e1158e2b1861e9a6b1cbc34385cc9a67168c1544d3184d60d8c2cd8d2f8ee21c5a696c08d1ed1349e397874d0a913496531866c8ba31cbc34385d09a3f150c2a54d1d84120aaa68dc4991a33143c8e44d178a1e13d268ac027018204e2689c4991a231ac43e84d0d93aa12aa685c3bb23f9341e16681e70451340602a80a0935b26ec1e289ac99f717dc2fe84cc99f309ac03b41ed83da07bc30f43bda34e13642868767077933d60ef824b045133c6236839d0ab60f9a676c11f068133ae31c866c99c703a40ac4cdf81d20694065427d858a0a5c0f0827c99b7336c77f823d2175336e11c82451dc11f663ec87ba99af0f1c8fe4cd38a86153a666cfd31faa))) (q (ReplayFast.packedGroup 6 0x1d9417f8adf253e00bc00e812b0752249c3148267081a3cbc5b283431319249e493834313212b7e133840d19c629e41338eff14e904b613c929f003a3cac763829b042a04b494f83a9004a194c22f848915bd04b621e85ed0be216040964ec7a53e3cac01282ad012e110c76346cb8d963cb2797c62916ca2bfa763c65315bf19846c48ec68d9704240be86cb0ea62b7c1a28b369e5b24fc4ac83bd12693cae94f802f1d6d3c761a28bb49e0f48ac3224bb397662ed277fc5430b3e1e4c77bc77b1b2d2ece5b28bb297af48b43b94927924e2f445eb8bb517920424775c50f078e3f7a770c34912ed1d9624282a08bcb249c5e88bb517921b4c3b285e48e67150c399876a8c3f09dc329808906064a7c012802f076a0edc1d48eb71dc23bac32e843d0bda17c46ac83650c3e159c0964eeb8ca6198422f860b091217041b64ee18ca6022404b8443019619841bf8ec78c160db275bc19f02d506de16781b696d30d145b44eada86e0e52754c023018e0a12395c72b0721394672883d89cb339646114e9d87be157272ac5ad11ed1ec65b28e550f613a160848ade9cfb0f1c90d4e7b8eae1f149214e75926a314c6208c4f021216bc2408fec9ce347e42be4077863a01da735cb65101a3232733cb65101a308272dcb65101a312a72cc3451765387e31481091a2137b61a28926977b37b470f89170212236c1a28bbc9c3f254470f8c4c92372c947208e591236042446d8345177d39664ac8e1f18a939562d68ad092b7256c0848c2e9ca31e0c3c94e4d8c46189c5544e458b5e33aa2c9cb650e5e164c63b4e4198fe37be1a28bd09bdb31e46f5c345179d0d8e32a872f0e361dc41b14de793760d1c6114dcd96ca20345ec4db185c628126c3c3c719a535ce3a88791095617f42cf4d6789021752600cd6316ca135c6004d6389ae30126acc3030729355e0f382cd0509350e1e3854e8ab318a42ac8b7499c72a845528c9f8c4a2d962a1873c94c3189c0848d42904b0b442e143638b3e17fc2a1836314fd208e26f84d1156d20669228824901b4a3c38e43e3a486150c1f1859e8fff194c6d841af835e04e21f6c23d07d9062e32d818a8ff718e46f647ef81b2327a053c199014d042e15f810a8a3b0acc28e46af88ea1aba086c0f302191f560208dee8d53018435447959bce37aa3a3c5ad1b0d1bc61648ce2825f03b409746ef893e1f5236fc05b1b9916de28387fa853b069414e4597819e1e5221ac07d0102359c9088d6300fe35649d68d57262e35cc30a860d1ca10c2e329816f005e4af494f81a90021076e024859682bb0b3436f40a3a20243f41fb8eec80f310d441186f11c9a16dc0518e5902ba01ec0408fad1046197c32d865703b601e46348fae83b701ec03f80811f02168c37a80bf04fe006c0f08f6f0e8e0c2c0ed415d8b4601f403d80811ece01fc7c08fad006209fc37782d11f2619a47d8407980f602047d4815d1f42168c03f8f81104601e47b7821103c21fbc13f82d1058a17ba03cc06b00f601fc0408f810b4601f47b3874700f23ec43f785ef286e06a43348f928fdf16041f8415d80f601fc0408f810b461bd4411815d1ede078410b804d07f63a520aec3db16ca168c040807b0e8e0fec74a806500f205740e285810aed01e603e807b01023d9c03f8f8100f20b440cf80ca8e8f1ffc3f743d98a8a167a051c823086a396406e80a284bf17f427c40a38de229843a384270b4e1d1c32f865b0cae109c051807d010201fc12f81812075097e21380a100a6012400d80a30dea09fc14182cf05a20b1440687ff0fde0f64634825e87b3109c05180a100a601444068d010bde0f64260861d03020db2406c07d0102060481443d9810201ec03f87ff0fde16040e28545101a0f642cf48138142007420f480d901a0f0c446480d83fa20323ffc1fb03ee204a378c747010201ec03f86f08b6f10d44118747010201ec03f85b70de3206437888d28b6f208c21a862900f601fc72c87ff1c8a07cc32a85b71c81391603f808120e601ec7c086290e8e39142138e5b014a014472a4e5b810201fc03e903b00f63e040c28e55866a3f423ffce59104610d472686291c8a020403d86f50ffe02fc13f801b006207840ed85e301be3eba0edc08100f6076c5b28f6f1f1608cc3f780e304be16042eb81c507e205720edc747084e01f404080db014a060481990291cb61fbc12f85810bae07141f881da8fff208c3148747086a391437a8e591c9a109c040807b0ffe39ac73382111caa3eba735c07b0102178c7d74e6780f602047b7807d1ece06ac5b280791f1608cc3f78e5504be019472e8d6d0bdd397616880ca9cab01ec04085810bae07142da8fb08fff1bd43a3842700fa020405180a100360124029827f058a060481990291cb61fbc314808100fe097c2c08e5503891fbe3ff81fd0fdd396e72d8ec7047641e272dc233046e3bda72cc8230e8e109c9ee4e558a8a1cf2728c55b0afa0712726c6290e8e391421385a69c8b168c72288d49c831d1c040807b14c239044094a618e8e020403d85a31c82235240cc8e50b462062406c3c9101910d641187470c52020403d872f086a11f43a3487b8c521cba3dcc3c90e971ee421b46f183fa0a4c3a586f08e8f1d1c314887b0b422354469928f010201fc38e482783f6152a3a3c7470c52209c2d28e451031) (q (ReplayFast.packedGroup 6 0x22b42fa495396ca319a4a6c12d0d6b09dc35a47338c520d145d9467d84ee099c20687330cfa25344a98791125a1e8c550892f154d254e2cf85430e3a2b424a6cabb1582252e38e8935925e1d143d0492d8932026c2838089081a1e4c3cb87530eda0d740a8818f020e12c41dd85b7253e0094496492f8b5a288c2e683bb08ea16da496c0eb120f06cc065473384ce19f453685070ca62e142068733090a16dc29e83bb099e35cc3de92431dfe2b4a399c5070ca62e1404d840d120e12643998693158a150c2cf87970eda13cc491c51915591cce56987331595241e2838653170a103455d8ac315721c5e2a184df1fc11ad6329850701124a7c01283a90b6e1224065866102ce182c0d1836c8cfb2afc33e8aa48be72afc2f98aa48d2712642838f690ed21d9c3a987750d2519f63298507081a2e140e185f395b6141c5638f2d09be3da41dd87670eea19f2212cabf16ca2aea1b1c4ff170904b60968267081a0d8c2f984250d6a18a45b2880d1842253c4cd8b948d6b18a4133840d0ab32d944068c64884b04b41b1840d0d6a109449784990c52494491684f30a3224d2212c267081a10943148b751f922e4a212c157084a1c643b6835d0ab11ad6096836304ce2e1c49f8c0d0212318c18e86290fa249443818bf7066e32740fd837306ea275c1f08bc88be718a47318d572422099c20685f316ca241c35a8b73125a055c21287170ee20f6460e85770b0215fc6f346b58be61034133862916ca241c7318d572422126435a8921063a248c4a585770b0215fc478834712a1248e2a286391ca11ad620682670c522d94084899b0932398c2068923172e1ad45c58485089e0d145b3492384ce1034485857f1722151431c85b51f560f62483cea9181624ec084890718ce17d61a285f5178d241e5c1831d04ce103448585850afe274c63085450c7216d41ec87930e061e0419b88f3846a157a2f9c267081a17cc4798b75125e055c21287190eda1bbc60248f38be6398c133840d11e6241c4ac8923089e37b2491c48515be251a483c40d0212266c5d08b9316d2113c242843b253e2e34017801d0a1e0f1c0958fde91e712643148267081a242c2c2857f120e23cc4a6892312a607ec1e3831d0a8218e4952854e920f126408489071337055c1ae92310849241e4838b929217398c2f582c50d89241e2c2857f13362e640fd8541078e153c25888a18eae1e122f9cea91aae099c5c3893f181a318c08485f318de1bfe1a28bc90beb0c0c1ca81c91b1117ce18e85f30dfe2fdc64e837306ea35645e445f3866e07cc0fd89d705fe161412e4363825a0d8a12fc25f0be617d42cf8d9d09f1097e928873d245a097a1b1c267081a338c3139251245a22845b2836314fe2aec0ab890691432a0455f890b02ae0d72362c28500624a7a26aca9d17fa2a921f1c345179109e60758492825b09e4096840d04ce0f8c27f86530cc2188430586c511421354310880c89ab099c7358e6704ce3f4c0848b6509aa319424c8e7b0959135626a8e5a9143099c4508c2d068a07345d948a1956622844a68c6d1d8e490a636c4d51269228627f810918da12643e892510ea648b4256835d099e13540a8853d11420db42438d8898db206426a8c36956731bc24c9251245a13cc28c8c548d8b1ec456d8aa50d6318cc25484d515650f8e63686291fb6399c31485930d8a1ac47f184df0e8e0f8c49d4fe38e8e2502358c629021239ac39e87d109be17f435846c59fa618a40848e6b16ca137c3628c649fb718a47ed8c17185a206426c8c049fb718a47ed8c7f103213546204fdb8c523f547ebc4df10313f567dd8c6e8d6b3da424c84df0d6931b67ea8c6d1fae2b1456583e309aa2ab27ebcfd71fb6137c1f1874715753f862cf87930f7e490a7edc74715853f5e5608ad10e671ccc7b44fd595b62afc5638adf15493f4e3148b65129d3f462a08d269f9f1374362c6c51ed13f261e38109093227542584fc3890237da7dec6271f7747147b44faf86360db27d5c7930ea61e0425884ad07ea15727d4cd9d1ed13e763c88f8b8f461732775c4810b9939d65638ad9154a2afc56a850f1ed24e1463dc6390b5e19aa636ca9d17fb2a9c3a38a9e8f333e74615437f81da0c5a13cd29f076e04b4412862b04f209dc32992110cc213fc221843d06fe1e6450d8651045e0534131829704c1286e31f85728f334a7c017801d02560ea44128267081a160c6368f8b17fa0b643cc8c7b18ea305c4a38c7d078e16bc0848fe08f3318a450d879897fb10341338825253e00bc00e812b0b0631b415681f317f931b67d486290b2618a45b28e67101a3194642894f0a1e16d40848ff297fb4a7c017801d025620947c58bfd180331d466b8c1697fb18a44128267081a31b46008bfd249131b673a895789ba144431492488f3332246158c6d12ae3baa1bfc37f253e007413c82150f320ab27d4cce30c4e1ec27cec5af1849255e4ab810918550dfe94f802506fe0c040dc943686ff4a7c012839506fe072465a4f8d8b5a16d46134bfd8a1e14445fe4f8b95b22b5455f8ac70b5e143c240918e9edf0d0c4f64f698932218a56fc49910c6137c56f4f2f895613341f9852a9e5b2afc5638adb0932137c431922f09553cae28c8c3e9e0f0f7c8c14ec7878e1f5c3de4adf8c663c1a493c05b07a904b630f812d0532) (ReplayFast.packedGroup 6 0xcdc2ff854a8863266c3c241ff8792189c948872f16ca16e43a687491bc210dc21881ff1962034c41b4bd18a2219aa5e7c5450b6a3a725e3c8470b8d2f161848394977b138c40c4bbba76217c23b1c7790ec61d5c31d84970a223cba484caa50b3224242d4857f0bd12ed63138d0c928b150c2bf854b128a1df43a28aa497670c242f6417782ee1952391c4850e452e66242853c94ff189c53f4b69811a2da25cac74d1b292e4e23a85a90bd12e463148ab2971b150c0fe854a814b014c0524b8794122acc590495392a61f425bac6130c952da631387b896cf16143254ad58c4e2ace0fe8d70944f0d145134aa58a8a16d42cc4a958a86349a544c62714033bdc3e846cd8caa05440bbc6cd02ed1d2e3138a01159e2a541e4808d0e952a16029809e8ab32ca42ac8a6c95030d1448f46b18c4e1ac456d49a7868e269a53fc4e110312986070809e934b0f244d249d789be189c40c49a58a9246f4921499b8eae12ca4ccc5b52521254e3bd8d90925f48cc549491b8afe286a489cc7309a2311a3d8c2ff0be11e4e63c84d1189917961e48dce8b27134413bc5112491078e1a189e482f301dc406817908860aa415582f305fe09dc1c481a9253e078c4a5427786d60cac13b821482f301dc6c6808902f212146cc89530c161e4c1b543bd90322eda0bcc653170a10340bc8b1f163a2ca41de8b1a82f301dc2c9929f07521ec422f808b0ca62e14406840d0c4e05e42f2891b12260dcc0d48371063624bc4cc8499177a150c8e18633169926661a28c5e92a7067c0d1836e8f630074018843f0f620aa417f818a9237117c045891306e6246a49ac4971865246e313873124a21db48d78f69192e2caa489c36f02a2189c53087310eda0d7448946cb8b524a422f2c0770ca62e1440685e506e6246a2f2c653170a203494f83a9081a0dac1b7860b02a21ec422f8e4101161b2c2f241798ca62e1403b840d02f20dcc4a98acb157224d455649538c4e1cc43b68f6914e105e694f83a9081a0dac1b7860b02a21ec422f808b0c4e195439886cd0eda0d740bc89028b2701dc2c983710c16366249ac519241924be5e2867d177522b62879332901b194c18182a70552110c405929f0c1600bc1b8836b035205aa3d8c653087e09c415447938cf61e4c16b85ec8f2719ec65380ca8edf3d947b686691ed51cce26d86448d8b18fc2be46ab8a3213ca33ec63b0a324cca2fac52d243a19122c9c3e302d513562888c3284ef007494f42758f261dec6ca412d8c46189456940b589c6136c620407784ce10340968277016a07040e1807704ea1aac20684d484eb099c2068aa516ea2ed460b8c0d180a469c3b7871b06ea327203bc1c3038209d403b809b0a0e17cc1f18383031e041c133840d0c4e20343138b651b9a164c72d8b9506ea236a1f1c02f253d01de04d80770382070c206892f07c517ce06486c4884b189c7eb8c5a80ef398c0e0862704ce10945d0807717c1109604d8507170a10940a8813c870f0b3c0d48386884b063c0a392ad0d721af4334847880ef0dd403b42758386189c7318d572422099c20687b1157e17cc5638acf1cea3da431f87690afa1dec4cc40b584ee04b4133840d038202d421287330c52099c2068275115a30b2212c267081a338a05ac12d04ee070c0e0867d016a17d4212490b868a0d1c4d245f58c4e026c133840d0bea1a4c5b2899a884b103413381c30cfa189c05a8507038210945b282751f7a31e213ac09b0a0e022413a442584ce10342128b651cc6099c206895317062e141ba890b1c4615fc496c5b518c110961338b65178d02d604d81c30cfa099c20680b5084a1a4c77f8ac48dff1a4c54244258c4e099c2068424816b070c33e86270382099c20686ff125a3bfc0e1850714fe2b4c5628375170a143c70e890b059e02d2496c267150a3da43b58a870ee20eca37fc267084919f649681c10136103433e86ff125f0d143498bd08dff363437f467d8382141c497867d01360704497850704ce0224206893504eb2e144858585016a09d494f939f1297007410a40b581360a1405a801b0062179c1ea85b6926b2e8463f83751ed248c464e467d9cc6355c9088be117a22e14287890b1d0219f42bf8bdc925f31bc5e4890b0b0a0d0c4eb492d8382026c2068a8115120dd449687650be524b655f8e631aae141c9088b851216388c2bf8ad526e619f6724855b1b6909de0968267081a19f44a68ab304ee1aae3148e668ab30d1457b42778d562d9c559867d04ee099c2068559125a1c74206834516d11efe1a28afe8e2f0d145e346ab96ce2acc13b8267081a071c35582670e2e1efc3a3871d126a304a3dfc267184230641d987970eda469c6034717981e252c60546ab838e026c20686ab125a0ecc38e869318ed1aae38b871d0f261e443df87a3125e1aac62b471798ca1c5c62e4b67956619f43148267081a2d9c7334b6987662f622acc6290ab1254e314895296cf2acc13b82670ca6141c5c2840d16ce24b42cf85430e3a32325b3c6530a0e2e142068c67129631c2559c67d1566070478e867d1566070404d840d16ce1a4c0e18dee96cf2acc33e81c107c52ace33e86530a0e2acc5b38b8518592d9e2068fbd03861264314840d24a248b4279851918812ace2838b8518dd266e1a281c3179d22b65b28c228beb18a4133840d16ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48f46ff45e98c7614442f44bff8a2231ea3d5c7790f552fe61e18bb497d3068c219c37108660db25f0c5ad0fa52f763ee867097b707844ed4bd784ce2f825e6c49909e92f1e24c8d16978725bc1a48a68977b0b745024bb186560daa5d4c4dd16992e9e2718bb0974b2e9456584dd15512e9627184e1153d2e562708b1e971b28045c3c345068e260213dc497176907c65c684dd09c62e1a011c02303e209ec0654b8d972a13845c64b9597fe136c60d4b9380ce01940a74b8d89a631125c3c4d718112da60df8d01031d2b7e27184d7156d2b6631b8a6e958714ac5eb84f6957f15e42b982250b852a96093833c92cf10444b34aa38a22143c555494988222522544ca9715822b64541c411089d2996042808706dd293e52793a514910cb6195832d006529560428083031d28064ca8343160d276e162827e93af18dc59649a7a4a248b48d9474788221d1a4d2c4e90ca124162828904933318fc92b49758bf20dcc2cd84f504ce28024b3c47b231125662888bb8929b125425d4863969a0d1457e459fa3f215e2227d251245a1cbc3b8850f0da6218c0a885fd0bf2167c9998267089d252624f8519063213ca27cc15109f119b638e866d04ce0dcc50089488d57127c355494996721bbc596490589d22412336c5ad0b3217dc33649478b06192a149c6290fa21cbc3818679066e0a4c0458d44928b160c374493f8ea61e9249dc3df0ff5246e2a08ae70efa1d348d7873f0f8631ec3fd84c50c69244e92886390b5e14445e1490b899a1d7c3b44909a2e245fc1fb8f32920b047426149038b422e1247dc5a31b3106de0fe81b689ab143c26a48e983fa07ec4b3480d8a32143c622407780ee4f723ffc34713191cf6271854b0c0346f432241798c0205e2391c2670e791b2e26792548c3f0544227c37306dd01de03b83b38c5a16842818d9883ff146461e41cf89b630f20dbc7d102f31c0c3bd83370a9e0eec08384c080ef06dc59281cf07664f742d080770c5605e46cc41cf836e01dc55086252422103494f83b7039e1b2c48d41cf836e2a845518625081a266203bc07727ba073c0ff83b3836e113a0ffc5a103fe187c40641ff860616841d941cfa7ba168403b81b71c9a2aa40ff81cf177a2a7a0ffc5a1060607fa227c629170d0ef62d1844e80ef23ec39181b70ffe23a403b890309fe14f426786290779240e5d285430c52254a03bc8e911f61c8c3ff890327ba18a40db872f00ee1d345c68a3a92070d143ff40778b4201da47dc1b70ffe23ec0db8af691f718a420683451822306c398876d234e3022474c1b71cb21ffe0db8a6c8e97125c38bc3c70d251ac66aa8784884b125c61d41b7836e16849ee436383fa47f20dbc1b7084a194c1b141b7836e109431586b1081a1c5c3b293dc8e2f189c4a38fbb127d109635881b7084a29fc0e18958884b06dc206842514fe3ef463f45e98cd62e4c2954425884a31ba0f1c4dd1a9106de0db86b10ca61c5c1b1862b0ca64f743b281e3087a2e120f1c40d0ffe150c47d81e30bd22eec5e341e38a86189c2c288e9128a152c3be874b03c523ee48289031f5224223ffc62712863eec49d47658ca6472a38bc1b70c5636649ee81798a0e05e2150c4990c4e34620e7c1c7039d078e47d8ab3127506de38b81e327ba12146c68089253e0a8400e80dd0ffe36a404e860b06e206dc1b6471783c64f74242807780ee05e42db809b0752249c15546ff8b6a18e433546b589322ed20f1c627081a078c35a8a7f17b61bfc8e28f6916991bfe3138ab3149d1ad653e8a89081a2aec56f8ac48d272e543aa84aa83c7078c18181ff27b90ece35a885683ff05e403b885683c71ac41d981ff0d261bfc4a48bd3129a215c17f81e28dff10340bc80770136215c15582ff03e61d9437f8f690ed21dec6c346ff979a0d0c4ed46938d2605e403b885705fe0d144d34693881a05e403b809b10ae1a4c17f890a83ff0a1c1aa840d0dfe1c5c63c81ff17e11c5e14386270e2e3eec0ff8bee8e2f189c6338d1b17e91bfe14383550dfe1c5c24c8deb068a244c5d4471797d207fc62b46ff8c4e137c7dd87170a860d144d28ba6876710341d986ff15863ef456546ff881a05e403b809b10ae0bfc4ba86931dc21bfa4baca83069225d21d9c40d13ae2b4c54c8ac31596126441183b293af275c5628a8f15721264489c4e107670f2425587550e9a1d243b88de1086e0ecc0f9808b04ce0aaa3a5d22d1ed11c8e24293dc8d6305cc4898aa50ca61ac4391929f006200bc00e821702564a7c1d48109242210341b18b510e96189c0fe87d11f823efc3818753066e18041fa84ac8e9704245268fcf14a90d8e1b193dc8e470424313840d14fe29946458c6f16d212643e88fd517f21d4c63f84ad09fe1c8a358c627081a2afc3a59251245a3da456383630d612a960b9817927b928060a8836e922729fc9ee8bdd0212189c329891309fe121429e84cf06c628043138d1318cd244e08486271402189c908840d17b64a7c1db87d124a21d4c3a28aa5181a16a42cc85fd095a133c3248912981b246c6308fcf18e52f6e3138c791f76319a3b2cf6f17b5073e94f801d0eca073c04e4bfd8c0a18242b94b9989fe2e625f0c31b06e12f763138a010c4e1034928922d157612642798519155d2f662658f5896cb0d14503499b8e5e1f443a68703106f) (ReplayFast.packedGroup 6 0xa0403b8179036e2a940bc8077036e05e403b8b210f9a2cea140c325036f1efc53a407782f201dc5aa4179836e2d240bc8b91036e283a0bcc1b702f20c9453941b782f218741408505036e133c33141b7852606dc03b8b5e850306dc379828109be2c92140c6850de506de0e082810a0a06dc2a181790636187433c85b916c919e60db8179064a01dc56f873c85030a040db867916c90a060db8179064a01dc1408aa30c4a49220dbc077143201dc312817906360c942a186f30c3a29f428281b68b7318940db4179838220640bc80771c8224bc40c8179144e24bc40c81fd068a467431985b8925f01dc0bc8b4c903305e44ac8819154a2b1a40cc81902f225d4497895902f225d440c8ab90c4a2ab424f85191caa2b241d991c9151d25d6552895991a205e454f8a7f103125361dd894c925f136c55648df8796130240cc17900ee206456548238062084a40ccaa50de505e60bc84e3103119e6319867890330a4c0bc473d95b2495233cc54303fa1cf2149c62510310a0626c8823153505e646f86f30a0a01dc468862505021f44928922d0a1e19e4133829302a2293c27a81fd092a17f40bc42938c4a49143ee836d06e619f43378a490bf60a4a140c62515b62adc2a187310eda0a048d348df80ee2d0a3fbccd308221df491684f68f43081410580328de701dc5aa86f300ee2862379c6f30fbe01dc5af8ad500ee29f2379c07714761f7c5548b91185919ae57d834514e109d613a81188b7319148de8d1e81ff2284669407780ee03fc5a2431f9aca1e8207fc077169201dc07f924116720d540b9838d0a8618945969251245a46bc31d849f0a3219f48e18a730cd613d418f85b9276919b631d849f0a324e1c33740ff80ee189407f8b3924a248b45878b2d08221aaa07fc0772482141c329890315fa283c3128b4b0e6249443b691af0e8a19b407f81fd14e51b560448e188ce3137436a461f8e761e1203bc1c100ed174646f866e889f141c48142958d0e3baa04cc119251a19c203bc099052a147c59d924109aa2c442278629159e10443a38e5700ee2b42227ca8316a10a5604c82952482113c2e8453f878a1fda227c625089e2a0c599862524a248b492287dd0a1e18ec64b861f234e4e9433583730dea0a040a885a90a7e15041b68b5d16ae184c2bf8574889f18942878b150a86113c1408a2b0c4a49143ee8b150dfe2acc4974281a4a248b492287dd0c76325c9d286f3050124be4978a888de70dcc0a88fae8ba3490404c8a0d161a2cfc312872f0e9a174458e890507762a522e8cde103fa2aac2688a8c87430f1c5da429581320e8414a85d08cf3143c1b5837106e6054499985f909e90a5633c8295142919e631282df052a1bcc58a461fa74a187c64b45d181320e8431286790ba2293233cc62505be19e45f586f388fe281233cc6250ba349143d185ad1dd50e86312895914c617243128295177e2eac922877509ae14aa14ac625248a49443ee922d0e8a143c2a185ad0ce225d433540ff881a0b7c31286550de60a54045919b0e5e1d346698595077631e42e840998ca6141c48180ff16a603fc3298507120602640a892410742135433c8c4914d22aba33cc63b274a1db43f187310cd618a42d68ace874313546318c33157616b431d86290fa503fe04c81510ca6141c4818625074203fc5dc8b41238a4e945e384f5180e125467140ff8cf203fc4ff8bc9141527fe07f8625147a27fc52646798c4a141c33c850f248a49443ee922d274a2f1c27a84950bf2338c33585ad180919e692086250a0e49143ee8679165618ec33585ad167d19e6312872f0cf21d3416f8511154630dc0fe85ad052a334c94885d101160eec2068c78874318945438bc107422f2a543c62512b2298c928922d274a13d45e3849519c62eba531ca63150d2f2631d93a50eda1f8c33585ad14292ee6287851118712a1e5dc8bc90c7616b433543a1a38a4e9204cc6530a0e240c04c862b0a3e490426a83a116a229a631484d514d249143ee866b0b5a2d4a534c63b165d27fe31d8be08743141c54389ff155e2b44567863b05be16b433587dd248a37f473f81bf0741285e3128a948133147c53486250a0e194c481809906e60db41b7831b04ce1cbc3b88293142a285c2d681188133147c3128bdd0132344c6ec8b3297bb03fc999863b141503fe28780fe813329a42838625013249040fe8ca70656085c689908706ca41dc68b844f248a16545ee4d178c4a37645954d138a1e34362888b2a9a031f74658c625248929a69208aa30ca6141c4818d0106e60db41b7832b04fe0b141688a6914f232c44fd4d01a482340455186252665340631d8a6e852707f41494ce3823a13a425e49598a1e2562658ca7b0b5a0b7c89b41198a86166a04cc1190132063a653c1b30865327626e83c71bfd32366bc85d48dab120436a4c7988ea115a638c4811b063e2a637c4dd078e12643494c6d89ba1c5a546cabb15562a341e4827a98cb18946b84c619142154262dc62723f6378245ac8b50ed52f7e16a81e897572f7c23f8baa989b0d244c147ab8f5614aa60dc26708c91f7e19288d08ba30b7c2e845e98eea1f742f447cd8a1e126419284df18361da43ef8bc70f9a05441b98e2898371d4c60d84ac979b47145e64c1da45a13d2373c4dd0dce486a60dc107067930361e1847b09ba)) (q (ReplayFast.packedGroup 6 0x3e2e1fd8e4a9be318ac6f84f718c5e29ba7b7c5dd0b2135fe1fd8e42958b0d1c53949fd81ae03546fa40f181e204ca4bbc62b0c5e2802474c977158a07e44fe41f791d229440fb89dc887310e46bf85509edb18bc026821503c2084432d81db03ba0aa27b5c5e70b213da621f80e1091d3d9671a805b1dc13d8e6c283fb1b153cbe20184051c55381616082b31c093cb60ea82b304393c7604b82ac9dff112c1e74ef788960a8a5d2c62b166e13843168b1a94af18ac31681f08f2718bc315862d174a295c0fe879318453bae02788bc9dc318b445e4ecf816a31fa763cd791c6e17aa756c2fd0559004e31680129d5315f4753c2d303d10ed61da929e9d3b18948fd4e819d920ff48494b8980362e2273fc327241d32361218245191a15425e4c1ab17911ff673f87fd1d9d39fe73f823b046e41fa73fd071048242ea467c657054e233a6edc0d50562075c01d828904820b946ed82009bd7379c1208dea9cf718dc286921e9ceb139c2614e6b8cbe0aa206dc04901b52e765ce83a9002118066cb84e10c01399e02c84ba9cb7373c72cc497245134ee24f8d3a8b3716b42cd4e578a0a130272ac5af254d394616982269c9b0b441424e4984ce05441ac836f16f1390628184c29c4716143284e1d81d614f2327c4e50c9d38667a783f51ea125f64f6897d03fa25b2569c1f703f22b4a6fecdfd14ea07dc5084dfd83f607e44fd4de78076379a6f9c2d70b85227e316889e9bdf00ac1e94ded85160ac41724deba7e20b926f3c24100e109c6330844904e23786076848e9bb302f42474db5803236d26e6c07f00fa3d8a458cf4b1e8a22c47a44db5805e0f4a6d4c55303aa08726cec1e7059a089a6bec5a3054d35e616a822c9ae7170475684649ae32bd41a28a6a9acb0b547084d53958e00cc088833c9a93189492a85f725cd346e1b987a31af9338e23e83c5195b17346bc854897ef048c1a049a98c02154247bc74f0fc1224e1b98892910b26a4722425d8d7e0972438c5430e9a1dc4671854a86bf2fdc1af45999f3a1662410c05b17510c860cf83208fe306140b547e7810e020c15287f08fb315bc8ec476183be089a33ac087059a032a320d03f1fea132c82145178ea21cda001c8411a92000c31b8849099e346c2fa421f892a3442056cd711091000e0338065029e0314292884900420054001812b015a14443b08675110a019c812806921c608f40bf818920c63ed406780370a2d02b60108015000604ac42486411042087c05687d8843f19d445380ad868a070443840039082359433a80c50a4a219440e876110920314035806900ce008426c918321c640946b987e702e605ac83186fd0d764a541a38cad043e02b400185168fcf04743f347d9a46a354a320cd9d1aca20746a48347018a149432186310c821fcc47b87d89b3b21242718d4891ef01ac0348d9d0aee16a447b4d9d817601a403380650b02191442f84930ff21f0c81190e11e661a1c0cc851d0ba936360ab93a49b0f14444244d738ab623da6b8c5110ce9359668d88489aab0e4c1314d538a22229a6a4c8651a8b212433a8d1b8a22210268cc31d0d01345e3bf879115ce338e08c81f304ce0a9a464c5a3060617aa449c2d907292216442889309a22322525c63914951fbe15b87ee82a7026c0a947d58a0a338a22cc0d10fa904b6314812c88af116432f84569a2701340f2430186020bc40654cd38412483a653c13906520cf263cc1f30aa1317e27388009893082436b47d98fb2490a61dc0c90b8530e6041808908b930de3ca8f3a81b7036c0504c3190c629ca60ec49909613046282811d14a930162de82848e2b203438a8c5e97d711ec5f4c511249d2f760bf8baf97d238a2333c6a1175e199a5e5c085010e0dc25dfcbbf227d2ea60448ba8979306c41b64bc7978e43b47c7828d20f52f1e5e38289051e3e125e3cf71051641d25e1c37506bd233e3508011119e1a3a187c0b901860c3a5dfd1750cd245e25dbc0bd09192ebe949936305161a7a5d5c1e105052ea61d48032974f0c0c1564ba1859e0a12467d287119d09be2ca826e973b4a7c0084b958c3a0cf25c8c4e317292e1e3148e4c96cb0b5c2e344238996108a212cef922360fdc8904293852610946084adf891a17c256dc9c309ba2792533ca67160d2b6656388d095ab0e9c5634acfa8022602565c31d19f12b2688a9085051243d208ac11500652b1e19383290065259602a896494af295c26e8a3a9567443c8b0835920c91c562888c3a86c30dd4337871506c12a9658185b516012a7e5d085b517392a5624b8c30951f127c28c924c951b063c0d983829513026c6a94a8782360d02541c37515c929a65d28a69068a2ea45944a6994d22edc26e8bd294d313845d349c58a22143c4e24a6786ea2bca2dcc6330b71241e0df890682a7141c0a94a6388f6298a502cdf3140928065278a0094c70f0c26e916e9403280453e4a4f970e2f0a2e0c37d0b8129361e38362947b406475383fb2029289e05f80bd071128360fe81fb12d927fe2c8857292eb184c91a49598932125c61c492f8f42483a40cc5ab1d391f362d386608f7f299c0fe8adc8e7b1dfc7c540ff81fe37fa379d219211d19e60e180768cc7307492845b98c762cda26fc49707410a4e24c849f18110a0624380ca82f3141425e407782f22d140e0807702f2) (q (ReplayFast.packedGroup 6 0x4c47ae8f490d76156c0a2479b8e26040c7a082c101de0b5c1688f4d1e9206643cd47138cf63d440818f4109923d5c06686c18dd63d622aac1ad20810b0e0818f41019a3d6433d8f51058613243758f56858715541638f4b204a040c7a082d31e9a06641668f4900fe0b0a2aac5551d0e00b481f82268aab19ec7a883fb019a3d640108027035a3d52161c2c101de1552066c2c31e8e1b048128f4b058e0332360c67b1ea203bc0818f410336132c16087a885871c4c7a5867b1ea21eb47ae855b0586040c7a0819b09960b0407780cd111e1552161c67b1ea2040c7a080ef058a3d2416186c08f5b1c4c7a581031e82066c33d8f5109960b0407782cb019a1ea62aa802f01024a7c7a947139c3240940818f410582066c9fc442388de108a161d2b71b4d040e0818101005e003c74382c3209e3d42161cce919ce1eb47ad40cd8042009c09780cd01950b0615782c31eba00b4160905f045d0b0e15b8f4b05820abc01682c28cf700bc8fc42c399ca089a160c2af0042009c016812f1e8e0b0415982b91eba3d2c7a4827f0cf6170a15ed05d1eb50aee23382c326790186030821b047a1c4c99d82bb03323d040a184051ead09be15e826e828b4a546d3412f9c3204bc7aa814520b23d4210dc0d71c3105160978f5520c6086c7a08145025e41cc7aa421b825e3d54231821b1e8e003c0cf81a503463a1c7a18f591e9a035c26587a8825f386480e812f03423d02097cbd904363d1c35d9295047a086c7a38f5b032203249ed8e150e2603547a28f491e960a5c097503d8bbe124a819c1ed0509086e10d92e517b1409606a8e18a03b068c7a64e19801e3a1a10dc68b1c323a1c81f821a9c33086c7ad824f04963d2c7a28dad81aa379a672c24f1eb52f660d0819f204a3d0237dc56f0451086e0d18f4d034a3d6410d80c920be08b236ec2970625104e1fd8f5086a31c3c37d421b8cd23d72099c35123a1003e7ad821b1ea2003c7a6813320663d2a10dc0e304363d1c128905d06a30074136421b81c64c3c7a28bd90462086c7a68e150dba1c3c90182591e960e3c0a08f4108263d5c7a6819906a2136c09a4bd981c616ce445826c826740f47a38bd90265003e007821b1e8d003e071800f207e09b2007d03f00360b4c1148f5b0ade15ac7a8800f1eb9104e0cc82b5071e053474380d527f209147a3931108261a0c1bd82e505da0d5414385c902ba3d2403f93130b663d7416a85710b89328e14382e697b3038c9878f450462385499d86f90dba480c12c8f4b071e0afc0078f5d19463d2404382d119ca067c0d08bd91b5a3d0a672c2d1010e038c03280ca9947003c071930f1e8a339414482e705ca036469a421b81c64c3c7a28065034636247a48e1904b23d2c152828904363d440078f5d05ae032c80e8810843701940718d891e924c3c7a28e1904b23d2c15c81d50462068c10d86d912aa328c8108f5d0b2a411a70cc0e3029a3fd41368f57003a47e470c502185ae0e8c01580ca801b066402f888f267a155499d800d0445223e004800b111d08ce2e580d9055e0b4c1678f471e9240848118f4511c6482c119507387f23d5a10ec1d7057208dc10e5071a01e08ba836c3fb1ea9418e1fd8e86a087132c821505f8ad63d6a6d6cdad1e8141762b783f0a0b70fec1fe8f550a623d5a15dc07f05764cf282ccb9b20a710047a7504f82860ff47ab5047a4223d4a821c1391e81410681d8f54a07f09447ad503d85b2003c7ae82d50ad609446838cf5029a3d247a282a51eae05041448f41047e13244b1400fa03a05047a090331e96003c7a38251026705347ab80e31fea0fd47a7400f856e11c4811855b04421b7437092030e6a003c099503381f63d3c0a683f51ead407680e84c920652f660718065082a032c7a081a517b140ee1fd83f91d0e40ce0a68f5684670a2411982e885d71654158807f19460a244aa86f727660ddc1755029a4223d42812c6fd1e851ebe03f87aea04708cc11d8f5b1e8a3a1c81086c31ea940867ad83fb1d0e407e071930ea03b05047a0501b8a3a3d022b3d2b51e810e662ad839908e20f9a2b1c5670ac53c5680d8f1507f645ba80dc3f307ee3cc27e0c5a305fe3f0280ccaff06ea2baa576cb0106ea2bb2677cd8b1b0210bc67750178a0e115280ac53b1be1403e01883f09aff35fc730500185fe0c0c5004ffba7ee49f46de4ff980a204aa220c0550c5a110277fc62d1dfd3fde02c812a821707540854ff5809e09b27f9c2ff060625da7f6c12b19493fa602a8ee09fcf0dc40d4836a8a7314e43e04cdf94e6283c0fe8b4482d304140b44bbb9776337c2f84f1987f60fcc78c4fe389d6147a7f0c01b00620f52698c54502ae34c27efc30904c93f6e093850514a93f5e08d8a5497f3125c5fc4d1d8106021c68e4fd58b4a472a6b7c0851ade1482771c6130c3615ca716c6131c593b46328814b116722cc3254a659da21654771418d832603d40c647db94ca3eba042c087010a1f6a7e9c209150d3f3e2d18b849447117c22d83bb081a288a7e4c0df013d3f0610482a69ee32e947b883351f8235245974fc18c562cda7dec6090c0a18ac2c88587049e15f27c5ccdd1f1639a22cbd3a90b2d3eee305865b010e020c5e582a90a413ed62be85869f5f34cc2904fab89022ad27d4c62b0c5a3e760e684ec9ecb0fec2008f651c95) (ReplayFast.packedGroup 6 0xe9c1d884c083c3084410a81e11cd5057e06e82a2821b19ac5a1406f82be01bc0864cb581ba380a0f2c05703c9017e02f819925ad09c61388f1507fa0fe41fa8f1284e309c465a840307fe3c7a65ad167080a3c3a138c27122d132b627e84e50a793256169822c8c3f187c8d24c938a22372a009c5a3002531e603b87658b4a1d92631c3c71cb531761ef85111cb530d60f08e4c8e3f168c181871f174d0c7e2d7831e94c329846e74bed8c4e34425ecc4e509792f365308e7c95ab13f42728aad9b460d6c25e47a7871e1e9a399c63b0e652a262d28d9892a718942a0895294c322842a449ad8c7e48d24bac5410ab909c6138917c925b3874247853c91631ebc35f836a8fe30f3c1ea805523e91c162a587050fe1223e53d8b05068a2d8241bc837192616d464a48378b5a16bc6484135819e00dc038868b25ca066c2658134900b355c66d473d8b5a1cf46ca431f863e173210dc5af0435200e28184ba8fe30c7419b47d984b61ebe169822e8f5b06a41c447a992ea483a3cdc23f1a3d1cd60f98a868e0307f43bf8701106d1c9e1ba8c968e3f084410a85a327751c4e24b86370e3d17662ec86608df70f7c8c346e189ae143492746df8ad635e2236c06b15a9003e236800e88573c4c2158f108d771aec36e89b2800f001c8fc46dd878626b2360c059026d1aee1e389ac84530934114467b81c6362233ac0b9018207422ddc4fd024612f430e84a109461e8419f40fd81fa05aa2b3c05114c1155607e8eb689ef0374239c051013d11ae5418af88837120423d8bec88273eac55643e78c0a18348f543a380620a0a1cdc44d18d10d3e016801904250c6623f85cc862f16848da42f7925a318a175c5a3060617c2166c3cd1c190b0e02b804d029d0b062d282ac827f0224034813e857b143c6214289986a144462c427397723172138cf1508023c8210ec411063213da10dc5411959056e15c87ae82b316ac2e64145877610340a9412f877631e207bc61311a103be3138bcc8157169454440a985ae0562030c0fd0fe1008616585df0629003e1cd8cc0801b0034664800f1d0e10047a7903b17363d42006c00d1eaa03dc7a8800f20b23a1a006c27101ee3d4465e81451ea63d7407b8f51025e01ac054821b196a3d242ca80211e8e076405580610566003c743823b001a238c36c86e112aa511c39382730b760d542e4848f084e106c0ad80ee84373d34097819d23a63d620a2c0f7205102ae07b8f5101563d742369046815705147ac806100423d1c1599025001e3a1c11d82c105863d3407b8f5100d602ac42c414580c200847a382b3204a003c743823b05820b0c7a680f71ea201ac097847308d63d747a982d7260903de0078e8701520ff47ab81431e82066c36040a9801a04bc09c806100423d1c00781448043003c74380211eaa104c0108f55001e3a1c7ad87d920a500867ad8021074a3d42010c0f70042473c7a9402180420b4c7a682cd1e920b547ae8061204a0b642ca80a90462092c1c788b0815300841668f4905aa3d74054847105a63d340309025001e3a1c02e8e331e8a0bac2e4855481ef003c2b38e868153008416a82cd00c2003c743822501523d4c8e7856681533d747a485951322003c1228e86804301a4030800f1d0e04bc9828f5301523d441228020815301a409780cb00560af2010c0211eaa01a4030812f01ee3d6433a80cb1e9209c47ae85950152003c743905b092502a67ad8f49204a17240548f450496201207bc0211eaa01840078e8707fa3d6c1388f571eba0c5c15b839d08d20204812800f1d0e0174006812f267a4ce407b904307cd03de15b9025001e3a1c02e834f0d16154c67a8de71e8900867ad80f7004104c6158828881ef15bc83840619e963d6c1d180611e8e0b1c2b782f680c3003c743823d02623d547a583a300d6003c743812f04363d1433d8f4901ee3d4c04480cb05960b247ae8f4d08ce018207bc21b1e8a19ec7a48f4b01ee08740988f55074601ac7ad800f1d0e04bc23080611e9a0b2406588030ad23d742ca88048cf704c47aa8f4b1eb6003c74386df20a5086e0988f551e960e8c03580f7001e3a1c097821a843b04c47aa8f4b074601ac07b8f5b001e3a1c0978255049e3d147a3821b84361a2c963821d286e3d2210dc00f1d0e086c9fb41319e963d6c0078e8719d2339c2f38103092614ec7ab84030261159e1fb8f4e87470e8c7a88f5b0bce15560078e8707fa124c29d8f5688df0b1436e43a380423d521ccc2c51b8503de0078e8701ee3d1c65e8f510ab63d74138906c862f066c0a18f4085d31774165831681ef154c7ad824f05d203dc7aa42e98aa6008416382f685130a24174413381ce04ca17bcf5b049e403c37d42c39e8206642b3423381d608ca138c4751eb6332413842c1801a04bc09c427184663d5c0078e8708060ff47a784771ea108ce2ed82f6828b406c743413184e23d3a081c48f09fe124a077c3831e85033607691f6815700ac0448f531eb611a41d18f50801b19ec7a8800d08de118c7ac91d51ea9008681d8f50801b19ec7a880cd1eb2003401080270aa9003638982c31e8e19ec7a881031e820b04055879b1eba156c0068f4d05920b3c7a58f49204608cc4718f550dc21cd467883991ea6473c7a740ab8e260b0c7a3867b1ea2040c7a080ef015640947a582cb058a)))) (q (q (ReplayFast.packedGroup 6 0x57c45b83290c3a2ae409183412472083401988df007e19ac28281e906820a440e48a850dca39aa0f4c15f072a06e4180403f916e1874091832902be0d0472e80bd099e00fc30992570c36186491c862d03d20fa47198439119217d413e81dd0382106c0b7839308da201475e823d207120161ac86850e8320dc8b2446da15a08f4778441b82460d0431688b70c3a1864309861b24ae02f40af8e5d03d210e446483291572083401988df07d2317c0f984cf083611b22fac62d116e187430c86130c36495c05e815f02460d0472e81e908720fa47198329157208342678c5f247207240e08def19b60e5430e803311be2a14464862d07d2187401988df03e61b947358f4707761d04236c83708d910e621c9239106217d23a0d1fd13ba26cc4e989c908f639ea2facd590b8511b64fc89f313da26d42a08ce28837490c31987c50ef2106c4e389e313ba246c4ef441b8bea14bc287841a88730bc416b839487d3186c30986190c3a15e45ef8ee283d316442c68d59039202a4754415f916e184c92b861b0c32187491c862d0056030c6b7852123f207a441d8d330b2215e205ec12306822e4c05e80b91ade345465c814e817b048c1a088b70c3a12fc02d846d097a140c32f9239118a0ca40b78c5f007e184c92b8ab90c5a02f421c848b0e820fa472e815e87d3122c02d80af0506201402d80af0c460c6c1b98101029e09240ee825707d23b3c67c84db147d1d061a086130652197c02d846d0872122c30d815f1cba0a0c3a08805105a214e1258fb4905b15cc3d78d5503ba05044164805872a0954129878a8e83186c309874104aa389c2bc85be8e8320143a08394906306e41c5482d89c60fa2402c2cb1e1d057e32f805b042616440af839503ba1e2a0afc6e50726057c15446e5859e366221cc05b0872084c3e0880488730c245e281c915be1b94303814e817b0d04194882100b611b40b7861b0c26186430e8b4d017a1f0472e8853068207cc194816f169a0eec21c91fd12a2319c52d847b02ae34b221cd1fd17e902f602d81f3042602f45f789b51256055c21c88050b222fec2409060900b057c60240bd88f6342c4a88c6713da055c05e843981c2201205ed0570822322a01fc1cd116e1874091803f097e133c7068b8f0c26495c1a081f3247202f423a8af308722e0c73d8b7c88732b9431b8e7b16d60f144d440bda47222dc30e8123007e395c194816f1c1a2e3c3099257068207cc21c81231c1a48e405e892088732e5c5b7892508f60f1421c905102ea3f72357c82d0d5e3c64792482d9e6a45cc1fb9180817b2b841e28aea807f2e3c91c8123106222dc3099257068207cc194861b0c32187455c832f0c5a0eec02d846d10de0a1c72e882d004a237c50f8b97133e2dbc23d84390aa2022c3bf87a3100a30145d18591191a3fac2ea8f35047200fc75b80bd2071301618185a305d60ef41548b6d980a1632402c48b24b60c0c6ac85a30552344c4028ea90b19287e5c7923902460d041dd81f31243138c57589a90c6e2b92416c82d006521be091834100b62e3c91c8831116e0ca455c8d5b124221bc019492182460eec45b861324ae187491c88df16da070450f8b9708f624843118d76811b11ec04684389ab7048c1a083bb1ab52e3e91c8123068207cc5c78d0b17152e3e91c8123068222dc30e861324ae2e3c25f84cf171607cc6a44ab9864e22da11bc541046d2a8e071814d1fea130a474d16522aa165487b41f783ee23a2491caa312462ae2124c04d03be092475b4483a2ee46141f9918c8127024c2414f4f8b4217b27a6c2b1056e440a7a5c07b01023d9a007d447001d3d260ab866c8d3b18943138c2281271a740494f47a35a13027a2c4c9098e4492211c07d08453d0e7a184cb098e45227a1d14b0992457a7a0c987166e0d2457c4f1f9ffe402c2ca900481e72d544c6834915fd00fe068803f01e53c5632b93ad055115860d2853c881315043aa82378e9a1ce43a7854f081208dc2b042a388a20a8a72ec20906810d9e0438e5c82d306a41b381689e272d1c1ef8b2c9e1f0e540e480a89def15040fd854e87d30fa48324eb784da02fc11344f1809a02ba1f4d0272266443c1f490e4865b07ac1968432837f00fc068828b01e703cc0ba84f0817b0d0419e8209197202f40df810e9d0f03b42494e7180fe01ec7bf4e5b898a131c8064e1d88b6226422a4e1989a6486c28b84068c07135c24f850d0c05385631c850f0cdd380e22c930b269537be0718cb89bdb005c6f74de78b5a34d26e6c02f003a04aa540c05b1179240654089009a6f033c69b4dcba35e33aa6e1c4850be1369e1278d570549368e6b88b188e0f1c1c19b4d998c26182c30c861d206535e62718a7282030404303490b8c36184c30c861d03da355c7268574820b04140b744cd893e13323f5cb0d0a221faa266c5190999048624f890b1a75044e08981210065344e07580a88ec7134c3b14bd18c762f42688c0d11bd9233e32988ce97b313f45ec4cf581da40f21f3c4ff07cd19ee032867a84530b1c114402181da008246fc50311bd199e93c866699e30c0c6be429185920a42674c2351c292e9e2d18ba689ef062427b455582fe1552673c07b1b9933960d392829993183430a85bf0af248446f9801081c3038477b432b80ca344a011c32b0045330631f8e708cd7) (q (ReplayFast.packedGroup 6 0xab446b809e921732c43de480189ce20040a784a3037604e2340c5430a92253434040fd86e23f9c07e4907859a0cf2097c12f07c917d62fa920e91cb0b6c52342dd85ba289246fc47b152d16de9318d9d08c902ae2db86350155235e2d180bf060a366415348d5963e2c8c70a8b1c82b312040ac43e996a62d3c5a883e9165d0ec61f883b109750b3630e82cc88db0c94236442f8ca610ba464c6291a31133631d84cc918b182c48542958a0a0a52372c07d1e951a76311869c86cb0d9437248b78942237a453c3731c911b2e04286ca804700a401146dd884e1b72452c0d51bd520c64188b5a87d318f41f4489f8b46227a44ece5d1892082417d840f1aae051c12d487d844a0bbc12d486fa4aa138426d8b1a90cb169404b8eac8983130403282ef0509217e2c08da70ade09441dc8f6904e115de726857690b318646694779890a16846a0877890ab0f1c584412f825e00922f2c63324aa136c27085e52345213e5c886849087048c5ca8c5e8bcb210c2dd8b1a822f045c2f283408d830c9431781370d82082c3da42cd864e045c16685f49093443c5b190e4887317d421c41538776054a420c5ad17a110e6335802d087120f647283eb11a911b623687b289ab082c67641ff89aa07fa261c5a3098633c241dc20d023e1ed2419c94314a231d462b8d3118e50a26144850f1e5520c6580834514ed06a6184826504c63844169839482d305a40d4812590fa0cf208ac1250416081408a4125a41e0d0409285f4822b17d408a833c8f5b0c9436b88310f5a1e72418c3250dae10841b5425d9f82082417f825c905b130c153401f8b4a007a410caf9068a29ba40ec39503720c3240cc2cb04c5124605f849089e706a450944c3950a0aa2175c8c905d61e846ac43cd8912032a0ffc1ff18ad00ce40280328253196c2f841178252045a089c503079a12f425d83cb02250f3628184a109e6044c1e684c28f770a9c3dd82a8900b399c25e47798ef22e6208bc11700651c1e1b985d0895b125c084870709591fe6184879f0bde16843e045bb89ce16ea3f9c5a11b851fae2d0857a82a7141c0a947e589fe367a3ddc053042907b60f682828e8b1894693442f802601da034c05b09e500fe0918069007d04663be8745023110b632f82ac85fb0bbc17e80ca885302fc8f2436785960c4a056c0ad085a10a42178e948007000c1b3403f800600fa0f2c00303c9044e0018112865b000c19647a18006344a3bcc003177516ee00185ba8eb7000c81046fb80062082066c003019902a600180a88643000c19046f180062b62365c0031ae519ae0018d528ccb000c483463580062ea22e0c0030b8117d60018ac68503000c14045e580061e822a2c0031b11144e00186f08647000c19141ad800606b227cc00310b10c36001830c8197000c0654033800600ca279c0032359063e2d28b8482a7026c0a9818f081a13e2278c1491cb913062d2809b055511b60888439800624ba215cd5d1142179220dc3cb100504560018125022902b62158e908007000c420401587ee4322001c003015a00521f4c54510310cae2718d48802b00544324301885213ca14ac1270cca187425e40c7a05642bc7b990b52166011c85c40c584d609d205dc3c70a822f32001c1cd000501ae284866080cf3d0c809406581360b02012c127172a395a001c003002b0c0442084db24a9000e4328067052a20cc0128015109e000c1ea883d078e019405d89ad10a9019e2758d4480cb20cc14a85850fe60d0c40e884f000620f41e38025002a0f5406380c5071201ac0338065029e09c408d85db053a21042698bbe8177213c035806510be02ec10d847504e1000e033806509d2053c4208123000620741a192350fe6184431f85851122215442f83bb0a820f7c2a48a430ff502ee42780bb00d6009400a84e909d621041ea883d09261fe464d42958ca2192c31f885500d6210437586fb09d6361a13ec2391d81057e2c88121935a162a05ec4fd0a7902367a1901080df18947e840698c5a129491c88b7068202f40af820b1cba187430c86130c360ca40f984cf09ce13a404687a1065647e405d80c50382212404e810f00d2235c45386251bee49248fe83f30802144c2868eb51d3601bc7494069818e03140348d4d04f901a6180864500d2172409087e505290c0631b8840852b0a543e1412180d2161c13182d9024209f6452863724a9048609086350c8a18dc44e41218f861a1c6b3408d817a13a40908b55116e187446f83411cba070405e84e709d207cc50c8b4d1632247c1e2808c8243397445b861d11be070405e84e70c46048431b89d7165e2c2c505891108f60f146bb41218d9602f201fc03f116e18740918341024207a42604121824200fc05e84cf024622dc30e8c5f0c26495c1948ab9068248e4316850502de084c278801d00a647e41f48e330a3e16e492a871520ce3ee479f90e91fe205d411e88f4824300fc45b861d02460d040f48121098107a602d80ae824348e40918121116e0a4430e8c5f0c26495c32f8503039206e41c582d7091a17b42c84121957222dc3099257072a05b430d81210b2216342ee857c824302f42678123116e187462f861324ae0f6c8fc88df0b7207a438a8b3716322d0c0908b5e83d3490c3e2877903d22cac3f58b3883d31f143bc87bb0eb621b42668b2c807f) (ReplayFast.packedGroup 6 0xf541e78447074e1e2a035c6430bca1642023c3070682051c18380470682041c03581b9039207340a481f105ea09941308d6f28450bd68528f3b04860bd2183c1cd071a0cbc183823106a61c3c348870d0df2011c104820b00d607c427681c9013a115c0a381dd0f662eac21c445789da07c4118843088733edc8878d11226510c679d8d371f6d0c1e0358047037207246f781cd03e213b479d8307226609144e189d10e9627b2183c39308de11948b0910f021e419455988a716fe1d2c5cb4297852e2f6a17ac9c3086227b2101c1f109da45dc79d84011d0e4632035c06b040635bc26a84390682041c907861b0c3a1b5c023858705ea07340f884ed028e096c6ab830708ae14269b58bc6860f22741e7885e85eb01ac6b782f5060e06e40654203808e01ac2c3820904ae082c12a8231071a18bc19781cd06a607c4276870d0e1e1adc37c8691142606e40e4809d040622f41ea802f075604e40a783390ac61eaa101c2030ad209c222bca3b0862296a035c0470b21001e2b68006808f01ac0628047126103166f780c484d30914121823d20d508867628ec907e63b0a04fc09f1db5011e023818f868205243d4404794ca18fc91a862f039a011c0a4833d0c32186c7138279278202b69c5863f0afa484454084570a12198414f85a6813f3b541f98ed6808f299431f923500d60e540a4833d06ca18fc91a8149067a18643178395039248fc30d8a7f08a20834143926302d2073424981b9099e154c1c6832f008e020c04f8323101602a41578443015a031e0638245047a28fc85a40c786a61c24386870f258e1be43488221018e100406b82e5215d031e85a8e131f9502b64fc8a25126e02b411c82691e02165477240ad938212044ee83c71371011e31f923502920cf430c8451072a072430e861b039a124c1c6832f1cd6063c02385690152291c0448a51015a025443c84811101011e317832f1d5248443758047120e091411e80c71999011e4fc8a25126e1aec51a823904d2333475980471df911461e78d9f08a239aa53fd263015e148400e80a919812996035858a802b005420083fb2189005600a90ce94a33a4474b83f31d25291e4838245047a109451fc401215d28f67778f3d0b2a3ca251bcef307e63bd2211cea11d5e3b5c2118ede946b3a3411c8e8e944b299476c4a1f84c61ebc1ca4a13839a09e2035c1cd00d527e67738f1b0b2a3c423ecc7d90729241e48386910e1e0d4a388c05900b60d0204acef91d723bb40df8e9e80d70254118838d065e0d4c384870d0e1e1c4497286f90d2224c471d83ad00d609e42e0c3ef04e1080e36082031a6e01c4051c03d1f3d01ae27889f90146169c2e084d5039213c404e862f072a199c03549f98392124a051c4d5039213c404e823108ae484428f80a30b8309542d540a381120e341978395037205240a185450b82043c36a890719ce0abc05189d701a627e477a8eb51dd206fc74d49f987e6118c51e8dab1e2d275e74486fd1d15028e05184251a223a5a04ace3b23b20f3c118838d065e13540e4889d06a602741ea87090e1a1c3c1d492c70df21a444988095099e48d43d4860d04aa095c2df8395242a275c4fc83fd080a34dc7d149f9926e0fe47498ef51a223ba249bcf371e4e165477649318ca220ce32586130fdf052419e4095812a0eb612b80c5829a1ea204ac4d503920f3c44e809d1c7608c41c683ad0cb2111c06287a904aa092c2df83950d82151469b8f77012a3e12062c4d5018a0f521d6c1c9092607241e7889d09aa027471d91d904620e341d687a904aa16fc3d5c6c11a6e3ecc1fd8fa48d833cc477d87ef1e790eb626a83d5075207241e7889d013a116c32b80c58c5e191c1d686c1018a16ae0a4834081ff12043d540c589aa0f541e783a9113a072404e8e3b23b20eec11881f304aa0ce448380c5126220cc49b8b52818b03fc2d589f9018903fe4fc8c1501fe31ca4fcc481199e3f0a483c203001b34dc662800c8f2b1e546ea46b38d661a8c1f986a4896f12dc1e5c3cb120d27ce8c991330b964632139cbb904e527ae30d83b884d72dcc1358a3688630f1c2188d9693c718ec5e749df84d628ea4ebc449088e2e124acc107247d20ce60c80ff18ed09ce621851904e51eae3d585d4818b0cf41a0861d0636186c0f983b90776031407f8833171503fe38b80ff1529031651a8c13018a2dc249bcd950efa48b449b895918d924de6038b771b1a303a498c94f126e1d2c49849c1938227ac3a589ce93a7221461249b3807e07344d4c9a909ba134c62049a99ac6305a4a8cc7d18a6236c615494389023002495c3c718c239f2437c3ef07712176313872f0e9a0f1c2a485fd176916ee1e18e1889b318dc26c44a990de24ac2548b0310ba0d244c885bb1285136626c9254929b070c254494394fe2c92497c38f0b9d24962d685b516b1055e57b890f15c62c740ab8bc290df250c492892f10dd250e49786430ab206dc3198600925f12a4421892b8c4649143de8733104112a64958623124a468c254492b8c8630c427192550c6e2082492c6370c8617947a048d78a9217f425841539a7237fc0838152824b021c04182aa821f043c092485990b2235a166cfdb024622dc16688d09243076c07d82ac923716b46a7480189fa2a8c40048d78c5e168c72e8c4904120bfc6698317023e))) (q (ReplayFast.packedGroup 6 0xf3a000c0470c5e000401b920f0682187430c8613020e047c04a81cd072a07c427681c91d4e0d941018cf1013a2f1c4b689630e26258204ac0370dae025402340378002073427681b9021e027c1ca81c9037200dc051c6cb02d100de02b80470002027c0e684ed03e21adc1ca9263018e0b9490a936b02760ce41c6800784061adc2e4862f065e00dc00383ee806f064c1308163056608ec01b80a2818f07240788394813f000404f80af839a13b40dc810e813f011c181811105f2108404f839308ca05ba04fc04706060ce43ce809480d73b74865840121bd005611e8b6306961c3c3488d371efa10047c14001831e011c2bf806b039a031c4d9809f072a0dcc09a80af003a0fc402982c7067a04040f48619247e05a47d79215039204dc00a924b253e02a40c68000826f0e540b4862f065e176c1908001249604dc0c6c991047a08e47528ef51e023bf4759855b031904de09b800124960c4c0df4137a06240bc1fb8eae826b041c02b81490676080c4df89cd11b62782035c0c71366011c2bf806b05d9027e023809f008e0c0c06389b30afe015c10982e500620fc41818057042600c42f382710c8e2c9494f86270606015c10980310052041c1a7862f100e087c0f240c7808e15fc32180c7099e48d4163860d0c260cf402b8135060e084c17288fd0062074c1f8813686430c846344137899e17241c6862f065e09c42ed8c69064204dc1a682b304720d4c5bd8708869b133c0b18dd113f10c8621e841e826f133c512813707fa3d340b14307872a133c91a81c90c1a03c631780f085eb0bd476d83f91dad0bd61fe8405219d04d626792350c260cf402b857f0606179c10982e500620fc413840c7808e031c91a82c70c260cf402b82ed04260b9447e80310269080e1018239047a3bea101cedd048a42da09ad2350c260cf42bf83f105ea0e549b581b9039a190c2e4838d065e09c42ed8193026a1e741be8320826b04ec925838b253e04d41578a3d04720354101419383263b7217ac5e704e10bb635b862f1ab2072407841359df6401c89191311f1e08f409a42919dba43441fd90de81e3168c69983030a8a02a4154882d07360ef2063c0470afe073432185c9071a0cbc035834f058e052491f80af175607a400e805307e2031c1ca81b9028605bc925838b253e0abc16b80f0837f3f3485c90371ef206fc855423b81aa08ec105c2ed27e201c2078c13701e208e41a987090e1a4b9437c82ed01aa03444eb40f1999a3c7c1a6870925ca1bf432080f0826f289409b80d5048a080e176835106a504de85783f72161031e0238149013f48fc04acfaf05222072035c047060634cc103820d0b4635640e481490cd60cf430e86190c360d947e784c308a20aa4221886e808f01ac6b4804700d6025404f82030d3a322c62a8c2d13aa39f2062cdef1ad1027e035809f015b095c6b4409f80d635a46f7806a812b03141d68ed080d70734023806b0d3a26a4342873118aa30b43b18c7e80d701ac4984015802a027a035c1cd012a0d0402381490f5226a40358c8b18aa137c616409580d607cc02380c7012a02b4118838d065e011c03583530e1e1a4438686f904aa07344d48209041607cc5099235135a07241ca86130b7e02741b9833d0d82041c69b895112863eca04ac0ad04620e34197806b06a61c249728255039a0824125820b09da284c71d81c9072a02740dc81490286485491f890702d2275c04a80d30716492c1f782af04c2108a087cca7029d02b6056832f026e043c90783410dae0c9c2c8810a821f02b409b8591021d04de0908650815b16ac0568711026e0b9641183d4826f04dc05683cf05ca13b40b087e485cb20cc09bc0ad0e22011c31788bd0b1616441ea85470062084c17a81370c320b1c3628e4d05ca114209ec70d069904de1ea83a909d618fc09b813d1fc61e1c94b86b8815b02b43218f9c815b07cc02380ad018f3154616892b191502b6419806b018e164417a85910b160b1c275862f0392052419e86190c3629fc13c839506ce02b2063c591018e0bd60a4923e818f031c30c87ee85e3117c9ee40c78b22162c163804709d6154c143832f071a07cc17892110aca15a417a833d04f20c1c1ca836502d2492c0dc800107160abc063835712862d721abcf331d720c4e2779296860f13ac31780ac85eb18bc19c800685e318fc0a4833d0c3615f46f9839505cb0bc42e142c79c4e498c1ca42c380b60f3c1ea87e51045064e86583f721a1011e0238193058635a4101c643071a0cbc0ee8249039a07c427690e5226608e46f78209028e1ecc5d588488327011c2f2832f008e190c10186d70682483c19382c302170e340e68149016e04ec0f89065204e3cec85281930486042c8998ddb0a3a443c6ce90e482170e4c0b6916102164392161c06b008d09861a58b630e123a8c4cb8eb08407011c321838d065e01ac0e481cd03e213b408782310416082404e843115e21a42087c1cd09da07c479d81b9071a0cbc1019133048a043c1a7813905860cec47e8848821f44cc06a8245039a06e41c6832f050e081c08790e505660b9437c870d0695043e9318d9d0b6e089c08782d5156609e44f9899c8407073427681f11e7607240dc838d072611bc2329161221e043c832820306260b1c872823d06ad080e27681610c5e083414f82030cc2) (q (ReplayFast.packedGroup 6 0x44a683a9004a07ac3178a6711a22a1c30c831b0d3a04141768225078e450208bc0850002022408a894d005e170c2df82d5031e045c2c1863f05f1045e00081eb14ce045c2bd418f8a0e111408d8a8c822f1864664847904ae483a034c08500d2045c07bc0f716cd04d608a80c30b8d045e034818f010a1354468861d0c361f541e783b90de2030c2e14069800207ac0428a87022e253453382eb00d204d413542eb800202140c78117129a299c0f58001129a2a1c008862f044a09ac6f680c70bb2053413182d50cc909ae0128175228108962eb8135018e198208bc085150e045c052c48b00d2029208bc2eb099e021454388d1022e37b40a6826b1c5a08943324117822e16fa175c4cf010a2a1c0008fd311a207ac0c780110c5e161c08b80c70f99045e0008025022d0a16165831484d7171416a8818831f02140c7811b1166063c04288d10c262d9c2c185be831f02145438089022a0ea40c787c10149063e0428089022a0ea401284ec826b176c12b80a2822f122c08b82eb0269045e0f981eb04ae028c08b901882d7189413540a584e2095c0c74085814a0214236802f18920c9400087ad019205aa0c7c483031e45cc1fc916c831f0ffc1fa9180814b0294104818f0f5213c405242018b5a2d420f6d01900de2bb20ebc1e915da18941e38fd0831f02941898cd30c321f9418980a510b2029472e810704122fdc00081eb079e07b42548175031e161c41b85bf22f5063e66983270c26186430e8e5d04121354317832f0aa6063c0eb9080831f080418f818e8403051c43e41d7850e08c41778fc9050a3e44877804103ae080436786d1258e1a344718d37217a0864781431f82aa159c09b80a286270294000820917ee397408381eb03da12a417b43078b0e1d0217bc4ed03e2147c38a915e84c31f5c3d141eda032299c0f481ed078e12cc3aa87570e9a1f1432285f70a9105d6102826118450296052817505ee0bc62758e2282eb0294421800105e205d427587a903e62eac183430d93a630aa183c1eb060e406413587d10f020fa2183cc6523fa07941e38541184905d600084a90d3a05d2178c0a505e20bde00084a9014a2d54421869d0fa21d4c3bd84a914ce0bdc0f98c65185a39f462a42f78d3a0d04907810706360c1c08242f189d62512176c4a916a905d641b8a6724a246bc675817483db299c27081e995ee0dd45714157828e09c208bc685040a47f2052c00103d6029408b81571c462d9c26786130c7e0cf4907810703e62eac0f4901904d61f443a98b2117da34e449a41e98c4a07a43e892510ef646bc1764157814a045c0ab8b530002406417889450b7e07ac0f68bab04d62d142408b2109ba458c927850f05ed07b680c81eb0c5e0d0490781070c3a186430981ed04d62d143e8872f09021d4c34385cd16420bdc26e8d3882af029400081170c4a49448d787d10ef60bc44a2815703e62b9c5768cd711a9055e31286550e361f443a9877b0682483c083831b02ae0c1e1e388d685e302941788b530002406426781eb061a2eac183430d814a0bc45a980012032133c0f5862f241e187430c861303da0c1e5a28481060e09ae3138dc104d6307a183c1ff249d0bc608b80011c760c1c0f986250fa21dec5738aed05e10c1e00086250caa1c6c05284cf241e0c6c42e815685f3151c9088abe85db0bb46a188d485e307942fb82f082eb12a45ad411782ea07cc08b8b5f18ca2d5208bc0a5022d09861e183c717e908161e283c717c505d6907831b014a045c0008a670d3a04143e8877b16be365c5aa411783e21a12082c2611475029600081eb02462fdc19e82050c260ca417c925714ce19d408b88b7014a041438a851f1c36412c7ec8f9902ea24e433e894085f3000425442f18c4a4ccc0f2854105110bb631285fd248a2fb43ee88d485d7092471642e587e6450214ad15321ea16548b14261985a33e45bc423b8952299a10fd01915da3a742a085491c7a2152109d1591e160fec8a441e995da15040f2c62525cd05ae0b5843283a73c2c0dfc3f72291064e31c831e831f40cc152418d878e2c7a0b4cc1f07862fca0b1c6590cae00445ce82f0826f09942b7825a826b0f3c357411f87ee424a087c795186d028e08780a307ee10048a3410fa27a3c0c1fd9138821710041fd911682033f6c09383ca80d3031c1e78ded1712049c14a8069097903c61e386e6818f141428383ce815f1e841ca400183820002051cf0507e63c22000c03f0001027e8cc8bfb185e298c64040959e7e08f4874406b9e2e381c79140479d96427c1fd9094806f01641ea4001808e000401b8d6903ba37bc0a381cd072a1ecc0dc8d6f00d64db42f7406b8f421fe201bc001008e00dc7ef920f064e01ac36b86130c960cbc0854037808e00040358037178a0c2413182d3037207246b780ca80d70cf4309864b015d00de02381b9006e0e543ed830c806f011c00081490ca2073402b832f002a48541c981f1071a0cec66d8848802b34cc1754007806247e2000c001203e35a2000c0470002073418485810b0a13b40dc810f000e483c19387d8800f011c00081c9178a06e40518047000204ec19c84d50392082404e8bc5242a092c2c281cd09da07c40dc8309065e001c00a82d711d50056118838d176616841e7806b002a0982003c6b7071a18bc6348007088e) (ReplayFast.packedGroup 6 0x2e6c22e435f9bbe1df43bf91af0f460d2e2d7834a86af2ffc1a8d3291bbd0d3e23d86e6869b137424b8aee869724bc722433989020cc62888e548657422484683fb04410c9e92891af0dfd0c862748944863f285c8fe8fd114f207f452e431383fa0c36312899a860f076c136804f08bd0be612181d285ef038c0a742f38052005c10a426b8f121f7413542ef838202d2150c3e3070505a63068672821700c44a540b5816a0a84012863302160a8401280b51086242c0b4924285431a1405a84db104102d600081cd05420bbc28186330c4a1f4492892550ef6133c6bc80b50c4a3194198868085df073442742eb8472292a150c2eb004a0a840008c4d15e90bb65738dcb0ef90bae17582a1039e07cc1958b0e85d70a840e68d7085cb160400a42a1839e07cc64741cf839e12a20f3c5410ef61e044798ae6839f073c0ebc1cd0002075c34241cf839a079c34284e3039d079e34284e3039a1a1417281cd03ce1a1431192450f460a8448d8b488543136c62141e785422e9c0aa8cf10612356400a825b0b02079c3d742a18d0a138c1508685039a0b9626d8be485431a1427181cd141e188c397874d0a7e1a140e680251af109ae63d84c50ff509762a0893a844b1ffc53a421f8942106a104c8530b2108160a38aa2840318ec649400585f600120f6cac51315075e6bc8347233d024e069809283a7165c69b418f88d60f7c576418d829e068409c40e381c63fd20b4c4e102d105ae0c886a882d326141a48af682b3043c2ed8270826b12441bf41198232347a097c75d19f5049e2d180bf05e60b3c41682a9089a17b208ac025045638cc73f410ba3424952082c425021628da04fc3df013d04063128a4481ef104412f40c7802e00ac1ea8c38815b15042af40a587923f42051cd570aed023e1b58fe7071102262748e22810b06845564069810a01a40e94085a2723c0c1fe913e80d3100c1fa8f04804b02140e180850fbe02140008025022a005c0348fd70cbe253468e85071822022401483d1011e028c07b8e3b043e0292051c085004a04540008c111fae141c00b894d011e02e424683d10b06087c1f880ac811f239c4608883119a0a8444b40258146023c0128cd31f82231412e40258002021404780f700d2028c4a68a67005607ac01283bb074e0eac09a8105018e049c25e84b7067a2da418d8151025e4592012c031050600044a681eb004a03dc5338b5503e213b489f818d21e9028e0478001010a16142c0894d02d6028c1dd8101020b1a740b48b548147023c0b585a1010a141c0188fd3000201a4141894d020a16142c081eb0c5e00945aa818f03ae0f1c7048c69202e0ebc89c80a302b2156c12890bc83af30b42da8c28831f450c87c818d878e06320b5c085011e3f4c0008069129a04142c2858103d618bc0b583a9074e0f3c0638011024e0f94634833d16d2095c18d8151031e04be0978c870b6a322a097ca9f025e0d7c3be418fa29e45741fd8f0c82d72534012869d16aa08140b4cfd102b3285c64841058002161411d408f80d200040428105011e05641dd81ed02d608940b4416b83d645920acc069010a023c082818f02b105a61008b5282b300040f5894d060e2dd4468409f8a821574521854a811f027c042803102d20e8c00081eb03ae023c080816b02b2027c042803102d2023c08083bb03ae0e8c0008a8703e615443a681eb0411089639a91fc841305ac397418d985a277c5bc408f810a00940eb809f006205a41d1800103d605ac047815996a62d143978687090208042e6408f841202140478069013e00c40b48105004a075c1d1800103d605648a190ef227606342ca89a910b905660eb8085020a00941e38a8703e6056468f830c831b3e343cc41598efe1e8c1e3818d164e0c340ac8b228413075c13c80ad800207ac05641d7820a00040c783bb03d9063e00080852032041401281d682d30824260410580d204140428001129a07ac71d8a67026a0e9c01281f109da458209acee311a10416000808500d2027c4a6858314ce07ac317810502020ea4008857b1faa11241d18b6103e213b414a9159090231fa082c583004a0bda052c1eb050645048b288e902d20f1c3cc409f813e0fbc052409f814a0e9c0428025000207ac245894d1c7607c42768a67013e4562052c085000207ac0528011020a18bc09a4105814a021408288d0826b031c1e781271cba1f32082c61d13d5029603483b7014a041404283a9004a00040c7848b0269063e052848b00d20edc08280850752009400081eb043e02b605680a2814b02141d483b700d200044a68a6703d6122c0528837229e45741f99142826b07ac10f914d05ca456a082c583143502960128105014a15ca082c025014a214c54340a58c26483c27680a480d302140008069022a253409a8e3b10d101a603481051c760fba082c08500d20e9c012800103d6253453382f6811f02241d7811480d300040f5808500d2041400887eb011d045e3978a21176a1d34253408f811e38ec2df408f800207ac0828011010a01a428381730462367c2bd894d036a16fc6558a67050a045c229844916c2234454386130c362afc12b8b4d090243cc8898f951e120a2c0474117810a234408d861d0c3629541dc8114820b01a40428117020a113c3068b66820b021404481150062393403481171f82))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c02b80231c520c94329805312ee023c88a90b7057e05b44c08377028e04ec5ee819f1df6401c95a80d7019e44b443b8f8e82db014c3d980bf828e080a047c0231c5205443d98107064a023c11c8981071e385c5ee80be811f1ecc0118e2906aa0cbc02990c3071e0ad4047813d89522c1a047c643011e008c02990c31ffa06641bd813d0e41023e0d3835a8047014c51381eb00461b5c024808f1972080a061c91d0b5e2462047c02303d648e426a8325011e1ecc468837102a2041c05fc17711d9023e513854480930e6404740238046289c33d81a307120b241368049009a0a945e3895d140e0d0c4fd402380a6155c16782c90406008c05f80c3025700640c640c38046155c16482cf019228040f580c3042a0a942079235196a184c21940c383d6155c16782c900a6080c0118a27041e25745e38679013902fe05f80c3041e14244ae40c3842a0a9420784f6817f015c02882a5037d008e016801b00a6155c1648203019228040f58a2706e625dc0c680bf246a10a4095860f0c7e13f4011898f03e608444c688fb110a0bb45ae40bf806200a400d817f0659014e02982d30aad014e05f80530afa08b46ce80c31592257491a86510c7e1b7c8b1856d1afa27c2061c22d159e05b406141bf978e25720b6cd9d1761030e02989ad045502fe2bd8053845a3674500857708ca2b3c05f876103be092406182d51e16014c106866b095227dc01782950df60ebc0df913e80a708b46ce8a010aee119456780bf1c4e445487a895d05163e5c029833a817f2804543822d1b3a15dc2328acf02da2b2411f8227017e2574152840f08e60d0211fc7e70036163a116c22d140208fc713816d9cfe05b22c7c0310be908fe6ce822d140215dc232858f0b2e08fc2d38a010b3203ca2d3cd9d045a28042bb8465049208ec7854599950e421405a8a668b2f3674500857708ca3bec88a824914ce2a1c2c9c0b501e5163e6ce822d140215dc232824504764452116c57d045a0914121857b20f515f64d68e36845b15f44d6822b045a006c05f826c8afb3bec11f8ecb0af726b4719457783d6498c36b41a99c7606a22b6c5af0b5a27ba2b2c28f03a505162a1809b144611d40a245638c5631e2112c2ef044901969e08065186a215a2afc4d30819130e4ad8adc800b194c00281ea870b194c2f98384892713f473a4479878e307217ac51109ae14b2062c0250189084e10982f50985023e192808e811b247c0848b2880cf019c04644478a221f245e84431868e29ba206c821166d0d66312844685eb10141fe914685230bd414842cb96c20bbc5a941938862280a0b8c2111b26058e4be816315a62834501416393da2b4c52d4161803a00c4329816302e20584008880703d62e84000810b119d058600e802f0062484431a86b3255605842f385db0cce1af423c866923aa1ae20b8c01d02c6194c017803102e239440b6847900220e5435092110c6a2b3c11f86b30d1e3da478a833a82e300740b186150c1a00bc01886970596064c4038171242218d436d857d0d461acc1fa80ed0926058435b84eb0b1d064e00e81630d2e0b2c35e865300621a8411c835900221a9c1b981eb1742000434f88cf0b2a49744fa82870b96064c3c743598d7a1a5c30a860d081a484436d857d0ab64d1a165c653005e00c46f98e4d187632ac23c80110d3e0e1436a85b105960d64350823912fd058e32981db04da039c93281628a9713ac6b5854b0ca1157631385928a9718fc2c542ed8b6a0bb20d4ce230b0a05340d445498b0a0052023c0471d0210141fc8ec48a8f26ac1ba899e8a7f1b0c0ee85ec8a370bbc25444f18e2a0bbc0ff410f87e2043a277cc6516bd0d461a88c7a83f307f40fc8a7d09c700944ca44e18ad20fba26dcf452012131480140679cb6019a14fc29f0621130e78283f91e110b7616e896313460b7c4e742dd89860b745e0418f8ca607ac008840d08f2063c36d408f811e0b2423244d58c4a189c4dd44c385c62392260c257055912de28d857c863f189418f43c38c522b2a1a7c3c3069d12ce4f384b3159901ae484806b07f610048b544b386862f52253c4d70ba11286288848286d7135c1b544538a221204229449181ca3fd2241c63b0dfe23dc5e7446f89ae2faa236c3ef230511763b187e30e4d0dae1b58a8e8797135c1e5434d89ba14441a6875f0eee14b222bc6290755114e29588dd18f50dae3af877706d51146314897884fb09f4121823f1df9111e31386291541110e31a845a887b08e489a4439892e134c5f644319476042447f41458e7a05142cc442583f63192205c4dd08150bae0fd892a81ff1444100889301fd079e31c85af03ce1e942e7823f05d5102e1e38d8309021cdc646840a884718e431d89ca822f189408b4409881239f2210c625078e045a13ed07d048a3b32134c42104d209f475f4421847e08d41218ed2813f07f404f434b8f461f741a5441f878e0dfa052c6250149106e31e8d9714862f3a1f4c3c50c3e38f21dbc541076d0f96269827a87a3125c269871687730f1c1dc4367878e0d9a1e5c48117d10ee62a08a60876f07f40f2425d84ba1d3c3c087e10f4a0d2a1d6c62512250eae31c85af0e5e1e9c69243938c4a0e0e2d78d3486ff137431c8c5c86fb1d443ba836b8a2214b21b3c6250fa21d4c397874d0a9217f40f14365a422) (ReplayFast.packedGroup 6 0x5dc2c281cd0c22011c2a080bb0c62071c4e389e113c6106c3c48b1f0efe200c6c889b0838f1614314831304d20c0c0e389cd0b6a21c4397426992c612844b54249a46a194404f81770b0a073430681fb04d22cb41248b4908362c7a134c31318ca2ccc20f81f79666285459283e9003e2c5205dc047039a19442c28177013e26b42d0887f0b4617842f180bb06760cbc10881f70d760c7a0fbc1fb04d2051c7df8fc707fe3f12023c32f02ee194491a860d135a0a94186858501c647640e681c1004e06347fb84b91f9e08441a785e10bc602ec023826903ee272425089e8869f48d4306830d0ca216140718027031a07041978ff709722e1219dcb2f168a12845a8430d854a08dc0bb8c4b039a31dc2508c88854b05dc2a083bb0e8908de0bb85af0c5248d43188236804f009c6da42379a4a491468d419f828e12fa0bbc9ad246a18c404f8177039a067c7118237054a0c346288a5f0a22135c38383e0861b26b40bb81cd033e388c04f8237054a18a42408d350b5a00b462742a58c5230fc52983e106e619f462c4237846e0c4c63942378c520c4c62383cb1909067e4d6819f131d071e2888d5906e6129a0cfc177013e26b45a781fb061905f66da84b9031905de0e689ad00022b340008a7302ee135c00081770c4a09dc539417782ee26b4558803f180505de4d6817700022ac20bbc001013e073450e8a7281871444268924e8177325471b8394813f05f405d81c70382067c0848911123a027c19c8914813f05f40e080bb033e042448e8911135a030c0e392350c26041c19e832d0c6205dc48683e7013e23e20cfc1c7033e05f458d8b27039a2c7c1d68b20838f067c05d89ad16460424979419f817618a40be8107246a18444d68bd91932067c5988b1316b22d1c59e847f0dc1067e91a8611020e32645ec80bb02fa0a94314819f166a2c5c1398b41093e47245ae419f833e0ce4585419f8c5211fc1c140bb82fa48d43098107067a18c430889ad14ee29ec2d780bb17b232645398a6b12462e0205dd2350c26041c19e8a6d135a48d4309833d14ee29bc05d8a7482fb48d43098107067a18c44d686510b0a05f45378a7712de29d41ef819f06b629b20bec10702fa067e32892350c22326425f8db50b0a067c0a0818c82fb48d4306817d038e113c11b41c782fa2c844d68b2316362c241f48b1f038e08de19d890e82fb19442c292350c26041c19e86310c1a26b41bb817d130e2c2c11b8b2e82fb19442c292350c6226b40be898f169e2c4c11bc1fb191d05f6084817d122e2c440e3834f168905f626983df092e18a42a0817d078e260c11b83330e490dde084844f11da2464488832d07be0d6e26983c708110cee91a8613020e0cf44d6833b14da29bc53b81cd069a29ca19dc9ad02122c6c59181cd163e2c8419d83ad1c462c9a19dcb21130a1094592432d94ea042448b43299d563ce42658f208603189422842f7a346073425442ed804a3d02174c2fb14b10b7e5ac83df16690b264af82df13410afe2d185850f610aee5ad82ef10610a965878b45191e0f140fd82a513162d2c71d847d04362d1a124cc8f161e13a492b89a5135a18445a3858b193215041d981070e0a2ba20bcc2bb057e2c3c91a8b2d0c7e2d1c0bc8b3904922d2c217892b163d0afe15d862b18f205e44d68b4682f32ba415d854115ce1c143be81070c72232424a8179165a125c58f42bb89d22c7c4958b2c854b0cbc66f81fb0a92262a14fca1105de2862089c11309b2144431d829f0c4a1f4c2d682a513322d7a152c29f0c4a144431d87d30b5a1574592429f8902135c0bf8b5082270ce4288863b022618943e985ad16ad044e641848109ae05fa016c4d717d1009e01680270226145214ac431166d0a2e01889da80d311ac034426b88ea142c6564249893e146472a8c7b0fba1dfc3b383011bbd090e1a1811a847f18dc300422d81d635b2112c225149d023e0478adc824f0b5c09340538ea21d9c02942278b5a29e210ac98b041f2bf41a18a72840718a439841bf911e0cbc012811a834f24fc2e7419fa4ae13a417b8611097d066666e81959c960fdc71a417f8b5a111a0bece7d114238f20bbc3c90a82377c215877f04d505be27f8a8882db367493182a6811b023453e41539bfa25bc4ae81fd131900ce10f8032828b16b428385a50289046e5aa8a7d132a046c57986d703e613ba08dc00106aa299c583862516be1cbc395874d0f3504464c9802514f503d65378025130d02fe31291fd0e621d140f987571abd02de537851914e1023e568805d85de190c44740538932054a011c0c500463c2c029833d065201b40c640538236008c047805d159e014c0a38f0a80a7008c029808f00ba2b3c86180b7017e445205bc08f00ba2b3c083802305b204ec05b90112092260447686fd0722480c39486910d9234dc0be40d38c86164a05fc0d5056604ec05b901107da412202ec053017e4e64047802300a625dc0b681110276046c35b816f00ba03d476e824320de034c87240f58d6e08d411e8ecb1e76034e1c085e708520a7c8ee405d81d2017411a823d1d963aec79d938b05d2034c74c405d81d2437c76e90351ffa035c02e807d032a1bf4872930105d20aec87340d3832a01f415f823d1e7a3aac798846701ea034c97d416da18608f4785408f8046119436b82970f66)) (q (ReplayFast.packedGroup 6 0x1e65aa842516bd014e0298047046201e4009407fa1460cd47f7407980a6011c118822500f2135c0e68b4c80f308c40298047044a046c0e68053008e08c4112807b169a143403c851f232101e60298047046201fa029c07b099e01e427484eb00a62d145398b1f165a07ec1e38e7d02f21d5448a874d0129014e0408053165e2cd42058b1a80a70d64286809f16422d4c2408c0d177a14ac5888a110eea1d44029832d1a71027e04f8b27090205fc592409f8a1a19c46378b5c812b153c2ff84ac810348cc040850d012a29b453b8dbf14e9025691980810a1a127c1ac809516462c842a0924d03f6180c3ae831d06661dfc57187011a3e194c0fb4095a4660204175834d169d02065978b3114de2c6c0fd83c70a821264358854e80f308c4040809500f2133c03fc591068e2d5403d823100fe004c286809f053e35641b985b90ba1027e03d850d03f618a45f48363196207941f9812e812b08c4040834709ce2ca400982eb16a902061188225023501e611882250102005403c816316aa025403c8081046208945a6801502c6084403d80130a1a147c853407980f613ac4238fe300fa01e2040c07b010213ac4238fe300f207fc13981e7051101e611880791c6638dc0a6827c810308c41128b61046208945aa811b03f602045a6809589ce2ca44958012810308c409684810dc2004a03fc1ed169901f62878519165901e6874823500f2429a03dc07b00fa2d0c0238b3b000229c40fd84e9165624ac58e407d80f60d1c0008a7080f708c457d834904862cec03e8b3909d601ec6b5407d84622bec1a4824300fa48cc59e834314e201fc3098b2b067a041c0918a1d163901fe59d9257163a0f1c1bf8b2a80fb2cec57d82310692090c5a081e7167a18fc6b592571672102c58e407b8c7e2cf40f3860d0c562d044a98b0d00f60c5c59c407b8c7e2cf459583df0a52135c686851f08d901e604a90e903ba10f203bc1db013d01961318cdb002a264c0e6898b0672261a009c295130d002e0db83c70ab100260058009068a0d2440f80250fe9002e41a800905de2142004c06500fa020400988ab00121b1c916800a8013019400988ab054a21d403e800915d20dd4336889a80130194009807d11560204004800b8dde226a004c00b00ca004c004807d00f605ec083923f040629ca009c07d010201fc00987970eda01e412f808100fe327c45740138016004c03b807980fa020445d86ef114501de03e808100fe1c741f583d9107a22bc0e2835d0c7e15fc327888c8027002c040807f0eda01dc38e83d9002620f203bc81711a5002600487e880cb00243f4807d01020efc363922d0da62112021c62924a1002e005862511b1002e34a8009077e1fb2004c867054a070c0048077105e002c41a81eb01020dd4707807d00fe010a005c8350016142c03e808100fe20bc3db83610e3217e43b684fb1089004e91981c48017004c032800b00f601fc0f581811ef5019641a8375105d004e150800b8012004c0da80090026057403e8283006207bc66081c5073e0194058928700fa4134005851100f102c6943815d00fa02c42ad8669205902c6943807d0cd24112032d069206e156c82a40438d121eda009c0090c56339c21a80dd07ba1114409400b80fa020403f887515d2231c3db8d2f0b39002600980650dca01ec040807f1f02059c00483871f250026040806500f6004c00481831f610026009807b010201940b386e509e63e4c6728f610a3e3eb403c84cb1f420fbc03d80810016002405880b30aa615c47ba80430445060e28f818680cb147c0b380130366060c673807b00fe33dc2798f7b04d2113c032426980fe01ec6738ce51ebe3e1c9098e71099601e20c1c16703d6004c28f81828367059c73181b30d360a8428f801300fa01ec3b741678ac64f740b3418380f601fc7c48f870cd23dea0b3c01300f60204372807f1f020da47c981670ca609a40c18fce84d301ec040807f1f0220942918fb1030f19a47d6407990e60dd4435401380f210d404d8187002620e4134807d010201ec16088ab163e0d741e488b485831894040807b05821ee444442c180fa020403d86d30ed61d2421b83c9107d09a603e88c3115e223428780ee830f212c430809b107209a442d4079830a061c31582c10cc2202c1a08078854317cc15042c1810201ec03f843505fe33dc1608d0285ff1ab421a42a5854a219c16fc4eb008d0b061f18384854b0a9416088a9054a0b0417f808100fa22fc16f889506ba1da43af875309a2373c56183f309990bfe15282c10a1e22fa16fc2a5058200fc41588bf00fa020436982038eda080a160c845008e13a416087670eea133c43642c180fa02041ae91a7110d0a9646588ab1136011c03e80810dde1da43a984e9163e39f44614269810201ec03f83c10dda1c72124c9850b062c8a11bc5a10f9506de0db8b5484430bfc500411f86560884200811e838f29241778a40833f1adc33f84c90d4905de31e898e81770f3c1ea80550581027e156804d03c1011e000804714de00040238177039a29cc00084a114f1011e05d809f008e08dc4d68b35164e2d4c16f84d3078e0fbc8b440bb813e011c11b92350c22224428f82731006067c24580bb1e72462c2009174817702ec20183ff1e6502ee8b884051e2d027e0bb81cd0676092491a8651013e) (q (ReplayFast.packedGroup 6 0xa1c0508cd11c7e0ff406f8e6081b702e4143802b0246036c050818901bf18b431584ed01720a1c01581230142037c31781c31132047c0e681b7016a07e20c4c0df0c5a09c428a88990312063206dc65d0cb64b3406d81bd2422078e7f48454837b096472582590c5618b41fc81bd1ced075e1ef883082471974316865b1a0a048c67e83cf06ca116c67f83a907f60f540278ca0824710046878259194102e601580b90246075c07d81db19fa34141ff814d1a11075e143802b017205e4315862f031703f465741798cba18b432d81631a0a0fec2008cff19fa0d941e741638c5618bc0bc862b0c5e0fec05080fd1b09028606f865d0cb648447f4845511160282091ce691a1e076c7c58cdd019f3fa407940b9850e05ec05c402b805618ac31680cf050e00ac315862d0c5e060c0b18d8f1402046e0e681f0819f13b4315862f039a280205cc62f044a046a015c02b050e02e404580cf000e392c162865d0c56196c12785e70b0e048c6ec8365104a3ef2067c0b901161974316865b019e39a47258365079e38d420083ff19ba053473b40cf8172022c32e862b0c5a196c1278259019e117c0c58cd119860ffc0ba8cd5039f073c0dec1c309d9062e6f18007800e276a067c08b00521974316865b079e0d946638d851b4a033c9fb868b258e33a42898e0a81730b14045865d0c5a196c1ed81bd07ee0fec05c818b1c5502e616280ed03ae02e471a41bd87b6022c315862d037a078c05c81e79c6a0fd40f2ce770a7613b20f1c0ed058a075e2f383151f7a07160e68cf4837b0b1432e862d0cb6061c12c8cd107e6330c0c5c3cf08b60ea41ea801b04fd061e32e862d0cb639a466e83f31c6a0f3c28a8fe1009e110a05cc2c50c5a3f8413f4087819a00840de8cf48057197432d808b0c5a021c1e78365005602e4248818707f6062c1468d9302f6362a0c5cddd02f6374a0c3ccb7051a32ba05cc62d010e18ac31780b903e20734092c55f0ab102e605c862b16aa02e4315862d05260eec31581250e2e2d7a092c62b0c5a18bc1b18aa8817318cc1dd82d905ee12a428d830916a619143de87c30ea21a1c2ea8481039a061a043c08b0cba196c0c580b906ca021c01540b98c5618b40da408783160fd41fb8087051a363c0a68cae810f375c0a68cb6805736141468dc8805318b43178029010e005c015808307aa02e410b8125038a062c67e41c58c5a196c32e80c70c5606d60ba81b385ee1a120c5cd81051a3712092c0b90c5a205440d881107a2203a05cc02b23f2062c316865b0cba031c05c8ff3024a123c12a82531f15062e00b80870052020c0c5860b17961484187419782c6363a0c3c62d163e373c61e41838c5e08920c0ca671c4105fe31584f082f718ac7b54179844a058c6c541718cba196c18341678c5628620aecdcd006d048e32e862d0cb603b409180c7091d048e3048605019a12da074c0e903a1046e315862f02e104562da874281fb08940b140f3880238d206eccb3198e156c670406980d229ca05dc92701750306060852481a70c1478e40bf89ae080205bc1db174d02ce92285e880bf18247da40098012017a058c009032d0256004867680f3002493a40698902237a029c0530bea081c3354053841a33b2024cd01192d008e0298529004601e40598d6b0c7e29dc5378a79016e120a011c05304620cbc011811b03860004069402380a600041188d6b09d604bc31f804916622c8c269807d15da008a024c23100a603146b586130c1a04bc275800100920f6c1ef807d03d601a4161920e80fb35ac30988d1000248fc04a8a270a8a03f2024c053018a35ac30988d10c7e04bc0008049163624443138115067a041c03e86cd175d02566b58613067a15541b6407d80a62be46b5863f03d62a0c1f78f05047a42fa024c053018a35ac31f811500a635ac31f83ef00a613ac5cf82310092091411e82912162179c2a5404980a604bc275800104623c8476b84d3047208d477a8ec500fa03a4024407d83d607a4782407b89ae0df473e405380f6025403c8053025e02fc5a58b1f24662d1c31c8b45165a3c4c03e80b0817f01e404a812f00f6014c28780bf164e137424c8b532476078a05fc07b00f20254919850f025e02fc5978b1b09ba0f1c24c923b095502fe26b849f06d62d3c591837d03c5025604a80790c860374029820f14f648cc53b8a6f06d601ea04ac0790c8603740298001008e29cc53d84e9246629bc5368a77083e29d203cc23100f2046c0eb8231012a01e61a3807880a708c40298001044a037453e80810245014e1188053171a0256079851b0235014e02980bf02ba0252091c12314e5057605f8053025e29cc53a86251f8504be45c9256817f02fc0978b4524ae079c31f8b46825f135c597862524ae18fc57c83ab166102fe05f848109ba2c8457b86251b6102fe0298a73168a2c7c1e380be812b0254091812f15fe2cbc590845d143a2564575412f89021894205802d1635048e536840b14e9037603c8053865e014c059834315fe037458281e708162c044cc8af681bb0d0c059923316022be42508b0281670d0c1978231013e08542758d6b0c2218c431f8af906862c041ef8aff01660d6c57b40b386862c0457f889107763bdc3be873f154a25d2058c4d318c5027e02384cf010213ac04acb1f10ba2d12040c4e9008d) (ReplayFast.packedGroup 6 0x8431585911f15022e0498071004215bc2b88e6901163a0a049c021012615ac7c540938c12181431589fe8117172c043c023132501c601080071c0237d465d856f07f637a2020cd93000e18ac32d862f055a03f2010c0410042001c315901500e2161c2c885530462021c66a808b19860fd409b8cc6811732bc66a800719761974316865b079e112c21380c7055a32840458459090e1a640dd933b01963cb41698cb2810f18ac010901500e216440038587026e08c4003862d010e024c6fc809d1c8501c666e8d931cee01c4049406d800e096a020d01500da0084003862d010e010466a8df91c86090404ec3f71c5e0f3c22584270aca3422020c0070c5a024c65d8cbf198e0ad403183f519860f3c21d844b084e332c6508469008203441478165033a1b8c66c4093800e18b420183fd1c4a37a41e7844b0482109c2b28cfe810f32bc6c283fd1b1d01b6003806d0042021c31581370b21022e3168b910f25021e66e8e7700e32e6c06d406d84f2019466e853b1cee0ff406d91d91c950196315858680771eec108402183e611d401d8021198601941ed8a130c5618b431781b70ab215443c2873b0abe101a032c6090c0a18ac0ca8e2504120ff41198e2e804318b4317805b1dc2019466380710a9a0a1c1e78023084e0082032c08700b601b4665839d08d2001c65d8ee100ca07cc32e86090c0a18ac316865b0c5e0f3c4938427018e112c2a682a91942099c66e824b041232cc2d4800f05a2223c0db855918e204646188419050203e40b540878c5a0f3c31780710a9a0a1c02d8ee100461824302862b084e112c0e983fd1a1e3424119820880e3016c6e3406d8c5a0ea421d83d680cb18bc10882f3000e1824302862b0046280411282c7001e27b42c880650aea0aea01dc62b0c5a18bc509800a805718ac41b40298c5618b4317800a801f02bc003c0070c56003c014824f1edd00a6007802904323372007c00f0c5618bc015803b07de01b4725807105f6071c1ef82bb14b101c6315862f03ae1032036c0070c5617742c3403b805600a4007862b0076095412c8581195e022c00385a905b218ac316862f111e06dc2ac840d092e0f1c2698dfb0e6629f419a81a7095d00ee01586090c0a18ac316862f0af2167c1d38e35007601b417d800a80db00a466e80e5000e003c315829f050900ee0078ff3061212a40b3402b80521824302802b00da167c66e801d05c100ae00380290c560fbc2c68e4b19ba076c0c385df23bd001e014862b0c5e001c015858d19ba3a0c072826d0036007411483f11b6e392c2ad822516b500ae014802b049e00ea015c00707de00ac12c8007001e18ac3178e4b1d0636dc2ad883105760ba2015c093000e00a43158b5b07de0372003c029001e1974302862b0cb6154c03880870462095412782590b02017c6708caf196648440ea8dbd19961b644aa826f196e024c01583650532001a049c00f0c5612a4045c2fb053d021e038806d805218ac317817b0b223fcc108818b0c5e084431580e50922076c0b8806c80e300a430486050aea2ff4038808719b900ae014862b0c5a00aa043c0e50b6501c6014803b849a3372015c3cf02ea330a014c02b0cba196c01d8365010e18bc03882fb00520bf430582991fce18ac31084a914ce103433e810c810f00ac32d92110cba00ec1b28fe908aa022c04e8070807701c4118802b0c5a0f3c01d8255049e13841bc8093197a021a049c62d079e00ec1bc8f2f00e20954315840102ea073c73040879c5636046d08e3901ae3fea01dc62d079e00ec6f08086807718b41e780db00e2003c3158ff3061200ec2548a3b17f22922038c02b00e205ec315862d1736037a038c02b2422197432d807103c60d92038c0710c5a0f3c043c0f31cd101c6015865d0c5618b432d862f0b223fcc108816306ca0f3c036c03b01fa33ba01dc00f0c5618b45148a33145a28bc11f8a2a8057003c315862d0c5e01b401580711c7e378c20283cf1c96390c213859109da17247f985dd0a5208447278d8502f2119c01d809280e300ac036800f0c5618b431783fb07ee39a47158591079e3fcc213821102f20be46c5402b80da05ec011802a80db00a4118802b00da179c7de80cd037633d2036c231005609540368d85049e36940ea862f0076003c315862d0cb638fc6f1840501ae0f3c28a8e4300e2109c276868b0d1a074c97292c70da233fc674929d0882382c69187f10c0e37340c28d3f0dfa3582036c62b0c5a18bc1fd83fd00da39842768fa90292070c0db8d29016a0232036c3f707fa0fec118802b001e00a416c862b0c5a18bc2f38fbd0b5203346ec842703a6021c17d81b7111e156413085d2805701b4007862d032a0f3c2138f8b0896074c68740218896074c67f400f8c121814316862f050e003c2a6821103ba249c12a82470b3e0fc40cc400f850e00ac05c82310142008404391f924222e6c1f7801d0aa602746508caf1986332c4ec842719ba093c2708cb319c20a2c6de8cb7001e1b6204ec087173618ac316809d01bf079406dc4031c6902768fc801d01da197432d85e706f23a1c1b281c30139021e010802901b6179c0438fbc81b7343c4b2819880430964010862b0c5a343c725896503cd008612682590c1218141f78575038a0082050c0b901b6028412c8e688143036c01580b90246)))) (q (q (ReplayFast.packedGroup 6 0xf3c66a8007001a18ac01e823709d900f6650862d079e109c0038cbb001a172432e865b0bb6116c1d48927017600f465740658042337202dc62b0b1a3372020c02100b6008c020405b8aa618b41e780071976003432d862f0896015422081290bda33441ea8ccb0b0216f42b5802b08c2042c6598caf0162064419140418c5a196c1e784270042335401d800b001a001c305862f0082249c2a6810b00620aa42c087f301462f2429140419942001c65d800d0b92196c65782ad007b380c15982b119661bd465b403b80160034003865b1be214c401e40218042003e020803b001a003c0054041801a001c32d803d825213842f6403b845a002a010c00b004200e420083f7045a38fa01cc62d079e002c116803a805f14c427640218042390c316862b09da14cc005402180160fec01085330c5a0fec010862b09d90086005800d1cc2003e242851e801700bc010800b001a172400380231a2a00f41c681cd0276003c0a1805b0072295c73c8df9056e010202dc62b0c5a07c4695403d8c5618bc3168559001a0084017803d00b60f3c0a1805d9c5e134c5d2405b801a002c003862b0c5a18bc2428a6900b613b46fc405b8c5a18ac317800b001a12145348489004200bc01e802301aa109c0a181a1027638bc69581d1089600e470981730122342201ec029007a345401185c9071a07240a1805b00820abc20a405b800e100c6fc404181aa082a017c0210016003401780411ce6016c723862b0c5a13b41fb8485079e38c202dc62b0c5a2e6c2768e31090a07342548174808300bc01083fd1c8e2e6c2018e30805f008402d802f00820ff469f40419736100c69e402f80b60084005800d0c5618b40178d4b008213b41fb8485079e34f202dc02100160034003865b033600bc26384cb008237e4721851d1b664ee41d285ea808318ac31684ed08ea18ac316862f090a07346d185bb0ab100be017862b0c5e05fc206402f839a18ac317840c804318ac316862f19b20084654802f19aa131c02d81f0805f4054005402199b2008409d8ca48043050c66a8107174a0634262802f23f2331a005c00b00420034003865b0bda04a427080411952050c66a40419afe050c6a383fb1a7d002e003800d002604a432d85ed09c2002c01d80210c5618b4317804119b2335402e8cc68083001c094865b0bda13842c0862b0c5a18bc02083fb1cc2399402ec4ed0996016e0e6840c8083001c315862d0cb6391c7218de9033613b428e81bb0396369416a822f027e00c43f8403b9c4a38ac1fd8cc28017001c00681290cb617b4270862b0c5a18bc1dd815909da073400540378ad21632009c013004618ac3178037044a27b201bc62b0c5a060c4e183d113ed004e315862f002500ae00389fd01b232ea010c65d099e14f452b400d807600ac003825b0c5a00dc0208cc30a2a0f3c006802119a203640158cb3007608c432e862b0cb618bc493805b00620e9c1d4854d198e116c055829b08c60fe47fc8cb719aa337465285870aa63dc40ad819109da04e42998ca909963362020c021006e3344006862b0c5a18bc1f98cc719ba161c2b48ce10b96223c5a981c1078e02d46174037801a00ec118802b004218ac0208daf056600dc73485870aa638ac01e800713fa1f1a01bc021005601046d7800713fa00ec118865d0c5618b432d862f079e145473485870aa600dc493805b00620ea42a6845b01560a6c7fb8dd31a52238c93e8cc48083003401d8231005618b420083fb008236dc6d08da5079e3fa45408477084e33cc6ba8dbb056e172c701404187f61014200800d007608c4010862b0c5a18bc01b8f650b0e154c0208de31c5e15a471c85cb111e2d4c0e080b50292130c69040418cba18b432d862f079e1454493805b150200c41d4854d08b602ac14d8dcd1b92348c471927d0c9900de01d802b00d9003601d823100560084003862b0c5a37d465d8d9b13fa003434592c708020fec6f28de91c022a0423b85871af638146d4400d800e10046f2862d07f637a41d38fe9006e003201dc62b004200ec020805d0b2239a202ec62b0b223d92020c62b008100ee315803b0083164466e403b8c56008404985911cd2033c020402b800e18ac32d862f00ba00ac2c48d070076364c15380fc8077001c32d862f03be00ea015c0070056017403282648057077c125805d000e182c3158d650f5e22c450f84a90056060202ec021000e18ac316865b0c5e01c4045805d013a3374668856f0ad6092c6638ce1055a32bc1f985cb1986023c447851500aa0cd40e08fec813b0174143808b00e20084003862b0c5a196c317809d0ade15ac12582ad1ec602847378e3f056e11c41fb83fd114a38ac6d6838d079e02ec220868b0ab2109c1cb8e530e5a1ad420b40a18c5618bc1fd8e4f056e172c452838d111d0276010808b00e239a404e8e830ae23e2a04ec2310c1218142d480a10ae50176045823100e2008404e805d0ade15c47348e83014302847b28d928143172c15b862d080238d41e78fe9084e380c687405d8042027404580711f1615ac1258f6300ba393c1fd8e6e80bb18b402e8e3f08e20fdc7158dad079e1a2c34684270e5a4d0422c8d050882394c37a839d083216546e9405d8c5618bc02e409d811601c4010862b0c5e3374668856b04963384657805d8b962d4c02e87be8127) (q (ReplayFast.packedGroup 6 0x374057800701a900c6018803d804603e2018c029006100de01b82970dae400401bc09d000a00f401b810d009b150c6d183c50e8900de01e8029000a0b3c012838903622edc0058037013a143c9ee8967004601d201ec029000a0dcc2d18031004a05b45138037107609b4036810d04ce0274005850f013216a432985a30b7219bc3ee877f1a3e07cc15687fd007a3d3a01bc023012d00c6005800500b604b43e887531862043464e855880530434329889f005206d4015ca1701390046632810c800b07340e08005009a007c18185a300220f3c01584ed006d00ae008801f0b460f3c002804d036a1a8c29c802a8023168c0028031009a0c0c03b803700d6168c21f844d00560c2c008800b24961e32018c01f00020c0c2d180bb0062007408587bb0e3e034c07082a30bda17c401d8b6c809b00042d1804d016d01de00f84ec80d70aa424485451ab100de2f685f1006e09c2002c01f021a0c0c2d183e10382072400a82e50346039400285ed0b520b5c3ad809d0c720e2c68b835500761dd43c48975015a01ac13a83c707e62c7c1fa852e80d708c4181838d0b461724143826703b20ae467882a92742095c1518955020a1bdc173400587c2068c0e481c11a66168c3d080050056049c065401f839a002c18185a31ab202a400f85ed0be20b5c925858d0ad201ac01d802b26e2058493c929f023d01ae925800100ee140c06e806b096a05f200fc0eb060602a40e08d59003e0ecc246401f80164994925848d003e0c2c93c92ab023f076c3c640a99ab2168c05483bd000a00ac00f8538815307246ac8d330151017e1c68c31025a0e3406e805f09ae492208dc05f00160274398876d1a7602e208cc42f038204b42dc823b186222b4005406583660192086c1b316a903e60d984e2811b06cc04640f3836606fa076c1b3032503960d98b5a81bf06cc2a340dd83661c5206dc1b3101903660d9882881af06cc1a940d583663022068c1b3166d033e0d98c44819b06cc55b40c783662f4a05cc1b3163102d60d98a32816306cc54c40af83662f9a055c1b317f5029e0d98bf0814706cc47a40a1836629f204ec1b316bd026e0d98b28812f06cc4f2409383663202048c1b31699023e0d98af2811706cc50c408383662d8203dc1b3125101e60d9899e80eb06cc4da407383662922038c1b313a101b60d98994809b076c0ee804d2779016e281805a80cb2d845af87471631018e27584fd195a15842934061a1120a3c7cd405f85da1032001c0030a0101760018c7880b7000c544405580061d92020c003062d00f6001839a8077000c47d4039800614da01ac00318d100be00191dc8057000c330402185b60b8c518401380462b3a007c3c70435002e00581c3001e2c7459d8b3900f62caa007c0231312003c59d800b120a070c190808916560eec59c8b3d06ae2d02007cb4300560bbc59d400b80262bec0078a710026003c0868021001613ac7118d6b0c7e2d0422b8b3c80432cec010802f00462ce44c48b2b011201ec58e402f96722cfc5a0800f14e218a492287dd10822caa015c00f021900a6001816e804300845a140138026008605a8b3a80272d0c02384eb001e020459c8013153a2aac0108ac1090203c455d4021953a48cc55d841f1579004e59c80130042255c61940218102302a009c081163a2ce41e38023002624cc477834d1c7624f2009c047099e0424510400f804a002e01189888013168c19283711fce1ed403082aa800f0f243fb4003800618ac316862f024a000c315862d0235000e0108e77000600840038df9001639e4315800f001238bc0148a130596172c73040038016008473c80071bf20adc001865b0b9217ac2f6853f1b1e004c11882511b6600d4039933b0df24d2c6848eff1c5e00a41c68ca325c5003e005800e80430534001400f80061814315859104a2017a006c2b31c05002e315862f001607340db800d038602d2006c00b0386002c315862f0c5a07342ac8003001a14547fb814d081a134c0468d2a801b002c315862f0c5a07342ac80290006053402e400b8c5a18ac276862b0c5a07c4001800b00ea001c315862f001a146c0db8fbb001d0036001800b00ea18b4315862f001a020c0078c31036e0d9c2ac400f800e02a41ca400d800e000c00580750cb63424007800d0559003e0038df9001e363c1478166801f000c006d30f1ced002e0118003000e18ac316865b0c5e076c7b68225055a2b6c0cb4009800618b47754003801e002c001800907fa100c202800d0072121471f400b94ae000a004c003001a0024005848514ad002e001862b0c5a0f3c66182f702e90026001800d000e196c09485ed19a20fe41ff8cc708ee330a001c00b0c5618b40108cd50076331c0018cc307e600bc66840038042002c3168515000606bc65440038c5a0f3c0108cd50076331c03180071976003432d804100b6019401e844b00aa11042f68cd107aa00ac036800305660ac465986bf196d000e6578ccb08c208c40038cbb001a17240018071196e04c45b28683001232fa038c00b0c160e8c1688bc90645000e118800d0b92001c32d828710ca0a9c03c8191000501b6316805507aa0034003865b079e112c2f6805b046219740638515001618bc2a6824b012e026c14d8cb309f23fdc65b8cbf014e329201ec0650042010402d82310c5a) (ReplayFast.packedGroup 6 0x1f40024017800a15fc1f7400d800a1ecc09781070046009419780f5131628744c24009800a194400285030cbe04bc00680190b0a48d43088009002e0f4c25c8db5021624840c6401982be001400692350c22005c25c85050a06197c6da818d02aa03ec260400d800a13f402380190036147c0068afd000a011c57c800b09fa140c28684d7003a19241f78f0717a900760028047091600748c5400d800a002c27e851f008e140c010800d09160c4400f847b0a1e462c89784d705b900360028021001613f428f812f0c920fbc108850f02a6001484b90a307fa0fe4766800d2141008600284fd025e011c10a401f962e00140238311003e0084164401f8902281200ec47b09022eb200dc0050032011c00d86490046001409786250016494491680390846127c28c867d09ea0dcc567815106da0c6c426898e803700140908019800a04bc27e85030b0a160c00d83ef0031006e5a7801b14e62b4455780690661006e31492450f462d4c5a28b11022a0c6200cc005246a184427e85850a06122c2c1812f063e0eec0ab84be802f224425d8db91006005c00c80050ca225142e0815504ae09642164019800a388c24540178976224440184bf1b72002400b80050ace197c023865100320ab409781e08033179c09a4017897e001491a863f028e1702008d2350009002640284fd0036005c00c8033003a004425f804b23f20022008c805009e12e40954009800a007402c805700a209c4216848b0bce192408740078dd2001601e8009000a0434026809c800b001c0048005021a1894008840d002b135c13b4007807e007a002c03f001200140038015011d001601f801f021a022c01f85b9014207f40028625005602740028009081a140c005851917c2223c2d0848503960ed470e403f807e001416680a0807f00240e1803f065e0014086809d008604640a280f28087043403d808f0c4a0dd400583c30cfa01ca01fc1c300f6002457c80c704760124086402b8c4a1f4438184e718be224408383bb012e0cda00ac009003e10341aa823b00163d2400a401f800a00240118025247201e406f800b00e23d240514011986200260e6809d007e028400480830c5216e42d680428013002402280110b0216843cf85bd000a0ecc7d7809303720f32008c09d000a007c01f80fd0021002604e803f000a007c086802b00123192022c03f039a039404e812d0c7216d4021c0dd0fa500261e28008807f00fc002403181921492002c031039a0244021800502260352002c031039a015400280d5170e07c413b8b1e800b01140f88004808b07340184005810600c408683c7000a070402a838d144203b408b8bb5008a07f40fa849b093a036404a870b00a50156000803080870d9c0864031807a0284018803d0ab2218c2ae840c806300f42ac8043007a00c41f280cc8063070c09e8043007a2e1c3988757120200c4068404380d600f42ac4031821201d2014cdcf0a2e465a003c00b0052054404e803100aa010c003846504ce03dc05c40438062194c020810d0c4a00a40a8804301b6198a02ac02902a2043404e80310ca6028402a805b0082218c28780ef0ab1016e312805b0932156202dc9a701710156086809d00621894329889f00b6019402f8af8805302740188007021a0dbc133802900b60172014c031005204340038e290c4a1f443a9808d08f21562018c09d01e604342a1862500da0094050887b24a21f443b891af00620154005406d821a150c312872f0e9a00f4050882700d9025e2ff8100806317fc18d85fb0061024e2d08d5080f700a433c40779792149a032c49f017210448e3850d012101760328c9e80ab16e43c18043893e0342014c1c300160174021810d013a00a4003805500cb104405c40558a86189403b402981060174021809d0052029c4a480ce8053027408685430c4a1d1c05787470b92127c31d80290fba1e449ff8bd70b35010e0a8804300aa024c02e80a7013a036c10e405580860174032404382a2015405c809d021a001c2a1807b0ed648b43b880430eb2306c050407b88221b4c35580ce80ef1c8c1b74075892e12c2035c3c702190186124809a80a7008c06b40338a0600ca018c59b18d6185a014c0ab1082027200ac90100f50036073925b23ae012c0a6800d09263904246400da4b6005491981330062179c36191d70036053411581db00a6008c2e4806107be003426b84d312c22c7c24286bb0051003684a916921a2448c7d286dd001901864f38969137a0f1c26986f280a748cc029848500462cc44db89c9014a26ba029c023136e27241b389c680732cc44b189c9076e25ca018c0e708ea00c4011864b0ca2184c0a584e909d632e426a833f042a00b44c34037930a15744c54031829a011a00ac037002a00dc02992330266168c76380e7197200c40ed82ad0bbe11d43298039029648fc274800b1fc6008c10a89c500c2202459840618a1a202401184b301e226f2029c0370ca100c601b80e708ea09b400b801d0ca213ac0298030806f168c2f386c303b60ab2018c023042a2b3c05f89868053018488b4009816207f405a4007800e016c08686250052001406e811a800f00dc00285a3000e002411082a680130014018800703e602740868da318b61562003c031005200dc1b9832500120dc40f98151021a002c04e866d0016))) (q (ReplayFast.packedGroup 6 0x2d3c007885c809300040a7815d04e1009e1f78141034204e401382710dc6002c02480370a3245d2024c04900320f1c02c83df169d016628c846c80af00dc024cb2f078e2c6a007c04d009e003c00f83ff00ae134c00c800509ae012202bc3ff006d01265a2806f168d00de01b8b31166a0d7c597400f809a013c23a80eb04f2040c02a861100922cc459a8b2f00ae12ec0078b1a80af2cc423a83bb04350126027827900aa1834308804d01d6040c20e84d3003212ec017c449005d001e00380330092057a002c06300090036006821480ab35ac0024053801a2b3a028ccad0009013e7118004809b2514002404b801a0a72024c6490009011e2758004808b194400240438c7e001201ec585000900de0068af8806b00340f540338b060012014c00d062100862748004803f00140148023003e00845918061108d008600280290002007c5368359006e0e0c59382bf16420edc504401f800a00dc01a80890642007c00284e9000221fc1dd80210c524914019834b1bce2d5a019cb5900de2d4a00fc03d000a00dc2748321004a022401a85bf0a3e00cc144801f0b5e0d2c73692448067001401b8321011216fc2748025231645fc8c78f1309ae00ca01ec00509d200240b48d6a806f001400680010052004c01b8063042900de002800d006a00a4009801d006e13a429484d70a2208048c5838f225a06940744037800a13a4004811d0faa128c102818c803f2cd400f8b4a80530014014802301ea00044b7803714e613ac4a28044806f008c2ae80f48053010c2698029092e008c01e4029800a38ec00280430052011c27584d3006e2d3c2298b44808f010c022c4d307de45f41ef885d169d010e014801d000a189c1c18b31128a133c42e8b2e806f0f1c10d8367168d00a60118029130e00140148037057e2cbc5268a0a806f2cd4014c00509a6189c252802300522e7c01b804304ee2d2a021c005173e134c00082bf0aba2d1466f8420806f00145cf8023006d00a600284d30086264c919898d0052263a021c00509a616142c18b5916a600a61e38028807b0e844c64035801a010c01e803515f1010e011800d000a18fc4a38980807b00144d6800d007a2be41f7917d07be2c0201ec005001a000401e863f128a35ac10a84d715f100f6002800d15f2134c57b803d008632b42858b051caa2c02021c00d09ae2bf201fc005001a00042a58214807b0034002802324662be401a8e23130100d6002800d099e13a457b8aff078e373c3aa8739232e00345804033924a2cca015c64b0009009600491d90761007e1ef84d722f9006e002801b003e139401587790b0a009400284e50a0612142b08ad50ef21614102821f0c920fc40cf8902805700d4019802b010d00e628c800a806b0094019ca6f04620444015c01f044e00ac3128a74805718ec0158a78805b0f7c2c59184805700146f3826b0fa5007e539801f005a135c0158089000900b60028089156a104c0028321155e0e4c598401f804a007c53984d700570bd43b991af17a229cc2888a790b5a49243128ad0803f00149198a73004a0bd43b991af17a229e42da802312f5006e00f801b005600b45458b3112a62aba016ca73005a11ec0118970805b29cc0168023060100ae002801b09fa13940198561003e149c01540338036007c29a802b801a001427e84e5040a063c05e8b9f006a162a00dc005003613f4272801f05e235ac30884bb077600ac23a8cad0a1600cc01c8a9106a22a5a01cc47d12a62b42019ca9308fa2b5a015c01f004329d453d821b14ed006e00284e91c4601a42458a73003629ba00fc0050642001491980050c7e13a46b58a73091601a4012801b89ae397c5f440159636006c00a800114d9005658f86290029006e009800516360bc427589450033003457b8b2716460974590401380462612006c0050026008400c8629008e133c0158b1f1f860014009801b0042007c0158b1f001a006402384cf180e309c61088e1076e0dcc1f08a388057007c015803318960f1c50b8c5280670014015801f0382006402384cf0066144429687750ea2373c74283c7129d00ce0108b4a805700ac240800d003218a40198019090218a4061403387062cc2015c09f0009007e00281a90037001401182df1316001400e8023001a070400c8047099e004c4c2898f11da05dc28883df1cb23a12006c0051c7648cc04380051c7600643148013004600ac0068481003600b44db400d800a008c00f8e3b00260b7c006402b800a006471d81c1004623c400989bb021210e44e4401f839a070400c8013163e042448a401d8046261a00cc0190002007400f92330009007e010801f14e500960118972803b006400080131542001400c8001155e2b3400e8627000214441938a7880430b7c002401f955e044c5684019800a00640d48001004625ba00ec2df14e50066002800105be29cc00c801b000a00040098a9b0902011c26780fe803700142408047099e0f1c3eb87750a5d006600280010026011c2678ab5154e125c1e3869314f1004e0408004801b271c21c8b1e800300040128023002600340028025004604bc0008987131613444c2400d931623844c340018026001406280011ad618fc275800d03d6008c306812f004a152c02083cf0d7644fc78183fd07de44e2009c00d00020094009400d801a) (q (ReplayFast.packedGroup 4 0xf7c002800d09ae084400a83ef212a07f44b740058002002c00e80230006011402a860d001e134c0028012801f009c1ef895d0b16084400a8541008200642158013004a006c0fe90948007002c000800700460074013801f008a005c008801507be184c00780030026134c1e3802d22d2142c5cc83ce8007007c008860d0002002c0038045002e184c00780030c2200740118009100212ec01d813b01c600d402980670096084a016d18300ee00d40299148801f009c00e83df0046003426b85112306003c292914903560db4029401f8016001c013801d003e0fbc01640278046263a00fc00b003a135c01f40198046260a00ac0231319003e925846c8017013c00a8009001606ec02a86110c1a12ec004852700a200bc496400b808a013400a8025001e013c000827923e6007c00c91830016146415e84811659006600c802507f60fcc030803700b60ca40a382570016146403f40198012021200ac00f009a013c0008059002a11d413c81c300ae00641ef8027078e101c39b87cf0015009e24b8a751c3e245a00ac001009e013402c801f00c2003c01383ef00ba070c0248015028e017a030c3f307be00da02fcfe510ba0cb202ed1f300ba2cd45a583df0a22460a02ec481163e2cb41dc8b4480b729cc2408ad680b30134598804f0032) (ReplayFast.packedGroup 3 0x2800300020f1c267827b142e2cca002c001000a2cbc2ae8b44800300140058007163e002401e800106b2000c2678b1b016611bc2d08b088013002c0028b1f0012000c2678b1b1646114c593400b8042000a004c043000e00cc01540078006008400184cf0026005426f801c800b011c001c005000e0fbc001800b0002007401383df001a011402a8611001e00242f380288013008c4ae801d0022134c0098009097a06ec556936b09b600e47d3828f0422425a008c0392305003e29a8004801b007401383df07de003426b8511230600c406081ac800b001c001800b0002008c00e895d004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39210 : (runProg 6 (evenMask 217) (s39210,get4 s39210 0) p39210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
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
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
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
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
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
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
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
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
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
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h91 h94 h100 h103 h107 h109 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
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
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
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
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39210 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4170,Z7232,(R u1 Z5 1)⟩,⟨Z885,(R Z5204 u117 117),Z885,Z885⟩,⟨(R u36 Z1831 36),(R (R Z5755 u107 107) u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u57 Z2947 57),(R Z6526 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4544,Z7531,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5336 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u36 Z2047 36),Z5850,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3325,Z6708,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4937 u27 27) u91 91),Z7668,(R u65 Z427 65)⟩,⟨Z1222,(R (R Z5438 u27 27) u91 91),Z1222,Z1222⟩,⟨(R u126 Z2390 126),Z6076,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3564,Z6838,Z3564,Z3564⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5089 u27 27) u91 91),(R Z7825 u52 52),(R u80 Z680 80)⟩,⟨(R Z1600 u91 91),(R Z5559 u109 109),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2699,Z6370,Z2699,Z2699⟩,⟨Z3778,Z6976,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4278 u107 107),(R Z7281 u52 52),(R u65 Z25 65)⟩,⟨(R Z942 u27 27),Z5230,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5776 u114 114),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨Z2965,Z6598,Z2965,Z2965⟩⟩,⟨⟨Z296,(R (R Z4606 u107 107) u117 117),Z7558,Z296⟩,⟨Z1118,(R Z5376 u114 114),Z1118,Z1118⟩,⟨(R u121 Z2117 121),Z5954,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,Z6751,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z481 76),(R Z4973 u114 114),Z7713,(R u76 Z481 76)⟩,⟨(R u57 Z1253 57),(R (R (R Z5467 u27 27) u91 91) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u109 109),Z6138,(R (R (R Z2449 u103 103) u107 107) u109 109),(R (R (R Z2449 u103 103) u107 107) u109 109)⟩,⟨Z3609,Z6865,Z3609,Z3609⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5116,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1675 1),(R Z5582 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2812 126),Z6418,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3826,Z7016,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4334 u27 27) u91 91) u107 107),Z7347,(R u1 Z41 1)⟩,⟨Z982,(R (R Z5279 u107 107) u114 114),Z982,Z982⟩,⟨Z1957,(R (R Z5798 u107 107) u117 117),Z1957,Z1957⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6636,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4644 u109 109),Z7599,(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R Z5394 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,Z5996,Z2187,Z2187⟩,⟨Z3445,Z6795,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5034 u109 109),(R Z7774 u52 52),(R u80 (R u76 Z577 76) 80)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5485 u27 27) u91 91) u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u57 Z2509 57),Z6208,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3666,Z6884,Z3666,Z3666⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5154,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1720,(R Z5622 u107 107),Z1720,Z1720⟩,⟨(R (R Z2873 u117 117) u127 127),Z6457,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3861,Z7088,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4359 u27 27) u91 91),(R Z7390 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1020 u92 92),Z5305,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1981 7),(R (R Z5823 u109 109) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6674,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4703,Z7624,(R u71 Z364 71)⟩,⟨Z1198,(R (R Z5420 u27 27) u91 91),Z1198,Z1198⟩,⟨(R u36 Z2256 36),Z6026,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3506,(R Z6816 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z623,Z5063,(R Z7792 u52 52),Z623⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5506 u27 27) u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2637 u52 52),Z6266,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3721,Z6911,Z3721,Z3721⟩⟩,⟨⟨(R u65 Z843 65),(R Z5174 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1776,(R Z5648 u117 117),Z1776,Z1776⟩,⟨Z2916,Z6492,Z2916,Z2916⟩,⟨Z3884,Z7151,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4196 u27 27) u91 91),Z7245,(R u1 Z12 1)⟩,⟨Z901,(R (R Z5212 u27 27) u91 91),Z901,Z901⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5759 u107 107),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u121 Z2951 121),Z6572,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4559 u109 109),Z7539,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z5348 u117 117),Z1077,Z1077⟩,⟨Z2072,(R (R Z5857 u114 114) u117 117),Z2072,Z2072⟩,⟨Z3341,Z6714,Z3341,Z3341⟩⟩,⟨⟨Z459,Z4947,Z7675,Z459⟩,⟨Z1226,(R (R Z5454 u27 27) u91 91),Z1226,Z1226⟩,⟨(R Z2396 u109 109),Z6086,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3581,Z6851,Z3581,Z3581⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5094 u27 27) u91 91) u109 109),Z7834,(R u80 Z689 80)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5563 u109 109),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2714 u114 114),Z6380,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3786,Z6981,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4305,Z7314,(R u65 Z29 65)⟩,⟨Z966,Z5258,Z966,Z966⟩,⟨Z1925,Z5781,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6608,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4615 u107 107),Z7572,(R u7 Z303 7)⟩,⟨(R Z1126 u94 94),Z5380,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2151,Z5962,Z2151,Z2151⟩,⟨Z3390,Z6758,Z3390,Z3390⟩⟩,⟨⟨Z486,Z4989,Z7720,Z486⟩,⟨(R u121 Z1271 121),(R (R Z5471 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2454,Z6150,Z2454,Z2454⟩,⟨Z3615,Z6870,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z745 71),(R Z5123 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z5601,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,Z6425,Z2825,Z2825⟩,⟨Z3830,Z7022,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4342 u27 27) u91 91),Z7366,(R u65 Z62 65)⟩,⟨Z999,(R Z5283 u107 107),Z999,Z999⟩,⟨Z1962,(R (R (R Z5803 u107 107) u114 114) u117 117),Z1962,Z1962⟩,⟨(R Z3118 u128 128),Z6644,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4666,Z7607,(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z5400,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,Z6004,Z2198,Z2198⟩,⟨Z3452,Z6801,Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5040,Z7778,(R u80 (R u76 Z585 76) 80)⟩,⟨(R u28 Z1412 28),(R (R (R Z5490 u27 27) u91 91) u117 117),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6216,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3675,Z6889,Z3675,Z3675⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z5159 u107 107) u114 114),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1729,(R (R Z5628 u109 109) u117 117),Z1729,Z1729⟩,⟨Z2878,Z6466,Z2878,Z2878⟩,⟨Z3868,Z7101,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4364 u27 27) u91 91),Z7396,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,(R (R Z5314 u27 27) u91 91),Z1025,Z1025⟩,⟨(R u7 Z1990 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z3231 63),(R Z6682 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4904,(R Z7630 u52 52),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1205,(R (R Z5424 u27 27) u91 91),Z1205,Z1205⟩,⟨(R u76 Z2284 76),Z6032,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3522,Z6822,Z3522,Z3522⟩⟩,⟨⟨Z646,Z5068,Z7799,Z646⟩,⟨Z1487,(R Z5517 u117 117),Z1487,Z1487⟩,⟨Z2645,Z6276,Z2645,Z2645⟩,⟨Z3737,Z6927,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5179 u114 114) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5725 u109 109),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R Z2925 u128 128),Z6506,(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨(R (R Z4063 u27 27) u91 91),Z7159,(R (R Z4063 u27 27) u91 91),(R (R Z4063 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4220 u107 107),Z7261,(R u1 Z17 1)⟩,⟨(R Z912 u114 114),(R (R (R Z5216 u27 27) u91 91) u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1879,(R Z5766 u109 109),Z1879,Z1879⟩,⟨(R u121 Z2956 121),Z6578,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,Z4571,Z7546,Z269⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5367 u114 114),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2080 u103 103),(R Z5864 u117 117),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3355,Z6723,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z4957 u27 27) u91 91) u107 107),Z7699,(R u76 Z469 76)⟩,⟨Z1230,(R (R (R Z5458 u27 27) u91 91) u114 114),Z1230,Z1230⟩,⟨(R u63 Z2407 63),(R Z6096 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3586,Z6857,Z3586,Z3586⟩⟩,⟨⟨Z705,(R (R (R Z5098 u27 27) u91 91) u117 117),(R Z7849 u52 52),Z705⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5572 u114 114),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6392,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3803,Z7001,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4316 u27 27) u91 91),Z7325,(R u65 Z33 65)⟩,⟨Z970,Z5265,Z970,Z970⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5789 u107 107) u109 109),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3018,Z6618,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z308 7),(R Z4630 u109 109),Z7581,(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R Z5385 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u46 46),Z5976,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3418,Z6767,Z3418,Z3418⟩⟩,⟨⟨(R Z515 u12 12),Z5018,Z7727,(R Z515 u12 12)⟩,⟨(R u28 Z1290 28),(R (R (R Z5476 u27 27) u91 91) u107 107),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2485,Z6172,Z2485,Z2485⟩,⟨Z3645,Z6874,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z751 71),Z5141,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),Z5610,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2831,Z6432,Z2831,Z2831⟩,⟨Z3835,Z7026,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4347 u27 27) u91 91) u114 114),Z7372,(R u65 Z66 65)⟩,⟨Z1006,(R Z5292 u114 114),Z1006,Z1006⟩,⟨Z1968,(R Z5808 u107 107),Z1968,Z1968⟩,⟨(R (R Z3123 u92 92) u128 128),Z6652,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4675 u114 114),Z7614,(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5405 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,Z6010,Z2243,Z2243⟩,⟨Z3489,Z6806,Z3489,Z3489⟩⟩,⟨⟨Z599,(R Z5045 u114 114),Z7782,Z599⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R (R (R (R Z5495 u27 27) u91 91) u114 114) u117 117),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6228 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3708,Z6894,Z3708,Z3708⟩⟩,⟨⟨(R u80 Z808 80),(R Z5163 u107 107),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1760 u100 100),(R Z5634 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6472,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z3876,Z7112,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4434 u107 107),(R Z7499 u52 52),(R Z162 u12 12)⟩,⟨Z1047,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1047,Z1047⟩,⟨(R u7 Z1996 7),(R Z5835 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6688,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4915 u114 114),Z7654,(R u1 Z389 1)⟩,⟨Z1210,(R (R Z5428 u27 27) u91 91),Z1210,Z1210⟩,⟨Z2313,Z6048,Z2313,Z2313⟩,⟨Z3533,(R Z6827 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R Z651 u109 109),Z5077,Z7809,(R Z651 u109 109)⟩,⟨(R Z1498 u94 94),Z5544,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2658,(R Z6288 u52 52),Z2658,Z2658⟩,⟨Z3756,Z6955,Z3756,Z3756⟩⟩,⟨⟨Z859,Z5184,Z859,Z859⟩,⟨(R (R Z1817 u103 103) u107 107),Z5736,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R Z2930 u128 128),Z6512,(R Z2930 u128 128),(R Z2930 u128 128)⟩,⟨Z4124,(R Z7170 u52 52),Z4124,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4239 u117 117),Z7267,(R u65 Z21 65)⟩,⟨(R Z916 u114 114),(R (R Z5220 u27 27) u91 91),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1894,Z5771,Z1894,Z1894⟩,⟨(R u121 Z2960 121),Z6588,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z291,(R Z4594 u107 107),Z7552,Z291⟩,⟨Z1105,Z5371,Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z5910,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3375,Z6727,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4961 u27 27) u91 91),Z7706,(R u76 Z477 76)⟩,⟨Z1234,(R (R Z5462 u27 27) u91 91),Z1234,Z1234⟩,⟨(R u63 Z2413 63),Z6120,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3595,(R Z6861 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),Z5110,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z5577 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6404,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3820,Z7006,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4327 u27 27) u91 91),(R Z7330 u52 52),(R u1 Z37 1)⟩,⟨(R u28 Z975 28),Z5274,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5793 u107 107) u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6626,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4634 u109 109) u117 117),Z7585,(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5390 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,Z5984,Z2180,Z2180⟩,⟨Z3427,Z6774,Z3427,Z3427⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5027 u107 107),Z7769,(R (R Z545 u91 91) u107 107)⟩,⟨Z1322,(R (R (R Z5481 u27 27) u91 91) u109 109),Z1322,Z1322⟩,⟨(R u80 Z2495 80),Z6192,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3656,Z6878,Z3656,Z3656⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5150,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1706,(R (R Z5617 u107 107) u109 109),Z1706,Z1706⟩,⟨(R u63 Z2840 63),(R Z6444 u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3854,(R Z7034 u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4354 u27 27) u91 91) u117 117),Z7384,(R u65 Z70 65)⟩,⟨Z1015,(R Z5298 u114 114),Z1015,Z1015⟩,⟨Z1973,(R Z5818 u109 109),Z1973,Z1973⟩,⟨(R u126 Z3198 126),Z6664,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4687 u114 114),Z7620,(R u7 Z344 7)⟩,⟨Z1182,(R Z5412 u117 117),Z1182,Z1182⟩,⟨Z2248,Z6018,Z2248,Z2248⟩,⟨Z3500,Z6812,Z3500,Z3500⟩⟩,⟨⟨Z611,(R Z5052 u117 117),Z7787,Z611⟩,⟨Z1461,(R (R Z5500 u27 27) u91 91),Z1461,Z1461⟩,⟨Z2631,Z6248,Z2631,Z2631⟩,⟨Z3715,Z6898,Z3715,Z3715⟩⟩,⟨⟨(R u1 Z823 1),(R Z5169 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5640 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2908,Z6480,Z2908,Z2908⟩,⟨Z3880,Z7142,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z194,Z4528,Z7516,Z194⟩,⟨Z1054,(R (R (R Z5323 u27 27) u91 91) u117 117),Z1054,Z1054⟩,⟨Z2033,(R Z5841 u114 114),Z2033,Z2033⟩,⟨Z3320,Z6698,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4922 u27 27) u91 91),Z7659,(R u1 Z405 1)⟩,⟨Z1217,(R (R (R Z5434 u27 27) u91 91) u107 107),Z1217,Z1217⟩,⟨(R (R Z2320 u46 46) u61 61),Z6060,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,Z6834,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5082 u114 114),Z7814,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u63 Z1569 63),Z5549,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2663,Z6356,Z2663,Z2663⟩,⟨Z3762,Z6968,Z3762,Z3762⟩⟩,⟨⟨Z877,Z5190,Z877,Z877⟩,⟨(R u36 Z1823 36),(R Z5748 u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u57 Z2940 57),Z6518,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4154 u107 107),Z7209,(R Z4154 u107 107),(R Z4154 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4172,Z7241,(R u1 Z6 1)⟩,⟨Z888,Z5206,Z888,Z888⟩,⟨(R u36 Z1833 36),(R Z5756 u107 107),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6528 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4548,Z7533,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5344 u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2054,(R (R Z5853 u114 114) u117 117),Z2054,Z2054⟩,⟨Z3326,(R Z6710 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),(R Z4944 u109 109),Z7672,(R u65 Z428 65)⟩,⟨Z1223,(R (R (R Z5439 u27 27) u91 91) u117 117),Z1223,Z1223⟩,⟨(R u126 Z2391 126),Z6080,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3566,Z6848,Z3566,Z3566⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z5091 u27 27) u91 91),Z7827,(R u80 Z682 80)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5560 u109 109) u114 114),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2701,Z6372,Z2701,Z2701⟩,⟨Z3780,Z6977,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4291 u114 114),Z7284,(R u65 Z26 65)⟩,⟨(R Z943 u27 27),(R Z5231 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5777 u114 114),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6600,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z297,(R (R Z4607 u107 107) u117 117),Z7561,Z297⟩,⟨Z1121,Z5377,Z1121,Z1121⟩,⟨(R u121 Z2119 121),Z5956,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,Z6752,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z482 76),(R Z4975 u117 117),Z7714,(R u76 Z482 76)⟩,⟨(R u57 Z1254 57),(R (R Z5468 u27 27) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6142,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3610,Z6866,Z3610,Z3610⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5118 u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1677 1),Z5584,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2813 126),Z6420,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3827,Z7017,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4336 u27 27) u91 91) u107 107),Z7350,(R u1 Z42 1)⟩,⟨(R u28 Z984 28),(R Z5280 u107 107),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1959,(R Z5799 u107 107),Z1959,Z1959⟩,⟨Z3071,Z6638,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),(R Z4651 u114 114),Z7601,(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R Z5395 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,Z5998,Z2188,Z2188⟩,⟨Z3446,Z6798,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5036 u114 114),Z7775,(R u80 (R u76 Z579 76) 80)⟩,⟨(R u28 Z1405 28),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u57 Z2512 57),Z6210,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3668,Z6885,Z3668,Z3668⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5155,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u36 Z1723 36),(R Z5623 u107 107),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6460,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨Z3862,Z7089,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4360 u27 27) u91 91),Z7392,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1021 u92 92),(R Z5307 u117 117),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1984 7),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z3228 63),Z6676,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4709 u117 117),Z7627,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1200,(R (R Z5421 u27 27) u91 91),Z1200,Z1200⟩,⟨(R u36 Z2259 36),Z6028,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3517,Z6817,Z3517,Z3517⟩⟩,⟨⟨Z624,(R Z5064 u107 107),Z7793,Z624⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5512 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2640,Z6268,Z2640,Z2640⟩,⟨Z3722,Z6920,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z845 65),Z5175,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1777,Z5715,Z1777,Z1777⟩,⟨Z2917,Z6500,Z2917,Z2917⟩,⟨Z3885,Z7152,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4197,Z7247,(R u1 Z13 1)⟩,⟨Z904,(R (R (R Z5213 u27 27) u91 91) u107 107),Z904,Z904⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R Z5762 u109 109) u114 114),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u121 Z2953 121),Z6574,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z247,Z4562,Z7540,Z247⟩,⟨Z1079,(R Z5364 u107 107),Z1079,Z1079⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5858 u114 114) u117 117),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3351,Z6715,Z3351,Z3351⟩⟩,⟨⟨(R Z461 u12 12),(R Z4948 u117 117),(R Z7676 u52 52),(R Z461 u12 12)⟩,⟨Z1227,(R (R (R Z5455 u27 27) u91 91) u107 107),Z1227,Z1227⟩,⟨Z2401,Z6088,Z2401,Z2401⟩,⟨Z3582,Z6852,Z3582,Z3582⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z5095 u27 27) u91 91),Z7843,(R u80 Z693 80)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5566 u114 114),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6382,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3787,Z6986,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4307,Z7321,(R u65 Z30 65)⟩,⟨(R Z967 u91 91),(R Z5259 u107 107),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1928,(R Z5783 u117 117),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6610,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4623 u109 109),Z7575,(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),(R (R Z5382 u107 107) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2157 u46 46),Z5964,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3412,Z6760,Z3412,Z3412⟩⟩,⟨⟨Z491,Z5010,Z7722,Z491⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5473 u27 27) u91 91) u107 107) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6154,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3619,Z6871,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z746 71),Z5125,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R Z5604 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2826,Z6426,Z2826,Z2826⟩,⟨Z3831,Z7023,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4343 u27 27) u91 91),Z7367,(R u65 Z63 65)⟩,⟨Z1000,(R Z5287 u109 109),Z1000,Z1000⟩,⟨Z1963,(R (R Z5804 u107 107) u114 114),Z1963,Z1963⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6646 u52 52),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4667,Z7608,(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1165 71),Z5401,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z6006,Z2207,Z2207⟩,⟨Z3454,Z6802,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z587 76),(R Z5042 u114 114),Z7779,(R u76 Z587 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R (R Z5491 u27 27) u91 91),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6218,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3677,Z6890,Z3677,Z3677⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5160 u107 107),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1743,(R Z5629 u109 109),Z1743,Z1743⟩,⟨Z2888,Z6468,Z2888,Z2888⟩,⟨Z3873,Z7102,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4387 u107 107),Z7490,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R (R Z5316 u27 27) u91 91),Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z5829 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6684 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4905,Z7637,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1206,(R (R (R Z5425 u27 27) u91 91) u114 114),Z1206,Z1206⟩,⟨(R u76 Z2287 76),Z6036,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3524,Z6823,Z3524,Z3524⟩⟩,⟨⟨(R Z647 u109 109),(R Z5069 u117 117),Z7800,(R Z647 u109 109)⟩,⟨(R Z1495 u94 94),(R Z5534 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2646,Z6280,Z2646,Z2646⟩,⟨Z3738,Z6929,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z853 65),(R Z5180 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5728 u109 109) u117 117),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2926 u128 128),Z6508,(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨(R (R Z4064 u27 27) u91 91),(R Z7165 u52 52),(R (R Z4064 u27 27) u91 91),(R (R Z4064 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4231 u114 114),Z7262,(R u1 Z18 1)⟩,⟨(R Z913 u114 114),(R (R Z5217 u27 27) u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1885,(R Z5768 u114 114),Z1885,Z1885⟩,⟨(R u121 Z2957 121),Z6580,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,Z4582,Z7547,Z270⟩,⟨(R (R Z1101 u30 30) u54 54),Z5368,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2081 u100 100) u103 103),Z5866,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3357,Z6724,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4958 u27 27) u91 91) u109 109),Z7700,(R u76 Z470 76)⟩,⟨Z1231,(R (R Z5459 u27 27) u91 91),Z1231,Z1231⟩,⟨Z2408,Z6100,Z2408,Z2408⟩,⟨Z3589,Z6858,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5099 u27 27) u91 91),(R Z7851 u52 52),(R u7 Z716 7)⟩,⟨(R u80 Z1640 80),(R (R Z5573 u114 114) u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2731,(R Z6394 u52 52),Z2731,Z2731⟩,⟨Z3805,Z7003,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4318 u27 27) u91 91),Z7326,(R u65 Z34 65)⟩,⟨Z971,Z5266,Z971,Z971⟩,⟨(R Z1946 u46 46),(R (R (R Z5790 u107 107) u109 109) u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6620,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4631 u109 109),Z7582,(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R (R Z5386 u107 107) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2162 u46 46),Z5978,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3422,Z6768,Z3422,Z3422⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z5021 u107 107) u109 109),(R Z7728 u52 52),(R (R Z517 u12 12) u27 27)⟩,⟨(R u28 Z1291 28),(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u80 Z2487 80),Z6180,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3647,Z6875,Z3647,Z3647⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5142 u114 114),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u65 Z1701 65),(R Z5611 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2833 63),Z6434,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3837,Z7027,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4348 u27 27) u91 91) u114 114),Z7377,(R u65 Z67 65)⟩,⟨Z1008,Z5293,Z1008,Z1008⟩,⟨Z1969,(R (R Z5811 u107 107) u117 117),Z1969,Z1969⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6654,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4679 u114 114) u117 117),Z7615,(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5406 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2244 36),Z6012,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3491,Z6807,Z3491,Z3491⟩⟩,⟨⟨Z602,(R Z5047 u117 117),Z7783,Z602⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R (R Z5496 u27 27) u91 91) u114 114),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2613,Z6232,Z2613,Z2613⟩,⟨Z3710,Z6895,Z3710,Z3710⟩⟩,⟨⟨Z811,(R (R Z5166 u109 109) u114 114),Z811,Z811⟩,⟨(R (R Z1761 u100 100) u114 114),Z5636,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6474,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,⟨Z3877,Z7122,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4435 u107 107),Z7506,(R u76 Z181 76)⟩,⟨Z1049,(R (R Z5320 u27 27) u91 91),Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R Z5838 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,Z6690,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R Z4917 u117 117),Z7655,(R u1 Z392 1)⟩,⟨Z1212,(R (R Z5429 u27 27) u91 91),Z1212,Z1212⟩,⟨(R (R Z2316 u46 46) u61 61),Z6050,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3534,Z6831,Z3534,Z3534⟩⟩,⟨⟨Z652,(R Z5079 u107 107),(R Z7810 u52 52),Z652⟩,⟨Z1553,(R Z5545 u114 114),Z1553,Z1553⟩,⟨Z2660,Z6292,Z2660,Z2660⟩,⟨Z3758,Z6960,Z3758,Z3758⟩⟩,⟨⟨Z864,Z5185,Z864,Z864⟩,⟨(R u36 Z1819 36),(R (R Z5739 u114 114) u117 117),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u57 Z2935 57),Z6513,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R Z4130 u27 27) u91 91),Z7171,(R (R Z4130 u27 27) u91 91),(R (R Z4130 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4240 u117 117),Z7272,(R u65 Z22 65)⟩,⟨(R Z938 u27 27),Z5224,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1895,Z5772,Z1895,Z1895⟩,⟨(R u121 Z2962 121),Z6589,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,(R Z4595 u107 107),(R Z7555 u52 52),Z293⟩,⟨Z1108,(R Z5373 u107 107),Z1108,Z1108⟩,⟨(R u57 Z2091 57),Z5918,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3378,Z6741,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z478 76),(R (R (R Z4962 u27 27) u91 91) u117 117),Z7707,(R u76 Z478 76)⟩,⟨Z1235,(R (R (R Z5464 u27 27) u91 91) u107 107),Z1235,Z1235⟩,⟨(R u63 Z2415 63),Z6124,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3596,Z6862,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R Z5111 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5578,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6406,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3821,Z7009,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4328 u27 27) u91 91),Z7337,(R u1 Z38 1)⟩,⟨Z976,Z5275,Z976,Z976⟩,⟨Z1951,(R (R Z5794 u107 107) u109 109),Z1951,Z1951⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6628,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4635 u109 109) u117 117),(R Z7586 u52 52),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R (R Z5391 u109 109) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,Z5986,Z2183,Z2183⟩,⟨Z3428,Z6775,Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z5030 u109 109) u114 114),Z7770,(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R (R Z5482 u27 27) u91 91) u109 109) u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u80 Z2498 80),Z6200,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3658,(R Z6879 u52 52),Z3658,Z3658⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5151 u114 114),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1712,(R Z5618 u107 107),Z1712,Z1712⟩,⟨Z2848,Z6446,Z2848,Z2848⟩,⟨Z3858,Z7047,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4355 u27 27) u91 91) u117 117),Z7385,(R u65 Z71 65)⟩,⟨(R Z1017 u92 92),(R Z5301 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1974,(R (R Z5819 u109 109) u117 117),Z1974,Z1974⟩,⟨(R u126 Z3204 126),(R Z6668 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4693 u117 117),(R Z7621 u52 52),(R u71 Z361 71)⟩,⟨Z1193,(R Z5413 u117 117),Z1193,Z1193⟩,⟨(R u36 Z2250 36),Z6020,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3501,Z6813,Z3501,Z3501⟩⟩,⟨⟨Z615,Z5054,(R Z7789 u52 52),Z615⟩,⟨Z1464,(R (R Z5501 u27 27) u91 91),Z1464,Z1464⟩,⟨Z2632,Z6252,Z2632,Z2632⟩,⟨Z3716,(R Z6899 u52 52),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z828 1),(R Z5170 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,(R Z5641 u114 114),Z1765,Z1765⟩,⟨Z2910,Z6484,Z2910,Z2910⟩,⟨Z3881,Z7146,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4531 u114 114),Z7518,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,(R (R Z5324 u27 27) u91 91),Z1060,Z1060⟩,⟨(R u36 Z2041 36),(R Z5843 u117 117),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3321,Z6700,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R Z4929 u109 109),Z7661,(R u65 Z415 65)⟩,⟨Z1219,(R (R (R Z5435 u27 27) u91 91) u109 109),Z1219,Z1219⟩,⟨(R Z2321 u61 61),Z6068,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3548,Z6835,Z3548,Z3548⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5083,(R Z7817 u52 52),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1574 u27 27),(R (R Z5551 u107 107) u109 109),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2664,Z6358,Z2664,Z2664⟩,⟨Z3763,Z6973,Z3763,Z3763⟩⟩,⟨⟨Z879,(R (R Z5193 u27 27) u91 91),Z879,Z879⟩,⟨(R u36 Z1825 36),Z5750,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u57 Z2941 57),Z6520,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4162,Z7221,Z4162,Z4162⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4176 u117 117),Z7242,(R u1 Z10 1)⟩,⟨Z892,(R (R Z5208 u27 27) u91 91),Z892,Z892⟩,⟨(R u36 Z1836 36),(R (R Z5757 u107 107) u117 117),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u121 Z2949 121),Z6530,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4554 u107 107),Z7535,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1075 u117 117),Z5345,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2070,(R Z5854 u114 114),Z2070,Z2070⟩,⟨Z3331,(R Z6712 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z430 65),Z4945,Z7673,(R u65 Z430 65)⟩,⟨Z1224,(R (R Z5440 u27 27) u91 91),Z1224,Z1224⟩,⟨(R u126 Z2393 126),Z6082,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3568,Z6849,Z3568,Z3568⟩⟩,⟨⟨Z683,(R (R Z5092 u27 27) u91 91),(R Z7828 u52 52),Z683⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5561 u109 109),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2710,Z6374,Z2710,Z2710⟩,⟨Z3782,Z6978,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4295,Z7287,(R u65 Z27 65)⟩,⟨Z950,(R Z5238 u107 107),Z950,Z950⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z5779 u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6602,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z298,(R Z4610 u107 107),(R Z7562 u52 52),Z298⟩,⟨(R Z1123 u94 94),(R Z5378 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨Z3386,Z6753,Z3386,Z3386⟩⟩,⟨⟨Z483,Z4977,Z7715,Z483⟩,⟨(R u121 Z1268 121),(R (R (R Z5469 u27 27) u91 91) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6146,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3611,(R Z6867 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5119 u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1678 1),Z5598,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2818 126),Z6422,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3828,Z7018,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4339 u27 27) u91 91) u109 109),Z7363,(R u1 Z43 1)⟩,⟨(R u28 Z987 28),(R (R Z5281 u107 107) u117 117),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1960,(R Z5800 u107 107),Z1960,Z1960⟩,⟨(R (R Z3092 u52 52) u64 64),Z6640,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4655,Z7605,(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z5397 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,Z6000,Z2194,Z2194⟩,⟨Z3447,Z6799,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z581 76),Z5037,Z7776,(R u76 Z581 76)⟩,⟨(R u28 Z1407 28),(R (R (R Z5488 u27 27) u91 91) u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u57 Z2518 57),Z6212,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,Z6887,Z3670,Z3670⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5157 u107 107) u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u36 Z1724 36),(R Z5625 u109 109),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6462,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨Z3863,Z7090,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4362 u27 27) u91 91),(R Z7393 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1022 u92 92),(R Z5308 u117 117),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1986 7),(R (R Z5825 u109 109) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z3229 63),Z6678,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4711 u117 117),(R Z7628 u52 52),(R u71 Z366 71)⟩,⟨Z1203,(R (R (R Z5422 u27 27) u91 91) u107 107),Z1203,Z1203⟩,⟨Z2280,Z6029,Z2280,Z2280⟩,⟨Z3519,Z6818,Z3519,Z3519⟩⟩,⟨⟨Z625,(R Z5065 u109 109),(R Z7796 u52 52),Z625⟩,⟨Z1484,(R Z5513 u109 109),Z1484,Z1484⟩,⟨Z2642,Z6270,Z2642,Z2642⟩,⟨Z3733,Z6923,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z847 65),Z5176,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1782,(R Z5718 u107 107),Z1782,Z1782⟩,⟨Z2920,Z6502,Z2920,Z2920⟩,⟨Z3886,Z7154,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4215,Z7258,(R u1 Z15 1)⟩,⟨Z907,(R (R (R Z5214 u27 27) u91 91) u109 109),Z907,Z907⟩,⟨Z1871,(R (R Z5764 u109 109) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2954 121),Z6576,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z267,(R Z4567 u114 114),Z7541,Z267⟩,⟨Z1082,(R Z5365 u109 109),Z1082,Z1082⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5860 u114 114),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3352,Z6718,Z3352,Z3352⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4955 u27 27) u91 91),Z7677,(R Z462 u12 12)⟩,⟨Z1228,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1228,Z1228⟩,⟨Z2402,Z6092,Z2402,Z2402⟩,⟨Z3583,Z6855,Z3583,Z3583⟩⟩,⟨⟨Z696,(R (R (R Z5096 u27 27) u91 91) u114 114),(R Z7844 u52 52),Z696⟩,⟨Z1606,(R Z5568 u117 117),Z1606,Z1606⟩,⟨(R (R Z2716 u100 100) u114 114),Z6384,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3789,Z6987,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4314 u27 27) u91 91),Z7323,(R u65 Z31 65)⟩,⟨(R Z968 u91 91),(R Z5262 u114 114),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1931,(R Z5784 u117 117),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6612,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4626 u109 109) u114 114),(R Z7576 u52 52),(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),(R Z5383 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2159 u46 46),Z5968,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3413,Z6761,Z3413,Z3413⟩⟩,⟨⟨Z493,(R Z5015 u114 114),Z7723,Z493⟩,⟨(R u121 Z1280 121),(R (R (R Z5474 u27 27) u91 91) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6160,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3620,(R Z6872 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z748 71),Z5138,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z5605,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2827 63),Z6428,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3832,Z7024,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4344 u27 27) u91 91),Z7369,(R u65 Z64 65)⟩,⟨Z1002,(R (R Z5288 u109 109) u117 117),Z1002,Z1002⟩,⟨Z1965,(R (R Z5805 u107 107) u114 114),Z1965,Z1965⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6648 u52 52),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z334,Z4668,Z7612,Z334⟩,⟨(R u71 Z1167 71),(R Z5403 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,Z6008,Z2210,Z2210⟩,⟨Z3458,Z6803,Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5043 u114 114) u117 117),(R Z7780 u52 52),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),(R (R Z5492 u27 27) u91 91),(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R (R Z2583 u52 52) u54 54),Z6220,(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3696,Z6892,Z3696,Z3696⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5161 u107 107) u117 117),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1756,(R Z5630 u109 109),Z1756,Z1756⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6469,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3874,Z7104,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z141,(R Z4392 u109 109),Z7495,Z141⟩,⟨Z1044,(R (R Z5317 u27 27) u91 91),Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R (R Z5832 u109 109) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6685,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4906 u27 27) u91 91),Z7639,(R u71 Z370 71)⟩,⟨Z1207,(R (R Z5426 u27 27) u91 91),Z1207,Z1207⟩,⟨(R (R Z2289 u100 100) u107 107),Z6040,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3527,Z6824,Z3527,Z3527⟩⟩,⟨⟨(R Z649 u109 109),Z5071,(R Z7801 u52 52),(R Z649 u109 109)⟩,⟨(R Z1496 u94 94),(R Z5536 u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2647,Z6281,Z2647,Z2647⟩,⟨Z3739,Z6931,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z854 65),(R Z5181 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5729 u109 109),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2928 u128 128),Z6509,(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨Z4115,Z7166,Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4232 u114 114),Z7265,(R u65 Z19 65)⟩,⟨(R Z914 u114 114),(R (R (R Z5218 u27 27) u91 91) u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1888,Z5769,Z1888,Z1888⟩,⟨(R u121 Z2958 121),Z6584,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z272,Z4583,Z7548,Z272⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5369 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2083,(R Z5869 u117 117),Z2083,Z2083⟩,⟨Z3372,Z6725,Z3372,Z3372⟩⟩,⟨⟨Z472,(R (R Z4959 u27 27) u91 91),Z7701,Z472⟩,⟨Z1232,(R (R (R Z5460 u27 27) u91 91) u117 117),Z1232,Z1232⟩,⟨(R u63 Z2411 63),Z6104,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3591,Z6859,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5100 u27 27) u91 91),(R Z7852 u52 52),(R u7 Z719 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5574 u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2735,(R Z6396 u52 52),Z2735,Z2735⟩,⟨Z3806,Z7004,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4319 u27 27) u91 91),Z7328,Z35⟩,⟨(R u28 Z972 28),Z5270,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5791 u107 107) u109 109),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R Z6622 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4632 u109 109),Z7583,(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z5387 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,Z5980,Z2173,Z2173⟩,⟨Z3424,Z6772,Z3424,Z3424⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z5025 u107 107) u117 117),(R Z7730 u52 52),(R (R Z518 u12 12) u27 27)⟩,⟨(R u28 Z1302 28),(R (R (R Z5478 u27 27) u91 91) u107 107),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u80 Z2489 80),Z6184,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3651,(R Z6876 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u80 Z787 80),Z5146,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1703 65),(R Z5613 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2836 63),Z6440,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3839,Z7031,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4350 u27 27) u91 91),Z7380,(R u65 Z68 65)⟩,⟨Z1009,(R Z5294 u117 117),Z1009,Z1009⟩,⟨Z1971,(R (R Z5812 u107 107) u117 117),Z1971,Z1971⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6656,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4683 u114 114),Z7618,(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z5408 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,Z6014,Z2245,Z2245⟩,⟨Z3495,Z6810,Z3495,Z3495⟩⟩,⟨⟨Z606,Z5048,(R Z7785 u52 52),Z606⟩,⟨Z1447,(R (R (R Z5497 u27 27) u91 91) u114 114),Z1447,Z1447⟩,⟨Z2626,Z6240,Z2626,Z2626⟩,⟨Z3712,Z6896,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z814 1),(R Z5167 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5638 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6476,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z3878,Z7127,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4443,Z7508,(R u76 Z184 76)⟩,⟨Z1050,(R (R (R Z5321 u27 27) u91 91) u114 114),Z1050,Z1050⟩,⟨Z2030,(R (R Z5839 u114 114) u117 117),Z2030,Z2030⟩,⟨Z3318,Z6692,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),Z4919,Z7656,(R u1 Z398 1)⟩,⟨Z1213,(R (R Z5432 u27 27) u91 91),Z1213,Z1213⟩,⟨(R (R Z2318 u46 46) u61 61),Z6052,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,Z6832,Z3545,Z3545⟩⟩,⟨⟨Z657,(R Z5080 u109 109),Z7812,Z657⟩,⟨(R u63 Z1557 63),(R Z5547 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2661,Z6350,Z2661,Z2661⟩,⟨Z3759,Z6965,Z3759,Z3759⟩⟩,⟨⟨Z871,(R Z5187 u117 117),Z871,Z871⟩,⟨(R u36 Z1820 36),(R Z5741 u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u57 Z2936 57),Z6514,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R Z4131 u27 27) u91 91),Z7177,(R (R Z4131 u27 27) u91 91),(R (R Z4131 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4254 u27 27) u91 91),Z7278,(R u65 Z23 65)⟩,⟨Z940,(R Z5227 u109 109),Z940,Z940⟩,⟨Z1897,(R Z5774 u114 114),Z1897,Z1897⟩,⟨(R u121 Z2963 121),Z6592,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,(R Z4602 u107 107),Z7556,Z294⟩,⟨Z1114,(R Z5374 u109 109),Z1114,Z1114⟩,⟨(R u57 Z2093 57),Z5942,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3380,Z6742,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4963 u27 27) u91 91),Z7708,(R u76 Z479 76)⟩,⟨(R u57 Z1242 57),(R (R (R Z5465 u27 27) u91 91) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 Z2417 63),Z6128,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3606,Z6863,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z725 7),Z5112,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z5579,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6408,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3823,Z7010,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4330 u27 27) u91 91),Z7340,(R u1 Z39 1)⟩,⟨(R u28 Z978 28),(R (R Z5277 u107 107) u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1952,(R (R Z5796 u107 107) u114 114),Z1952,Z1952⟩,⟨(R u57 Z3032 57),Z6632,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4636 u109 109) u117 117),Z7597,(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5392 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,Z5988,Z2185,Z2185⟩,⟨Z3441,(R Z6777 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z574 76),(R Z5031 u109 109),Z7771,(R u76 Z574 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z5483 u27 27) u91 91) u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2501 u128 128),Z6202,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3661,Z6880,Z3661,Z3661⟩⟩,⟨⟨(R u80 Z794 80),Z5152,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u36 Z1715 36),(R (R Z5619 u107 107) u114 114),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2858,Z6448,Z2858,Z2858⟩,⟨Z3859,Z7062,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4356 u27 27) u91 91) u117 117),(R Z7386 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1018 u92 92),(R Z5303 u117 117),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1975,(R Z5820 u109 109),Z1975,Z1975⟩,⟨(R u126 Z3205 126),Z6672,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4695 u117 117),Z7622,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1195,Z5415,Z1195,Z1195⟩,⟨(R u36 Z2253 36),(R Z6022 u52 52),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3503,Z6814,Z3503,Z3503⟩⟩,⟨⟨Z620,(R (R Z5058 u27 27) u91 91),Z7790,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5503 u27 27) u91 91) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2634 u52 52),Z6260,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3718,Z6900,Z3718,Z3718⟩⟩,⟨⟨(R u1 Z830 1),(R Z5172 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1771 36),(R Z5643 u117 117),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2911,(R Z6486 u52 52),Z2911,Z2911⟩,⟨Z3882,Z7147,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4535,Z7519,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R (R Z5325 u27 27) u91 91),Z1070,Z1070⟩,⟨(R u36 Z2042 36),(R Z5847 u117 117),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3322,(R Z6704 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R Z4931 u114 114),Z7662,(R u65 Z418 65)⟩,⟨Z1220,(R (R Z5436 u27 27) u91 91),Z1220,Z1220⟩,⟨(R u126 Z2386 126),Z6070,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,Z6836,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5086,Z7823,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1581,(R (R Z5553 u107 107) u114 114),Z1581,Z1581⟩,⟨Z2665,Z6360,Z2665,Z2665⟩,⟨Z3775,Z6974,Z3775,Z3775⟩⟩,⟨⟨Z882,Z5201,Z882,Z882⟩,⟨(R u36 Z1827 36),(R (R Z5753 u107 107) u109 109),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u57 Z2945 57),Z6521,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4166 u114 114),Z7223,(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4178,Z7244,(R u1 Z11 1)⟩,⟨Z895,(R (R Z5209 u27 27) u91 91),Z895,Z895⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5758 u107 107),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u121 Z2950 121),Z6532,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4555 u107 107),Z7536,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5346 u114 114),Z1076,Z1076⟩,⟨Z2071,(R Z5855 u114 114),Z2071,Z2071⟩,⟨Z3335,Z6713,Z3335,Z3335⟩⟩,⟨⟨Z440,(R Z4946 u114 114),Z7674,Z440⟩,⟨Z1225,(R (R Z5441 u27 27) u91 91),Z1225,Z1225⟩,⟨(R u126 Z2394 126),Z6084,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3570,Z6850,Z3570,Z3570⟩⟩,⟨⟨Z687,(R (R (R Z5093 u27 27) u91 91) u107 107),(R Z7830 u52 52),Z687⟩,⟨(R Z1603 u127 127),(R (R Z5562 u109 109) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6376,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3784,Z6979,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4299 u117 117),(R Z7288 u52 52),(R u65 Z28 65)⟩,⟨(R Z964 u91 91),Z5240,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1924,Z5780,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6604,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4614 u107 107),(R Z7564 u52 52),(R u7 Z302 7)⟩,⟨(R Z1124 u94 94),Z5379,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2145,Z5960,Z2145,Z2145⟩,⟨Z3388,Z6756,Z3388,Z3388⟩⟩,⟨⟨Z485,(R Z4987 u117 117),Z7718,Z485⟩,⟨(R u121 Z1270 121),(R (R Z5470 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2453 u103 103) u107 107) u109 109) u127 127),Z6148,(R (R (R (R Z2453 u103 103) u107 107) u109 109) u127 127),(R (R (R (R Z2453 u103 103) u107 107) u109 109) u127 127)⟩,⟨Z3613,Z6869,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),Z5120,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R Z5600 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6424,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z3829,Z7019,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4340 u27 27) u91 91) u109 109),Z7364,(R u1 Z44 1)⟩,⟨Z997,(R Z5282 u107 107),Z997,Z997⟩,⟨Z1961,(R (R Z5802 u107 107) u114 114),Z1961,Z1961⟩,⟨Z3105,Z6642,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z328 71),(R Z4659 u117 117),Z7606,(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z5399 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,Z6002,Z2196,Z2196⟩,⟨Z3451,Z6800,Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5038 u117 117),Z7777,(R u80 (R u76 Z583 76) 80)⟩,⟨(R u28 Z1409 28),(R (R Z5489 u27 27) u91 91),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u121 Z2547 121),Z6214,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3671,Z6888,Z3671,Z3671⟩⟩,⟨⟨(R u80 Z800 80),(R Z5158 u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u36 Z1726 36),(R (R Z5626 u109 109) u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6464,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨Z3866,Z7091,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4363 u27 27) u91 91),(R Z7395 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z5310,Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R (R Z5826 u109 109) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z3230 63),Z6680,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4716 u117 117),Z7629,(R u71 Z367 71)⟩,⟨Z1204,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1204,Z1204⟩,⟨(R u76 Z2281 76),Z6030,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3521,Z6821,Z3521,Z3521⟩⟩,⟨⟨Z628,Z5066,Z7798,Z628⟩,⟨Z1485,(R Z5515 u114 114),Z1485,Z1485⟩,⟨Z2644,Z6272,Z2644,Z2644⟩,⟨Z3735,Z6926,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z849 65),(R Z5178 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R Z5723 u107 107),Z1791,Z1791⟩,⟨Z2923,Z6504,Z2923,Z2923⟩,⟨(R (R Z4062 u27 27) u91 91),Z7158,(R (R Z4062 u27 27) u91 91),(R (R Z4062 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4216,Z7259,(R u1 Z16 1)⟩,⟨Z911,(R (R Z5215 u27 27) u91 91),Z911,Z911⟩,⟨Z1876,(R Z5765 u109 109),Z1876,Z1876⟩,⟨(R u121 Z2955 121),Z6577,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,Z4570,Z7542,Z268⟩,⟨Z1088,Z5366,Z1088,Z1088⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5863 u117 117),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3353,Z6720,Z3353,Z3353⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4956 u27 27) u91 91),(R Z7683 u52 52),(R Z464 u12 12)⟩,⟨Z1229,(R (R Z5457 u27 27) u91 91),Z1229,Z1229⟩,⟨(R u63 Z2404 63),(R Z6094 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3585,Z6856,Z3585,Z3585⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5097 u27 27) u91 91),Z7847,(R Z703 u94 94)⟩,⟨(R u28 Z1611 28),Z5570,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2717 u100 100),Z6386,(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z3801,Z6988,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4315 u27 27) u91 91),Z7324,(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R Z5264 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,Z5786,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6614,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4627 u109 109) u114 114),Z7580,(R u7 Z306 7)⟩,⟨Z1129,(R (R Z5384 u107 107) u114 114),Z1129,Z1129⟩,⟨Z2160,Z5974,Z2160,Z2160⟩,⟨Z3415,Z6766,Z3415,Z3415⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5017 u117 117),Z7724,(R (R Z514 u12 12) u27 27)⟩,⟨Z1288,(R (R (R (R Z5475 u27 27) u91 91) u107 107) u114 114),Z1288,Z1288⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6168,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3644,Z6873,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z749 71),(R Z5139 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),(R Z5608 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2830 63),Z6430,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3833,(R Z7025 u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4346 u27 27) u91 91) u114 114),Z7371,(R u65 Z65 65)⟩,⟨Z1003,(R Z5290 u109 109),Z1003,Z1003⟩,⟨Z1966,(R (R Z5807 u107 107) u117 117),Z1966,Z1966⟩,⟨(R Z3121 u92 92),Z6650,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4674 u114 114),Z7613,(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R (R Z5404 u114 114) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,Z6009,Z2242,Z2242⟩,⟨Z3488,(R Z6804 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5044 u114 114),Z7781,(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),(R (R (R Z5494 u27 27) u91 91) u114 114),(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨(R Z2585 u54 54),Z6224,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3707,Z6893,Z3707,Z3707⟩⟩,⟨⟨(R u80 Z804 80),(R Z5162 u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5632 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6470,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3875,Z7107,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4398 u114 114),Z7497,(R u36 Z160 36)⟩,⟨Z1046,(R (R (R Z5318 u27 27) u91 91) u107 107),Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6686,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z387,(R Z4913 u109 109),Z7652,Z387⟩,⟨Z1209,(R (R (R Z5427 u27 27) u91 91) u117 117),Z1209,Z1209⟩,⟨Z2310,Z6046,Z2310,Z2310⟩,⟨Z3531,Z6825,Z3531,Z3531⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5073 u27 27) u91 91),Z7808,(R Z650 u109 109)⟩,⟨(R Z1497 u94 94),Z5540,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2649,Z6284,Z2649,Z2649⟩,⟨Z3741,Z6953,Z3741,Z3741⟩⟩,⟨⟨(R u65 Z856 65),(R Z5183 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5730 u109 109),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R Z2929 u128 128),Z6510,(R Z2929 u128 128),(R Z2929 u128 128)⟩,⟨Z4123,Z7167,Z4123,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4235,Z7266,(R u65 Z20 65)⟩,⟨(R Z915 u114 114),(R (R Z5219 u27 27) u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1893,(R Z5770 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2959 121),Z6585,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z289,Z4584,Z7549,Z289⟩,⟨Z1103,Z5370,Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z5890,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3373,Z6726,Z3373,Z3373⟩⟩,⟨⟨Z476,(R (R (R Z4960 u27 27) u91 91) u114 114),Z7705,Z476⟩,⟨Z1233,(R (R Z5461 u27 27) u91 91),Z1233,Z1233⟩,⟨Z2412,Z6108,Z2412,Z2412⟩,⟨Z3594,Z6860,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),(R Z5107 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5575 u114 114),Z1659,Z1659⟩,⟨Z2738,Z6400,Z2738,Z2738⟩,⟨Z3808,Z7005,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4320 u27 27) u91 91),Z7329,(R u1 Z36 1)⟩,⟨Z973,(R Z5271 u114 114),Z973,Z973⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5792 u107 107) u109 109) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),(R Z6624 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4633 u109 109) u117 117),Z7584,(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5388 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,Z5982,Z2177,Z2177⟩,⟨Z3425,Z6773,Z3425,Z3425⟩⟩,⟨⟨(R Z519 u27 27),(R Z5026 u107 107),Z7731,(R Z519 u27 27)⟩,⟨(R Z1313 u30 30),(R (R (R Z5479 u27 27) u91 91) u107 107),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2491,Z6188,Z2491,Z2491⟩,⟨Z3653,Z6877,Z3653,Z3653⟩⟩,⟨⟨(R u80 Z788 80),(R Z5148 u107 107),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1704 65),Z5615,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2839 63),(R Z6442 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3840,(R Z7032 u52 52),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4352 u27 27) u91 91),Z7383,(R u65 Z69 65)⟩,⟨Z1012,Z5296,Z1012,Z1012⟩,⟨Z1972,(R (R Z5817 u109 109) u114 114),Z1972,Z1972⟩,⟨(R u126 Z3197 126),Z6661,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4686 u114 114),Z7619,(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z5409,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2247 36),Z6016,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3498,Z6811,Z3498,Z3498⟩⟩,⟨⟨Z609,(R Z5051 u117 117),Z7786,Z609⟩,⟨Z1459,(R (R (R Z5499 u27 27) u91 91) u117 117),Z1459,Z1459⟩,⟨Z2629,Z6244,Z2629,Z2629⟩,⟨Z3713,Z6897,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5168 u109 109) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u114 114),(R (R Z5639 u114 114) u117 117),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2905,Z6478,Z2905,Z2905⟩,⟨Z3879,Z7139,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4524 u109 109),Z7509,(R Z190 u100 100)⟩,⟨Z1051,(R (R Z5322 u27 27) u91 91),Z1051,Z1051⟩,⟨(R u36 Z2031 36),(R Z5840 u114 114),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3319,(R Z6694 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z404 1),Z4921,(R Z7658 u52 52),(R u1 Z404 1)⟩,⟨Z1215,(R (R Z5433 u27 27) u91 91),Z1215,Z1215⟩,⟨(R (R Z2319 u46 46) u61 61),Z6056,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3546,Z6833,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5081,(R Z7813 u52 52),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u63 Z1563 63),Z5548,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2662,Z6352,Z2662,Z2662⟩,⟨Z3760,Z6967,Z3760,Z3760⟩⟩,⟨⟨Z875,(R Z5188 u117 117),Z875,Z875⟩,⟨(R u36 Z1822 36),(R Z5743 u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u57 Z2939 57),Z6516,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4150,Z7182,Z4150,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4255 u27 27) u91 91),Z7279,(R u65 Z24 65)⟩,⟨(R Z941 u27 27),(R Z5229 u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5775 u114 114) u117 117),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u121 Z2964 121),(R Z6596 u52 52),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z295,(R Z4603 u107 107),Z7557,Z295⟩,⟨Z1115,Z5375,Z1115,Z1115⟩,⟨(R u57 Z2095 57),Z5950,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,Z6743,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4964 u27 27) u91 91),Z7712,(R u76 Z480 76)⟩,⟨(R u57 Z1245 57),(R (R Z5466 u27 27) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u109 109) u127 127),Z6136,(R (R (R (R Z2448 u103 103) u107 107) u109 109) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u109 109) u127 127)⟩,⟨Z3608,Z6864,Z3608,Z3608⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5113,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1674 1),(R Z5581 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6416,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3825,Z7012,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4331 u27 27) u91 91),Z7346,(R u1 Z40 1)⟩,⟨(R u28 Z981 28),(R Z5278 u107 107),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1954,(R Z5797 u107 107),Z1954,Z1954⟩,⟨(R u121 Z3046 121),Z6634,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4643 u109 109),Z7598,(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R (R Z5393 u109 109) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,Z5994,Z2186,Z2186⟩,⟨Z3443,Z6793,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5032 u109 109) u117 117),Z7772,(R u76 Z576 76)⟩,⟨(R Z1339 u94 94),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2507,Z6206,Z2507,Z2507⟩,⟨Z3663,(R Z6881 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5153 u117 117),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1717,(R (R Z5621 u107 107) u117 117),Z1717,Z1717⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6452,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z3860,Z7087,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4358 u27 27) u91 91),Z7387,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1019,Z5304,Z1019,Z1019⟩,⟨Z1976,(R Z5821 u109 109),Z1976,Z1976⟩,⟨(R u126 Z3207 126),Z6673,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4699,Z7623,(R u71 Z363 71)⟩,⟨Z1197,(R (R Z5418 u27 27) u91 91),Z1197,Z1197⟩,⟨Z2254,(R Z6024 u52 52),Z2254,Z2254⟩,⟨Z3505,Z6815,Z3505,Z3505⟩⟩,⟨⟨Z621,Z5062,Z7791,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5504 u27 27) u91 91) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),Z6264,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3719,Z6905,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z840 65),Z5173,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1773 36),(R Z5647 u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2914,(R Z6488 u52 52),Z2914,Z2914⟩,⟨Z3883,Z7149,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4539 u117 117),(R Z7520 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5334 u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2044,(R Z5848 u117 117),Z2044,Z2044⟩,⟨Z3324,Z6705,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z424 65),Z4935,Z7667,(R u65 Z424 65)⟩,⟨Z1221,(R (R (R Z5437 u27 27) u91 91) u114 114),Z1221,Z1221⟩,⟨(R u126 Z2388 126),Z6074,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3563,(R Z6837 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5088 u27 27) u91 91),Z7824,(R u80 Z679 80)⟩,⟨Z1582,(R Z5557 u107 107),Z1582,Z1582⟩,⟨Z2697,Z6368,Z2697,Z2697⟩,⟨Z3776,Z6975,Z3776,Z3776⟩⟩,⟨⟨Z884,(R Z5202 u114 114),Z884,Z884⟩,⟨(R u36 Z1829 36),(R Z5754 u107 107),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u57 Z2946 57),Z6524,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4167 u114 114),Z7227,(R Z4167 u114 114),(R Z4167 u114 114)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39210 ok39210)
