import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s23132 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035930177937129530) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 5771984968) (lf 1400875) (lf 1400875)) (node (lf 136354476007576) (lf 936857584076898324) (lf 136354476007576) (lf 136354476007576)) (lf 17248821441)) (node (node (lf 106507) (lf 1144037459983581280) (lf 106507) (lf 106507)) (node (lf 105564995960976) (lf 6124949611188743929864) (lf 105564995960976) (lf 105564995960976)) (node (lf 1876195) (lf 909818389160312864) (lf 1876195) (lf 1876195)) (lf 3457325)) (node (node (lf 12013723795) (lf 136351925076026) (lf 12013723795) (lf 12013723795)) (node (lf 140200551866527) (lf 972886380290555912) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040878283) (lf 114361558761520) (lf 16040878283) (lf 16040878283)) (lf 3539291)) (node (node (lf 156132798840852) (lf 94563772039212) (lf 156132798840852) (lf 156132798840852)) (node (lf 1035941177349128326) (lf 7453367388276404027404) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2040053) (lf 1138742))) (node (node (node (lf 1138823) (lf 123154362794056) (lf 1138823) (lf 1138823)) (node (lf 11068532857727317475340) (lf 1026943867054456904) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 999920078253867162) (lf 101165136347158) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260681)) (node (node (lf 94567664820362) (lf 136349643374616) (lf 94567664820362) (lf 94567664820362)) (node (lf 34638307581975) (lf 6124994647185017716744) (lf 34638307581975) (lf 34638307581975)) (node (lf 128108474179749) (lf 999910174259494944) (lf 128108474179749) (lf 128108474179749)) (lf 3522871)) (node (node (lf 10201768068) (lf 15435874376) (lf 10201768068) (lf 10201768068)) (node (lf 141300197695665) (lf 6493920523659648335884) (lf 141300197695665) (lf 141300197695665)) (node (lf 1941733) (lf 118760007991358) (lf 1941733) (lf 1941733)) (lf 3244399)) (node (node (lf 12819095707) (lf 5637734454) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 936831195797438484) (lf 42336231399437) (lf 42336231399437)) (lf 139654621749478) (lf 15301959780))) (node (node (node (lf 2483200005) (lf 126453166161996) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 1035953265466703956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 140202833862863) (lf 936856484699471894) (lf 140202833862863) (lf 140202833862863)) (lf 3162395)) (node (node (lf 1695883) (lf 1143997876692221976) (lf 1695883) (lf 1695883)) (node (lf 11585104751532957843482) (lf 118756382867464) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 135805726957799) (lf 7453376408669798318116) (lf 135805726957799) (lf 135805726957799)) (lf 3522881)) (node (node (lf 18143619751945) (lf 14630469718) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235326147) (lf 6272586616372495335436) (lf 15235326147) (lf 15235326147)) (node (lf 1144045712428351662) (lf 122060287705182) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3539321)) (node (node (lf 11208532131) (lf 1144040757645852726) (lf 11208532131) (lf 11208532131)) (node (lf 13893198023) (lf 882786895388737556) (lf 13893198023) (lf 13893198023)) (lf 1007675) (lf 981879286095626284))) (node (node (node (lf 1122439) (lf 123154631229526) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 1103489670777962516) (lf 11745452199) (lf 11745452199)) (node (lf 123710025212113) (lf 6272631660065350516762) (lf 123710025212113) (lf 123710025212113)) (lf 3195173)) (node (node (lf 11879456909) (lf 589878) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 972870987127537672) (lf 1564735) (lf 1564735)) (node (lf 7047274597) (lf 118761215803430) (lf 7047274597) (lf 7047274597)) (lf 3457357)) (node (node (lf 1269787) (lf 139654620758136) (lf 1269787) (lf 1269787)) (node (lf 125357547602052) (lf 118756651302924) (lf 125357547602052) (lf 125357547602052)) (node (lf 1007667) (lf 1044953873959944260) (lf 1007667) (lf 1007667)) (lf 9060401163)) (node (node (lf 94569074278532) (lf 1035930175722389562) (lf 94569074278532) (lf 94569074278532)) (node (lf 5839151171) (lf 936842190913880084) (lf 5839151171) (lf 5839151171)) (lf 14093884496544902398014) (lf 119852807667723)))) (node (node (node (node (lf 155659) (lf 105558217064459) (lf 155659) (lf 155659)) (node (lf 10994520702000933650442) (lf 136347495530568) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12765696389844703002698) (lf 972888580119150612) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3252619)) (node (node (lf 1155211) (lf 1144040758250029158) (lf 1155211) (lf 1155211)) (node (lf 483379) (lf 5682263782215928414216) (lf 483379) (lf 483379)) (node (lf 15504007363) (lf 111063023042592) (lf 15504007363) (lf 15504007363)) (lf 3244337)) (node (node (lf 7748434236364146507923) (lf 12885590080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019871287591070) (lf 8191264170624869285896) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 130857723248842) (lf 8560145030894435418160) (lf 130857723248842) (lf 130857723248842)) (lf 3375457)) (node (node (lf 1302559) (lf 1026915279752052780) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 972886380558991372) (lf 57729259987013) (lf 57729259987013)) (lf 8121147495) (lf 12886040640))) (node (node (node (lf 1204363) (lf 139647037456456) (lf 1204363) (lf 1204363)) (node (lf 103915460059301) (lf 1144040757645852744) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101305051) (lf 1044917583901622294) (lf 15101305051) (lf 15101305051)) (lf 3162383)) (node (node (lf 385041) (lf 8412490000317058220056) (lf 385041) (lf 385041)) (node (lf 11437512784544503578646) (lf 936831194992132104) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003074083391570215076) (lf 7453250307880231714852) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473723)) (node (node (lf 84023517438318590189256710) (lf 15033172044) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1153027620231151792) (lf 7305577262904345001996) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8523735143) (lf 118760410644548) (lf 8523735143) (lf 8523735143)) (lf 3441009)) (node (node (lf 14966841503) (lf 5637767222) (lf 14966841503) (lf 14966841503)) (node (lf 1495254455082844172) (lf 6272586620770541846548) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 25233924214) (lf 16644104312))) (node (node (node (lf 13221568645) (lf 119852807913483) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 1026940568519524438) (lf 3288719399) (lf 3288719399)) (node (lf 1144037465621479630) (lf 972888580253368342) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3293467)) (node (node (lf 1433759) (lf 105564659515436) (lf 1433759) (lf 1433759)) (node (lf 105015911276715) (lf 6272640657369000624136) (lf 105015911276715) (lf 105015911276715)) (node (lf 128108608413863) (lf 7453277330577507614758) (lf 128108608413863) (lf 128108608413863)) (lf 3227975)) (node (node (lf 119307280507029) (lf 16643981398) (lf 119307280507029) (lf 119307280507029)) (node (lf 14161633475) (lf 7231817308207136849932) (lf 14161633475) (lf 14161633475)) (node (lf 7315726385) (lf 8560172060188781084734) (lf 7315726385) (lf 7315726385)) (lf 3391869)) (node (node (lf 11476983971) (lf 8412580091001303466042) (lf 11476983971) (lf 11476983971)) (node (lf 16040714439) (lf 118757188173844) (lf 16040714439) (lf 16040714439)) (lf 2105565) (lf 1035922481624170540))) (node (node (node (lf 1122313) (lf 136347495612427) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 909818392448942118) (lf 16040452263) (lf 16040452263)) (node (lf 123709890961617) (lf 7453250302382673575962) (lf 123709890961617) (lf 123709890961617)) (lf 3211559)) (node (node (lf 14027202705) (lf 14630469686) (lf 14027202705) (lf 14027202705)) (node (lf 35738356211743) (lf 855785093397463048) (lf 35738356211743) (lf 35738356211743)) (node (lf 8121032805) (lf 7453277332776530870314) (lf 8121032805) (lf 8121032805)) (lf 3424597)) (node (node (lf 120409073901723) (lf 94563771793452) (lf 120409073901723) (lf 120409073901723)) (node (lf 43435608825923) (lf 7453232280287582666764) (lf 43435608825923) (lf 43435608825923)) (node (lf 13651140118577370775602) (lf 972888583474593862) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 83567984181259)) (node (node (lf 125355869642884) (lf 9371927876426256826426) (lf 125355869642884) (lf 125355869642884)) (node (lf 186922681647172) (lf 882806691967041556) (lf 186922681647172) (lf 186922681647172)) (lf 140204310257855) (lf 125351036895243)))) (node (node (node (node (lf 548883) (lf 1008911876090232843) (lf 548883) (lf 548883)) (node (lf 6862972516324592599178) (lf 126450682986568) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122610379350219) (lf 118761215655956) (lf 122610379350219) (lf 122610379350219)) (lf 3449251)) (node (node (lf 1155085) (lf 10201137176) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 828743704423596040) (lf 12550824083) (lf 12550824083)) (node (lf 1876069) (lf 909831583300042784) (lf 1876069) (lf 1876069)) (lf 3391797)) (node (node (lf 5704458261) (lf 125357211287616) (lf 5704458261) (lf 5704458261)) (node (lf 175926223028272) (lf 1044953869933412360) (lf 175926223028272) (lf 175926223028272)) (node (lf 130857051963562) (lf 972886382974910512) (lf 130857051963562) (lf 130857051963562)) (lf 3514795)) (node (node (lf 6375612447) (lf 102260353220662) (lf 6375612447) (lf 6375612447)) (node (lf 1477237857281687620) (lf 1044953870201847820) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 8523800663) (lf 1138764))) (node (node (node (lf 1597587) (lf 5771984907) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 136347495596108) (lf 130304007577765) (lf 130304007577765)) (node (lf 69825498701911) (lf 8191120063133374562326) (lf 69825498701911) (lf 69825498701911)) (lf 3293455)) (node (node (lf 81605370723245044590002182) (lf 83567984574488) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16644571321) (lf 6125012661583527231496) (lf 16644571321) (lf 16644571321)) (node (lf 61029942616103) (lf 972874287541518372) (lf 61029942616103) (lf 61029942616103)) (lf 3277119)) (node (node (lf 711652314142883974) (lf 17046683724) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4765294659) (lf 8191020978444014092300) (lf 4765294659) (lf 4765294659)) (node (lf 69826438291535) (lf 999907981276201030) (lf 69826438291535) (lf 69826438291535)) (lf 3391859)) (node (node (lf 6510092321) (lf 125351037141046) (lf 6510092321) (lf 6510092321)) (node (lf 7449731147) (lf 7305604288900155785236) (lf 7449731147) (lf 7449731147)) (lf 141303956054201) (lf 17046790270))) (node (node (node (lf 11074183301) (lf 125353654517844) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 16443179131) (lf 4228243499) (lf 4228243499)) (node (lf 1144037465621381278) (lf 765696601867157530) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3440925)) (node (node (lf 1187857) (lf 11543429164) (lf 1187857) (lf 1187857)) (node (lf 855787295844221082) (lf 7305658325498614562824) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135805189808295) (lf 999900283486847014) (lf 135805189808295) (lf 135805189808295)) (lf 3408201)) (node (node (lf 119307280490633) (lf 125359358771296) (lf 119307280490633) (lf 119307280490633)) (node (lf 55530505150531) (lf 972862191302819852) (lf 55530505150531) (lf 55530505150531)) (node (lf 202317522337840) (lf 118761216000062) (lf 202317522337840) (lf 202317522337840)) (lf 3506557)) (node (node (lf 15235113123) (lf 102260353335354) (lf 15235113123) (lf 15235113123)) (node (lf 14027440272) (lf 828752501322055700) (lf 14027440272) (lf 14027440272)) (lf 1941725) (lf 105557411676171))) (node (node (node (lf 9740205143286557491204) (lf 1008926172627337306) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362477585) (lf 13960151163) (lf 4362477585) (lf 4362477585)) (node (lf 1153045214564942032) (lf 7453340374375221149722) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326247)) (node (node (lf 1812111379) (lf 16643981366) (lf 1812111379) (lf 1812111379)) (node (lf 96114251527134608856825886) (lf 999900281473581064) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 136355080093924) (lf 7453340383171314171946) (lf 136355080093924) (lf 136355080093924)) (lf 3359063)) (node (node (lf 981886983952621706) (lf 94563100852268) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 56630151012419) (lf 972874285930905612) (lf 56630151012419) (lf 56630151012419)) (node (lf 2007219) (lf 1071975471858434118) (lf 2007219) (lf 2007219)) (lf 83572212547608)) (node (node (lf 10847144907794593103878) (lf 1026926274868248640) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 52232641470487) (lf 118759605043220) (lf 52232641470487) (lf 52232641470487)) (lf 1153061708849987774) (lf 102263641669690)))) (node (node (node (node (lf 1138821) (lf 1144019866924613643) (lf 1138821) (lf 1138821)) (node (lf 59926672416811) (lf 125351037157448) (lf 59926672416811) (lf 59926672416811)) (node (lf 122610245066907) (lf 8560289130689348747284) (lf 122610245066907) (lf 122610245066907)) (lf 3383707)) (node (node (lf 95117487743109) (lf 119856968712216) (lf 95117487743109) (lf 95117487743109)) (node (lf 20669939732) (lf 936830095480487944) (lf 20669939732) (lf 20669939732)) (node (lf 13134568226422339960868) (lf 118760543928352) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3522869)) (node (node (lf 83572884127876) (lf 622664) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115691421873) (lf 666609712812425228) (lf 106115691421873) (lf 106115691421873)) (node (lf 892973) (lf 999917876343980080) (lf 892973) (lf 892973)) (lf 3457381)) (node (node (lf 4228112407) (lf 105558888153142) (lf 4228112407) (lf 4228112407)) (node (lf 12175256455500754599946) (lf 6493929535256949604372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7986667575) (lf 1138774))) (node (node (node (lf 872488965) (lf 123151745384459) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 1117018059967332428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 69825364418639) (lf 114361558548502) (lf 69825364418639) (lf 69825364418639)) (lf 3227927)) (node (node (lf 1433745) (lf 1143997876692123672) (lf 1433745) (lf 1433745)) (node (lf 34638576050203) (lf 792708304429383688) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214782563847118798918) (lf 114361558663204) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408193)) (node (node (lf 1253401) (lf 15301640276) (lf 1253401) (lf 1253401)) (node (lf 6644359235) (lf 7453160222693544607756) (lf 6644359235) (lf 6644359235)) (node (lf 17114718415) (lf 14497218744) (lf 17114718415) (lf 17114718415)) (lf 3424633)) (node (node (lf 2617548835) (lf 126450683002934) (lf 2617548835) (lf 2617548835)) (node (lf 14027448523) (lf 765693303332274196) (lf 14027448523) (lf 14027448523)) (lf 9445854497302812229816) (lf 94567328743468))) (node (node (node (lf 73735) (lf 119852807929867) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 666609718919331852) (lf 11879702699) (lf 11879702699)) (node (lf 193520556818464) (lf 891797393312579610) (lf 193520556818464) (lf 193520556818464)) (lf 3178785)) (node (node (lf 2214731785) (lf 136350985551916) (lf 2214731785) (lf 2214731785)) (node (lf 12953559227) (lf 8191102041038283653128) (lf 12953559227) (lf 12953559227)) (node (lf 9076843046387410583718) (lf 972886382303821862) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195211)) (node (node (lf 972861642219094152) (lf 136354743648356) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 55531042086981) (lf 882782497342226444) (lf 55531042086981) (lf 55531042086981)) (node (lf 974931) (lf 8560199085085080240196) (lf 974931) (lf 974931)) (lf 3408255)) (node (node (lf 6778298373) (lf 102260219150394) (lf 6778298373) (lf 6778298373)) (node (lf 1728595) (lf 7453232284685629177876) (lf 1728595) (lf 1728595)) (lf 2089087) (lf 9328820278))) (node (node (node (lf 79174032212100) (lf 1026943867054456843) (lf 79174032212100) (lf 79174032212100)) (node (lf 864788446912544912) (lf 1103509466953613406) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6913040483) (lf 936859783502839834) (lf 6913040483) (lf 6913040483)) (lf 3260715)) (node (node (lf 10403094675) (lf 12482871354) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117051) (lf 936856483759947784) (lf 140200686117051) (lf 140200686117051)) (node (lf 16644907236) (lf 936859784576581674) (lf 16644907236) (lf 16644907236)) (lf 3391835)) (node (node (lf 2214813709) (lf 94563637755948) (lf 2214813709) (lf 2214813709)) (node (lf 98531217785703672605851654) (lf 114361558466572) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859795) (lf 130856380924014) (lf 1859795) (lf 1859795)) (lf 11543085067)) (node (node (lf 1035923583015338118) (lf 8486529200181396406336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 136904298930329) (lf 7305793440084505690132) (lf 136904298930329) (lf 136904298930329)) (lf 17249067233) (lf 102263910203450))))) (node (node (node (node (node (lf 155653) (lf 1116994971498381370) (lf 155653) (lf 155653)) (node (lf 90067113590792198824411146) (lf 119852807848008) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1794139) (lf 972886381095862292) (lf 1794139) (lf 1794139)) (lf 3162371)) (node (node (lf 221195) (lf 1035953267949748324) (lf 221195) (lf 221195)) (node (lf 105564995944592) (lf 7305541231908302716936) (lf 105564995944592) (lf 105564995944592)) (node (lf 15369789635) (lf 909820588183601184) (lf 15369789635) (lf 15369789635)) (lf 3506477)) (node (node (lf 14161207443) (lf 139650460008506) (lf 14161207443) (lf 14161207443)) (node (lf 864796144299262110) (lf 8191246156226359771144) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16040878251) (lf 118759605272624) (lf 16040878251) (lf 16040878251)) (lf 3244383)) (node (node (lf 156132798840844) (lf 1026915279752036396) (lf 156132798840844) (lf 156132798840844)) (node (lf 126457193447558) (lf 936856484028383244) (lf 126457193447558) (lf 126457193447558)) (lf 2007269) (lf 12482723851))) (node (node (node (lf 1204359) (lf 123151745351691) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 1035953265466703944) (lf 97318390292645) (lf 97318390292645)) (node (lf 999920078253801626) (lf 909809593067241494) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293449)) (node (node (lf 94567463469188) (lf 139648178307096) (lf 94567463469188) (lf 94567463469188)) (node (lf 65425170161687) (lf 6493929528659879837704) (lf 65425170161687) (lf 65425170161687)) (node (lf 9003074085041039229124) (lf 1071967769371164704) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359035)) (node (node (lf 1237015) (lf 16643981384) (lf 1237015) (lf 1237015)) (node (lf 869299194305118384) (lf 828743704692031500) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1941677) (lf 999903583229689918) (lf 1941677) (lf 1941677)) (lf 3285391)) (node (node (lf 14966579355) (lf 5771952182) (lf 14966579355) (lf 14966579355)) (node (lf 1495254455082893380) (lf 972859992816402452) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 2039929) (lf 15436144742))) (node (node (node (lf 9463472261) (lf 136348770959436) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 1117018059967332436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 140202833862815) (lf 972886381230080022) (lf 140202833862815) (lf 140202833862815)) (lf 3195163)) (node (node (lf 1302663) (lf 1143997876692238360) (lf 1302663) (lf 1302663)) (node (lf 11585104749883086422042) (lf 1044909887320227848) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 131407277777095) (lf 972886382169604132) (lf 131407277777095) (lf 131407277777095)) (lf 3547567)) (node (node (lf 1261025489527685140) (lf 15033172054) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 13624729795) (lf 6493947545257412608012) (lf 13624729795) (lf 13624729795)) (node (lf 7449976937) (lf 127557845844072) (lf 7449976937) (lf 7449976937)) (lf 3187075)) (node (node (lf 11476967587) (lf 1144050653250650166) (lf 11476967587) (lf 11476967587)) (node (lf 14966972619) (lf 891794094777696276) (lf 14966972619) (lf 14966972619)) (lf 1007725) (lf 1008900883859898412))) (node (node (node (lf 1237127) (lf 125351037157387) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 1103490770289606676) (lf 12819226795) (lf 12819226795)) (node (lf 123710025179345) (lf 6493992588950267789338) (lf 123710025179345) (lf 123710025179345)) (lf 3227941)) (node (node (lf 14026940557) (lf 622646) (lf 14026940557) (lf 14026940557)) (node (lf 35738356244535) (lf 7305703361494888349704) (lf 35738356244535) (lf 35738356244535)) (node (lf 66527500755045) (lf 999917875672891430) (lf 66527500755045) (lf 66527500755045)) (lf 3490125)) (node (node (lf 6107389979) (lf 837764092583657516) (lf 6107389979) (lf 6107389979)) (node (lf 125357547602052) (lf 7453223273088327909388) (lf 125357547602052) (lf 125357547602052)) (node (lf 811091) (lf 1071975471724216388) (lf 811091) (lf 811091)) (lf 10201653272)) (node (node (lf 125355869642914) (lf 1116994970223018042) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698569923) (lf 7305703368091958116372) (lf 14698569923) (lf 14698569923)) (lf 141304358887647) (lf 119856096297014)))) (node (node (node (node (lf 286731) (lf 105558753935371) (lf 286731) (lf 286731)) (node (lf 11745468587) (lf 5772050504) (lf 11745468587) (lf 11745468587)) (node (lf 12765696389844703002650) (lf 8191264177221939052564) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260675)) (node (node (lf 1269899) (lf 1144050654123114616) (lf 1269899) (lf 1269899)) (node (lf 417811) (lf 666607513789169672) (lf 417811) (lf 417811)) (node (lf 15504007331) (lf 13960151072) (lf 15504007331) (lf 15504007331)) (lf 3260721)) (node (node (lf 1220629) (lf 12885606464) (lf 1220629) (lf 1220629)) (node (lf 1144019321196232862) (lf 8781559980984648679432) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 130857723248810) (lf 7453367408067613327408) (lf 130857723248810) (lf 130857723248810)) (lf 3408225)) (node (node (lf 2214846491) (lf 864793387331960886) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 936859782563315724) (lf 40136939708425) (lf 40136939708425)) (lf 8121147479) (lf 1105992))) (node (node (node (lf 1335435) (lf 5637767179) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 123151745450060) (lf 95119232770189) (lf 95119232770189)) (node (lf 15034196186) (lf 7453223278585886048278) (lf 15034196186) (lf 15034196186)) (lf 3211535)) (node (node (lf 647185) (lf 83568521297944) (lf 647185) (lf 647185)) (node (lf 11437512780695877238806) (lf 972859992011096072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003074085041038983332) (lf 972870989006585892) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506491)) (node (node (lf 84023517546408279848181766) (lf 15301640268) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1153027620231119024) (lf 7453151215494289850380) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449927759) (lf 999906881764573252) (lf 7449927759) (lf 7449927759)) (lf 3457393)) (node (node (lf 999903581552459926) (lf 5771984950) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1695823) (lf 828747003763834900) (lf 1695823) (lf 1695823)) (lf 25233924200) (lf 16643981323))) (node (node (node (lf 10000375941) (lf 119856096297044) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 1035953265466703958) (lf 4228259887) (lf 4228259887)) (node (lf 1008928926708908190) (lf 8781559988681230073878) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326235)) (node (node (lf 1695903) (lf 11543314476) (lf 1695903) (lf 1695903)) (node (lf 105015911276699) (lf 828753600028393480) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407143526567) (lf 855785095410728998) (lf 131407143526567) (lf 131407143526567)) (lf 3260743)) (node (node (lf 101715094462601) (lf 17046683734) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235375299) (lf 7305604284502109274124) (lf 15235375299) (lf 15235375299)) (node (lf 202317522370664) (lf 7453376422963449479230) (lf 202317522370664) (lf 202317522370664)) (lf 3416479)) (node (node (lf 12013854883) (lf 9150449853951027707962) (lf 12013854883) (lf 12013854883)) (node (lf 16040845519) (lf 1044916484389994516) (lf 16040845519) (lf 16040845519)) (lf 2105533) (lf 1116987274916986924))) (node (node (node (lf 9739988966106397196292) (lf 139647037456470) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040583343) (lf 909820591472197674) (lf 16040583343) (lf 16040583343)) (node (lf 141302345441489) (lf 7453277323980437848090) (lf 141302345441489) (lf 141302345441489)) (lf 3227943)) (node (node (lf 936845489248239752) (lf 15033172022) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 69823350956087) (lf 909828288926007304) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047258185) (lf 972874287944171562) (lf 7047258185) (lf 7047258185)) (lf 3473749)) (node (node (lf 120409073868947) (lf 1026915279751790636) (lf 120409073868947) (lf 120409073868947)) (node (lf 56629748359235) (lf 7453250294686092181516) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023669) (lf 118761216065606) (lf 2023669) (lf 2023669)) (lf 83568521052171)) (node (node (lf 1368103) (lf 9371972912422530613306) (lf 1368103) (lf 1368103)) (node (lf 186922681647124) (lf 891813891221798932) (lf 186922681647124) (lf 186922681647124)) (lf 140203773386943) (lf 125353654517814)))) (node (node (node (node (lf 548899) (lf 1026926274868150283) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 136347495596104) (lf 1417261) (lf 1417261)) (node (lf 122610379350171) (lf 999913476418420756) (lf 122610379350171) (lf 122610379350171)) (lf 3482023)) (node (node (lf 5167521805) (lf 10201169944) (lf 5167521805) (lf 5167521805)) (node (lf 102266595197074) (lf 7231790284410349322248) (lf 102266595197074) (lf 102266595197074)) (node (lf 13134568226422340206660) (lf 891820483057057824) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3424565)) (node (node (lf 5704458261) (lf 126456722931776) (lf 5704458261) (lf 5704458261)) (node (lf 175926223028256) (lf 1071975467697684488) (lf 175926223028256) (lf 175926223028256)) (node (lf 1941613) (lf 936859784979234864) (lf 1941613) (lf 1941613)) (lf 3375461)) (node (node (lf 2080595991) (lf 1026922976333217846) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 5682272796012252938260) (lf 1663051) (lf 1663051)) (lf 8523800631) (lf 1106004))) (node (node (node (lf 1597603) (lf 9328836684) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 139646433132620) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232909938767) (lf 7453277321781414592534) (lf 52232909938767) (lf 52232909938767)) (lf 3326223)) (node (node (lf 1187979) (lf 83568521445400) (lf 1187979) (lf 1187979)) (node (lf 16644513944) (lf 7305604282303086018568) (lf 16644513944) (lf 16644513944)) (node (lf 57731273252903) (lf 855785095276511268) (lf 57731273252903) (lf 57731273252903)) (lf 3309887)) (node (node (lf 83573018345606) (lf 704596) (lf 83573018345606) (lf 83573018345606)) (node (lf 6644342851) (lf 8559955859918876213260) (lf 6644342851) (lf 6644342851)) (node (lf 69826438291503) (lf 114362766786634) (lf 69826438291503) (lf 69826438291503)) (lf 3252619)) (node (node (lf 35736342700049) (lf 126450682986550) (lf 35736342700049) (lf 35736342700049)) (node (lf 6375989319) (lf 7453178241490100633620) (lf 6375989319) (lf 6375989319)) (lf 136904835801273) (lf 94561624227851))) (node (node (node (lf 13221666949) (lf 136347495596043) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 1103463281693196296) (lf 7449468971) (lf 7449468971)) (node (lf 1144036915530023070) (lf 101165404782618) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3473693)) (node (node (lf 1140957193) (lf 123156845821996) (lf 1140957193) (lf 1140957193)) (node (lf 855787295844155546) (lf 7453232278088559411208) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9076870068535266394310) (lf 7453340380972290916390) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424585)) (node (node (lf 119309428007061) (lf 126458870415456) (lf 119309428007061) (lf 119309428007061)) (node (lf 46734412161093) (lf 765688905285763084) (lf 46734412161093) (lf 46734412161093)) (node (lf 202317388120112) (lf 936857587298123844) (lf 202317388120112) (lf 202317388120112)) (lf 3539325)) (node (node (lf 1351717) (lf 1026922976333332538) (lf 1351717) (lf 1351717)) (node (lf 123159329751184) (lf 7453223277486374420500) (lf 123159329751184) (lf 123159329751184)) (lf 1941693) (lf 9060286518))) (node (node (node (lf 9740205143287027277830) (lf 1117012563684425818) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11215908654132681342992) (lf 1103509465208782916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1153045214564909264) (lf 972885281986871322) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162411)) (node (node (lf 5570207763) (lf 17046683702) (lf 5570207763) (lf 5570207763)) (node (lf 96114251527134608588390430) (lf 7305766411889671651336) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 136355080093924) (lf 972885283060613162) (lf 136355080093924) (lf 136355080093924)) (lf 3408215)) (node (node (lf 981886983751221386) (lf 94563771940908) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 56630687883331) (lf 855785093665898508) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023651) (lf 118761216098378) (lf 2023651) (lf 2023651)) (lf 981868287690473483)) (node (node (lf 10847144912193109417990) (lf 1026926274868314176) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 52232641372183) (lf 999900282278887444) (lf 52232641372183) (lf 52232641372183)) (lf 1153061708313116862) (lf 102259413696523)))) (node (node (node (node (lf 1204357) (lf 9328820296) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 136347495612488) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610245001371) (lf 693636808134836246) (lf 122610245001371) (lf 122610245001371)) (lf 3178761)) (node (node (lf 774698310208405636) (lf 123155503644696) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 20669825044) (lf 972858892499451912) (lf 20669825044) (lf 20669825044)) (node (lf 128108474425541) (lf 1044943972181000224) (lf 128108474425541) (lf 128108474425541)) (lf 3359031)) (node (node (lf 10201768082) (lf 688200) (lf 10201768082) (lf 10201768082)) (node (lf 106115691389105) (lf 6051198665889813790732) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693645) (lf 1044953872617766960) (lf 7315693645) (lf 7315693645)) (lf 3506533)) (node (node (lf 6375596055) (lf 1026926274868150326) (lf 6375596055) (lf 6375596055)) (node (lf 14698537163) (lf 828744804740546580) (lf 14698537163) (lf 14698537163)) (lf 17114800375) (lf 14630871130))) (node (node (node (lf 1409359877) (lf 123154631229516) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 125351037157460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 105785658223678075989245982) (lf 118759605059606) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277079)) (node (node (lf 1695889) (lf 83568521478168) (lf 1695889) (lf 1695889)) (node (lf 32439015923739) (lf 101164196823048) (lf 32439015923739) (lf 32439015923739)) (node (lf 108203214782563847118798886) (lf 7453340379872779288612) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440961)) (node (node (lf 18143619768341) (lf 15435874388) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277955) (lf 936831195260567564) (lf 13356277955) (lf 13356277955)) (node (lf 17114718383) (lf 122059750834270) (lf 17114718383) (lf 17114718383)) (lf 3449251)) (node (node (lf 2885984291) (lf 139646433148982) (lf 2885984291) (lf 2885984291)) (node (lf 14027448519) (lf 792714901499150356) (lf 14027448519) (lf 14027448519)) (lf 9445854496202495295672) (lf 94563637493771))) (node (node (node (lf 188423) (lf 119856096297046) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 114358605537292) (lf 11879702695) (lf 11879702695)) (node (lf 193520556818464) (lf 909811792090497050) (lf 193520556818464) (lf 193520556818464)) (lf 3211553)) (node (node (lf 3288473609) (lf 139649520484396) (lf 3288473609) (lf 3288473609)) (node (lf 12685107373) (lf 8781397851398063046664) (lf 12685107373) (lf 12685107373)) (node (lf 9076870068535266164902) (lf 936859784308146214) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342667)) (node (node (lf 972878684850667668) (lf 139653278580836) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 15302435010) (lf 891789696731185164) (lf 15302435010) (lf 15302435010)) (node (lf 974899) (lf 118761216049220) (lf 974899) (lf 974899)) (lf 3441023)) (node (node (lf 10773348923200854310916) (lf 1026922976333365306) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5839167571) (lf 936839991890591764) (lf 5839167571) (lf 5839167571)) (lf 69826438225983) (lf 9060401206))) (node (node (node (lf 83572078723204) (lf 1035951068658057312) (lf 83572078723204) (lf 83572078723204)) (node (lf 105564995961004) (lf 5460866824533992112136) (lf 105564995961004) (lf 105564995961004)) (node (lf 6778806339) (lf 972888580521803802) (lf 6778806339) (lf 6778806339)) (lf 3309867)) (node (node (lf 12013707411) (lf 12482936890) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117039) (lf 972885280778911752) (lf 140200686117039) (lf 140200686117039)) (node (lf 16040960227) (lf 972888581595545642) (lf 16040960227) (lf 16040960227)) (lf 3440987)) (node (node (lf 1812111373) (lf 1026915279751970860) (lf 1812111373) (lf 1812111373)) (node (lf 98531217821735768226848774) (lf 999900281742016524) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859763) (lf 1044957173837004894) (lf 1859763) (lf 1859763)) (lf 11543863340)) (node (node (lf 126455045701766) (lf 9371972915721065496640) (lf 126455045701766) (lf 126455045701766)) (node (lf 16644833497) (lf 936856484565254164) (lf 16644833497) (lf 16644833497)) (lf 17249067201) (lf 102260353220619))))) (node (node (node (node (node (lf 286725) (lf 1144016568389681163) (lf 286725) (lf 286725)) (node (lf 10994466657705893576714) (lf 125351037075528) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 52232909905947) (lf 8191246162823429537812) (lf 52232909905947) (lf 52232909905947)) (lf 3187075)) (node (node (lf 352267) (lf 1117018061242564708) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 7453115184498247565320) (lf 1466419) (lf 1466419)) (node (lf 15369789603) (lf 909823886718533664) (lf 15369789603) (lf 15369789603)) (lf 3178801)) (node (node (lf 12013756563) (lf 12885491776) (lf 12013756563) (lf 12013756563)) (node (lf 1144019871287689390) (lf 936859782294880264) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 16040681643) (lf 999900284157935664) (lf 16040681643) (lf 16040681643)) (lf 3318163)) (node (node (lf 156132396138508) (lf 1035922479140995116) (lf 156132396138508) (lf 156132396138508)) (node (lf 126457663250566) (lf 972885281047347212) (lf 126457663250566) (lf 126457663250566)) (lf 2023543) (lf 12483387450))) (node (node (node (lf 1335431) (lf 123154631229512) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 1117018059967332424) (lf 97318390292621) (lf 97318390292621)) (node (lf 990912328639266970) (lf 114359275880470) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326217)) (node (node (lf 139275) (lf 774702704428941336) (lf 139275) (lf 139275)) (node (lf 65424633159703) (lf 828744803935240200) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003074085041039229092) (lf 14497218592) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391803)) (node (node (lf 47832447000599) (lf 688204) (lf 47832447000599) (lf 47832447000599)) (node (lf 9445602264933595545776) (lf 7010429357724455305228) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676909) (lf 891820490707484740) (lf 15906676909) (lf 15906676909)) (lf 3309935)) (node (node (lf 12819095703) (lf 125351037042742) (lf 12819095703) (lf 12819095703)) (node (lf 1495254455082893324) (lf 8559964871516177481748) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 206716307161192) (lf 15435874315))) (node (node (node (lf 10000343173) (lf 5772050443) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 1144039658134208596) (lf 1433647) (lf 1433647)) (node (lf 140202699612367) (lf 8560181045397803286550) (lf 140202699612367) (lf 140202699612367)) (lf 3244315)) (node (node (lf 1433735) (lf 9371981900930087698456) (lf 1433735) (lf 1433735)) (node (lf 105016045559963) (lf 7305649318299359805448) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407277777063) (lf 118761215787044) (lf 131407277777063) (lf 131407277777063)) (lf 3162439)) (node (node (lf 84122774184073) (lf 15301640278) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161600707) (lf 828747003226963980) (lf 14161600707) (lf 14161600707)) (node (lf 7449976881) (lf 7453367415764194721854) (lf 7449976881) (lf 7449976881)) (lf 3219847)) (node (node (lf 12013838499) (lf 864793388674187322) (lf 12013838499) (lf 12013838499)) (node (lf 16040714443) (lf 909808493555613716) (lf 16040714443) (lf 16040714443)) (lf 25502367852) (lf 1026915279751708683))) (node (node (node (lf 1368199) (lf 126452897726550) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 1103509462390210586) (lf 16040452267) (lf 16040452267)) (node (lf 141302345490649) (lf 7453223280784909303834) (lf 141302345490649) (lf 141302345490649)) (lf 3309861)) (node (node (lf 11879456905) (lf 688182) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956091) (lf 7453277314084833198088) (lf 69823350956091) (lf 69823350956091)) (node (lf 8121032807) (lf 1044953871946678310) (lf 8121032807) (lf 8121032807)) (lf 3375445)) (node (node (lf 32437673615379) (lf 94563100704812) (lf 32437673615379) (lf 32437673615379)) (node (lf 15302434948) (lf 972867688861040652) (lf 15302434948) (lf 15302434948)) (node (lf 811059) (lf 8560289157077627813956) (lf 811059) (lf 811059)) (lf 10200743947)) (node (node (lf 1026915284114751620) (lf 1144016568389894202) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698569875) (lf 7453277320681902964756) (lf 14698569875) (lf 14698569875)) (lf 140204310388959) (lf 123154362794038)))) (node (node (node (node (lf 548875) (lf 105562176667712) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 119852807913544) (lf 11611234467) (lf 11611234467)) (node (lf 12765696388194831515674) (lf 8560199058696801173524) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293443)) (node (node (lf 1400971) (lf 94568200896536) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 6124985639985762959368) (lf 3959873587) (lf 3959873587)) (node (lf 1859779) (lf 14497021984) (lf 1859779) (lf 1859779)) (lf 3309873)) (node (node (lf 172051) (lf 119859653066816) (lf 172051) (lf 172051)) (node (lf 1581121) (lf 118761215557640) (lf 1581121) (lf 1581121)) (node (lf 130857723052202) (lf 972885283463266352) (lf 130857723052202) (lf 130857723052202)) (lf 3440993)) (node (node (lf 2214846487) (lf 102259682132022) (lf 2214846487) (lf 2214846487)) (node (lf 57729259986953) (lf 972888579582279692) (lf 57729259986953) (lf 57729259986953)) (lf 8121147447) (lf 1138760))) (node (node (node (lf 1597579) (lf 9328820300) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 125351037141068) (lf 103915728511141) (lf 103915728511141)) (node (lf 1826911) (lf 7453232285785140805654) (lf 1826911) (lf 1826911)) (lf 3244303)) (node (node (lf 647199) (lf 83568655515672) (lf 647199) (lf 647199)) (node (lf 136902151184537) (lf 8559964864919107715080) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892455) (lf 828759099465662500) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 84023517546408279781031942) (lf 15435874380) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1153027620096901296) (lf 936830095748923404) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8523735119) (lf 114362498351174) (lf 8523735119) (lf 8523735119)) (lf 3482023)) (node (node (lf 4362346521) (lf 125351037075510) (lf 4362346521) (lf 4362346521)) (node (lf 5302214727) (lf 7010456383720266088468) (lf 5302214727) (lf 5302214727)) (lf 136905775456441) (lf 16644137080))) (node (node (node (lf 11074117765) (lf 123154631229524) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 1144039658134208598) (lf 7449485359) (lf 7449485359)) (node (lf 1144037465621479582) (lf 118761215672342) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3375389)) (node (node (lf 1695919) (lf 11543347244) (lf 1695919) (lf 1695919)) (node (lf 105015911211163) (lf 7010510420318724866056) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805726941351) (lf 891813892429758502) (lf 135805726941351) (lf 135805726941351)) (lf 3293511)) (node (node (lf 119309428007063) (lf 125358956118106) (lf 119309428007063) (lf 119309428007063)) (node (lf 1613893) (lf 7453178237092054122508) (lf 1613893) (lf 1613893)) (node (lf 1657385143260479536) (lf 972886383914434622) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3441021)) (node (node (lf 15235080355) (lf 102259682246714) (lf 15235080355) (lf 15235080355)) (node (lf 15034097870) (lf 6272631656766815633428) (lf 15034097870) (lf 15034097870)) (lf 2007277) (lf 102258474139659))) (node (node (node (lf 79791760533807327459983364) (lf 139646433148939) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 101166881923120) (lf 1450033) (lf 1450033)) (node (lf 1013431976714764496) (lf 909828290133966874) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260711)) (node (node (lf 1204243) (lf 15301640246) (lf 1204243) (lf 1204243)) (node (lf 69823216705591) (lf 114361558433800) (lf 69823216705591) (lf 69823216705591)) (node (lf 8121032777) (lf 909828291207708714) (lf 8121032777) (lf 8121032777)) (lf 3490133)) (node (node (lf 837756402512576650) (lf 837764093791649836) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 56630151028807) (lf 972870987395973132) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007267) (lf 1044949476047650886) (lf 2007267) (lf 2007267)) (lf 83572212531224)) (node (node (lf 56628540203047) (lf 9372062984415078187066) (lf 56628540203047) (lf 56628540203047)) (node (lf 1531270608053633044) (lf 909828289731313684) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1153061708850118878) (lf 126452897726518)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035933476472012864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 119852807929928) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510733373595) (lf 1044949472692207636) (lf 121510733373595) (lf 121510733373595)) (lf 3514795)) (node (node (lf 5167751181) (lf 10201235480) (lf 5167751181) (lf 5167751181)) (node (lf 3422855189) (lf 7305577260705321746440) (lf 3422855189) (lf 3422855189)) (node (lf 13134568226422340206628) (lf 118760409694240) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3473717)) (node (node (lf 696341) (lf 136352327729216) (lf 696341) (lf 696341)) (node (lf 175926222913568) (lf 5534689831825006821388) (lf 175926222913568) (lf 175926222913568)) (node (lf 893029) (lf 972888581998198832) (lf 893029) (lf 893029)) (lf 3391845)) (node (node (lf 4228112411) (lf 1116994970222805046) (lf 4228112411) (lf 4228112411)) (node (lf 50033081294923) (lf 675621310113693716) (lf 50033081294923) (lf 50033081294923)) (lf 7986798679) (lf 688139))) (node (node (node (lf 7158066364012550996100) (lf 119852807847947) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 125351037157452) (lf 103915460010125) (lf 103915460010125)) (node (lf 69825364451415) (lf 8191147084731138834454) (lf 69825364451415) (lf 69825364451415)) (lf 3162391)) (node (node (lf 1187975) (lf 1026904284635660312) (lf 1187975) (lf 1187975)) (node (lf 136352328261784) (lf 7453178234893030866952) (lf 136352328261784) (lf 136352328261784)) (node (lf 65428391780423) (lf 882806693040783396) (lf 65428391780423) (lf 65428391780423)) (lf 3350935)) (node (node (lf 86871620378758) (lf 14630469716) (lf 86871620378758) (lf 86871620378758)) (node (lf 5033746499) (lf 8781316788803793485836) (lf 5033746499) (lf 5033746499)) (node (lf 13503584176538181550126) (lf 118760813297738) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3375481)) (node (node (lf 87046201075363972919787536) (lf 139646433132598) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7449731143) (lf 936833394820726804) (lf 7449731143) (lf 7449731143)) (lf 9445854497302812360920) (lf 94567328563244))) (node (node (node (lf 13221798021) (lf 136348770959444) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 1103490769484300296) (lf 4228243495) (lf 4228243495)) (node (lf 1843297) (lf 855768595756744730) (lf 1843297) (lf 1843297)) (lf 3490077)) (node (node (lf 2214731789) (lf 125355869110316) (lf 2214731789) (lf 2214731789)) (node (lf 846779546229620890) (lf 936839991085285384) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9076870068535266394278) (lf 972885282792177702) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457353)) (node (node (lf 119309428007049) (lf 136354475212896) (lf 119309428007049) (lf 119309428007049)) (node (lf 55530505183301) (lf 101164465258508) (lf 55530505183301) (lf 55530505183301)) (node (lf 1007735) (lf 972886384317087812) (lf 1007735) (lf 1007735)) (lf 3359103)) (node (node (lf 6778298403) (lf 1035930175722291258) (lf 6778298403) (lf 6778298403)) (node (lf 123159329751184) (lf 936838892378947604) (lf 123159329751184) (lf 123159329751184)) (lf 1810621) (lf 9060384822))) (node (node (node (lf 684626317392527492) (lf 1144034160575987723) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 106114751783085) (lf 1103509465611436106) (lf 106114751783085) (lf 106114751783085)) (node (lf 1153045214430691536) (lf 8560172040397571784730) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3195179)) (node (node (lf 1812127763) (lf 105565599039546) (lf 1812127763) (lf 1812127763)) (node (lf 96114251522628260181950494) (lf 7453340364479616499720) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15638249700) (lf 8560172049193664806954) (lf 15638249700) (lf 15638249700)) (lf 3424599)) (node (node (lf 8043618172539877081226) (lf 1026915279751938092) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 56630687948871) (lf 882806691430170636) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023635) (lf 122060287901790) (lf 2023635) (lf 2023635)) (lf 981868290979348504)) (node (node (lf 88859811120685952352403462) (lf 1144019866924777536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12618104422856248672326) (lf 7305766418486741418004) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1148553160883421374) (lf 102259682131979)))) (node (node (node (node (lf 1335429) (lf 9328836680) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 1026940568519524424) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410684874907) (lf 7453178242589612261398) (lf 120410684874907) (lf 120410684874907)) (lf 3211529)) (node (node (lf 79174300680324) (lf 125354526933016) (lf 79174300680324) (lf 79174300680324)) (node (lf 34638307680279) (lf 8191020976244990836744) (lf 34638307680279) (lf 34638307680279)) (node (lf 128108474425509) (lf 114362765885472) (lf 128108474425509) (lf 128108474425509)) (lf 3408183)) (node (node (lf 83572884127876) (lf 704584) (lf 83572884127876) (lf 83572884127876)) (node (lf 141300197744825) (lf 6124985642184786214924) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693613) (lf 909831590682116158) (lf 7315693613) (lf 7315693613)) (lf 3424615)) (node (node (lf 6375858207) (lf 1116998268757737526) (lf 6375858207) (lf 6375858207)) (node (lf 14698504387) (lf 7305586274501646270484) (lf 14698504387) (lf 14698504387)) (lf 16712130791) (lf 15033491552))) (node (node (node (lf 2483101701) (lf 125351037075467) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 1026940568519524436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123710025195727) (lf 7453340372176197894166) (lf 123710025195727) (lf 123710025195727)) (lf 3293463)) (node (node (lf 1302667) (lf 1026904284635693080) (lf 1302667) (lf 1302667)) (node (lf 11585104751532957909034) (lf 909801896485847048) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 128108608643271) (lf 7453367401470543560740) (lf 128108608643271) (lf 128108608643271)) (lf 3473729)) (node (node (lf 13745439023113) (lf 16643981396) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 6051225687487578062860) (lf 13624713411) (lf 13624713411)) (node (lf 140203773452495) (lf 127557308973160) (lf 140203773452495) (lf 140203773452495)) (lf 3473785)) (node (node (lf 2886000675) (lf 1035953265466703926) (lf 2886000675) (lf 2886000675)) (node (lf 14966989007) (lf 101165002129428) (lf 14966989007) (lf 14966989007)) (lf 1040507) (lf 94567328809004))) (node (node (node (lf 319495) (lf 123154362794070) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 118756652048396) (lf 12819243183) (lf 12819243183)) (node (lf 23623114784) (lf 114359544315930) (lf 23623114784) (lf 23623114784)) (lf 3277089)) (node (node (lf 3288604689) (lf 12482723894) (lf 3288604689) (lf 3288604689)) (node (lf 12953559213) (lf 7305676339897124077576) (lf 12953559213) (lf 12953559213)) (node (lf 9076870067985174806694) (lf 972888581327110182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391821)) (node (node (lf 972878684850667656) (lf 136354877866086) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 13222035588) (lf 909804095509102604) (lf 13222035588) (lf 13222035588)) (node (lf 1007715) (lf 1044949475913433156) (lf 1007715) (lf 1007715)) (lf 3506559)) (node (node (lf 125905692565667) (lf 1116994970222952506) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107603027) (lf 6494019607249497178132) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902529118) (lf 5771804683))) (node (node (node (lf 83572548509830) (lf 1117015860944044043) (lf 83572548509830) (lf 83572548509830)) (node (lf 97318457409680) (lf 5682227753418909384712) (lf 97318457409680) (lf 97318457409680)) (node (lf 6913024067) (lf 1044953871141371930) (lf 6913024067) (lf 6913024067)) (lf 3391789)) (node (node (lf 14161191059) (lf 123157785346106) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117023) (lf 7453376393276635529224) (lf 140200686117023) (lf 140200686117023)) (node (lf 16040960203) (lf 891813893100847152) (lf 16040960203) (lf 16040960203)) (lf 3473755)) (node (node (lf 2214764557) (lf 1035922479140929580) (lf 2214764557) (lf 2214764557)) (node (lf 98531217821735768159698950) (lf 7231979437793722482700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1728691) (lf 1071984269159415912) (lf 1728691) (lf 1728691)) (lf 1105974)) (node (node (lf 126455515504774) (lf 9372062987713613070400) (lf 126455515504774) (lf 126455515504774)) (node (lf 15034163352) (lf 972885281584218132) (lf 15034163352) (lf 15034163352)) (lf 17249018081) (lf 981886979388424203))))) (node (node (node (node (node (lf 548869) (lf 105562176553024) (lf 548869) (lf 548869)) (node (lf 10994520702001000833034) (lf 126450682921032) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 52232909840411) (lf 936859783100186644) (lf 52232909840411) (lf 52232909840411)) (lf 3227907)) (node (node (lf 614411) (lf 1144039658134208523) (lf 614411) (lf 614411)) (node (lf 450611) (lf 972854494452875272) (lf 450611) (lf 450611)) (node (lf 1892579) (lf 108863999754272) (lf 1892579) (lf 1892579)) (lf 3211569)) (node (node (lf 14161240211) (lf 12885524544) (lf 14161240211) (lf 14161240211)) (node (lf 1144019871287689374) (lf 972888579313844232) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15235375275) (lf 7453340386469849055280) (lf 15235375275) (lf 15235375275)) (lf 3342687)) (node (node (lf 156132798791692) (lf 1144008871808499756) (lf 156132798791692) (lf 156132798791692)) (node (lf 1035941177349128326) (lf 7453376395475658784780) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8523817079) (lf 12885426187))) (node (node (node (lf 1597575) (lf 125351037042699) (lf 1597575) (lf 1597575)) (node (lf 130304007577771) (lf 1117019159478976584) (lf 130304007577771) (lf 130304007577771)) (node (lf 999919527894007962) (lf 118757322391574) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293453)) (node (node (lf 253969) (lf 8043555118842196099096) (lf 253969) (lf 253969)) (node (lf 11437512784544503578662) (lf 7453160220494521352200) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003056068993060733092) (lf 7453232293481722200100) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440955)) (node (node (lf 84022336846697872777953286) (lf 704588) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1153027620231151800) (lf 7231790286609372577804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1957999) (lf 114362364133444) (lf 1957999) (lf 1957999)) (lf 3375473)) (node (node (lf 14966579351) (lf 126450682888246) (lf 14966579351) (lf 14966579351)) (node (lf 12249124496039062568972) (lf 6125012668180596998164) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 206716307161192) (lf 15436177510))) (node (node (node (lf 11074084997) (lf 9328836692) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 1144040757645852756) (lf 3288719403) (lf 3288719403)) (node (lf 140202699612319) (lf 936859783234404374) (lf 140202699612319) (lf 140202699612319)) (lf 3277083)) (node (node (lf 1695879) (lf 11543167020) (lf 1695879) (lf 1695879)) (node (lf 103916399583387) (lf 972867688592605192) (lf 103916399583387) (lf 103916399583387)) (node (lf 135805324288199) (lf 7453250308979743342630) (lf 135805324288199) (lf 135805324288199)) (lf 3211591)) (node (node (lf 101715094462613) (lf 15435874390) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235342531) (lf 7010456379322219577356) (lf 15235342531) (lf 15235342531)) (node (lf 7449944113) (lf 972885284402790462) (lf 7449944113) (lf 7449944113)) (lf 3375485)) (node (node (lf 15235063971) (lf 864793388808405050) (lf 15235063971) (lf 15235063971)) (node (lf 14966972615) (lf 114359141662740) (lf 14966972615) (lf 14966972615)) (lf 2105581) (lf 1026915282369413164))) (node (node (node (lf 1630343) (lf 136348502523990) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 111058929401888) (lf 12819226791) (lf 12819226791)) (node (lf 141302345490641) (lf 7453232287984164061210) (lf 141302345490641) (lf 141302345490641)) (lf 3162407)) (node (node (lf 14026940553) (lf 704566) (lf 14026940553) (lf 14026940553)) (node (lf 35738356211759) (lf 972874285662470152) (lf 35738356211759) (lf 35738356211759)) (node (lf 7047274569) (lf 8560289140584953397286) (lf 7047274569) (lf 7047274569)) (lf 3391829)) (node (node (lf 85232590957989897410068490) (lf 94563637575724) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1630279) (lf 8560027917512914272268) (lf 1630279) (lf 1630279)) (node (lf 679987) (lf 8781695121958818873412) (lf 679987) (lf 679987)) (lf 774702708119928856)) (node (node (lf 125355399856260) (lf 1144016568389910586) (lf 125355399856260) (lf 125355399856260)) (node (lf 119860928987282) (lf 855785094202769428) (lf 119860928987282) (lf 119860928987282)) (lf 140204310388927) (lf 123151745204235)))) (node (node (node (node (lf 286739) (lf 981890277923356683) (lf 286739) (lf 286739)) (node (lf 12550774955) (lf 125351037141064) (lf 12550774955) (lf 12550774955)) (node (lf 104576584825607806998102042) (lf 8781559987581718446100) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3318163)) (node (node (lf 1663115) (lf 105563317338136) (lf 1663115) (lf 1663115)) (node (lf 12550824099) (lf 6493920521460625080328) (lf 12550824099) (lf 12550824099)) (node (lf 1859747) (lf 127555697704992) (lf 1859747) (lf 1859747)) (lf 3375413)) (node (node (lf 204821) (lf 123158187999296) (lf 204821) (lf 204821)) (node (lf 35738356162593) (lf 1044949471886901256) (lf 35738356162593) (lf 35738356162593)) (node (lf 129757540335786) (lf 7453376415266868084784) (lf 129757540335786) (lf 129757540335786)) (lf 3490145)) (node (node (lf 4228128799) (lf 102260219002934) (lf 4228128799) (lf 4228128799)) (node (lf 57729259970569) (lf 8781559983183671934988) (lf 57729259970569) (lf 57729259970569)) (lf 8523800679) (lf 622603))) (node (node (node (lf 1335443) (lf 9060401228) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 126450682986572) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332690034775) (lf 7453250300183650320406) (lf 53332690034775) (lf 53332690034775)) (lf 3260687)) (node (node (lf 647215) (lf 864774696976515096) (lf 647215) (lf 647215)) (node (lf 12886417560) (lf 693629111553441800) (lf 12886417560) (lf 12886417560)) (node (lf 61029942616135) (lf 7010555471708161441828) (lf 61029942616135) (lf 61029942616135)) (lf 3211583)) (node (node (lf 711652314142883974) (lf 16643981388) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1597507) (lf 972858892767887372) (lf 1597507) (lf 1597507)) (node (lf 8523735087) (lf 118760544862278) (lf 8523735087) (lf 8523735087)) (lf 3359091)) (node (node (lf 6509830169) (lf 126450682921014) (lf 6509830169) (lf 6509830169)) (node (lf 6375989323) (lf 7231817312605183361044) (lf 6375989323) (lf 6375989323)) (lf 136905775325369) (lf 17046683659))) (node (node (node (lf 13221601413) (lf 125351037141003) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 1144040757645852758) (lf 3154468903) (lf 3154468903)) (node (lf 9371954918371161129118) (lf 747682203089240090) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391773)) (node (node (lf 7600842271574581133446) (lf 11543412780) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 855787295844221098) (lf 7231871349203642138632) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 131407143297191) (lf 909828290939273254) (lf 131407143297191) (lf 131407143297191)) (lf 3342663)) (node (node (lf 101715094446217) (lf 139652607492186) (lf 101715094446217) (lf 101715094446217)) (node (lf 42336097181763) (lf 936833394283855884) (lf 42336097181763) (lf 42336097181763)) (node (lf 202317522370608) (lf 936859785918758974) (lf 202317522370608) (lf 202317522370608)) (lf 3473789)) (node (node (lf 12013887651) (lf 102260219117626) (lf 12013887651) (lf 12013887651)) (node (lf 123159329751184) (lf 6493992585651732906004) (lf 123159329751184) (lf 123159329751184)) (lf 2007229) (lf 102263909990454))) (node (node (node (lf 9740205138888510980100) (lf 1008926169741606923) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362477613) (lf 118759067967536) (lf 4362477613) (lf 4362477613)) (node (lf 1153045214564942040) (lf 999900282681540634) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309863)) (node (node (lf 1543675923) (lf 15435874358) (lf 1543675923) (lf 1543675923)) (node (lf 96111964126363120197550110) (lf 118759604944904) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136904835916005) (lf 999900283755282474) (lf 136904835916005) (lf 136904835916005)) (lf 3539285)) (node (node (lf 981871590588432522) (lf 837764094328520748) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 56630687899719) (lf 7453277316283856453644) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007251) (lf 1044953874094161990) (lf 2007251) (lf 2007251)) (lf 83571944112152)) (node (node (lf 10846928735012479320070) (lf 1026926274868215872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 186922681532436) (lf 114361558532116) (lf 186922681532436) (lf 186922681532436)) (lf 1153061708850118846) (lf 864793387331960843)))) (node (node (node (node (lf 1106053) (lf 1116998270033264704) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 123151745466440) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610245066955) (lf 1044953870738718740) (lf 122610245066955) (lf 122610245066955)) (lf 3547567)) (node (node (lf 81000834017446539126980612) (lf 10201251864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 20669939748) (lf 7453151213295266594824) (lf 20669939748) (lf 20669939748)) (node (lf 13134568224772871192612) (lf 909835981346619424) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3506485)) (node (node (lf 83572884127876) (lf 139650862661696) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115691421881) (lf 5682263784414951669772) (lf 106115691421881) (lf 106115691421881)) (node (lf 893005) (lf 118761215885360) (lf 893005) (lf 893005)) (lf 3424613)) (node (node (lf 6375596059) (lf 105558753935414) (lf 6375596059) (lf 6375596059)) (node (lf 12175202411205714526218) (lf 6272568606372032331796) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 7986798647) (lf 1106006))) (node (node (node (lf 1089541) (lf 119856096297036) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 1035947767908483148) (lf 130303739076749) (lf 130303739076749)) (node (lf 69825364451407) (lf 909828289865531414) (lf 69825364451407) (lf 69825364451407)) (lf 3211543)) (node (node (lf 1302673) (lf 1035911484024619032) (lf 1302673) (lf 1302673)) (node (lf 1531963) (lf 972862191034384392) (lf 1531963) (lf 1531963)) (node (lf 61029808136231) (lf 909828290805055524) (lf 61029808136231) (lf 61029808136231)) (lf 3375425)) (node (node (lf 86871553228934) (lf 15033172052) (lf 86871553228934) (lf 86871553228934)) (node (lf 5570617411) (lf 5682272791614206427148) (lf 5570617411) (lf 5570617411)) (node (lf 17114718439) (lf 1071967774337515594) (lf 17114718439) (lf 17114718439)) (lf 3408249)) (node (node (lf 1335331) (lf 125351037157430) (lf 1335331) (lf 1335331)) (node (lf 7449862223) (lf 972862191839690772) (lf 7449862223) (lf 7449862223)) (lf 9445854497302812360888) (lf 864785690750451723))) (node (node (node (lf 1105927) (lf 139646433132555) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 1103463281961631756) (lf 7449468967) (lf 7449468967)) (node (lf 23623114846) (lf 882790193923620890) (lf 23623114846) (lf 23623114846)) (lf 3522845)) (node (node (lf 3288473613) (lf 126455380754476) (lf 3288473613) (lf 3288473613)) (node (lf 855786745484361882) (lf 972868788104249352) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8781695141208057757862) (lf 7453376409769309945894) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162443)) (node (node (lf 828746454143238280) (lf 126459138850916) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55531042054213) (lf 855760899175350284) (lf 55531042054213) (lf 55531042054213)) (node (lf 974947) (lf 8560181070686570725444) (lf 974947) (lf 974947)) (lf 3383707)) (node (node (lf 6778363941) (lf 1116994970222919738) (lf 6778363941) (lf 6778363941)) (node (lf 15034097808) (lf 7305658332095684329492) (lf 15034097808) (lf 15034097808)) (lf 1153055660864929980) (lf 5637586955))) (node (node (node (lf 684626317392527492) (lf 1144034161448697946) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 106114751766673) (lf 127557845344360) (lf 106114751766673) (lf 106114751766673)) (node (lf 1859683) (lf 972886381498515482) (lf 1859683) (lf 1859683)) (lf 3244331)) (node (node (lf 10134659219) (lf 12482838586) (lf 10134659219) (lf 10134659219)) (node (lf 106115691405487) (lf 972881982243979272) (lf 106115691405487) (lf 106115691405487)) (node (lf 16644907238) (lf 972886382572257322) (lf 16644907238) (lf 16644907238)) (lf 3359067)) (node (node (lf 2214813717) (lf 1035922479140896812) (lf 2214813717) (lf 2214813717)) (node (lf 98530627489893313900199942) (lf 909828289194442764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023603) (lf 127557846040680) (lf 2023603) (lf 2023603)) (lf 1008889885857349643)) (node (node (lf 95668720124038) (lf 1144019866924793920) (lf 95668720124038) (lf 95668720124038)) (node (lf 12618104422856248672278) (lf 7453340371076686266388) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249067257) (lf 102260219002891)))) (node (node (node (node (lf 1597573) (lf 119852807815179) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786292748) (lf 1035947767908483144) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 999920078253867210) (lf 792716001010778134) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227913)) (node (node (lf 774698310208405636) (lf 126454038577176) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 30239992635415) (lf 8559955857719852957704) (lf 30239992635415) (lf 30239992635415)) (node (lf 130307766132933) (lf 118760812396576) (lf 130307766132933) (lf 130307766132933)) (lf 3424567)) (node (node (lf 10000416900) (lf 15301640264) (lf 10000416900) (lf 10000416900)) (node (lf 106115557171377) (lf 6272559594774731063308) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315497005) (lf 114361961480254) (lf 7315497005) (lf 7315497005)) (lf 3162479)) (node (node (lf 10671579287) (lf 5100863542) (lf 10671579287) (lf 10671579287)) (node (lf 981897982089117834) (lf 7453160227091591118868) (lf 981897982089117834) (lf 981897982089117834)) (lf 17114783975) (lf 15301927012))) (node (node (node (lf 4630585349) (lf 125353654517836) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 1026943867054456916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 140202833862875) (lf 7305793441184017317910) (lf 140202833862875) (lf 140202833862875)) (lf 3408153)) (node (node (lf 1433739) (lf 1026904284635758616) (lf 1433739) (lf 1433739)) (node (lf 11585104751532957909018) (lf 114358336356360) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 128108608643239) (lf 972885282657959972) (lf 128108608643239) (lf 128108608643239)) (lf 3506497)) (node (node (lf 18143619768329) (lf 17046683732) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161584323) (lf 6125012663782550487052) (lf 14161584323) (lf 14161584323)) (node (lf 140203773452463) (lf 130855843856494) (lf 140203773452463) (lf 140203773452463)) (lf 3506553)) (node (node (lf 6644129827) (lf 1144039658134208566) (lf 6644129827) (lf 6644129827)) (node (lf 16040730831) (lf 855765297221861396) (lf 16040730831) (lf 16040730831)) (lf 1007707) (lf 94567328825388))) (node (node (node (lf 581639) (lf 123151745466379) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 101165002874900) (lf 16040468655) (lf 16040468655)) (node (lf 123710025212121) (lf 118757590827034) (lf 123710025212121) (lf 123710025212121)) (lf 3178789)) (node (node (lf 9731940489) (lf 12885426230) (lf 9731940489) (lf 9731940489)) (node (lf 105565801365676) (lf 7453250292487068925960) (lf 105565801365676) (lf 105565801365676)) (node (lf 1908841) (lf 8191264187117543702566) (lf 1908841) (lf 1908841)) (lf 3440973)) (node (node (lf 972878684850651272) (lf 139653412798566) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 125357547602052) (lf 114358604791820) (lf 125357547602052) (lf 125357547602052)) (node (lf 1007699) (lf 999917877686157380) (lf 1007699) (lf 1007699)) (lf 3539327)) (node (node (lf 125905692565637) (lf 1026922976333430842) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107619411) (lf 7453250299084138692628) (lf 6107619411) (lf 6107619411)) (lf 14093884496544902529086) (lf 9328836662))) (node (node (node (lf 1138699) (lf 1144037459110920203) (lf 1138699) (lf 1138699)) (node (lf 864788446912544912) (lf 630578716770140168) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15504023779) (lf 909817289648668704) (lf 15504023779) (lf 15504023779)) (lf 3440941)) (node (node (lf 10403111059) (lf 125356808634426) (lf 10403111059) (lf 10403111059)) (node (lf 140200551866543) (lf 936857583271591944) (lf 140200551866543) (lf 140200551866543)) (node (lf 16040960171) (lf 909828291610361904) (lf 16040960171) (lf 16040960171)) (lf 3490139)) (node (node (lf 1279039888104259596) (lf 1116987273641558060) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 113263053914246) (lf 7453340366678639755276) (lf 113263053914246) (lf 113263053914246)) (lf 1108019663920054450) (lf 442379)) (node (node (lf 1035923583015338118) (lf 5637767240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16644776088) (lf 8560172037099036901396) (lf 16644776088) (lf 16644776088)) (lf 17249018049) (lf 1026922976333217803))))))
set_option maxRecDepth 524288 in
private def p23132 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1430d4f038c861b1a780c21304e53bfe19a83989dfb001403546678cce02c277dc24f1c493be60748ef49def1b1c36cc7450db13bd60468259019d18a602c80b10c521d0c30d806f000a07a2728c0b11ca204a2779c06504b6033a776c19501063bb2778c0bb1ddf033413e466f854219ba776c0f51dd70a8473b4e319c620bc20fec06503f93ba601c80969dcf02ec1404ee59cf219da771c0db075a3b6a770c0db076612cc76d462d816218b473c806e9d4b016401e81bb1d4a0822319c63301613b7e109827c9dbb02dc064827c9db70e34304c0590c11086610c8d989db3032406181f69daf18a405841e983d207c2398c74b0e6215a276ac2e511b93b4e19d835c9da3054c08b4ecb80b23b2a767c2b905dd1a2673c86889d9b01640394ecb807a01aa764c13f01b209243374ec780b200fc1c7806c9c630c34140466f80b2396c382866f03de003c0028e309cb70164311863d1cb5199e33381f28d631c8c3584ec5842609e2761c7050cf53b0603181a702613a1e07b8e869d7f018c09946cf8d6a1b3a75ec31b05013aee0e181e09d7318ac0584eb781ea049a101c2b904053ad61ef842f08153a5e0328e969d5703247554eb3810a080a758c2e506213abe3ac86a58e961a92756c7230cf13aae05b828086ff019c1dd833b06fd3aa6070822f04f13a9e04480e1045e39a2752c67b002a1c143064ea3845e09f2750c25b03ed169e2d38e9f8b8a1cdc3a587489d3b16cc1594e9b80c63a6607b81328c2b18543764e9784b6385a74ac5870b4d1be63a586f89d27394c33b47398e761ce2318c63101611b9e3a586e69d230a2414c4dcd8ce637341394e65837a38267328e248d470c4470486a28bc3164421885e09d1f0a2414b4e8d851a0bb415f4e8b877e033a744c0df0c09387e05b80bd1c3d3a1e03181a5025d39d61448e749c7302c471c86749d0b1d0c3394e8381be01d2740c04700f539fe06580cd061539f60de84b703e939ee399866a9cf31ccc30f4e6d80ba39b273bc05b016239440964e75852e37d415f4e738eae1a8a738c2971cdf384c2d34e6d807601aa6ccc5690b8a36643974e2b8c321782389c5691c561c4a735c0e31cd3013404d4e67810a01740de8e5f1ccb0814731c6691c9f1d1433a46679c9e19aa307c05d1cbd181604480430135001e333866f0c0a183c30d86cd000d1b2631680b08c1302c4314862d0c0a182430d86c9000f001c0374e618e661b2272fc1bd03e1397619a83f306f9396e0358003024d39660238daa9caf023c1dc80ce9cab3944058462f8c5e02c2729c7330c71394631c8e4f8e6618b2317c62f098e049a346c60f0d19001e00383789c9b01340f04e4b8e8618d2724c13900e9391e02d803d01b204fc710c06b0162388430d4e4584ce390e03281f69c831c8c3234e2d9c5a199a71fc193024d38f63a186669c77018403a46438e8a190a362c7430d8938e63a2862a82e3022c0b84e37861609741964e35816e09e2719c14f00e918ee31d87230cd938c6093806b1c5f18d4716c7430c3538ae3ab872e9c53183c3374e27808601d20f4c66f0162183c31841e383c600740f44e25837a07ba711c27301621a14710c7430c51387e025809a9c3b02dc70dc0b90615386603282671c2f07040fb472b8a9a184e309872a9c2b019c19d83829b27007c01981e08eab01246d047478bbe18663aa86190d431d1c2e24175811605d2183c5871b250c1618380c90609185e30b86a09beb37d435141cb839607342bf46158c2a1cfa6f5cdeb0d45384e39b86918e961a42308c7390c221aec1884e1187b60faa707c59506de0fd26fec5c508b637f43a44e0d8e1e185435f83129c1736ec01a4e098c321ada22cc45907b61c34703c6e907d538162c985e09c071adc34dc7570d35380622b8dff8dce37f63a5870a9bf706c41894df98b7a1782349c6930626184435d4df78eaa37d63ab868e9be70a646dec5c51b7a1a4a6f8c125055137be32886e98e761ba26f6c59b0bdd1b9637286f78eae1bda6f5c7570e6937a6308869f0551379e1fa8de58dca1bc63ab86f09bc719446f0c73b0d25377e2cc812507ed377613182109bb71d543ab872687af115c39c873b0e190f361e680bb07ad37662fb85b69baf164c17582a69bab0f6c1f44dd3803600c41ae4b85970a087468641c5838a070c16a4dd185f20b426e7c06101ca01d203dc06100f525b616e82d912d9369e1a18da68b7717f42dd4dcd8e861a126e5c2db05a937262fd8dc785ba175a6e2c06706fd1b2e36584c78e4618ea25ec4bd098e15fa6e1c1a7026d370606080c70069126624c8dbf8b8a1c5c6dec73b0e9936ee0e281c70afd36e603383c106fd36de1e580ce9b6b03f41f34db38062047a6d8c0f7023136be2c085ba9b5b16042cd85b880f3018407280789b57018403c4da984be15026d3c08f07820e7a6d2c46708c2175a6cfc08f067a367a6d1c3bb089b019c19d83808893113406584489b430184073807880ef018407380769b3f0ee41cf4d9d8b8a0c443a4874b0d71366e2e286f71b331d5c3a34d978392084238ac74b0e29365626781fe9b27169c2ef8d918e6a363e3ab87549b1b162c2d44d8b820e05ba6c4c58d0b51361e2ad82969b0b146413785529b07170414682e3057907fe0e4826103fd36062df842f07be10226bfc5170745) (q (ReplayFast.packedGroup 6 0x14ac0a481471a6914ae5f6814d18110e066338c8102ee2f640a38cce812f018c3438097156a316c0978e99176504be06d81bd010a092c04481411cda186c3a18673040a084c10a8c651cd631e204bc06301623a6404b40b1849602140de82b9041219d43a2862b0cee1ccc335861f0c0e065402e80f102ee2af406d803b0162397c00a806f075612b4197836b0702325a04bc24b010a06f415c82090cea1d14357862b0cee1ccc335819500ba018c54b8bc501b60c3c0588e5f05e20eac256852b0bb2303c2a080b90192025c097468780c6319c64081771d322f6232dc0db1cd904d60318134812f006c15c80850496022410486750e8a026c3438f0080eb01cc03a8c6b012e2dbc14ec1791909025e04b8cfe80eb01cc14e807518d2320c32d8b6982f22daa32dc09719d901d61258085037a196c03a8b4d18b6085c534c2050cea1d14343837480eb01d437fcb770d0b05e4644467b81ee1026204817902ee2caa204cb5d02f62f1203ac14b049602140de82b9041219d43a286af0c5619dc399866b032a017403181f1095a19ec10b821516ba2d8c06e830f008e02c4178852900ea0eac2ec8409171d19ee0a5824b010a0ae410486750e8a1a1c1ba8b5d02f619ec0228bc486eb092c1ba467b96ba05ec6d88bc48cb7196c04b8c6c8cb7037c0318097028a1926644863982ee2fb21bac0dd061e09ca14ecc6719020a74151c17916d10a7666780978086018c741407380e6025c6698d0718e233c461e8c91053a05e45bf429d98e2324407a819301060a8c02180df01ba0184724829c8547037c10a8e5919750a760de824900ba01841028e670cee19d425687330e8a18e4315812901620dd41d5829c812f025c6358cc919d230cc0418195057209540de82a1041219dc33a87330e8a18e435781bf1d9e06b46424097812e3c9c1518c690c8f2dac0bc8c828c6b04e403d42a38546307459c8179184518161398433861a0aba204c0b90a810d3e1578c8885470a840de808500ba092c1518b4d042e3822151c2a1037a021402e824b0572389204bc06101be010c04b82a318d230bc72480df049606fc31a87430d0a320c06e830f1e021812151c2a3069e3072202c04301be0184724434f854206640de804301be092c62d84050e660d3c6364405810a037c33b8205042618121a7c05d00c218e40938e3317650a8e0de808504960ae410486770e6618e402180df00c2392402180df00c206fc61b8c2302ee38cc5cf41bf832a01741508eb6812f319c04b80dd1901025e02180df00c2392461680f500b6065466382b9010a29a406f824b1c9a19dc33a867b0e661d1438286390c561abc3248eb7025202c40b382a307be10cc20486ff0e221d74640830f05e214b42ee4073812e06fc6698d0718e233c457a80731879027e0448213013d01ce0c980db037a020c124805d192204fc1a78e67040a12b433b86750e661d1430f862b00d601cc058803f06da35121a7c0890426085465d804d0136038c6a7429d870a352a103c0831d5906fe04b8c2b1992331c5698c67185a092c04282b900b2036c0ca80f51cb60a8c14e864702ce100c640813f061e05dc5ec81bf19be081c33a87450cb61abc0da82f108aa08662ec8448840f012c042824b0412081c0db81bb0426078465341bf81ea02145348405069e082410381bf0431393604280890412081c0dd82131cd2329a1a7c6770cea1ccc3a286390c560d3c09446478572021412586470e4619e41048207036e06ec1098e4d194d396e792819501b6016415c824b1d6e18d43a1861b00b2021472d87050cf63bf41044c2b812e022402e82551cca0a8460e8c33154e30bc041819501b60ae40de82090cee19d439987450cd618ac34386af03e202c425683ab18460c3c17882730a5a17641098215189630ac2a0804d0172026a732ce65156a31ac60e81991d92316a732c25500ba020c7918e649e3b04e41574e65832a3c7467446b38096048204bc0971cca1acc793cc671e432da40bc8c808d670a843598c1c9ccb025c7328097010606547908cc9198e2b4c6168b6904960ae402c8217040e19dc39986391d6e3c9609f8c809e430654041805d04aa3c845728ce918662dbc15c81bd01ea034c01c82090cee19d439987450c0e19ac315801503ea02c41b8c32f06e212b41d58d0f070f019c1c34f2184aa01740418f211e470ae40de8e25841219dc399866b1c493c860ca8f1d985e3c7456f434f886602c204bccd31a0e31c46788af5187a2dfc02e8249010606f406d819301ea00e410b82051cce19dc33a867b095a1ccc3a287050c0e187c3158627002a01bc0588097069e0da46a2cd451a96368c6a74e6598ce31ac5a68c6900ba095404082171cc93ab60b38ead04113c7e2d984009e3b3b246414ead9d5a191a359c08300ba09541508c33154e30bc59c80db057206f401c8217041219dc33a87330e8a187c343806b04e606b4611432b8e0a1aca191c32b0b960c8a36dc6b50db5373e0238dce828b01140a246418e8619020fbc065005e07da093c0ef0276049a78dc2411e3303841404f178116068c7874e1780ca385a78ac1c104d2390a789c0b70176114a71cce39041101de02480769d07052c7414f1181d20eec0674f0f81d23c361de80ce828b051403a4f0b84be0a02784c25d06153c1e0428e769e0b) (ReplayFast.packedGroup 6 0x368c766836d1a1d0dc612781bd00ba01ac30d8e3d0e22180c1b8860e94cf050409f8be50a5630ca32dc65b046e2f7c67c873380961aca11bcc6902ee320a11ac237046a175a359c0e30139196e35980e31cce31ec03982e11a2a1ccc55a865b1766012c2958c1d031a027a399c6b31a2a399c0398a670e66012c0c580e3013f027c06e80e3037a01741238085040a393c75c8bd387560f42399c7330272397a399c0e317a60134399809f1c9a1cec2d984ad09ed1cce5e9804d01c6336c606431d863a175a359cc791a2a1acc39981531ae539a619d8dc48d671acc39941c783c614840e3473382ee301a32dc1bd048e050432d8e490c363a14399820897a739240bb8bd2988f04fc6234c0d82ee303272fc141027e33745cf4cdb813e336a68ac34f18b531ee68a804301be31ec67d8e3a98f7010c06f8e5f1c76055463d4e678546319a68ac6af02aa3452732c3f3025933ee0aa8cfa9cbf01a45334c7f84d61502583c46307a9299e63f834f14ce397c7328153160d39961a786b314cd397e0258c09829e38ea533ca670e8605540bb8c0898ff037c0718b048cc7198c1814a678d5e1d0e0bb8a968c4f00940f0434f854606f4123808500e60b841a780db18fe299c5ae8217040a025c76186270e86145c7124e5d837a3a141048e5b856e0c0a66dc0db037a091c39d82050cee139c66d4e4d837a091c10286771cf2393263fc073069e31fc72d8bc502721aca72dc139027a33746114c7f98fe32243598153193d31fe1a78e4918fe013415181bd048e2f1432d861b1d0a0814109809b01c63272726c65b1811392606d8247042a391a713c5690d1d36c66d886768cc709ac2f6434f869e035c5ae8abd19121abc0aa8c9e869f0a8c0de80850cc62d7455e8217012e0c342048e27069d08f61e480ce847308f42e982388cc7198c55e86af1c4f053c6444663854601cc3318abc838f07840e3850e8cc70b845338bc50cc631fc06f8e588cc706f412382150082389c33182049c6717ac135830899bb069409a4605805e047a151cc8100e638cc56982a30c0a333a66dce791d9918160bb8bd90a5630b4302815319b9181602586050426336c071809a8c0b037409f80850c0a01ac00284338866025a302c24701ba188c34686049c8f06ec01e82051dca01aa719cc811c660a8a71fc523047d38ce3578ccf1c57055466e4e27810a08540dd80968cc719dc33181db0a2a38962e28e098d820c4a702c341067e15fa534c06b1c5e29a26d6c5f71b59377633186769bb3011471d4dcd8e9a370e38784569b731b8c3a64db381ee04c26d8ce7b171d365e09f8a689b2b16cc27b4097848e025a6c5c01f1b6507a602e81e88ccf01743334d4f8b7a38aa6a5c0851d4935160438ee29a0f0924770400780be001a66fc18d1c8d080e04282028eaf021c77f475384aa3bb23a8c05f1cf91d3e1d78e5c824f0634093474b81ca389a3a4c0671e211d160c68ec88e870204774473b849e399a399c5c11ce91cb62e08e8c8e4b01440f043078b7a0c1a391c5bd1c091c7e0318dc280df0164037406b80b201aa038c05900e101b602c806c881f16fc20741ef80ba07ba102c0850409059e041816686f3017c1bc4397810e0e5a1bbc05f06ed0df602f837c86f7017c1bd41f580ba07d20f8c05d03e107ce02e81f2825b016c096412980b604a2095c05b0255082604282088733021c1cc45dd8b7a177215ec5c1057910362df840c881716fc20542c38b820b0a160c5c105810afe2e082be8bbf16f42ef414580c6051238ec73b0e391bd639d86f48da71cec369469f8e761a7a38bc73b0e2d1c663a587488dbb1d2c36e467d8e9619f2327c74b0c9d181e39986068cc71ccc33147118e863b5a301c7430c051b5e3a1871e8d871d0c36b46c18d861b02356c6c30d591a6636186988caf1b0c32b470f8e221c3a376c7110dd91b8e38886e28cab1c4432a46e18e5a1b8236ac72d0da91c1e39687188ad31d5c2b446b58d6a1c1a382c7050e49199638286648cbb1c8c32e46618e8a19822e2c7530b891d363a885c48e931d242e2472f8e9e1712306c74d0b8915a63978568802b183400a460b8c160052303c6070029180e301801498570ae40ca825105dd2e3e02e8efa94d303d402d8e3e8d5f037c0218e3a8d0f019475046818b7e3ad22f0c5bd0bc119d60468ddc8ce716046ec45bb8b0216ea1cfc08f073d028e04480a2894b160c252466b80ca36520fdc06503f507e603281f884230234108462b811a365a2dac5810b6904de031813680fb018403e409d8112027204dc0890135028604480a08263018c09844a38b06128a255c5830955129e2c184a68953160c25445b78b0216da2dcc5810b71187e0458d8a82df022c0b7416d811605b20b9c08b02e50e0e0338382870b019c1c2452b828e3a1a1c0c3431b7101e6023807883ff039c72c40b180ca07fa03ac26b1d1501ce0398075192231c40bb8bf71d36051c68e40979b9a081203ac07300ea025c1c0824b0162319c5a68c6918b6020410b81bd14d102c679080b10c8d04ce09c8e9a8163018c058867b0265025e0398097070331ac67f8c8502ee2f940a381771d362f9204bc073012e31a4641817717be3a6c0a38cec8293123401a412f8e5a1a0204bc07500e6025c1c080b1156a316c0978bb3028e31b2058c0630162))) (q (ReplayFast.packedGroup 6 0x10e0218daa846f09740688ebc845f2a1406a8abc828b08bc036812701a200dc6638145150a30245bb4145806e01b4093822f046e2bac05480d1198e05141f04237809630243598b04845f01b409380a9006e06f4204822f0572082433b8e53037e08dc13c814b0c910f860de83e1037a2bd455382b9037e3a4c104447b9b6208221f0cb771d12084c10286771a3a1d0c61b4279952e05dc55e4237984605dc5cf422f97ee05dc648412780da00dc093822f04f233b463482370c8e2f7c2958c2f01ea064c18d825d010629ac02e80e11d52012c65481b9007a3b2c534861b0c3a0a9414f8e4b0c06198409483e10136084c0ed829908f6389a13cc12719da049c0368279045d1a160a68ec084f331a43238cf104aa31a40ca866f04f230ba1b6c1b91d9638b40f74279990605dc5c08bde845f049c01b8adf19da31a46048bdf02ca05ec5b5416580c233ec3a5412780da00dc093822f02ca09e41b68b4c8c7303a4140436d807201ac30d8c6d037a093c74282050426097418d8e351cb909e60b28c6d01c2097418d8ea918ca09741278ec51c8d059613c81970316062412e824f037a021402e863916ba328401c806b0c3638f4742860f041212b415b81650616180c2f5832f194612dc5b18c9684f318e437f81bd049e0db4102821304120adc12e831b15ca09e231cc24f170e186c0de8e85040a084c6388c890c7203843424c71970e186c12781bd1d0a081410980e104ba0c6c13c4b8781c209747658f1906363a8c65b422f845e31c46608127045e00dc0368cbb170e31c2302c0510c0a1c925c3cb4d049e06f41b6866f040a307410d8c6518da316c0be8b87176533060c78c5a997703841278ea718ca391c10980a0889b0c7c2eb422f824e01b401b822f01c21134653824f037a0ae41b68208970f014407b8cd6970303dc5bfc04b19ad08be653806d024e093c0de822f06da082415c844d96fe05e4648436d849e021402e86771c9e39e473d8eb900d63b3430783ab007e00e41b684ad170211345c3422f806e01b40938cbb049e08bc64881770d0a2fda65ece03062132ee12781bd010a017415c82090cee393c7538e791cf63ae4765806b1d9a183c1d5803f06da12b465e844d198108be109822f1c8e32ea342c04b0135049e01b81270d0a333c55a4cff8a7217b2667c0e504ba333c1404cd398da30260728c08999f0c6c63646858d0a03940708a8502f22af2342c68519b62baa342cccf19a61a1267cc4810945334e0488cd2999f333c5bb8cd3881230260228c08999f1abc66d8369991205dc69a815117d9049e01b812701ca03a4582412780da00dc1b48c71156a316c0938b4d199e30740be81451765333e0938b4d18b6333c0be8bb2999f0a840938b4d199e31946e7814f18d9333e12781bd043636c4102412799a6316c1508ccf00ba049c31e8e29171d334e60e814b18d9333e5d98c4b18d90da60368369198f024412781bd02f2102455e8c910572082433b8e53037e05146114c6784be09e2296c25f04f9052e030814b0e950da601b806d06d214b45428abd02ee2a5c025809c8a5b093c0de8c67194e093c0de808500ba3a2410982051c9e3ae42968280989701840a7874a8a5b06f41278e890426081433c86b10cee394c1198ca7061a1abc2968c9102ee2fdc0a78d1c8a5b0eac12782b9037e0bc42ec8c790a5a312c0a58d3686d301b401b825f199e2a146638368999f093c0de8ccf18cf319c5bf4ccf84be3a24663c2330a19329e0ca818b1921319e20482b9028a082459c86770e87394c0df43699d12026c55e804b0e8501b66338f21006e03846678cdb006e03846338c8102ee2f64025809b042630cc56980d903163a9c6538ccf007a331c0dd80590106334c12882b9040619dc7278e791d7201b41b480ed01ea30b466bc14702310da61d58cc71a960cbc1b48dc519ad33a60d483029867319c6198f2099b70c6c664c25d050130ce01b8c33199d321612e81a91e1d196e0d4865a98f706ec1028ddd03b531e62a08c6b890e143a619c0611c561d2a04fc523048100de01b809f19fd303607b813680eb0694031807496df04c45b4c0311b89027e01b809f19d901ce1e5807296c70f1c1c3465b84d636da219c3c707090d3e240850e8547121c26c409f806e31b404f8179069d027e01b8c6d006e2ddc1a782a3006e027c0718d32813f18e4025818b013e34ca14ec33b012f0f1c6e240738bd631fa01bc03700e62dbc14e8c6a80e700dc03982a30492196c06e809718d22d340de8217040a19dc73c817d176614ac60e8433156a00e409f806a886731a45a681bd02fa2ecc10b808501ba053c2194097812e2d8c5b44b8d85120af25b1c17902ee2cac5b1815317192d8e0bb8b2b0a562ce40bb8b2b027e39245b1805102412f96022807a812f2da404b813902f22a145f28cdd16712f960bc813b1656011431a4ae5816e0c0a0e3c1791509025e04180dd02f22a1420481bd008a053c5728b63055e0c3404b8213038d2b960e982150472223232dcc5b069e320a151cc670546331a01bc07318f6196c6648c6b19d22b9464280371a25299e01981e686e30a5c34886b9062100de53380d90316020c01b8371186614ac0bb8be486e3020c07a8370806f038c12781bd00ba00dc01f8d0b0136084c102873b0cee393c2568e791d72) (q (ReplayFast.packedGroup 6 0x14743f54c69851237ca632c0290032047a3f5c0710fd5312e30a83ea969f05f40bb8b4e9893381c3064c478e860fa261ec5d506592eb62d287370e2a1c642ae8494968f2eb40be8b46986f05dc0bc8b2496c305ec5b04c33927224941aa891a83a3073c0e8857e985f02141238630985b07040fc4c2b88a202dc1e94c23875a0cd41be8ef70731307607483d2981f0ec419a84b706f9302e07a8b389813021c1d78710980f09540ce86c897ef0684166816c97db163c2ef4bdf87920e125ecc3bb07a12f4e12c8223173f070c1084abd8a2a2af25c5c3dd08152e1e1378d9c97031534309873c96ff0e7c2884b77855e16e25b5c08d04c6033a5aec0ef01ea2c5a5a6c10502e92ce602d8e50837706ec10d8eb2961717e42f64b09848e06ec10a820494d7067c07f813687830f04535412b831a39540954b0583420b34131830295eb0b3433a428388ae1c2c38686e70e720fbc1f583890ab2169213dc283017209ea575cde10d752b961e8847095bf0cb40d28f08957b11e424a4ab58e1e1d72090c5ff0bad046e090801b02352a9e1708326952f171435682c0950b0ab42dc4a6b86860e1a1b2c65703090d6e1ad801f06c929a619e835c8e970a1c34c82968e871bb43a646ff8dce1c54249856307d1103e21a840e8d970b9416046b38a2e18321b4c51706d11ac614382eb055119ee2bc84a50946015419f835c8cf3083c6e5461f8c3e0faa33bc4810a11192637384310c8f1c2c22b461f8dda1cfc2d446038a2e0e92295c575083d11ee16d85d6843f09bc10f4473822a0612236ce730c9910de107850a881317142aa85a885871a841448e730585101610782ce87c30a241614369810e02041d2434f9d3e16a2178c0830102060e0d8818285df0f74206427980ba1b347308e290d92002c0f84237810e0ec438842338036078210cc04f0139081e19a838d038f0de4782806e837f016c1f9874f0d9604b20d6c4870a110596125830f0c620cac177414b9a220e2c68641458832187a099c4730b9211b206ac0e5009236aa038c521069d01b60b68171020e107a01bc03700da04e403880d515be320c0a0813f17be3a6c61740f1819a0f4206ac13901ca01f2038c06d006e051403880d501b232746448c5b027203c40998e9b184504ce099832f192104ce12781bd05720a8423d40f1821e2f1206ac07100da04e401b80f1156a316c03080d50e962d32078c071028a01b401b80f10266052c575807101a206fc036414b814e034412781bd0272302455e80d503662a14025860302962a9c29580f715ea0ae410486790d620bc42ec81310192032c0d38b090bb631e4585414b981205941978af482670f8413c40f180e201b409c80370c922c14030874a80e301b409c814b00e2316c0a0813f17663a6c60e4071829605140368139006e03c409980711d0e09741b4813f046e30da038c03700da05140a5813301e204e40d68070832b03a413e407180e23a6c0d54071827236cc65380e9037a01740ca8bd300e106b6653803700da05140a5813301e206b40d38195038e04fc0d38c4908c606f412780c90c720ae410486790d62069c06180bd061a0bc42ec84490806081c07681791672012c70f82330a1e05262478148835b04e46d98ca7049e06f40ca82b9041219e435881c7027e312410c85d9035a0bc217ac4030895086623183bd08a1071e0de824f0572082433c86b1184603d41508207193e0bd42018463043104ce0788133188e32720cacc91027e30f2078c05d037a093c0788f1d0ced03c633b81c702720c3418d8ca70c8e10dc15c8071080a082406481a70cf21ac417880f10bb20eac074819518f2148c05084088cef2fb40a08c88886f0c340e38139194e191c15c8071080a08240d386790d620bc460380f181e2050410384371941191e5fb8141192110160318071075604c4014801b0cf6038406782750135071e0e38c2302822e7a0e3c13d027e2f120cacbf7181e302c0ca83b700e1052e0a2806d006e052c55a8abd04f22bac55a8b0501d2071c66d8af4838f2c141278405031606f402e8139057201c40b28209154e19e435881c7049e03dc3238063075603a40448603019e069c58483b7161631e42ec8e308c8f032409844058096071a0b2c1bd049e0ae410486790d620a840d68c2a829701b401b816519a6052a0b2c13901ca37640b243e1827201843a58408837f04e46ec414b98b62ecc09d8c1d18da052c0be8b4c82cb1014204414580da04e46198ad31902050409f8bd91d3630b2093c347068a15fa038c08504a20ae471c406d824e01b40388adf01b2320a054ce2d03e101c60368127006e320c06a8b6b02ca33b2036c127028a036462d8127028a034c06c8b5d024e051406c803707c201c4093814501b201b40de80a919220ae410486771ca606fc61180f716fe3222038c127028a00dc03880d907c332741b4cc89065f097411bc31b0c710296702835c80e3049c0a280d900da06f405280a900ba32445e28c9d057203c401d82090cee39e473d8607065e01c4307836b095a325c117c3bb070d05160938145156a0f845a680d518b505160938037028a08dc1b4822f1812191a1b4c23706d22bac12e831b0c722c12301c23301350da662583690d5d08de30182370c8d192664e80d51715191e5bb80d51911180e13c83e181a2) (ReplayFast.packedGroup 6 0x19c032879d0f2e1e2c3c983db08ae1c2c38686e70dea375470783570f461e7c59dc47f09b129a6063859b016a019c01380170ce60f546968a6906c2222c3cb836f0f1529a60308aed00ce34b4693838b0f1522fe00b802503cd1bc61ed8e0f08ae1bc4384488b89de1e8a442cd3b1103031c05a83d490ef1df43b1879307b621c46f28dde90e3044c708485b849207a2003c00703e121560dc885184ae07c2426c04900f5212e6e08386908f0f241c34843890e134a0bac41902e920ee0e58e42906f101c0b34833832603d4096482d869615fa412c24f03e90d8e0298362903b040c09b481b821e045445f47e380ca07e401580ce8fbf0b642eb47d98b3e17b23e7c6011b8d1f062ac855b18c11efe25284a300aa29a23dec4810416142a3dccdb91afd1dd617583128ee3013c0514729811e023463546f38de600dc16e808f0112023403885230a1e1e8411f82410a1a11dc28a826d03a6149c2a684950e2e1ca2379c11709be1bcc3b881190eea1eb23b8c6f30ee21dd627287a68ee31f043d646f38de616743d68767811e02343b346f3811e0234379876789d201c43d046f3822e137c08c87ac8743167408cc5ff0b6d02a6054806e806f1e1408b8c4f0f021bcc3008771006e1efc3ba80890052006404583f902321ef43b38111024a2e4a01bc1170c0200dc0b183a10eeb1f042dc43a1805200641fc811918d900de08b86010f8e023c046808b006e1f042dc83f9011e02340388c4f011200b400c83610f7210a4234885b106e1dd409283a08f83030405f808f011a15cc2ce859b168d1ee66278089005200641fc81190f72216c42588370eea0254088812516291ee662780bf017a1f6418587ce8ee31bcc3c087df022e1f2c0478089011a022c421809500e21ee43b888728f73221442180bf017a0224016801908521f6442a83630616222c1ac82ed16f91dc60b18b448de7030405983d3022e1f7c379884310aa023c0168019011a01c4442836306b2349a379c6f3022e022401680190f7e211c40e8833012a0d4c1ae8b748e6311e46cc43a196760e8462046f3822e030405f80bd01161dc422586f30b360c2c3988c6f1a46058c3f147318e6221c421888768e6310bc21a88808de7045c06080bd0ee2112c04586f3109a1ee442546f3822e1e043b887c10bfe16dc3e380c1017a112c1ed86f3104a137c06080bd08961704217843110ee17b42938519186d1bce2cc828d189e02245bd86f310363342379c3db0b8202cc047808d07ee30c437982170e6230d423b852d0a21206e05f80bd016602341508cef1a46085c1858d050a5a17b23e3c0bf0f8700ac72147c1818202f4225808b0f861f043dcc163085e31ba3b8c5c1011e022c5d38423085a1dc43e187b90f8e37323b8c0c10166023c044802d003202341e7835d0ee220b440d809517060d5442847718ee217045e24825904a17043b8883b18c70d4c6234ba7822e17542ff80bf01662e9a5e2c74317552ee606080bd011e022c2ba859b08a2109a5d5c1151c212e9e13e832c972f363c2ef4b958dda0fa2428c07110a11dc628f8770968f150428847df968e17043ef87eb8b1a16a439b85190e311f7e3f587190e6e16a42c587de968f045c3de808900520064045811f022a1ed65de8bab02f22c8a0f2c4290fb1045e62781170f5a07943c28b470f6a0a342c68b950f791f1e047808d0f8d2e5608a82990d321d042d447c78a3601c43e34b478f022e5405f802b1c860c6c63287ce8ff321842d447cf8f9e2d1c15c87f8972b0b74044808d047e08e42928bbe9683125459ec7070d292cde143810f053120fe143829883cb1e145a080bf042602cc13e81e486cb0d942e247f98112022c59b8b4683cb045c3d6802b0426023c00c808d0ff220fc0f28b3c8ff3023c04682bb00e21fe45a987371b121e025a9c691052d079603881e4968736f47474b4198ca1f3a430c7370d223a3a41fc0890116086c10a8b428ff3075c3d047d9811e022c21f84228f9f02345a087cf02f205ec5dc47cf968202240468b1f02ee2d4a3b8c08f011a147441f476d98360aa61ee83ea822f0ab415481170f9e1f6414482990d2e1bb470887de8553043c08a876c822f1dc401482ad0032045c627808d01161db43fc828d05321a3c34d88470b3204945cb82a88ee31e1401482ad0032045c05f802b1c86313c3b8886097272e4c58a817917292186430828d011a022c14c868f178a2e5c09282a110b6058c5d34b97972e0ae45c94bc5851a1a6c73982bf02c6216c2cc8df090c30a3404587750532058c3478b93174e39cc15082be8ee30ab4047808b0ee210941ec828d18c11e4634b86ed07d51dc614680290032045c214877105321a5c3768e1110c11dc614682990d2e1bb47088771011e02240d783ef16322f141d0879098c30fac628c29918371a643774b3d811202340458b3d18c2085c6314b3f803200ac0f04b37967e0a845c98c1b02fa2cda627c0bd005204da59fc0890116313c5d3817d167d30de39786130a951cae395872e97531cbc383849296830224046808b168231440be8ba88fc721dc17687e2840f0eb41034bbf803200ac0f34b578e5e184c2a7483f80e220fa5a3c08901162d1c61b8bbf02f62d5a62acde90eb52d1e5a38c5498e3145c3a64c6d8112022c6298b4502fa2eaa3f5c08f011a)))) (q (q (ReplayFast.packedGroup 6 0x184c02b41b380c22a6202bc4ed0ec204641d981910136009c02b844d105e054c28b876f0a9606cc14f43d780c2008c00b8ed114a50ce62e385d1054a11c2190c32100c20e2419b8a928643018419083390f3a2a7a19cc5d50b9e174c00b80250b6607843e782b08643174c1eb8061066e2a7a061c09b004e01940308acb066e2a3204dc02700ce01943cb809b199a0cdc5eb409b8f2e009c08c80670672222c4408a9d0322026c3ce8bea813711ac234806700c60cdc5318b9d0bae030c04d8a6306420c5c5f1840117e9026e03380b5002e026c5948063173a04fc3ea80d905be19bc0bc8bf5058a2ec2061c06700c62e7409f87d514c6036406280c30f9e0b6c337830317e92a760338bc3066e321a440c88111171e5c01380671a5a0cdc600440185421d121ebc5b307ad0ce63cb84010672019c1528c00880329f406380b500ce0f444454339953a0e3c3cb802700ce018c0a98401188a0ce464d4401804e054c08c85b3054a17442e3842d08e2100254ec06714fa1e5c692802717f2054c0318c3f0672324a544c47f09451e5e53e838b018e02d4031879707a231023cbc7970231113606380b500c20f4454c4321864211323eac06500ce2f5c124825517c62fd418d87d494c31a6414d4027804e008c00b835d023e019c0308a9b18060e2c5fe48858362117243bc5a50fe3384c14c400381b609243888b390c36000c035479787e61e5a3b1cd55071e35ba233c38b071a3582141c38d1aed046614181190ec61fc41c5846714fa357c2308d5a900306f40f444678506046423387628377093c0dd446788ce0a9423a47f182320a940338d6a8c1f093c307479d8046005c08f44678f3a180406287f108ce1f5468b47f18fe235d23cec0c7016a01943ce880107a235d2400c5f90c020314061806308ce3294626874505420c246a8479d99c6119c670476382320a940308b0c8b2f0c0c579431f863e18e2232c59b0b690466141811900c211942cb8463066e2bc22cbc46500c2046419b8aec88cb0a0c08c846507160d34033859708c61d8a2cbc0670046005c768888a88cb0a0c08c846508c6165c0a98a7d1a4d165e2cb81188ec70cdc698446594fa34ac19bc1530b2d0a0e141879c858f156c14c41198232019c60080670232301444084631805046606380b502320e341638c17182a2c1c60c42c785061e7408c838b14c20a0c05a806500c6009c00b83370ec62e845ed8bfb1822117c2328bc701b206343ed888510020d845ea85d7092200f40dc8ecb0c3a1884330865d03b606d4109830d01360b7c596817904362ed41638be08ec7018c030846317462f240ac8339827e1d8a19bcc13054b031c05a83d08233018454e8877054a04642008a9a854b01845448a9a853f12dc12b86c91cc20df40088339066e39dc152829f0b4a15a439a487780c22a74031815910ee018403181591513118c54c4a7d804e005c1ae4283818e02d40308455050629f41ea8a9894fb115453e4a7f87122be253eca7d02320a0c06380b500c20f542008b0c94fb0a0c06380b500c229f41ea8aec94fb054c1418061018e02d41ea8b0c89b711fc25243d789f213dc23f84a885070a0c26f84db07ae16aa432c6d90cd11ea612a866e89b704643d44283850629f406380b500ce136c43283d51ad5219608c886489b70e341418a7d0232031c05a886507aa35da26bc4db0ae6135a141c0c7016a019c14183d518010a0e08c828294c3009c00b858306c2298253ec0c7016a21dc45fc3d51a71222e69688898716349a141c7a905061e4a442c4a1117d21ee43d8c5902f62d6a43dc17d02ee2d2a095c2a104aa04aa43bc11907f521960a9840090bb064c605482996a61cda410c821151629ec0bc8a889043208453f817b155d20860be817714f9071e0098005038d19ce2cd8672902b0f6c707480786de2faa400c027002e127c1b047ed8a4a37223d1c5250bad1d7608983ee86e30a1c1b841198fda04643d1875c8efb2af459e82968ebb1d7440085f70b6a031c06180b500ce01940318061004e005c1ea8b0d189a33846b5877d0f160a841c58d511ab638cc6bc84b711160d82400c0c7018611423aec0c701861d723d1c7a3055a21dc3cb47ed82321fb23f8c6391a311e8e08c87a31a811fb606380b507aa35d23d1c0c701861e8c2fb84508f47031c06185b90ebb166c228470d82762a92384c06115751bc6378813f02822e6a378cbbd027a30822eec1f50c7604b22d7caa902762a622cbc023002e047208cc1190b661e8c06380c308a2221208cc1190b5e1c3208cc70902321bc43f641198f461c2406180c708a203145c181190612348c3ae87f10b2e0dbc2ee47f190520bac403475d902a0bac444470980ce01942ce82a28233030c3d180c708a22e0c2ff81190b0a16743ae8d230bba1c241b7888905da2df4400470981861e8c06384511a4617fc41482ed16fa1fc22eec0c3018e1144032886b10ba219422b87091b1e177425b84af19cd1d76170882110f60dbc435875d10b921ee444875d10f52086414875d10412e0e0338d308ebb16143ae4b7d85b20c9a3aec75d1bf12dee29485dc8ebb370c3ae4b7585d61c8c534c3110fcb1b043af47db827e05045d047d5818a02d414047d398363a423d1ca690b3616cc386479f8a4a12aa378c7d30fca1f6c37887d48e1b) (q (ReplayFast.packedGroup 6 0x37526bcce010cdd35d62178456993b0f7c2178dde850b0a1464e454d84de1532537c26f14dd35ce017803307cd32ee0898cba91a7234c137890e9adf0d4c6ea4d6182260aa26afc2871be535560e984a69aa711fc2534b8b9b362e2a2adc01d00660d72204c4090d320a5c2b0855b069d12ee2c984ba8d0334dc16746478d0210bc3234d5187860f1465b42d185a20b4c0468d369a97022c04682d29a6f0a3c14880349a6b0be419344098e8210225bbc5f716ed34ce13285ee9a57171c2f74d25859e348e281857e9a3b17ec17c85f09a330a1414b4d1789b2135468ac3c91b8929a662f82eb14d1344e6dd81e098a331447084d0d83ae2eb66868bac9a2316fc66d4cd18dea1bea65bc5f7196d2e8616c8ba10bf633420c0c1af0301122e245857e9a1f075c46c478f8af60b3a0c2c287021e1e3c0c24d0d8ab6304a685c0dd0c4d34161758d9c99f737846534cf187be2602308c6110b490dc61758370972b2e5438d4cef8baa05bc16a4ced83ae2322366c7050d99339e08983ea99c71a646c34ce186ae0fa266dc3dd188d1bfe1ac86fe8d2706c43494cd786b2302a669c3f31661334617c86de999f31441f74ccd8ba2171c1fc846e82d305a418084210aea17c23c8c3db0f212f560e9834d17a9331e1ed8791107d330620e857e905320a46c44cbb98a221c265bc59b0bd932a62938c5e994f0a1c14b482d869220b2530ca610b89329616c81208e971d2c2e24ca38aea108260cc11518313286026809c993f0a1c64e4c198f823062349c2eb0d2532760e9829699370f940b5842087db1a5c34c86ed0b8a157c1f64bed822a2fb222cc43108b11d7e704875e8dbf1b7c2f84c9787be3662649cdcb059e06840b74c918562055a414c287105132266f78e10990f167426e4c8381960c22640c2dd024131be2fb8b9c98db162c1a746f98b2a3662323c6f90c8d31ae018801f023931a6089829898cb16042fe85d698bf164c17585de98b317e43ec4c4f8bf617b2626c5c118d131061728e951bd62e3261fc6ed0e3530d67488e131d2930c62cf84dc98570d2c19e84a2984337dc2ef4c1b869a128a60cc5a917071cdc34886e71705305e2b383ea982720a42d546938d2620fa5d0c2f91741304639b85aa858f1c6430687371bc20b1c2d24c0789de11fc6034c0d88f2138428a8ba8951313bc5444c0b8e860fb25bdc58f16f5301e2ce84d2862b045418a46e587ba0bbc37283e8862b06c441f8aeb0629301621a8d228c3f0f6c30f4bfd803e079a1bac37502b92e862fd8ba08243160409043e187c237d47474bfb8b2a15a25fcc3571ba92fd66e284dc8ccb04540d886651c21187e08a858b0c3d2fb634c883e8fe30a1c08a87f11b112f8e2948bec97c3378441f4bdb8b7a1c6439b8e9497af04545eac3ef174f306c14d4ba18a0a17ca5cec59b0be12e4e75785de97070fac2b38298858717041614b7d822a0d925b0c5bd0b0e0d3a5adce9f0b551df6270877c96a7053475f4b5180ba301a53fc3bd185506fe0cd81be8f3b148c3ce4763871a29fa233c4670ec520de0cb8836969703a45ec440f87be103a101c25104051d461d687568e9f094c3a8405f80be1d3a227c1a3089d16c60d185b08f7b148c3de4b3d85d61c8a583c1a91c652be616c8dd08cef148433b4175834605d2232c5f708c905160d1814495e317dc6f6462b84c218aa55ec083010a0f82413c3cb04ca033a3c7cde305311b7e2bb82ce8d07075c11043a58f1e144c3418abd0a420e9230ac6151b190e960438081104e0d4c1d286df0dd237544314acb8a4614843e24abd8f1e144c043808106b20e9c36f86e10dd20fa42af872e8d071e3c28980870102021429185210f76213c0eb82210d061b8c1d24aaf84b607f2554c02f0036079a552c51509252a762bd84d8952b120429084a4952704fc3d440db81b6001a1bac135181a057a0e3c21506e9001e0e38006904b06f44124a8d8bf217c2545c051023d0cde19b8b6118bd222e275888a94fb1394490428385062c32531c0e50501294e08a8a0e85070a0c6b54a27923e222e276895891030d641ab891890d7138427584e9144d05d6083817481bf06e412a81ee8087037c0214867891600d2428c30b061220be16c82d4901b130c42347d5898a07f2227c3c30836113a3cec20f047512ee29485df0eb61a7c38e82a70aca12ea3cbc5fb064d1e4e33086688edf146c2494761850e3662384c4b710a119be1ee83e88ccb1b9c385845c8c4f06e442d45cf9c5207c217ac46305e916c620d816e88d70f541ebc46907ad11360c680dd16710f5e23585d6804f009c08a879286730f9c2bf433782fa05dc5a84321844a09f2152c31508ba1c3c35f429f8cca076a116c19b03670fcc094411984de0c52061cd53071e35b200bc22d002d026e28a85c480af186c0354017802e189a013c0c7016a015c1ea809b00c22bb453e809b004e019c0308aff14fe2c3a013c1b3004e054c78f80578136009c02b80c300c20cdc54540c380ae026c38440578136018402b82a515d9015e04d802700ce018402b83371529015e08c842d004e026c061833900ad030e011801708d23b440d940578232009c53e809b06420f5c2eb846b01860fcc02b40c380c60184554405794fa026c01383d701860c842eb85f90c0216c44358867101a16f42c385a90e7a) (ReplayFast.packedGroup 6 0x2fc047808d168d0a8e3d684df0b3a1f1c15142d1811a022c16c82d280bf017c781883684ff167c2438ea88377137c3d081bb04fe1744394427f81162acc0468add14aa02fc059882f0b2e167c42185e30bd62bcc16882b90ba6200c3ef847b102e09fc3e5826f15c5165e417859715f6030405e84528b2f02fc05e808d011615d42be88430b2e17ac428459781162acc0468add15e60b5c2cb482f81162acc047887285a3022c559808d15ba0084016801915e60b442cbc2b9100506ee26f859d037616dc2e387288377167425680bf011a00ac04584df1c8613642bd81bb105e045a0ddc0bf0056390c5688019158a023456e81bb1cc6183a0ddc08d15ba06f40458ab301122a0c05f80bd043606ec10182b70b2d1e863d384e10f4121ce2118afd10e52b160f38ac49d5f00cc01882929b9711fc757448b8b3e122a112c2db044a097416a81a1019d05ae2408031041e0a4421b80711b960f140b5839e9d9f023404780709d93083c16d879d04820a2e070809c821b0a2c08682989d8b0f1463f48ab822a22aa737c58d1cde329a533c05514ce0d822b2c565052d343628e8d0c8e271c4c2494ec383723b0612481f09d6f145423c8ba8946b145428b8a349d6b148c243850a9d67121c29b850a9d5f39ac26e4ead8a4e30da754c53709a520ee133883a9d4f16fc3064ea58a4a12926f3c537196d360e2cf853709a91a263448eca998332dc6428af098af10a40b74c5387b6379a15ec2ed051a0af25e4ccc105a916c6291820f05a60b3c2bd81050b62143a5a2cbc918a62d1207cc0f901fa10825e4c17d16892d661dd83848d47360c17186a28fcb17ec5b885f08eeb1f943ba4b49969205ec0bb8b5896932d240be8c5697632ec45944bb7965e2edc0bc8bc89d472ebc0bc8bc097632f0c0bc8bb0968b2d540bb8b4498a705ec6294ea19d3e2564270895c9a1f343c4ac4e9f89d213944ab4e99808e344a3e1c7c3019d1a2e32e868a96072bbc09f8c3a83a307441084afd9606101c57e4e93832a0c8a748c1d10ce91a2634482729d1b0cd41d683789d0f146428a8974973302dc06583d09547069c09a4a8f97322a8c54749c5806600c44e24e8382762c8a73ec0e700f939d62fe84749cdb11fc27784a49cd707241308e429ccf09e41bc800d801a399600981e89cbf097c7738da89c6b148471a42ab80b601741554e5d885210fc2104e5584d207f2729c5c7151139462748e4d8a2a2eb2724c3c3073d2a6e02a8a9a81b7092406d4c558b263154391462d80b218b23bdc08d011208e43bd406181ce01840d48f0c9c8f066c7324e3981c60ee404e801f073d2e660a0813f173138d6240850a8da31b9c3684e338f223a42718c487086d17862c88c550bc11ee628b87b89c5b045441f4e2b9742107a6aec38b1ab936fe6df876e958704f409d8ac29897312c2d24e27851a0b8c153440585b6101270fc437041e1e3a21bc523086d2aae09d8aaa962317ec588479d85b61e725cec5f717391216292848493d316f44f4412b80ba04aa317c05b0c5d05960c78164955706345554e018cda1884035800503e1379613b8275019d2db62fc842916d934d602980a4973b166c2f6826b173914fe2cf853f0bdd33ae08a8e909963014c1ae4cab888611c2433c5ef04ca219c169810502dd30862728de496e30bf417d80ce96db10fc2384b1185b234d257dc08b011e1092233c46715f6380458844ab8aea15dc084448389561294241835c9547050409d8aa2899b13342bf49fd885a11ba242c48503ba12924e1c9c313f92aee2188dcc8e1b0b946108e8e8de31bc455d870d152127a62df85c113d12a6e0478a9a96cb2d946758b71043632c25b2cb65042a08745b64b6596ca085c6554e1384b2097c28542b5856a34821e7c0b7079d309e02a84a281ff067c07f8130846700bc1194a9b867a00d24f6c9ed17922a6c09f8ba2955703bc09449ed93da2aac0a08c2693db04ec09e8ac086930d241cf46b18b261ac242ec3f310b9270e4f682e3138538061c48b00933b38044ce4e0f91e6240c17189169b23364476a88de9c13040c2bf4b93972634ea703c1a702b9364617582ed11e91e2e013878a9a7f09a40fc49cb8b0e3642001c05d000526764e582ed13392e4e69f85db1a3d0b061728b930581264617282eb132127161498e04823b014c08e4997938a0bb44cb4e0185d60b944ca4df78d3e1d6a6fac0fb01fa15fa6f8c8611d29371e6e38c5e9bdb0cf46f5c3c5073d37a628b85c49bcb145c2d34ddf817202dc1844ddd85d60c426e8c3591ba12e165c28cbe9b0f361c350423d87be08f2542c5fd07f22a1230cc2eb0c322f8a6e8c3571411373e1ac8357140533c61ee8cf09a6711943398b9787f20aba433c2ff1a660b3a244c48910cd102e09c82b4847b1664092823d08152d065a084648e4f2e5c3934c69850e31a267dc1d719f5305e3068df30dd2305a4b4c5910b2625a26e3cdf7194d33461378d850d7a0c4231fc26515e10fde348863e847b33441fb406780ce08f25a0c29709be2d024b9c1d712e5370e0898d5e96ef166c5bb4dbd84d220ea6c8c5a91b22177a35ec6130d790f3e06583ce9b73040c75f4b5784de2d5a6dbc59f0bdd2d5e5ab8d9d1b67149c1708af09b6309bc4844d9b99a236026ccc26f0e552d5e1378b569b0f1bdc20546498c92))) (q (ReplayFast.packedGroup 6 0x6cc04f8e2f1d99009600e8b1d038e06241c08b2b010e00942678b2f166a06cc59281c9162a34540188b531645072612a82a10cce12b45ef41b3834a2c6409f8b14804b0e0459581b31662071c06580251d8e39a45934025810e007458e805d0312032c05b861b0c4239e47258641181219745a8824f04922c940d281a1004a2c6458a8b1707aa2d74203845502ce1a8c0da41c7815606cc59883b3038e2ca20d9c01d163a06240d381a9162a06cc59241c7875e17720d9ca93163106ae1d783c11655047e06e8b18813f06240d281a103522c545ae81b3166100960d281a11632196c58a401d804a007453d4025804a03244fa809f004a2c6406c819f162e069459280b7019201ac30d86231d0a1a347218e6b036e070458f8b1b038e080c76f8b20813f032401e8802804b007458c8b1514f6036409f81ab166a3b640e081c916362c7c01e806b0c36188c725868d004a2c9408f81c7013d00960c481a1004a2d7409441ab94f6133c0d5401d816e0324721801d0f8638ea04fcb33013e2c82267cb2f0272133c59987759d3a2c8a335c3851651133e31481390192133c58e825113d62c52314c3b507622ca42eec3811655133e12b818916320364314838d071e2ca4593837f1659094609f8b18835702dc0648e431cd6070458f8b1b010a094c0d58775102e29ea0d5ce6b163e094c04280c91c86070458d801d03fa02dc59181ab1c76055459741ab94f6047c66f8b33076a1324594409f816e0324262852d050202c416e809e823f17740d58b3514f6036459281890192016474b8b1b007a39547218e6b00d6133c0db8b1f0c3639e4594825110f63a141d98b310346047c58b465b9b2e2c5a2eec1ab166a032459084d194f62c94187824b01b2385c58d803d0d12085458f866b01622ca42568505040e2caa0d5c5dd14f603640d58b170346210c59883b71d2e2c6c66f81cd9cd6021458f41cb844609f20d5c843031229ec04181ab165212bc1da8eda8357048c0b081ab0106210c065852714f6295c76c8033039a07040e48b1b070e134466f81cb0762196c59548438192094c58f81c91c851dd60d48b190eea2cc240bc01d1b55196e20b8b7e804b072458f81c1163600ac012865b099e272440b8b288cb700cc0158025108e2ca41f98b31165e196c0d489bf108603aa123c247137e2c824fdc1a5026d27de7358b1e93eb04e44f5ce43005e3afa2eec5471641176e1c78261870e0cec59341f5895a2cb41308b1f04b62c841348b3500b6091461787050a6a033406485d90bb62cc4007c88308a1002e0cc805b054200243648e771cf6003c0fa40098012002c2ee483383ea18ec41949e7933a06d24e4c9c914f6039c59649c9899e2ca42628b3301a200f41c6806f0c363a144df8b091641270e0808e08937f03a459649b580e62cd24cec139027e04c458a482f87e620ba151c1a90bd6141415184529337386458d40118022004c094863b03e1264e111827a91832cb4441c463165d21ee04282510d9121ce124824f16423be458f4843877e17ac23184508f63066c0cb87b09083085458f482f826e2c5240bc65b19a501861d980611661200e70b8b1a90030e0459447cb810a20023e4cb1f160a2c5a3e3c18d03161ec63d88b148f872cbc0aa8b2280c30eb45958b2d011e0182314c4b10c5202a6000800b01511ed609a8b23029a2cba3d8ca6b162d0cc625b8331076a0df23d6cd5b07162c323d3cb450f691e8617288fa8f3726fc4fd82e313d51e663cc899b05da27223ccc2eb05ca264a3c6c99d13851e2608a88c085bf0b7c2eb4209821e0454452411f85720822025c04b023d014e029811e8c53095c3144785822a22523bac3b719bd1d9e2da8b970b6d1d0e1a4839f1d5e15fa394c1a3082605c2390c1d30f391c0e0aa8e7c8db704140b6464b81ce37622f1c9b513ca0b8c4fa459793ce26ec17189f686f333b448843778f7e0d6a010c76700410cde08a8df285a30cdc5db421b8eea2cf210bc42f1b990086060802d1b8a00820ddc7431c2103d610d8217179d030e2bb857b09a502f628c8b868117137c1c680c2804303d43d682d103760084044808b0f1a0e341af402182161e043c48021017a030405980bf0f86137c15782870532054c34784651b1e1a6c3d88c5f1bae149c25884d70f4d06ee05e80bf05a2023404584df0ce60c241bb85b70aee06ec16b80bd0182114c05f83090f121e043d887850f361e641718c0486ef137c33980c1017e023c04685c718f21432168c6f3004202f406080b3017e137c3e1808d01160b4417c88510af60ddc2cb435f90f62ec207acecf06be03d201bc0bf017a00dc18143778aee2a721afc0b3003236aa0ddc08f011615d40dd8bb8854711440ddc429084903d615181bb01ea0d7c05f80c10a8202fc01581f9011e0224540808d15b612bc28685230f92025442040f5817e00ac0fc808f011a176407a835f15922b4c56d83ad066a12bc129853511061c8473084eb06f103d607a835f89661e9a07ac029017a02fc01581f901ea04dc55040f5817e00ac0fc808f15a60cd41d6808b1562023456485d9018202f407a819306be2b642f58acd05722b5c1bb844b0806059c32586db07310dde2318ad486bf022c5588193011e2b4c19a83ad005a00641f9840708761c0c730837707120d7c56745978182) (q (ReplayFast.packedGroup 6 0x133c592416580c22c6402f8b2104be132c32c8b1503361ed459483f3063e03b459c8e77027e3a0c1508a7b036e2c9202fc659162a066c3da8b2907e60c7c076801b023e017c53d8165166a018431a8b3882cb047c32c8b1503361ed459483f3063e042625b800c80bf047c32c8b1503361ed459483f3063e003425b8b3500be0186042808706fe2c7a02fc659162a0c7c0cd87b516520fcc07682511671003613c800d06f9004e3da8b290cb22c5402d831f0106064c0848b1d05462c84030811f095a004c59883f3076618cc3678e6506f9004e0b28b2500520a8c590805f004600740098b3502c21ed45948031003617ac0e483ad05e62caa0e4c013166a059459285eb00520a8c590805f0046007408f81c9019e196458a81930106016c18f80ed1d72190c18582b702ce100c789416585462c840848b1d0cb22c5415081648547004c59a80230052007412f81c9137e033a0e4c01308d62cd2030c013166a11ac590811f0cb22c540c9831f0106016c17a86330d6a042458e806116460a84592805f00262cd40b080310036008c014801d05462cc419581c90f6a2ca432c8b1507e6064c01885d90876100c203839f16550cae3da8b290cb22c5400e816100262cd4590805f00c2042458e82a1164a2c8c1518b3107e6047c0c9831f0106016c17a86330d6a3ae432180ed0656176421d840706ff1414595432b803a0c2c28282b706fd0a8e01480230062006c2f58b0706160c5c69b82a305a90bd632c8b1502122c7403082a1164a2c8402f8013166a05843da8b290062006c0118029003a0ecc1d68b31165617ac179c50503930c2c69b885080c32c8402f8109163a1ed45948659162a059459281c900c229ec3a28b1883932c840b28b25023e004c59a8659162a064c04187b516520c7c0768e7707e601cc598416580be047c0098b3502122c7432c8b150326020c3da8b2900b60c7c0118029003a072475c86310ea6059436c832b07e62c7c59884cd019e141459583350732100c78985d905e60c3c58c41c98cb22c540118029003a0eac0678b2d01ce29ec2008b1880bf047c0098b3502122c7432c8b1503261ed4594831f01da0074066826b04ca2c9458f82a1057219140b281670766100c598853b08a5004e0848b1d0cb22c540c987b516520c7c25b83b50026017c590811f097e0a844018b2480bf004c06687b51652042458e8659162a064c076801d04b2097458f8b25037a0ae415081c90e9e2cc459786690c862cb417a816680271ed45948109163a12dc32c8b1501da008c014801d0026034408f81bf019e2cb459082a1077a0ee45928b2316622cac18d8e5b00bd004e3da8b29076a042458e84b70cb22c540c9808300b60c7c31886331c521b3c25f84d31642196c3848a7b002600141be81251c41134e32c8b1502122c7425f8b2305422c943da8b29076a064c18f808300b618c438284b7003a0c6c18485d90a6912fe3da8b29076a196458a8193063e020c0848b1d096e199a0dfc7b51652196458a80ed004600a400e80d1019e2cb41de83b9166206fc5954109821212ae01781fa821300bc7228b2502122ccc26284bf0955059632c8b150106016c15c8165163112ae3da8b29166a0ed432c8b150326020c02d831f01da00c401787571642047c7218e6b1d72033458f86430572059c2018b7e821319643da816109be042413481f6821312ac06184d30af2042240bc7491659200e12e826316422c7c08f87ca8f87196458a80230052007464280e9164a3bcc1508b1c8f6b2da41dd8b2c83df01bc00281ee8eeb063458c40a98152199a31dc63b10491d5e12d81f68c8b191473d81bd054207ba351c01d0269196e08f84b70c4e2c6c0ff8b2c8cb300743da4641804a177604f8a7a804b009459644cf865e2c8a266c3ab07920f2c1e28b2916622cac20387568997008c014801d01a2033c235c3bf16590c7e122802f1c860c7a1bfc83716550d0e26584cc854717ac15183e508a50c7e58e802304ab2cb4127c257166a00741df8872845b179c69142058bda15cc284420380660e0a0e4c25707e612dc41941c784b2071a0dbc26b01ca3af20d9c25f1d1506ae58f81b70353094c10241a7955e2c720d2ce291049007600e8b2c833f2c8c6ca8b2e83130ecc0d38b28803b007453d802596461c0c597401d803a2c7402e8189004a2ccc0cf8b25034206a40d98b19162e2cc406c8083034a2ca40d38b23065e0dfc5908b27049200fc71041a7876e0ebc59a8343165506960cf8b2503422c5c0418b1901b206a459881a5162a2d740d9801d163a062406483b307e608b4001885d098e2c841278621163e3b2c0e38b1a833f0094599801d163a062406580b7019209540e48b15033e069c58b8b311632020c06c820303562c8423584cf0cb20c7a267c01d163a01740c48c090e222cac1db83b3166a2ca41a1c343101911ae18686388357080c58c80d90312032c05b830f03560c7e0da845507a906ae10181c9162a2c6406c819f162e020c0d38b31003a2c7412a805d0312196432e87111c020ecc25681ab1651080e0128b3302721dd459741c984a2007458e82a104aa032c05b80c914ae2c6406c840106da2c845918b1b032a0c7c597823108d5071e1118194804b009404fc0d9163100960e3801d163a06240128b2909660e347338255164a) (ReplayFast.packedGroup 6 0x2cd413e8b3116560b74030803f007a2c9c58d84a10462048427c4061842618e40338b1d00c22c6c0e3873b163d018642a879300c1019e19a806706fa1b1c72786871cd606aa033c009003a20ba030c21310aa06e433481db1c9e124427c81a91902089c58f405f80be2c740308f0b166a12dc5948b4b1659018602f8b1d095a00a459980610a5a09f459a8259096e2ca427a83c100e10186014805f163a09d40308b2c80c7149c33b4061895a00740068b35096e2ca41dd8749005a0e1a02fc4ad155d00a601484ad034e00a4010801d096212cc59a8b2904be019a014cb230052017c0628ebc80bf009453d8065163a018c04f8b1500120074592819900b61ea2014c029166a008426f802514f60074030806f163a135c12b805f1dea033c58f85dd04ba02143078b251cf638f430d80731d9a04e43518b1503320a8431480a880e7009453d838f164e0a743148b51166101be010802514f60074779807316523a5c58d809f00dd01ce12d8021003a205a030c061034d01be0128a7b071a00f41d58009003a081c0378b2b0c360f0c3628b31105e0dea030c029166a009453d801d04ae017c77a8b1f0bba183c71e861b00c22ca41da800680c3009453d85db004a29ec037803f04c1017e12b8021004a29ec00e80cd0756190400388171651001e1c6800680530084014405b933a2c62014c01d001e2cb2013c2590395005e24084a8801b00340738a7b002e2c845998b23004e2c741248b19023e002400e8029095a130c5948b2f0b6613e402d800707162c9c2508b1b037207c471e861b133a3b2a02dc00903122cc40058685162900a60cf8b32804f02e43ea400d877e2ccc00e8027002e2c841248b3316462c6408f83bf0012007459785b307aa13dc23184ad09862cc45948189032200341f98b15029a04c2013cb1d04d213143f140238676203200bc3bf01d20f42009c2671cd62c7c0098b290992080c0fc40139d0a004c584899a80270ec43618335072e1d4417086d70d8a137c5908aaf095a14d41be84350b22145c2a98ddb1bf1003e07481b280172c6453d813f0016003c5908193015602bc0328b1d018a02d41d58a5705420db458d827d002e08c46d283d28017004c00e800b04be3c3a009c00900560064016808f00422cac59983ad1652130c425400f827e02ac0568009003a019458e8401004e2c947668b070c420c3432e89e708aa004a005cb1914f62c840118b1d001e2c941878a7b001604fc05580af09a2385c5998b1b098a1a240588840801f0eac00e85eb001d008e09f80ab015a02bc004801d08022c94583830d002611544f380730cba12b470040138bd60eac228400b84d209ac58e84011649002652b87b51652004c58b8105020e00241da83b3075a2cd45988b2b165a14042bf85e51106113a004c013162e196458a831f01da008c014801d00122cc402d800b00be2cd403083cb019e2cb478b80e716322c8453d813f0899017e3da8b29036e2c7425b80091662002c02f805b0cb22c5418f87750019002e02d81b7163a1ed45948659162a0c7c06f80a702ca2cd425b800b164a098c58f860f165a19c43678c0f06622cac6cf8b26814f033402d81b7163a002459887b51652196458a80ed014e047c5968b210f86097c12c812d166a2c7c31e84b70349059602d81b7163a196458a831f01da09ac1328b25163e06641508f0681bf016c0db8b1d00122cc40098b170cb22c5418f80ed08362cac04380df02ca2cd41358b2503323baa0b2c013162e0024598841b1656100c02d81b7163a1ed459484b71845037e066805b00122cc432c8b1501da029c08f8b2d16421f0c09686370db2059202dc1b7163a002459887b516520074597805b023e017c5968b21019a118c3e1825f04b2112c59a8b1f096e2094432816480b7196458a8775036e2c743da8b2901be2c9402d825d04c609ac5908b1f166a02140de84b710b5016e02d806103922cd202dc1b7163a037c59287b51652002459881bf036e2c740098b170cb22c5402d831f005e1f2c0f48b1f03720b3457a8b0516362f4c109830d1c462c820dfc4ad096e26d206fc7b51652196458a81b7163a016c18f80ed054206fc59a80610d9218bc73c8e7b027207d41b780df03de07cc58d41f5863e06dc3338b1c83e73a0453d41bf837e06dc58e87b516520c7c25b866703931ed459481b7163a12dc29380091662004c58b80230052007404280870f4a2c7c59583c30836033c7898507186106fe0db8b1d00122cc40098b170f6a2ca400e80cd037e02140438b1f1656099420d8b3508a6141c25b8c310f4906fe0db8b1d0cb22c5402d831f0d9239ec0df8b3504ca2e3c58f41bf8f6a2ca418f84b703e506de0fb84ab04b62c8408f8659162a099c592819903e905960098b170f6a2ca4201841b0ea22caa02fc0230052007406880cf077a2cb2004c02f00122c747228b2500122c743ab8b21023e196458a819b005e07ec0fa8e428013196458a800905420724592400980be2c843da8b2902ca2cd425b81b70cb22c540cd83f3063e03b40df80091ced072658c805f16421ed45948165166a12dc0db842d00262c5c32c8b15063e03b400e8b2306362c141848b1f196e02140e480d914c629ea0e4c19b07e6102c59c41b78f6a2ca432c8b1501da096412e8b1f164a0a8431d8e468327))))) (q (q (q (ReplayFast.packedGroup 6 0x12b630a8dd48957146c23c8dbe893f16742dc446b890e113e29b8c30889711e427084928877058c323441b961e35746b644198b12163447740c38af615dc2be84d91b7a030a20bcaa319ba31ba1f6c3ed053215842b38c0a82f7105c0bd8179178d105e000817716bd102e28a82c382c60b0a200c42907cd0fde3a08e9487c70f8c2748a2687c7222c49143d38afe0f2e20b83c306910b3e16d82ce8463162c11843ad875a112a1dec57f075f0f941f18034875b114c2fc85ee87572364137891481fb03f454543998bf211ba1cbca8b00a612a21c3c5bf1d6d0dfe00483c5086d0df602681e686f709b4390420d8a46123c106850a86db0b6c1078e3e86cb04545304335811a209a165c1a105961b6a198c8610b490cae17c831f85b20b3a18dc5bd0e9503d607a800086130fb414c42f58ba2171c23a42f3841e38d215bc75f17c5052e0a58ae6854b145c35040ed81da0c4a151c1a302e10a867098638853b163443b427d872609e629b81ac84eb392c5554273811208e2133c10f0f11098628a851713b5096e08a898e84b304544f241b581ba09cc34581b484af374c029425589ca2782128cbcb158630a2127c515125509365f0865080d7187403542478f321e6a11bc10113f502b60568424846316342c389ba844f14642a64143890e050a103c51b0dfd080e16d85b0839715b40e541fb81d2319a0fcc4871b0503162fc80c483ef148467c41f581c608620f9c2ff10cd07c62ce8bf483df147434141ed885233ba0b4c44702d101460288e0a814f01740f780a703da38820f7c6cf0c4a01aa0f4c14f0c9507363d68d6a839715cc2bd8064832711e427181928393162461041c783620a9202bc4790016138461f8056837f1a7c15341a78862069a0dbc57d0aea347420c8af8833b0ca4136819c836714a461b41ab89c614742d3412d8a5204b20d4c59d180e2cec78a84da8327064c6ea41a78362086a0d2c5170a95067e0b18d86833b2e042d241998b061e8a0c9cc3f0925062608a83ee82e711d43aa815882cb075c3be414d829a033c22387e4829b111429c8c4e828714dc0d685110a4618aa096c7270a95047e17c81098a6e2bc2083c49f09e9041623c805681db380c15340df8b1a169a00bc521002d036e2de861881a31cbc2e287070d32159424a40c7898a3952062c59f088214f42f640ad82da05cc0d1841e815702ac056892a816b049c6e240af84ce33a2056cc3301560d4c48f40ab910230ca054c6010fbd029e1d983f306f9027e33185f080e718342ae849280df0b6c107816b1925019e087814307ee20fa032c127070501864c8899880bf37b4287405b80b61384273891e80b72484275895680b3148c10782db0481015e1ac876e807f145c631403d9a7e142a014c2d902d900965818c8c804304543e983ee803b149425440138a4e38d2006c6990a321712005c3db06b20fa2004c523041e143a003c13902361bc2001c541078a143a000c003163a0004003824713ed001615782b10b660562001c007000202d412a400180020094014800701d6000c59580051001000e32c8b15004a0ec41d78002800b196458a8025076a0ecc596800380162cd2000c659162a009453d82510cb22c543ba801300022c74001800701a2009453d8059003a3882001c009010a020c58f8bf7162d000632c8b15004a29ec1288659162a001c068802514f6016452c80291642001418680010c36188c3468b1904e6063428c871101060d92000c00701a2009453d806b001a000400140058026196458a80210eea000e0148b210cb22c5400380d10176009453d80590e221b2471080030c3639ec0028ecd03e20dbc256866a805326fc0034021810a020c3e440138cb22c5400380d1004a29ec5928199163204fc00987a91639004e0128a7b0026007601e8b1b0382001c05c8e428027196458a8b250332009453d8059000e03440098009003a016c71040138cb22c5459281cd163a0a843bf4007965a001c5ec8b28800f001c006c7c71631001e004801d026e2cb40148013163a09240128a7b023e2c5401084ad007e2cd400680070766002a01fc02900262c7458a8b2d0492047c1da810907e600fa010cb150052004c58e8249004a29ec08f805900422cd425b83b502121e940f486670e220014092805680432c54596802900262c740128a7b001a12cc1c687a501b6341c005c00b1661004e59680f100ca00745968e57165600840098b2880432cb4032801d0776033c0168021166613241174013965a004c01fcb31077a23041ea4013965a00a40128a7b00260e340068b350f62093419a83ad010e047c0128a7b00b2002400e86c91cc200fc417837c807f093408f802514f6016411b861b001200742568c2d1636016c7654013875a021c59680650052047c0128a7b007e2ccc0068b35049a004c304862d095a00f46168b1a8027009453d8009003a06740cd8b25162a004c098861b02723b3201fc029004a29ec00e8021019e0efc59a84af049a1ec46a24029965a2c845a5802907a22cb2014cb29007e00a402f8b1d165a009453d8b1901b20eac06680c701820164004801d001a3c3c1dc824f166a2cc45958191010e1b24730882f181d017e77785d50ba239ac74b8240807f2ca4596802900be0eac06680c701822ccc0128a7b003a003431c8f0f0772) (q (ReplayFast.packedGroup 6 0x47e78d823a81233abc05a405b8242016c048814316220ab41fe811f099d048602d809105f2050c6378af10b36160416c84070886051429b82d3099e117c0904145828a05bc1488d24880f10fc27140a181c2028219ac78b06690ef63c583bc875f1e2c1d740518f1601420a6c78b02990d3e3c5848886971e2c54d400f8f16003a112c78b04490c563c587e4857f1e2c66042b98f161a02146c78b1bc909fe3c58b7084a71e2c69b419f8f163bd2084c78b16d5033e3c580ce806b1e2c01a4091923624142bd80910a2a18346f08115107e2382048c10900b615ec5108a530362067c328860d030e3a1c048836d04da0c544d2419f8dd2384450c410982860ae428a857b0c1a1c5c146825307f2119427a819f05c20422129c27f06b2094c2b183db12e6125a146c05b0a0e0a341fc84ce851b14542bd827f0c320a3215cca530572145c50242b98af618346f0883f13490a36283857b134e370c45b427f8af60ae2131c359116107c608a8e3283a30e0426e41c98a560bfa0cfc57b017a232a0c9c5171b9901b6036842280b7246c48f805b032610fc216857b0a2a183437487190e1624640058457142d064e48d805b11ee050c48f8193140214542bd872f0dc21a847398c6f05c20d6462383d90ace0afc0b08427072635fa0c9c57b0a2a1834374800b1231050e0a1891a82eb311c2ac834e8287050c0ba85150af6282430686e90016286a0bac57b09d2145406f860d0dd2267c00589a28287281428b8a250af631b450c412785c202f202dc9191236145c093814302ea016c1ac8193143e112c38d86ed001628520c9c1d100b7145c093814302ea058450e857b171610b465b805b1d5905d62cd85811bce121c0ba81a3169a15fa0a1c2631d42067c1464127832615bc2ba85790afa07242fb82bb04fe379c29b82790286132c09383c703e109fe13f89188573267c6e188b084ff246c28b819307b2247c1ac82b9143e2e5422541c98392098e27c8262840f081c608426384fe07e46d38142839315ec75081c91d42145c131840a857715d41a483cb19fd098e0c9851707b2098c20341d186b2145c6884193832607442cd8d51073e0d2c2c0874283a3064c6d3847714122814274851503a2162415d8a0688ef064c6d3819f057713e413f41ab85ba0cb20cfc57b09163a8428b857b0b6218720c9c19f039e064c0d582bb140627fc4b88519015611da15dc1cf035615ec24582bb12360ae628b82b888ef15ec66d42bb8a2e166c5078975057627bc2bd874d0e1e11dc45a8a85143235d451044778af6370c4d2439589ea19ca161c539196d0aee2bd8b56835715ec291850f08ee06ac50189cd13fe28145038a0107ba145414485950e6106ae28b81ab143a283450a8dcf07b6094a0d5c5170af606ac15c89cf1422282c152828907be2fea15cc3dd04c70d64129c57b188d06ae2bd89d3141e288c50c83dd05121be20c9c19f039e15ec0d58ea1032628244b88a070a32186a0c9c1cf06b615ec0c9848a839f121c29b85108327145c2bd8ea109e2101c30e85d90af60f741ac8cf50bb631d46ac839503260ae415d8d490bd614446b38477091a094c3898b631aae12d429a8e8c83270d644eb89d5032627420d5c57b0a4609e42868ea1035607265048a05140e162428a85a6835715ec245851709e23a841ad857b058618741ac8cf50bb631d42f58d49057218520cfc201039218840d58c6f085a098c2bd848b0a2e073c30783dd06b212642bd819f13a912662bd8c0c83570724310857b0c1212645048971140a281c2c481aa8933072430484990c43167c29b8d2b04f1126628b857b1d42101c24c861d9426284430dc5890b4d12661ac84988a6b1b3429a44998af6303424c81d712ed18561c389d48c130804131852304f215ec245852304f2080430a428d9412281450385150519122e50e8a0d143e373c606440b94260a3450844078a2e0b0e7508a2514460a362c481d18af6169a0e4c20105c207242c0859b1d22148c13c81d104c7280c4e6840b1409074628b8263143a074450642638a2e073c30781d186b215ec3508c0d1ce62e344ea41cf8a2e0b0c4e941c984c60b84100857b0c12187410881cf03a2072430d41d18916173413c41c984c6084424781cf0a2e0d6c2bd8ea109e2101c28485cd03a216142f485db0a5a07244d089cf141e2844505828d08f2325a0e4c57b06b2072451144078bd608b45328a75080e29e230ec2e10c1215ec29182790c2a186e50e8a0d143e18661ac8c0c8c2b145c2d8860f8586273a2d8c5170af60f7408a8cd71d42289451185890b6118262bd8a03139a28140b18515152d177607183d08bb735946ac840718e916c66258a2489ff083c3c780088147028c3b8804d002d0b4e57884ff05a515ee48d856d8ac2157c08a8c608acb14dc33b8e350702372a2a6c4f70f7d14b65098dd11449136621484d88a0310a421f85790ae6107c28082fe82931e2c0a4451d8a8e0c42283c5371c610bfe21f8b0a844f0bfc29d85ee8233046435e822689c734742ba84291c55136e29b87d889b310fc1cc44d78a46175a269ce0d08b9134624385370a16171c3ec44cf89ea1192166c2cd02e113364e181308997121c29185110c56321a264c42d0a4e313a25fc5230a1512ce61f8aa489630a1c65d429d850e0a72257c5f91b6d) (ReplayFast.packedGroup 6 0x117602f89de87a70f4c01085a307c50f4e1e9845d1262081c49f445d87a600844ad444f983228b21e9c021049e2f6a15ec73f0e1e117215ac4e912b5096627488d48403260c716896a836b3abc41641759bea0e5a069c4810d8e113a056c5a30159017e08a87c11706169201dc5190a2e2592010c03b0a5a16ac39b86e7002e0d3406986590042145c5ad81750b82263a010c9a90042263201dc5a3152a13dc01d82b5036a163429685a5002e196439f870f0e6e1a94348858300be1a1c100858d0b4a1cdc348883f0b4e2f6c12c42018a2e20fc7168a2b14662764396817708b9017e00b86590a42120429685830856017c6e4820081a72a5432d8017069a1b9c2d184f70a5a034a15ac52d0b462a5427b80171ba6156c29084810076160c30081b505ba1964267829300be0f4c100c20113d216342d287370b4e1a9434885171c5a28cc15e89d8836b14b42c685a50e6e1b9c2d18a9509ee005c1a6865b01a7034c35181b48497039412142318b82240a0dac6e70dba1c645ed855f07d2261c3198a3281a7062434640ad8cb61a8c27b406b84960c3c0da403b891e168c01d84ad002e19641828213069a2a54767852d092208c412b82b10cb6169439b86e701a634841fd80ad0092013c03540d38bc63754030406b856a32cc6658be7027201040dc8ae916e6076c069806a815b374c2ad835d075e02b2247c4ad002e00ec32c85a3060a0d3454a84810b06156c6e9829309a2168426082b10cee123c6cf8d1e8daf175412144ad802e00ec25686598c5e013c02c44ad952a12043678659095a113a01dc017152a1b3c32d86a3069a14b42d587370dce17d40ba803a8d9f2a542d184f68d9b08745c440638726018a363c4c31b4e19da2d0c5a10671133e30084ce856b0ffc15a452d89be2a52268c521090214b2044c08916ca1dea1e5c4d10796073a362c5371c691b0e767853a8d7b24bc04a88d883a3121c0e846b589be07e474f46a3890214842cf853703a11a8622f81588a7714ec29c80ce8ce323ec47f867111f11a3628c851712f114fe2fd82fb0a7d12b629b8e6b1d6a12b2127c517049d1a1e2cf85230a6e09e43438dc88d17145c4d444ab86b212aa344c13702b11a1e2088c4e8d0b0bf40b6468389be07da33ac5190a2e25fa2fac5190a2e2332249c4eb0925082e2fc85371d6a136c257820b0be90f4e2cf8523090e136c1e982788cd714646cc452d867212a2059c0b31c750d561aa852c8ccf143c284853b173d0cf62bc833d00e119765a48ea3000116be3ed85ae8beb110c1814211842219d406480cd0a760eb42fa417182e206840d185f080d71984035462b951e2eec55c813d183d179607a8bcc8673381419c45978bca392428444ad890e14dc2cf862b09a2142c0578d2a8553229c15488a4891f178c03084ad0f1904fe09f865d153d098e45982631169023e247808e8a83199c6a3414986de34ba05fce0706e9023e0a480bf011a023a27dc0cd1905123605c80bb0a8102fe0a4850309f602fc246406180c2165a0dfc5930bbe06fc3ad406180c20bb44c889c686ab0d543358a428bc7178c340c7a1132d19c627482068cd70d4c1ab8a3886ab0d541ab8a308ccf2bdc1c58d4c815b0e74056412d8b1e04b2246c48d011e37042a043c38a32145c28a897a86bf0f0c62742519de2307209fc251028204fc5d2428385063b4c331417986be20841c58b490002199c0bc8bae8ccf2f041c58bc286c300c41b046639ab62c341c78d768cbb2b0c556465b9cd6031c71a449f8bfe127a001c0030a1519661c084c30ced09961328210811f142c286808f0291192e3438e450651138e4a9893b09c6257a323c0d301b22d5220dc41b15ad03de07b8326883733541c58cd887ab39fc1e78e1b07a900ee5ed893e807300ec01c80008117022c20d46459a5a2224576464388662f7c65b463d8c7a34a2320c8e5024a24ca1d0c4ef074118f6577838b1a5d124e397870706ae124c2b18c468c770bb45f140738b4a1cdc39c871500e518e60468089048118de21f8c588c6b045408788ae8c6702541d441438bf2050a01bc2f9006d18262bb8608859b068416644ff85b613fa053c3b3014d017e02f850a8c6317f43b34225811208920f9c0c903e506a627781a88c5f148c764462d8b822d0a15ccd4b057118262be86091cb918a61ab83551175189666e832681ef057407b89fa8c4736c44674615850e185230ecc191361186e2c5858d136d15c62a389ca81ef057c07b815c818715c406146199b22383a184c287022a0d6418445118a2208ea30ac115199d183e14383368c1310fc1658a8c828b068c0a2408b81161d8c57f458981c632820bac58902e9176e4e2835c8b631a3c34d8dd68b13157c1f440ad885202b226ac1150f210d3e1a784d48af338d40388539073d156623f8b3b0676345a0b1c8f502c6243229ac5190a2e25f2295c5bf01790c7629287ce862f13b453e40b1862e0c7201ec0b10079102e07f840a8a23328411f44e38c92251a26ec1151891133e21485d6896b056c0ae8045808a368224cc115126d125e2bc841e84b3170412c448b987204fc576437d84760df411f44899d1e2bac75844778a2e3a9a225cc191271109e2de8746881703dc16842d385b6387a0e8c1d10359050e221846e81e302e407841219732027a01bc03704fd))) (q (ReplayFast.packedGroup 6 0x136c364843f0a0210a420380b700da136427e869b01620fe42a640b189b20ffc214843f16da1b2420380ff0d36160c05b806d09fa0e0c282850101c6039c0ca8609029a166c637857f023602c41f2841d0de21b642ad834b111a1e1407a46d982f2224234dc43f0852101c36480b700da2db41c1850101c6039c30484d9029a016c265811b07fe1a6c1ad85810afe10740bc44cb87f23a8427881e300e6132a364c43f0d0a17e42148ae4832b2db40a6825f03291a1621f84070852032c5b683b900d90536214843f0bf2101c3648685083e079416e84d70ad618bc17f814d0a0a09dc5b680e31c7d1a162ba83e50d0a17c2364c5f9085239742b786c785ba135a35acd9b1939153e277854e8d47337419441218bfa166c090469b8b360ffa338c3ff09b1198e12d829a8cb738443ae865986a6247225cc5f1046e15fa252cc2709490d1e1a38d93045d0d1e1178da3068d11f60e584a8868f0d1c25441d7918e075c476427384e62272210c2d91c390c762c1831c806b120400481dd03be05ac1ce803486e70dcc23e84b884973a0412543b58a4a09665448e6d0352015476940ff81fe2a8c6dc84208017002c1da82591c9a1962005c3790cb609bc1da865911a2363439b86e704de233400588ce876b0ed432dc2590cb209ec1588a6d07862d6a12cc6590562096413d84e9076a29b427487eb11d9196613d83ab03c6343c1588cac8c6715845a0462f887e0bfc1358a8c8c3f130414c44c7898e2aaa2d8c2870b6220fa028cbbf00a116d62fb859b196e33a42f743e79b2608cc1f3454f8b3a16d21d6c10f11290cd6084833507591446709851089ff0b842f885ef085a149c6fe830f0a9d0f1616e8523041e0b4c27f820317420f142468da90a21061e0878b37035e061a30dc5bd1a09179662285b3188503d607a85e48c170064016835c8997078c4ac88d9099624ba303cedd0651004e28b80130a9d11b623684728b4f171467185a688b7167422d45cb8cb2005a153c593054e37dc391456788fe13bc2ce8d171c2e03341348dc5180d131634886e70532159c67344b783a614b20e8c5231d6a39ac0e843c19bbe33221dac3c1122102ce00c80b28687077c0ee803485af16f41338a5e83fb094c16b40c384d207f41a184c50185090625b83b510b5067e2e585c704f63aac0cf8240818f13bc75240af818e02ba233c663045e119a01fc3db007d02460488dc48bdb130c5ef45e39ae636ea2e4c8d104de242a2dbcae119ee0e2c67940af95e202bc65b45ad819a3b9a2c8cc9519320e2c56045639cfa39d21b0c01b06c114ae416839e84971abc125807c80cb198c0e685ad00c9097612e8af08a3f2234668888e827b2f1c55f813d184912ce5f58a9107162fa224bc8b9118a0dbc461449388662f7c2f6448f877e32da22ec5c91879116e27785b6878309bc46a417b82f631740bd8b4f17690ea63708613075208742a8438388660f041c18345083d064e2df842f0325000e240800288af147c100443d886210f2227c1cb1c2a128a21ec457156a2dea01ec1c100790d4608a8a44830f378c0c34309822a24f2174cc470ac62ea2173c58f057b16444a342ab886216445538d4e846316f411840f5800203d410e8bdc852b224c1ac889484e7075c44642258b8e174c196420b8a2a124a100c5bd157506ce2de81b283b315742af857b19c213ac25941d5811a09ca0d2ce37064d0146028818380662ff20b3c20703a63942093ceb31cd607e2086c5bd0b7e253a06fc4e900e6074c726407381be0084039844e81bf043401080730306037c30f861d147e36240d882bc821b00840398c191475037e0c1851700e6081c01081a503aa187c06f82b5021a049c2df894c824f18346f084e51482024c2478127040104362fc85a3087e136c75040df8306008403981a503aa145c30f81d901be16fc51e8183004201cc28b81a503aa187c0ec816701be1704304802100e6186c2d2873d0c261cdc348845d021a361410041d980e600844d841d5804201cc1038a4d0bf207542728a4b0126136c2478989087e0b842958a4883ab00840398517058e045451d41a58a2e2d820c1c207004201cc0c184ed13dd060e010820700e6017c4f9416797b6178c522410d80b218bc33c84050f3a089400d81a102de315c1bf843d0736125a049c507041501ce274807311c616342d287370d2238b4492407389d2146c0868bad03aa076468682070b460ac45ed8073058e0d641a8829511ca163406f85a50b7e170452887350d360aac04988fb126e24fc49a88cf0bf210a4291847a821b081c46f820706122422049c58d0b4a1d04360873f0e1e1cf430987370d22193c08681b105e237ec305860705d20b9c72081670306024c36481a5076e116a039c0730aae15545d443098a360c22314c5bd0c19098e31482628c030a1c2de8df28bc70454163c2c70aaa158443b44cb83ae02545b343d38bf232aa053c19b014d0f2e2df8d86835b132c0d6422581c20892103c3d300420f2c10345cd9946313a1e5c5fb0b463a8435a859f0a6e121c73585ef0796142c2e6883a840f081c1e98021049e12bc5ad85c10ce112be16e85fb05f212ba2d0c51501a113461468328895f083c10186de840f12bc68688cd040e233a260c28705122372257c021089512b617c82d90bf60ca2247c537095d) (q (ReplayFast.packedGroup 6 0x215c41582ad108a0aac22b851b0f7600bc42741878106020408a84730ca21ba41f78e1102ff1964418411184e60a2c0418081035e04440bf86510dd238440c387dc8517020c04081850fcd09ce49b8081030e1f5a0c0c181100a097e2de825f0fee020c0408b7c84bf145c3fa41818302020c040822588da2af20c0cabd0d521b841b4882a82b71b8c638413d827a056c43480830102214c08a8c8908e5056e2cd8083010e0e9412f815b0302046c3e68d1d194a02fc2098411176506060ad808301022af4355865508e606043b5415b874a020c0408139044a056a12fc3a5010602040c382250eca056e12f8abd0fee04542398def02b5097e04180810d5619542398794844b166c04180871622347465282ad0826104408d876b022a2eca0adc2ad16221fdc70887fa827b020c0408123926e04542398c8910bd03de2d7813c805700640158ecf0ba2079c31c409d8a1637ac2874095922a06c44aa405986ee09ca012c123004a0ab404e829510e21bbc34c8377023620fc30f829b11c60b640e980f702b6000404a8059118d03de01282ad0bfe3afc07b840a813b0a541bb811b0c822e8c75f81350816006c05b809c82b71abc4f641498b2a16644774123804a0ab414a89330226239c493883f0d2e1bb432d410f8a2e06ca085c5bd066d03de75f86a300360a2a05fc10f1155011624384c31b4e1422012c5ff1b5e02fc01280450216137c41f86950d1e184c6c78be30c760b84294854b0aa2146428b826d12da0c9205fc10b008a056c05f849f1c2a238408d880711cd00966d6849f0216097c0ad8e15017e03dc0228149118634e45f880771d36009207bc91d052a049461d8e9b17e102fe05f80f706ea0f3c69c40f782b6035405f8dad044a11741918ca51cfe387445f40bf82b6042c05f811b17e102fe2ff80f7058a02fc2ea812284bf36b4479415b8bfe36bc24f815b09e9057e6b88d6307162c4a0adc49f02be056c03c801682b717fc6d6849f02be16e42b9815b1cb20c8c210832c82bf05b431e8b591a71056e11284a8808b127c0af8953093e251c6d6849f0216057c12f815b145234e45f88b59008a18f212fc49f069a057c6d684e282bf042c24f858102be144c28b8a2f135e14d416e84cf060628da0afc10b093e36b412f85bd02be097c2de82d50c1e26e216ac5bd1789097e52789c1198e291a0afcd5f136503de2ff85b90ae6127c6d78ccd08de04cc2ea80f7024607fc12f415b886234e453f8d4082170454085893282470354196410b822a36b449f85ff02460c9c091811502160eb417682f70bfe16e42bb815b02be0cb453580e50f4e0c8416a42ed9b5a17fc56f815a82470fb408a810b050e0eb42ea82d911f60bb40ad82c50246178449b43ed822a23921f2c4c30773025c65b425f895213d212ec25f04b90e5e322816c872b233413789068007120425f8003091a14421c3c477070700840a6cde1193d01b623f84ef0a7e0534253806d0ab6390a1bbc1130759098e40d810f04c509c6012829481cf16f438c87590d72183434f82eb0c360c4c13880e6852b1e141aa889d1126146c44a829507d90dce275816c86ab224c1aa83771146002c44c85bf06e50dde44985bd06e7225c44a803f02d90d561fe83731136225c1aa837709de119410088a286ef226c44b8355113e10f4451864302da0f341b78d6a86e7145c44943559142224c01081d30a2e1024450434b91de185449d43038eda20fa017cecf005d0a8e2ca8372828b0d4c32440c788fe031a046c14505450226046808885ff15cc2cb42df89c20e1a069c0d303f1087e28c821e811f121c04742c58bfa07961fc8e7508de02fc6d084b500361c7a0c0c10f030107262778d52832b0f3469d416d91c20a1c2bd891b066e145c48c41698a2e169a0abc5071d761b1207fc58d06e20bac0e980fe829b159c1da8d9281ff14b430840fd8c1a0fb46f0834d1aaa0a6a07cca850c6103d6147837c81cf0a1c62f8b3d0636375c1db81910c4d02c6240800902d60d2a036c59d09de1564253405b8b061fb2017c0350b95002e00585f9087e136a005c0b109b2002c0178b96801702c421f8b6d08522e64017800b072a166c63785f90a423194162809e801703d4058843f16da01b4214842309fa002c0f28b9d09b231bc5cc80cf01c6397407383f90a0216042cd84cd001e0b84321802f01f20db402d84df0b661bc428f405b8cf60ddc0bc805a81f302c421f8b6d1732166c01785f9013d02c65b68b9903ca03d45b68671001600bc07c85751cba29ac05840f983ca2db43388429001601b4017843f0bf217c431780cf01ce0c0c64d8137192102c6158815701ce14ea036c43f08520ee41df81c880172db407a83bf023613641fc800b01ea2db43998429087e00bc07c85f915ca095c5458b9901d2005c039806d0a0a13c4750835509fa08e453982de801703d45b68733085200bc30484d903ca17e40b4800f06da002c2b785751a6a046c1fc80fd0161002e2808609001616042cd857e801717e421480f5087e107c27e8b6d0e6607940b4800f06da00bc28080f9072e002a07ac43f005e14042fc8cb705fe17cc2ba8e5d160a38d425f800a8163005c005402f8d0a053421f84070bf210a426c8b6d016232dc31b85cd0be60bf401b816d01c600bc57a8e3509960ffa058c43f0bf2) (ReplayFast.packedGroup 6 0xac16e823f0b12010c141816c822f0b742fd80131a8617c408b8445088e1342126cca71d1e263207bc0f7052908f62928481041e1efc038419598be2cf41db82eb050e1b0434c861706220c4c6538dd701ba06440ca421f8902087a04fc59b0bee32dc04f823d0d850906277859d0c6108f6071836c844b120421b87bd0b6908862528eba843f0b6c2c1820f06fe00245e4852a83f3017c4ec41ef9d02213425441eb8b4e15542b08e7082eb160c0ba41d99ba6156c14940e798ee31cc1c58ab6806b00d407341a3806a09020cec0351a15029e01a80a6832b00d43134187806a1132095c0350255005601a8014830b00d466f4181806a388a0bfcd27094232e20b2c44106690536306814d00c5056e22d85c71cd9055e0d081a318dd054e2d98644827b166c2218133055e16cc07c412f928223a40978934801f003c15f412f89aa38b2091c16d06ae145427581d905d104460128b768147170c3194087836a0e7a041c113098900ae18c82fd0bf61b1c2918277005609fc29d84bf0a1a15cc1af402989ee3a92000c16f0052167c2cd800100260f144a4893d022a38cc708899501032fb437740138002081c0e985850b521cdc348808101061cf430986e70bf60ca413682231052004a041c2070bf615dc04140818002081c0e9859b0bf6167c2c285771d420204041c31f04460ca2040c40906620982000c0010b3e081c0e981e3062e15ac2fd80810b0a020c0434081810217ca043c5fb0a4e0672042cb5b010739bc01d40018b361e5c2cf800112b9020629086770822175a000c675056623c446c828702ca256435e80a3127a0c2419b800102a62972009c0131d1e096a009c013135638444d4407f91e2139447740638a2e005c54a834d09be1ee40318c36806b01fc39b811101061dfc2c685a509be13a427287a5090e020456580850a5a12940ab87af006a1dfc03f80850102020c3ac8c5f0a4e0bcc3bc40858102044401a877f00fe1cdc2c685a509ca1e9427480830eb21f142838e311952221a040c1110efe01fc39b858d0b4a13a40918111006a1dfc0408085043e0e0c33f4083825e1e0c03f87370d3a044401a80830b1a389c2d281eb09be1ebc0fc84e50f49020e03f87370222020c04385a48107021404183e103a6044429684e90fd104be03f87370222097c74a8083010a00d40888587058201fc35c85471d61048e6c6886280df00bc037407f827a074c348864f194e01fa01ac111006a1634043c58b0fb900d608880350b5101fe041808108e61f5a01ac1230e6e04440b386dd010e020401a8603107900d60ad8737025e1a4403f85cb006a074c68c806e825f1a9455e864f010602040974003841e000a0adc11102ce056c3e287b300421cdc3488c9e82b71cdc33e8519010a020411081d3027b01cc088412f88e61fda091c7d102220204042812f0f6e048c28c8813070619fc11081d3004104be3e88111025e204c1c186a702fe20240178387101d04be06f8110824702040428122822304bc0888786825f056c3bc8081010a04f4097865282b7020c043813d0ca219346f086f70302056c4248115107e1f820c0c2ef081a0f7c422413d827a1e520adc111010602040ca815b101611cc08a824c82b706041d287ab02b617dc0ca81850b02020c04382f10362194432a8de10d7e38b418982e118de1fdc23d84130822316a0c0c15b00160654041808103021a5c32a81868303002c716893682b706540ad8111103207bc0c0887e83df0bc43288de11c5a215a0cac15b032a044440c818110fe0bc432888570dd20454708886c830306140ad880505b606043d5419580161f9c08887d10fae0bc408a86510dd238443ee4185830a020c04081950016089449b419582b6020c040822510ad06160c282f10c9a39cc55e41858222020c040819482b7061408885bd02b620220c2c083010a0614178864d1ce61b2c32986e10cae16f404380810c06026c3fa802f1079061629187ab0b0204440418081030a20442fe842908f61fbc0cacabd0d561954239880a830b148c2de87ab030a0b6c0178195107221e428d808701021cbc37083a706b224da0cac42918c906160c2825e830f11cc49b41858106021436586ab0caa39cc2de808108e60a94415418188520e94632415b82b60da20bfcabd0fdd023e0478008828b022c0b6412f825e087a088c1110f5600941fc80830102061c3b581850fad04f6041808108e5048e0f78cfb0cfd044608881230f5604f40a2817f0ed605fc04388450d6a1f5a0bfc08701060bbc37e86e10df61ba40408d610c061da20a2c859027a1dcc42488710dde1a6463487e0827b0ab409e8859103e21240a28b110ffa2af435386e91ade20d20a2c849103e216443a8145106904f615685ff0106021c09e87010d5a2af40c08b1108920654422817f0dc9065621782ad0329060609e86fb0dea1ba43fb87fb0fe60f742178ce1102a1ffc22d87a4827b020c04382ef1b022112091c1110106021c43e886f10be0f7c09183a5081a329438088fd0d5a2af2091c85f07be020c043840d0e021ab455e88fd02461f9c2cd8b111a3a0ab4216823d0eed048e43f87e710be164c2e88083010e0f7c21a840f0df61ba437a83f5104624dc1b78dd517f21e941a68a8910f104460418081027a1eac091811103020b642ff81870ed6)))) (q (q (ReplayFast.packedGroup 6 0x12e2cd85fd009608e4124804f00ca32dc02d83bf08e1016e0ea804b049208e4027805b01150196005844302c9013e02780250126013c23280250172012c12482390016166c2fe84f50a4a07ac2da8503002e07646e9821e809f013c1fc80b7009608e4005859b01d6118c54682cd010a16cc54a835b00c9021608d8cb70472166c281821100d71bc414a406582361e7c055865c809f0fe405d804b0492002c2cd884d00f6007c1cf8523038609e400b84f50c61012e02784651b5a009403585d10baa08ec0ea8075027a012c04584410265012e02780251b5a0754035846500ea04f42e885d50476010c042859b0132012c0328af1014a04dc08081030a0606da052c1d500d61744021804f010a00946d6846500ea0264025800480cb11946d68025014a0012025cdad0086166c02580fb00c902966d6859b046e01960b680a500c9022e06781090c7d01d6021859b01c61ccc2308a8d196e01d400240858bfa03142a7835b0bba01160b68465001601140e6404f80d61744234808b07f205b408d80430b3617f42498013009e08641ad8dd3090602dc09b85b3010a001c3c2408b80d6117c6f3406b80d60fe435785fd015e0f4c23884410116013c1ad8dd30a4a120c09b85b3000e0a52045c16d00262dbc08d859b0116031c06ec0ab052a0ddc2d78bc08117005c04540af88c6038c24783d0811705b427a8493011501ae0ea800b0b360e642218441015e17f406e806b02d9039e09b800481bb0b6c0f940af819e038c73a406b8bfa01ac0fa847480d704440ea859b073211040488465004a02bc2fe800b02e2010c09c844309be36b41098455039a106c71c80e3066a033c0b1814701ce16442db818b037a052c12280dd00d61504135815f034617945808d6919860ec40c241638016039c2c885b702c6052c0de818b01ba0c3c2a0826b02be068c0bb8c0280d7063c03542498ba21b5a11fc6431b160f9211ac00b025d034e0698d12810f034c043422d81a6176a115c0d30971030e06980c280cb034c032422381a6178a048c0d30121014606980508443034c26b421f81a60ce2108c0d3099902d606980b48417034c5e441f981a63a62052c0d3014907ae069847a83bb034c1eb41cf81a608d20e2c0d31c09070e0698dc8836f034c2bf41b581a60e0404b8345097a0b240e740158b9e00520a6c14d0c39065e01282ae832b0f3469640a98a2a16f405440db89ce05b2056c2e501b63102054c0a90159061e60c890883032a440b3ce7d17dd054e105816c829b05343f88908829b053401382b5004e0a7406f8351029b05340a982eb0ae1054e6ee80df0d8216f46f4892a829b037c2c685a50e7216f4359892a822f0a6434786911b1e1ae428e85de81e712242a3870c81b7161c1838c351be218442978041042a31ea06bc38d02d9034e06985830b0213e406b80ab14e5035e2c1835a81a7160c2c083e28163371c2a28370815b1c642e287590329000e16d80028153171434c87190eb21a742c784790ec2317c41f82eb0d622cf4712861b01e614cc298813b07e2061a04ec0bd1b6619aa01ac0db006902162d98bee80ff046c65a826317a1009e05480d3004e1b3c0e9808501a61b3c0e985a310520a2403f8c12804f009c010828f043e00ea013c48100421484767858301a6035c03880ad152a12942518c2b03a60d340588253083215fc1ec85a90e6e1b9c1f4809d004d035e069820f0a4212042d186cf09ee0882069c0210aca02a606f844a811b0a7c00a403b80e6074c414803b0811009e73781eb0a32259a010c027011a161401085a90e6e1a4406f89b1194e074c0394021804e02342c285a90e6e1a4401081d3194e1a2c204409d89ca13b4508408d9832009a02bc5730aee10142f38436804f009c02b859b11e224bc02fc5170299015e02b85610b36252408a8c5080af166c49e4027804e166c4ac40278b36167c4ae8949127a015c497401382a6022a000c02b000201cc0ee85fb05ba004c013864b01a5009e01580010b4613dc009805f004e149433d8583090207dc3df833d03b2045a013c02b0bf600042d184f700e60b74009832904ee009c19e81f6810b20a446e405f895e0006000802b0b06004c2fd802100be14842408667057606d46dd82110af1017e015802100be17ec2c180130a4210ac3ef405f800217ec17c85ef1a3a2c44015858305b2004c2d18443011a2be40e2857d052214843928e99026e02a435082b2800300ac2fd85770042017c16c82f915f20214303801b0001017e0158013013a007c02f8578813b00ac0108573002614846c98ebb0139017e0158021002617ec5cf81c304ca0bec290805e810b3aec195405f85fe17ca02dc3d107a500f6146827708860c52009c013005701cc0e98167081220a428b89ac8027002c2d183fb0042004c26f81d30b561cdc348805f1d1e07ac3468517005e07e2009c02b0a4214b40e9868300aa0d342c18127007a0b6417c81b7095e004c689403d88322f5c3fc8254805729dc54a81d3010a2a5424085210b0617ec10982dd00b61214343802f007a00ac111822b065212042528ecf075e160c17e80d718fa105436d8117845a19da06bcd1b1722035c672824900ba12042528ecf075e07dc2c1830d03b20ef411685e91afa35ec1db8197030100ae2c18a950a42120401784a5022e) (q (ReplayFast.packedGroup 6 0xdac0b6408b871605b2044c38902d9021e1c7816c80ff0dbc0b64077880610aa03ac40308a501ce212812e80e30e6c097406d873a04ba035c445025d0196214812e80071484001405b82360b5a02cc11508b1014e17588e680a30b6c07a400180022562025c001012901260008308808b00044ae403f80021af201ec001075500ee0008960806f00044ee403380022652018c00113c500be0008900805b0004497402b80022522013c00111e1008e000893c803f329c74786628033329c7478962802f06dc1bf800906920b6c004820f0415004e233816c8003004c00b8001098205b403984ed03a60a5c737869907ee23ca00bc03b0026000410381d3005600644718517002e23ca00cce6f09be08f200bc5bd002e0d944724017870618a2009c1870026005c01380230032007a011c10d005e08c200fcc19127d006606f85870032007c46e80ad096e03ca00fc4810b9610dc004802f03a637b4471868302d100661c180ff0eb6317c2a280348027006400b84810b460ac413d8013118e09bc28c8a6d11ca045416384df01f9004e13d80270026188c07f893e80270a1c00f88db05d60454009401f850e09bc28c8a6d066d006646f88c9050e146401389090216245a00bc0df0299004e2c3811710ed002e1a9816c800b00140b68023002e00b4009802d002e001400584410886008c1fc80190866025c5b78033003e31ac0f081c901b900b600283f90d5e008c03d8be50036016c0bd4017800a0fe400b400b800a0fe40058017909a105c011811b01ed002e00283f9004605b42cd85fd0016005c00980450925005e7408016801700141fc8cb7004605b400c81e3001616cc2f6864500d22f940c0805900fd002e00283f9196e166c011816d001617f43188d1d02e200c4016801280630f24048402d82361abc0bd4023804600141fc811a804700141fc800b0046021409785bf0a32305c6af88e4804700141fc80190016082401b81d300462e9c15440238b360064011800508c62a3465b803107f20824016803703a6002c0978cdd0b7e04fc315854914c100de00c800507f2008c01e8a95006d00f600283f9005a166c2318a8d004633740b6829509d604fa01bc8a9131224e4258896a805b008c33987030009008e0028463196e0fe42d985ed004600b2018c3bf01d200dc0fd402d82da39f404284b28047166c00284630b662a341fc807700460d7400283f90b66118c2cd8a8d00360a544fd8006804701dc2cd81c5046e01aa002c59b0bfa00946d68465007a008c018833f068200b43aa803f08c2014c1158004807f00f401681110eaa008c0188143026e014c0ac402d804600c46d68025007a04f4005816f0032014c3b882d08047008c01e8dad004a006401f813d06ba1dc4024802c807f00f4232859b007e110c0258137103a04041b0849b036d012e01e81110eaa32c40ac403f807a1d542328dad004a166c54681210602374c65880e6804700f4232802306760ee201ecdad032e119401e8af100a214dc27a403d80e2119400c85fd007a00fc2f584c308de13d42e88346807f0eec232859b0bfa32dc0368492807b01c46d6832f02da012c01e80250032002c09785bf0296022403285c9119a00fc31140658096052c01e84651b5a00942cd808701c601d41cc8065011616dc10a8cbe8117022c1c585b7042a330a045cac7042a2b82043c14b010e2b1c10e8a86810f2e141c586cd198501c602584651b5a009409e8133009e025c018823f0d1101b60da8090809736b4005804b1b4207a4021801b00d9016e005805a80db0b4402dc15702dd012e01e8cc51b5a119400c802500a20de4099842d00163a2426f812f0b7e0f0c02582d102c2027467883ca80a300f400b404b829e2f9201ec4650032166c1198d9303c6128401e806d009e07e42008e74807b00f400c846503c605b425085fd0a9e364c119800b03fe08bc5cc816f0c0a05e201ec0190016166c02683e701a5006600c803d08ca012c5788cb71c3201440c1809708d613d2028c05b009632dc23080190bfa06641148e348097016c00c800b0b3617f41df808b08c2012c292819903d608a404380708097006455481830016166c0258db500a1012e00c803d1b5a11940458443155204dc02580250009022e01e84650116379c27a408b807a016c6d6859b151a0cbc0128b99013d016e02d803d003211940368183012e203465b408586ee1e12036c5fd0a9e190a02dc03d0096013c00c8055007a119425081e70016166c111404f839a05b2025c019007a1194005859b008e07fc73a813305ea010c11181e7093a01e40ba836d0e5205ea01ec01907f23a0401e846900960c741fc811b082e0abc378835480970d6c1fc803d0bfa002c00c8469039e046c5cc8aa9015605bc32e404580da090201ec3f9023603dc1fc8416803300f41fc804b0032038413b80bb016e01146e2803118d6002c0b78d330b661e9a022c03d02da012c00c83f901d2039405b80131ba6047409b80f6807b012c00c80e101d2039405d80b705ea00b43218e69008900b60b68e75039a374c12b8c5702f50066025825d0032009414040198096006422f82c30ba2175431c825d0b360c5475580ce803300642fe80c1019611040078470803305b41fc803d003200b40598dc506ba0f44009403d84ba166c067803d1d55) (ReplayFast.packedGroup 6 0x3c4884081801e242203dc00f120d01de00789f080e3003c182406d801e27e2035c4ef000101a6007827a80cf003c4874063801e244a02fc5b30001016e2dc800080af003c464404b801e262a024c00f055d00fe00783c0807b02c418d402b801e242a00dc00f1325005e000800f0036005c69683c7079232dc27d804a802f005c00d80bb1cb22bb40e98367018a022c1cb817f14cd006e0248017003600ac1c28d2d007a0e5c25080c48037005c00d8d3914ce060c6e2839702a2010c5f7803f16f101260008017003634e40e083f91c86391406480cd04d22bc4228804a807b010c0248b78802f00f4538801700c6249a00bc001007a056c02d8525003634e41fc8057126e254c03f80171a5a0d3423e405794e2015c49d83db013e24b202dc001001e006c69c83f904f634042e488d300ae235c137891280af000403f843d1a5a190c01b404b972600da024cd39003605445f7803f82fa322a00dc295003600fc576401b82722f9403d807d17de006c05b813100e100fe6458069027205042458e9b17dd00ee00581891bfe221201bc0011262252c49f800b1baa1bac38386d50dc2184c01b895b0a42120428b83a300120e4c4af85090b3a13bc54485590cf6129476980c2806f003c000800b122e146c01d895f090e0dcc01b83a31b0a0254293839311b60d9c21b81ac806f14541b9854a8053145c28a89ac804b24cc0128029001e242449b81a711c900ce000800f05b617dc2cd820f0a46089c08f4029801e00040128937127e24240d881c709a6188c47282e105c631bc10188fa804b0004002893f11ca0094000800f12120bac2de8939048224ec5f18d8f054a2492012c00f121202a4472400f800200a400788e5055a0a5401289370c82019a012c0010052003c15680250b660264019835b023602ac49c837317fd00ce0008099004a003c2d982ad00660b74292824b006e046c22781dd016500ce00080290d1a0264002893f0c022392014c0330052044c000800f055a0a52019c001001e0ab40198113052900ce60b80010a2a145c012800f0b660ab40198287199e0d3401f81f7117900fe000800f004a16cc28b851500660a1c667834d096207dc51a40338002003c01285b3135a2a545ea81f6801f00fc042800f007e046c0198167008a2fac052807f069501165ac8bee801f24cc0198947007e021414a800f00b6020c02288d10a32305a022c75900020b7400785ff12962a9c5f1403f8066003c01f89471296036c0d98517124d00fe019800f007e01245d58081009500fe000804b012e00fc022404b8002025c47588e70066003c47288f311de0524218807f18a62eaa024c93b087a24fa022ccc7126d00ce00780450a2a00cc091893f040224ca019c001008a1454007803f009208c40258049006600fc08d8bee809301140078049127e23cc44086148093000401f80450a2a16f4024804b812e250c0dd89368093000401f80450742046c024888106b62fa2024c001052a046c16c803f0bfe18943208b9a808b00041d0800f12b624e42de8115128a093c0dd403f81321262019c0010066025c73e811b013200fc0608b5907761674048403f800200cc0128469001e03c41ad8b9906160c7474940338002003c2ff83cf034a0f5416e82510645003e02f8001001e00fc33984df004a29c40198515127204545f7811b1b16054427a83e506c60e5a007cb11008a012429286f3001e2c44025811511f5003e00082dd0f2e0bf42ff800f0355012e00083a10ce6166c0128bef023605d40a8849b03960e5a024c001008a00fc33984df1622166c02f8a710066144c28c804b12dd0116000803f0ce6137c2e080330a320114024805700bf000400283cc80af0004289859b1302012e240811502ea2fba024c0010ce6137c01f85c10066144c58880050bfe0b740cc86f30f2e0bf40d5828d00ee01aa022c0010ce6137c01f85c10066146428983a1162217fc21d804500920b743798797035601ac17e828c809307c44c2404580020e84321800500fe0652019c0010b3600ca01fc001000a2c4447e8937022a33ac34b86ed07d60f6c4a1403d86b602ac693403b89c2041201bc3b5000100ce61b84c91b9900c6043808915fd00b66b6808b161d00ae000859d09de116c2ac8e52804f24444a888ed0d26256a011caef1a52022c6974001804600ac00083db005a009c26e402f822a15b460b40298abe158463040278b7a00ea00bcdd50da20022000c02d00020124626400980fe036c04a4001800200bc0168009095a3bc4050803f004e02bc2df8235183a296a004c27b001200b41588a6d0b8a1a6402b8026801309b4256803c800300242df80310a0e00b42e28699002e000402284790e5e21ac01440318062002401b85bf0a46012c000805f0065012e2df8359015a1ee413e804480531c1c309849506f6154a004c235001200bc2838ea109e612bc158804b191d00260178ecf09020024283816b00da00a2037c48100de02e400440c59a7a035c57640c1814a2fa205cc06d04a502ce54c8c1501ae3002057c5c50d32015e024883e802f015c2408017050a172a016c517005902b61ac82de80530d0c01440a59522022c5f5409f8a2e002c6234099810a012404bc3f9004901c661c813b1915019e0d7806680d714e4038806b040902561c8816c8127))) (q (ReplayFast.packedGroup 6 0x4003800f000200bc49b4007804a001c3328926800f00ec01240058006010c26f800500d2001c04388c714de0272003c037000a000c2de84df010e231c003866b00d60122002c0050006010c2de85bf0aba170401b878111ba028c01988ed03be01ba002c00309be001401b800701e6149c61b851711c5001600184df000a001e2d088ec800b000c03584df11de043c4714003802a16f400281d30006001c28a8519001a23b401088c6801b00542de800503a6001c28a8003007a00340108082801b015c0068ca6800f0d9401240038026005400281d30b7a001c00b8003004a17d41b240178026001400381e31552148c107803f01620db4028804d059e3b140474013802a00140e985bd002617143168699194e2372009c015000a074c28a8517002600a401e80768027004c28b8023000a074c00b801b0499004e0118013002a00140e985bd000e078c1198d93167e007c013851900321a3c00d8d8f011211fc25281e103820d3c29389690bbd009e2e2862d0d32329c00c80bd0095007e2de85130e321d6406e801e8047031c00a401b8d1e363c00a8be3000e01c400d82bd0bbd006e3478d8f002a2f8c2de86990b8a1a4435c809b000a149c2a185451a120c4400d8e3500d9007e5f182e7128e03e46fc4013802a00140e9801d000e03a40448585004e01940098023003e1a3c6c78df917c6013a009c0270026007407485770112001400380030061009e009801d0116005400281d3000e009c16d8220804f03a42c280990046022c00f868f1b1e27f46fc402381d215cc2de80ab00c2007c34b869906ca1bb404d8dd50a26306c05c4013800a074c009801f0d3200542de85f50b89004e0118005003a078c07480891b26004c75d8007019a31fc71a4023800a007407480891b26004c75d8b3f03c615cc04c808b057207f42e985d514d618140b984a28027011c02a80128043001400bc1df0a4a029476980c2800b00542de8a95000a008c00b8515178a020417588e4802f020c17588ec800b2a5400e800501d2093c2c280150b7a009430684271bc238b40224005802e001c00a88eb126e04542de8d5f0a2a2a540024017804a005408a80170056331c0434017822a00b434988e6802b001c01b400983720052003c001000e005c004894512a2064c49540098b7e14540a98937042e24ca003c039002e0004003802b00ce10bc6bc800b00f5001e00e8001002e00e41ee85bf0142001c1e680210a4a038406580270cde1bac37486d508ee0022010c001012200842fa8c470e5e002c309892901d613fc6ce4039802e000449b89330326249200bc0a1003a001c00083cd0072005c2ad860b06b6008454a805503c201bc11640398042032c1c08039016a014c165862080a7032c01c8dc5068a0e0403985d1024d013e21a8946808b0114294852711de021c2ec804f03ae01a40f1807101ae231c1378cae809f02240e840458a5216f42938045137a38c40eb896b136214641b240458a4e0dcc02240498a5223ba022c5150b7a01140eb80d0808b176401fc20d0a460b6c10782d3007e0df2003c155000d010e02f8006807314f41e380a88027026400940318cf210141078aa9034207b200ec049000d005e003804f00be0512003c01d0062001c09a8b99002d00c604c80fa800f001c07d402d83620162003c01d01320a5400e8099023600b40188b9b0116033c0008007007200941ad8be9110223b201cc12500560bac01b40078062007404c811b00022f9c00380ad00f900c600e8099010900b600e8099010a007404c811b02ce007404c811b005a2f9c0008bbd019a0e145f58b9b01822a44378801701b2125c23181f517e600e41f9802b128e22b42d88093014d00b600e80990236000401680450002007404c802d02362e6c0b38a9117d6030400b846303ea2fcc3788bbd0c8e0fcc1d98497005622b409585b0805b099c05f82eb0191008e029802a803b03ec00b801d08c2008c0698aa30061007600e806901ca00b4681804300fe235c137806280870074078402d803a005c03480e516b200b40788cfc805b005c0728b591a6203d407b4023802e1184073401d81ca02bc0118043003a03ec045809f00b613d42b9852503de038c03282491cb207fc05b80bb00ea04ca00ec0db00f2035402d80970ae6007427a402381ca037c00b8b59004613d4083849b018a039400b8b590046037c27a81f50942041c057824305b601c401640df813e03ea06dc0db01bd0396044805b011603ea06fc0e500f2010c06f40fb879a005a07cc0370862254a07bc0af006d03d6216843500ca022c237403182ba09c2016c0d71a41009e018802c801324b40048926801f145c4944005801e009a000c0050001027604e800081e7003c11280008147028c00040f1801e1722075c00f072903a607c800081cf0b1400040e383ca0002070c2590001037e007819e81bb159c00040db801e16b206bc00f0c31034e2b18000819f116c00040cd801e13ea030c00f00c1032e32180008193003c31a40c7801e3642062c00f0541030e0d480008173003c12340b3801e0de2058c00f1cbd02be6d68000815b003c6ef40ab801e1a02054ccb700010296544800081431194000409f8b76000204cc3f90001025e6d78000812317dc000408b8bfa0002044c59d0001021e00788de8107) (q (ReplayFast.packedGroup 4 0x74c00180090106145419b400989be01ac03180090b96031a004c07b0a2e04b2003c0370b7a00740028003000e0024006800f11da01ac4778be31b1e0a94471400f91ca00dc2de84df0922145402284270aae22045d4400d806e16f40e984df018e0c3c006804511da1454395400d806e16f426f806b11de14a42e5866b118d00260018005003a001c01b81d309be00244778529056e046406388c7001a172c476400d91ca00dc2de84df0956238a004c003000a007400388e500d6048c4764007806e16f409c84df050e164c17580070626086c15b80ed0d721aec35b805d0d221a7c3698d8f107e1ac462f8041033603bc297800900220fc41f9856906660252003c2eb050e16f409c84df017a00d428a8007001a003c0df8dd70a8a32f2007c51505d606e4007854510aa0c4433486b90cc21a440ed8041107d003e0c882eb0b26177c53487590eb6067476186910d3e10e4336883f098e1ac2006c2eb0a5212ec5f1805d03721d643ad86910d3e1c7441f86b1008203bc0ed808d0cbe0a8c13a40078a2a0bac1438b750e460a9c62a85450eb21d6c02e81b9031a1a4438e883f008203bc0ed808d0cbe392c71e812905463b02002c005000200dc01e8081000200dc2de8005050e003419b40018002001c006c51700f5001e01780808003) (ReplayFast.packedGroup 1 0x1000a000c26f80370b7a001c04080090166015c035851900c614a403d800b07521cba004c037010e0a1c04085bd000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23132 : (runProg 6 (evenMask 217) (s23132,get4 s23132 0) p23132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h40 h44 h46 h56 h64 h80 h84 h90 h91 h100 h102 h106 h107 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23132 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4402,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R (R (R Z5654 u100 100) u102 102) u107 107),Z1023,Z1023⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z7153 u40 40),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4672,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6718,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7417 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3531⟩,⟨⟨(R u65 Z427 65),(R (R Z5113 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1595,(R Z6865 u44 44),Z1595,Z1595⟩,⟨(R u117 Z2757 117),(R (R Z7692 u28 28) u40 40),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3741⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R (R Z5268 u106 106) u107 107),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R Z1814 u100 100),Z7010,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4486 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1101 u30 30),(R Z5687 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2344 u125 125),(R (R Z7192 u28 28) u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3355⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4766 u20 20) u84 84),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1358,Z6751,Z1358,Z1358⟩,⟨Z2602,(R Z7476 u80 80),Z2602,Z2602⟩,Z3579⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z5133 u20 20) u84 84) u100 100),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1650,Z6890,Z1650,Z1650⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7737 u28 28) u44 44),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3821⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5444 u91 91) u100 100) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1931,(R Z7048 u40 40),Z1931,Z1931⟩,(R (R Z3069 u91 91) u107 107),(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4536 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,(R Z5774 u106 106),Z1127,Z1127⟩,⟨Z2435,(R Z7267 u40 40),Z2435,Z2435⟩,Z3441⟩,⟨⟨(R u71 Z326 71),(R Z4867 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1471 u30 30),(R (R Z6789 u44 44) u80 80),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2644,Z7546,Z2644,Z2644⟩,Z3619⟩,⟨⟨Z557,(R (R (R Z5157 u20 20) u84 84) u107 107),Z557,Z557⟩,⟨(R u65 Z1695 65),Z6920,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2876 u120 120),(R (R Z7763 u28 28) u44 44),(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3864⟩,⟨⟨(R u65 Z840 65),(R Z5502 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2016 71),(R Z7074 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z3131 57) 62),Z4224⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4596 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),Z6138,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2482,Z7308,Z2482,Z2482⟩,Z3489⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5090 u20 20) u84 84) u91 91) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,(R Z6825 u44 44),Z1553,Z1553⟩,⟨(R u56 Z2667 56),(R (R Z7623 u40 40) u44 44),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3675⟩,⟨⟨Z599,(R (R Z5192 u20 20) u84 84),Z599,Z599⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6942 u44 44) u80 80),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u57 Z2944 57),(R Z7813 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z3939 u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5546 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2097 57),(R Z7113 u40 40),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3234 u64 64),(R Z4339 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4427 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1049 u53 53),(R (R Z5661 u100 100) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2316 u46 46),(R Z7159 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3322⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4706,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6732,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2547 121),(R (R Z7447 u28 28) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3547⟩,⟨⟨Z436,(R (R (R Z5117 u20 20) u84 84) u106 106),Z436,Z436⟩,⟨(R Z1604 u91 91),Z6871,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7703,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3758⟩,⟨⟨Z705,(R Z5279 u107 107),Z705,Z705⟩,⟨Z1821,(R Z7018 u44 44),Z1821,Z1821⟩,(R u57 Z3020 57),(R (R Z4140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4510 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,(R Z5701 u100 100),Z1107,Z1107⟩,⟨(R u126 Z2377 126),(R Z7200 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3382⟩,⟨⟨(R u7 Z305 7),Z4778,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1364 u28 28),(R Z6759 u40 40),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2611,Z7506,Z2611,Z2611⟩,Z3594⟩,⟨⟨Z515,(R (R (R Z5141 u20 20) u84 84) u102 102),Z515,Z515⟩,⟨(R Z1656 u80 80),Z6894,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u56 Z2830 56),(R (R Z7744 u28 28) u44 44),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3828⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5454 u91 91) u102 102) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1950 u40 40) u46 46),Z7056,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4559 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R Z5790 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2448 u107 107),(R Z7279 u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3447⟩,⟨⟨(R u71 Z330 71),(R (R Z5060 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1484,Z6806,Z1484,Z1484⟩,⟨Z2649,Z7582,Z2649,Z2649⟩,Z3645⟩,⟨⟨Z576,(R (R (R Z5163 u20 20) u84 84) u107 107),Z576,Z576⟩,⟨(R u65 Z1703 65),Z6924,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2891 56),Z7774,(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3874⟩,⟨⟨(R u65 Z849 65),Z5515,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2022 71),(R (R Z7078 u44 44) u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3202 126),Z4236⟩⟩,⟨⟨⟨Z141,(R Z4615 u107 107),Z141,Z141⟩,⟨(R u71 Z1174 71),Z6427,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2491,Z7337,Z2491,Z2491⟩,Z3500⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1559,(R Z6839 u28 28),Z1559,Z1559⟩,⟨(R u56 Z2677 56),Z7637,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3710⟩,⟨⟨Z641,(R (R Z5213 u91 91) u107 107),Z641,Z641⟩,⟨Z1766,Z6965,Z1766,Z1766⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7819 u44 44),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4007 u102 102)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5565,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7129 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3256,(R Z4347 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1070,(R (R Z5667 u100 100) u106 106),Z1070,Z1070⟩,⟨Z2323,(R (R Z7163 u40 40) u44 44),Z2323,Z2323⟩,Z3333⟩,⟨⟨Z247,(R (R (R Z4756 u20 20) u84 84) u100 100),Z247,Z247⟩,⟨(R u121 Z1280 121),(R Z6738 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2560,(R Z7455 u80 80),Z2560,Z2560⟩,Z3564⟩,⟨⟨(R u14 Z453 14),(R (R Z5121 u20 20) u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6879 u44 44),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7714 u44 44),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3763⟩,⟨⟨(R u7 Z714 7),(R (R Z5422 u91 91) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z7032 u44 44),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,(R u57 Z3030 57),(R (R (R Z4148 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4519 u102 102) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,(R (R Z5715 u102 102) u106 106),Z1115,Z1115⟩,⟨Z2407,Z7235,Z2407,Z2407⟩,Z3388⟩,⟨⟨(R u7 Z317 7),(R (R Z4838 u100 100) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6766,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2620,(R Z7518 u44 44),Z2620,Z2620⟩,Z3610⟩,⟨⟨(R Z541 u107 107),(R (R (R Z5147 u20 20) u84 84) u102 102),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u1 Z1663 1),Z6898,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2842,(R Z7751 u28 28),Z2842,Z2842⟩,Z3835⟩,⟨⟨(R u14 Z774 14),(R (R Z5467 u91 91) u106 106),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u7 Z1993 7),Z7061,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3116,(R (R Z4188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4568 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R Z5915 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2452 u107 107),(R Z7295 u80 80),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3454⟩,⟨⟨Z334,(R (R (R Z5064 u20 20) u84 84) u107 107),Z334,Z334⟩,⟨(R Z1496 u125 125),Z6811,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2659,(R Z7594 u28 28),Z2659,Z2659⟩,Z3653⟩,⟨⟨Z587,(R (R Z5172 u20 20) u84 84),Z587,Z587⟩,⟨Z1718,(R Z6928 u44 44),Z1718,Z1718⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R Z7787 u40 40) u44 44),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,Z3878⟩,⟨⟨(R u65 Z856 65),(R (R Z5523 u100 100) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z7085 u28 28),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,(R u126 Z3207 126),(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4624,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u56 Z1202 56),(R (R Z6551 u28 28) u40 40),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2504 u80 80),Z7364,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3506⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1577,(R Z6845 u28 28),Z1577,Z1577⟩,⟨(R (R Z2713 u100 100) u120 120),Z7654,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3716⟩,⟨⟨(R Z649 u78 78),(R (R Z5247 u100 100) u102 102),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1777,(R Z6988 u44 44),Z1777,Z1777⟩,⟨(R u121 Z2953 121),(R Z7829 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4016 u107 107)⟩,⟨⟨(R Z940 u20 20),(R Z5602 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2202,(R (R Z7133 u28 28) u44 44),Z2202,Z2202⟩,(R Z3260 u125 125),(R Z4374 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1080,(R (R Z5674 u100 100) u107 107),Z1080,Z1080⟩,⟨Z2334,Z7170,Z2334,Z2334⟩,Z3341⟩,⟨⟨Z285,(R (R Z4760 u20 20) u84 84),Z285,Z285⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6743 u40 40),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2586 u58 58),(R (R Z7470 u44 44) u80 80),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3570⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R (R Z5127 u20 20) u84 84) u100 100) u102 102),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1634,(R Z6886 u80 80),Z1634,Z1634⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7727 u44 44),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3780⟩,⟨⟨(R u7 Z722 7),(R (R Z5434 u91 91) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1897 u53 53),Z7042,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z3034 57),(R (R (R Z4156 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4527 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1123,(R Z5741 u102 102),Z1123,Z1123⟩,⟨Z2418,(R (R Z7252 u28 28) u40 40),Z2418,Z2418⟩,Z3425⟩,⟨⟨(R u71 Z321 71),(R Z4848 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1461,(R Z6782 u80 80),Z1461,Z1461⟩,⟨Z2634,(R (R Z7526 u28 28) u40 40),Z2634,Z2634⟩,Z3615⟩,⟨⟨Z546,(R (R (R Z5151 u20 20) u84 84) u106 106),Z546,Z546⟩,⟨(R u1 Z1675 1),Z6911,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u117 Z2865 117),(R (R (R Z7759 u28 28) u40 40) u44 44),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3860⟩,⟨⟨(R u1 Z814 1),(R (R Z5476 u91 91) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2007 71),(R Z7070 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3120,(R Z4212 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4591 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),Z6031,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7300 u80 80),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3469⟩,⟨⟨(R u7 Z339 7),(R (R Z5071 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1530 126),Z6815,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2663,(R Z7614 u44 44),Z2663,Z2663⟩,Z3663⟩,⟨⟨(R Z594 u80 80),(R (R Z5181 u20 20) u84 84),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1729,(R Z6938 u80 80),Z1729,Z1729⟩,⟨(R u57 Z2940 57),Z7806,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3882⟩,⟨⟨(R u26 Z884 26),(R (R Z5532 u102 102) u106 106),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2083,Z7101,Z2083,Z2083⟩,Z3211,(R (R Z4332 u91 91) u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4651,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1229 u84 84),Z6702,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2509 57),(R Z7383 u40 40),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3522⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5104 u20 20) u84 84) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1583,(R Z6858 u40 40),Z1583,Z1583⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7673 u40 40),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3735⟩,⟨⟨(R u14 Z654 14),(R (R Z5258 u102 102) u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1788,(R (R Z6996 u28 28) u40 40),Z1788,Z1788⟩,⟨(R u121 Z2961 121),(R (R Z7845 u40 40) u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R Z966 u84 84),Z5638,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2287,Z7145,Z2287,Z2287⟩,(R u126 Z3293 126),(R Z4384 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4416,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1044,(R (R Z5655 u100 100) u102 102),Z1044,Z1044⟩,⟨Z2295,(R Z7154 u44 44),Z2295,Z2295⟩,Z3317⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4676,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6724,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2541 121),(R Z7428 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3533⟩,⟨⟨(R u65 Z428 65),(R (R Z5114 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1600 u91 91),Z6866,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u117 Z2758 117),(R (R Z7693 u28 28) u44 44),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3753⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z5271 u106 106),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7011 u40 40),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4487 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,(R Z5693 u100 100),Z1103,Z1103⟩,⟨(R Z2345 u125 125),(R Z7196 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3357⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4767 u20 20) u84 84),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1360,Z6753,Z1360,Z1360⟩,⟨Z2607,(R Z7478 u80 80),Z2607,Z2607⟩,Z3589⟩,⟨⟨Z493,(R (R (R Z5136 u20 20) u84 84) u100 100),Z493,Z493⟩,⟨(R Z1653 u80 80),(R Z6891 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7738 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3823⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5445 u91 91) u100 100) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z7049 u44 44),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,Z3071,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4548 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,(R Z5777 u106 106),Z1128,Z1128⟩,⟨Z2437,(R Z7274 u44 44),Z2437,Z2437⟩,Z3443⟩,⟨⟨(R u71 Z327 71),(R Z4875 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1472 u30 30),(R Z6791 u80 80),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2645,(R Z7548 u44 44),Z2645,Z2645⟩,Z3620⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z5158 u20 20) u84 84) u107 107),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1698 65),Z6921,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2879 56),(R (R Z7764 u28 28) u44 44),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3866⟩,⟨⟨(R u65 Z843 65),(R Z5508 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2018 71),(R Z7075 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 Z3181 62),Z4228⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4599 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),Z6142,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2485,Z7309,Z2485,Z2485⟩,Z3491⟩,⟨⟨(R u71 Z364 71),(R (R (R (R Z5091 u20 20) u84 84) u91 91) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1554,Z6832,Z1554,Z1554⟩,⟨Z2668,(R Z7627 u44 44),Z2668,Z2668⟩,Z3677⟩,⟨⟨(R u14 Z609 14),(R Z5208 u91 91),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6953,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u57 Z2945 57),(R Z7814 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5549 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z7121,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3245,(R Z4340 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4431 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2318 u46 46),Z7160,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3323⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4732,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z6733 u80 80),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2548 121),(R (R (R Z7448 u28 28) u40 40) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3548⟩,⟨⟨Z440,(R (R (R Z5118 u20 20) u84 84) u107 107),Z440,Z440⟩,⟨(R Z1605 u91 91),Z6873,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7706,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3759⟩,⟨⟨(R u7 Z707 7),(R Z5418 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,(R Z7022 u40 40),Z1822,Z1822⟩,(R u57 Z3021 57),(R (R (R Z4142 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4515 u102 102) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R (R Z5710 u102 102) u106 106),Z1108,Z1108⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z7209,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,Z3384⟩,⟨⟨(R u7 Z306 7),(R (R Z4803 u91 91) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1365 u28 28),(R Z6760 u44 44),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2612,(R Z7508 u44 44),Z2612,Z2612⟩,Z3595⟩,⟨⟨Z518,(R (R (R Z5142 u20 20) u84 84) u102 102),Z518,Z518⟩,⟨(R Z1657 u80 80),Z6895,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u56 Z2831 56),(R Z7745 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3829⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5455 u91 91) u102 102) u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1977,(R Z7058 u28 28),Z1977,Z1977⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4560 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R Z5802 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2449 u107 107),Z7282,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3449⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1485,(R Z6808 u28 28),Z1485,Z1485⟩,⟨Z2652,(R Z7588 u28 28),Z2652,Z2652⟩,Z3647⟩,⟨⟨Z580,(R (R (R Z5164 u20 20) u84 84) u107 107),Z580,Z580⟩,⟨(R u65 Z1704 65),Z6925,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z7776,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,Z3875⟩,⟨⟨(R u65 Z851 65),Z5519,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2023 71),(R Z7080 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3203 126),Z4248⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4618 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1175 71),Z6471,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2497,Z7347,Z2497,Z2497⟩,Z3501⟩,⟨⟨(R Z386 u80 80),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1560,(R Z6842 u28 28),Z1560,Z1560⟩,⟨(R u56 Z2678 56),(R Z7639 u44 44),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3712⟩,⟨⟨Z644,(R Z5216 u91 91),Z644,Z644⟩,⟨Z1768,Z6976,Z1768,Z1768⟩,⟨(R u121 Z2949 121),(R (R Z7823 u40 40) u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4011 u106 106)⟩,⟨⟨Z917,Z5576,Z917,Z917⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7130 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3257,(R Z4348 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4447,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,(R (R Z5670 u100 100) u106 106),Z1076,Z1076⟩,⟨Z2325,(R Z7164 u40 40),Z2325,Z2325⟩,Z3335⟩,⟨⟨(R u14 Z262 14),(R (R (R Z4757 u20 20) u84 84) u102 102),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6740,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2581 u58 58),(R Z7461 u80 80),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3566⟩,⟨⟨(R u26 Z456 26),(R (R Z5122 u20 20) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6880 u44 44),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2772,(R Z7718 u40 40),Z2772,Z2772⟩,Z3775⟩,⟨⟨(R u7 Z716 7),(R Z5425 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,Z7037,Z1871,Z1871⟩,(R u57 Z3031 57),(R (R (R Z4150 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4520 u102 102) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1118,(R (R Z5716 u102 102) u106 106),Z1118,Z1118⟩,⟨Z2412,Z7242,Z2412,Z2412⟩,Z3390⟩,⟨⟨(R u71 Z318 71),(R (R Z4839 u100 100) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z6772,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2623,(R Z7522 u28 28),Z2623,Z2623⟩,Z3611⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u1 Z1669 1),Z6899,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2843,(R (R Z7754 u28 28) u40 40),Z2843,Z2843⟩,Z3854⟩,⟨⟨Z775,(R (R Z5468 u91 91) u106 106),Z775,Z775⟩,⟨(R u7 Z1995 7),Z7062,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3117,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4583 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),Z5958,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2453 u107 107),(R (R Z7297 u28 28) u80 80),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3455⟩,⟨⟨(R u7 Z335 7),(R (R Z5066 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1497 u125 125),Z6812,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2660,Z7599,Z2660,Z2660⟩,Z3654⟩,⟨⟨Z588,(R (R Z5173 u20 20) u84 84),Z588,Z588⟩,⟨Z1723,(R Z6934 u80 80),Z1723,Z1723⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z7798 u40 40),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,Z3879⟩,⟨⟨Z864,(R Z5526 u100 100),Z864,Z864⟩,⟨(R (R Z2080 u102 102) u120 120),Z7089,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R u126 Z3208 126),(R (R Z4322 u91 91) u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4644,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1203 u20 20),Z6622,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2505 u80 80),(R Z7373 u44 44),(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3517⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1578,Z6849,Z1578,Z1578⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7663 u44 44),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3718⟩,⟨⟨(R Z650 u78 78),(R (R Z5249 u100 100) u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1779,(R Z6992 u28 28),Z1779,Z1779⟩,⟨(R u121 Z2955 121),(R (R Z7833 u40 40) u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4019⟩,⟨⟨(R Z942 u20 20),(R Z5611 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2207,(R Z7134 u28 28),Z2207,Z2207⟩,(R Z3261 u125 125),(R Z4375 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4476 u100 100) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R (R Z5678 u100 100) u107 107),Z1082,Z1082⟩,⟨Z2336,(R Z7173 u80 80),Z2336,Z2336⟩,Z3351⟩,⟨⟨(R Z294 u78 78),(R (R Z4761 u20 20) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6744 u44 44),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2589,(R Z7472 u80 80),Z2589,Z2589⟩,Z3572⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1637,Z6887,Z1637,Z1637⟩,⟨(R u62 Z2789 62),(R Z7728 u44 44),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3782⟩,⟨⟨(R u7 Z723 7),(R Z5437 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u117 Z1911 117),(R Z7043 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z3045 121),(R (R Z4160 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4528 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1124,(R (R Z5755 u106 106) u107 107),Z1124,Z1124⟩,⟨Z2427,(R (R Z7253 u28 28) u44 44),Z2427,Z2427⟩,Z3427⟩,⟨⟨(R u71 Z322 71),(R (R Z4849 u102 102) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1464,(R (R Z6783 u28 28) u80 80),Z1464,Z1464⟩,⟨Z2635,Z7533,Z2635,Z2635⟩,Z3616⟩,⟨⟨Z547,(R (R (R Z5152 u20 20) u84 84) u106 106),Z547,Z547⟩,⟨(R u65 Z1689 65),(R Z6912 u40 40),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2866 117),(R (R Z7760 u28 28) u40 40),(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3861⟩,⟨⟨(R u1 Z817 1),(R (R Z5480 u91 91) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2010 71),(R Z7071 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3123,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4592 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6083 u40 40),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7301 u80 80),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3470⟩,⟨⟨(R u7 Z340 7),(R (R Z5072 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1535 126),Z6817,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2664,(R Z7618 u40 40),Z2664,Z2664⟩,Z3670⟩,⟨⟨(R Z595 u80 80),(R (R Z5182 u20 20) u84 84),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z6939 u80 80),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u57 Z2941 57),(R (R Z7808 u40 40) u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3883⟩,⟨⟨(R Z887 u20 20),(R Z5536 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u57 Z2086 57),(R Z7102 u40 40),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3231,(R (R Z4334 u91 91) u107 107)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4654,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6713,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2515 57),(R Z7384 u44 44),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3524⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1588,(R Z6859 u44 44),Z1588,Z1588⟩,⟨(R u117 Z2746 117),(R Z7674 u44 44),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3737⟩,⟨⟨(R u14 Z657 14),(R Z5262 u102 102),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1790,(R Z6998 u28 28),Z1790,Z1790⟩,⟨(R u121 Z2962 121),(R Z7849 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z5642,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z7147 u40 40),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,(R u126 Z3294 126),(R Z4387 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4419,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1046 u53 53),(R (R Z5657 u100 100) u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2308,Z7155,Z2308,Z2308⟩,Z3318⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4688,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,Z6725,Z1235,Z1235⟩,⟨(R u121 Z2542 121),(R Z7438 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3545⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1601 u91 91),(R Z6869 u40 40),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u117 Z2761 117),(R Z7694 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3756⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5272 u106 106),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7012 u44 44),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z3018,(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4488 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,(R Z5696 u100 100),Z1105,Z1105⟩,⟨(R Z2346 u125 125),(R (R Z7197 u40 40) u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3359⟩,⟨⟨(R u7 Z302 7),(R Z4774 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1361,(R Z6754 u28 28),Z1361,Z1361⟩,⟨Z2608,(R (R (R Z7479 u40 40) u44 44) u80 80),Z2608,Z2608⟩,Z3591⟩,⟨⟨Z503,(R (R (R (R Z5138 u20 20) u84 84) u102 102) u106 106),Z503,Z503⟩,⟨Z1654,Z6892,Z1654,Z1654⟩,⟨(R u126 Z2816 126),(R Z7741 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3824⟩,⟨⟨(R u71 Z748 71),(R (R Z5448 u91 91) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1948 u40 40) u46 46),Z7051,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4555 u106 106) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R Z5778 u106 106),Z1129,Z1129⟩,⟨Z2441,Z7276,Z2441,Z2441⟩,Z3445⟩,⟨⟨(R u71 Z328 71),Z4897,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1476,Z6799,Z1476,Z1476⟩,⟨Z2646,(R (R Z7557 u40 40) u44 44),Z2646,Z2646⟩,Z3642⟩,⟨⟨Z574,(R (R (R Z5159 u20 20) u84 84) u107 107),Z574,Z574⟩,⟨(R u65 Z1700 65),(R Z6922 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2882 56),Z7770,(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3868⟩,⟨⟨(R u65 Z845 65),(R Z5511 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2019 71),(R Z7076 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),Z6286,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2486,Z7314,Z2486,Z2486⟩,Z3495⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1557,Z6833,Z1557,Z1557⟩,⟨(R u56 Z2671 56),(R Z7628 u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3707⟩,⟨⟨Z611,(R (R Z5211 u91 91) u102 102),Z611,Z611⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R Z6955 u44 44),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R u57 Z2946 57),Z7815,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z3979 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5550 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2128 121),Z7122,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3254,(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4434 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R (R Z5664 u100 100) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2320 u46 46),Z7161,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3325⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4751 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),Z6735,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7449 u28 28) u44 44) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3550⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z5119 u20 20) u84 84),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1606,(R (R Z6874 u40 40) u44 44),Z1606,Z1606⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7708 u44 44),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3760⟩,⟨⟨(R u7 Z710 7),(R (R Z5420 u91 91) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1828,(R Z7023 u44 44),Z1828,Z1828⟩,(R u57 Z3022 57),(R (R (R Z4144 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4516 u102 102) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,(R (R Z5711 u102 102) u106 106),Z1113,Z1113⟩,⟨Z2401,Z7221,Z2401,Z2401⟩,Z3385⟩,⟨⟨(R u7 Z315 7),(R (R Z4804 u91 91) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1439,Z6762,Z1439,Z1439⟩,⟨Z2613,(R Z7512 u28 28),Z2613,Z2613⟩,Z3596⟩,⟨⟨Z519,(R (R (R Z5143 u20 20) u84 84) u102 102),Z519,Z519⟩,⟨(R Z1658 u80 80),(R Z6896 u40 40),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u56 Z2833 56),(R (R Z7749 u28 28) u40 40),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3830⟩,⟨⟨(R u14 Z770 14),(R (R Z5458 u91 91) u102 102),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u7 Z1990 7),Z7059,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3106,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4564 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R Z5806 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2450 u107 107),(R (R Z7283 u40 40) u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3451⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5062 u20 20) u84 84) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1487,Z6809,Z1487,Z1487⟩,⟨Z2657,(R Z7590 u28 28),Z2657,Z2657⟩,Z3649⟩,⟨⟨Z582,(R (R Z5166 u20 20) u84 84),Z582,Z582⟩,⟨Z1712,Z6926,Z1712,Z1712⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7778 u44 44),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3876⟩,⟨⟨(R u65 Z853 65),(R (R Z5521 u100 100) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z7083,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,(R u126 Z3204 126),(R Z4315 u91 91)⟩⟩,⟨⟨⟨Z163,(R Z4619 u107 107),Z163,Z163⟩,⟨Z1182,(R Z6495 u28 28),Z1182,Z1182⟩,⟨(R Z2502 u80 80),(R Z7356 u28 28),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3503⟩,⟨⟨Z387,(R (R (R Z5096 u20 20) u84 84) u91 91),Z387,Z387⟩,⟨Z1566,(R (R Z6843 u28 28) u40 40),Z1566,Z1566⟩,⟨(R u56 Z2683 56),(R Z7646 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3713⟩,⟨⟨(R Z646 u78 78),(R Z5224 u102 102),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1771,(R Z6978 u44 44),Z1771,Z1771⟩,⟨(R u121 Z2951 121),(R Z7825 u40 40),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4012 u106 106)⟩,⟨⟨Z935,Z5586,Z935,Z935⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7131 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R Z3258 u125 125),(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4450,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,(R (R Z5672 u100 100) u107 107),Z1077,Z1077⟩,⟨Z2330,(R Z7165 u40 40),Z2330,Z2330⟩,Z3337⟩,⟨⟨(R u14 Z267 14),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u26 Z1296 26),Z6741,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2582 u58 58),(R (R Z7464 u44 44) u80 80),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3568⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R Z5125 u20 20) u84 84),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6884,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7719 u44 44),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3776⟩,⟨⟨(R u7 Z719 7),(R Z5429 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1873,(R Z7038 u80 80),Z1873,Z1873⟩,(R u57 Z3032 57),(R (R (R Z4151 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4523 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1119,(R (R Z5719 u102 102) u107 107),Z1119,Z1119⟩,⟨Z2413,Z7245,Z2413,Z2413⟩,Z3422⟩,⟨⟨(R u71 Z319 71),(R Z4843 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1445 u84 84) u91 91),Z6773,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2630,(R Z7523 u28 28),Z2630,Z2630⟩,Z3613⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R (R Z5149 u20 20) u84 84) u106 106),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u1 Z1672 1),Z6900,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2851 u53 53),(R (R Z7755 u28 28) u44 44),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3858⟩,⟨⟨Z783,(R (R Z5472 u91 91) u106 106),Z783,Z783⟩,⟨(R u7 Z1996 7),(R Z7063 u40 40),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3118,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4584 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),Z6002,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2454,(R Z7298 u80 80),Z2454,Z2454⟩,Z3456⟩,⟨⟨(R u7 Z336 7),(R (R Z5067 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1498 u125 125),(R Z6813 u40 40),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2661,(R Z7608 u44 44),Z2661,Z2661⟩,Z3656⟩,⟨⟨Z592,(R (R Z5176 u20 20) u84 84),Z592,Z592⟩,⟨Z1724,(R (R Z6936 u28 28) u80 80),Z1724,Z1724⟩,⟨(R u57 Z2938 57),(R Z7799 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3880⟩,⟨⟨(R u26 Z873 26),(R Z5527 u100 100),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7090 u40 40),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u126 Z3209 126),(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4647,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1210,Z6666,Z1210,Z1210⟩,⟨(R Z2506 u80 80),Z7375,(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3519⟩,⟨⟨(R u1 Z398 1),(R (R Z5102 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1579,Z6850,Z1579,Z1579⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7665,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3719⟩,⟨⟨Z651,(R Z5252 u100 100),Z651,Z651⟩,⟨Z1782,(R Z6993 u28 28),Z1782,Z1782⟩,⟨(R u121 Z2956 121),(R (R Z7843 u40 40) u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4020⟩,⟨⟨Z943,(R Z5616 u106 106),Z943,Z943⟩,⟨(R Z2210 u44 44),Z7138,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3263 u125 125),(R Z4379 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4480 u100 100) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R Z5681 u100 100),Z1088,Z1088⟩,⟨Z2339,Z7182,Z2339,Z2339⟩,Z3352⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4762 u20 20) u84 84),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1353,Z6745,Z1353,Z1353⟩,⟨Z2590,(R (R Z7474 u40 40) u80 80),Z2590,Z2590⟩,Z3574⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1639,Z6888,Z1639,Z1639⟩,⟨(R u62 Z2790 62),(R Z7735 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3787⟩,⟨⟨(R u7 Z725 7),(R Z5441 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u117 Z1914 117),Z7046,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z3046 121),(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4531 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,(R Z5762 u106 106),Z1125,Z1125⟩,⟨Z2429,Z7259,Z2429,Z2429⟩,Z3428⟩,⟨⟨(R u71 Z324 71),(R Z4853 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1469 u30 30),(R Z6787 u80 80),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2642,Z7540,Z2642,Z2642⟩,Z3617⟩,⟨⟨Z548,(R (R (R Z5155 u20 20) u84 84) u106 106),Z548,Z548⟩,⟨(R u65 Z1692 65),Z6918,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2868,(R (R Z7761 u28 28) u40 40),Z2868,Z2868⟩,Z3862⟩,⟨⟨(R u1 Z823 1),(R Z5494 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2012 71),(R (R Z7072 u28 28) u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R Z6087 u44 44),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R Z7302 u40 40) u80 80),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,Z3472⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1541 126),Z6822,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2665,(R Z7619 u44 44),Z2665,Z2665⟩,Z3672⟩,⟨⟨(R Z597 u80 80),(R (R Z5185 u20 20) u84 84),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z6940 u80 80),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u57 Z2942 57),(R Z7810 u40 40),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3885⟩,⟨⟨Z897,(R Z5540 u102 102),Z897,Z897⟩,⟨(R u57 Z2089 57),Z7107,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3232 u64 64),(R (R Z4335 u91 91) u107 107)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4667,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6715,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2521 57),(R Z7393 u44 44),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3528⟩,⟨⟨(R u65 Z422 65),(R (R Z5108 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1589,Z6863,Z1589,Z1589⟩,⟨(R u117 Z2748 117),(R Z7690 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3738⟩,⟨⟨(R u14 Z663 14),(R Z5263 u102 102),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1791,Z7001,Z1791,Z1791⟩,⟨(R u121 Z2963 121),(R Z7851 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z5652,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R Z7148 u44 44),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,(R u126 Z3302 126),Z4391⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4422 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1047 u53 53),(R (R Z5658 u100 100) u102 102),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2310,(R Z7158 u40 40),Z2310,Z2310⟩,Z3321⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4691,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z6727 u44 44),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7446 u28 28) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3546⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5116 u20 20) u84 84) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1602 u91 91),(R Z6870 u44 44),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u117 Z2764 117),Z7699,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3757⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R Z5276 u106 106),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R Z1817 u107 107),Z7016,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z3019 57),(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4491 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1106,(R Z5700 u100 100),Z1106,Z1106⟩,⟨(R Z2347 u125 125),(R (R Z7198 u44 44) u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3378⟩,⟨⟨(R u7 Z304 7),Z4776,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1363 u28 28),Z6758,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2610,Z7495,Z2610,Z2610⟩,Z3593⟩,⟨⟨Z514,(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),Z514,Z514⟩,⟨(R Z1655 u80 80),Z6893,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2825,(R (R Z7743 u28 28) u40 40),Z2825,Z2825⟩,Z3826⟩,⟨⟨(R u71 Z749 71),(R (R Z5449 u91 91) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1949 u46 46),Z7055,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4556 u106 106) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),(R Z5782 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2443,(R Z7278 u40 40),Z2443,Z2443⟩,Z3446⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1481,(R Z6802 u44 44),Z1481,Z1481⟩,⟨Z2647,Z7572,Z2647,Z2647⟩,Z3644⟩,⟨⟨Z575,(R (R (R Z5160 u20 20) u84 84) u107 107),Z575,Z575⟩,⟨(R u65 Z1701 65),Z6923,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2885 56),(R Z7772 u44 44),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3873⟩,⟨⟨(R u65 Z847 65),(R Z5512 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2021 71),(R (R Z7077 u40 40) u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3201 126),Z4232⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4614 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R Z6327 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2488,Z7326,Z2488,Z2488⟩,Z3498⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1558,(R Z6835 u44 44),Z1558,Z1558⟩,⟨(R u56 Z2672 56),Z7630,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3708⟩,⟨⟨Z625,(R (R Z5212 u91 91) u106 106),Z625,Z625⟩,⟨Z1765,Z6957,Z1765,Z1765⟩,⟨(R u57 Z2947 57),Z7817,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3984⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5558 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7128 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3255,(R Z4343 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4439,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1058 117),(R (R Z5666 u100 100) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2321,Z7162,Z2321,Z2321⟩,Z3326⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4755 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1279 121),Z6737,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7451 u28 28) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3563⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z5120 u20 20) u84 84),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1614,(R Z6876 u40 40),Z1614,Z1614⟩,⟨(R (R u117 Z2770 117) u125 125),Z7712,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3762⟩,⟨⟨(R u7 Z713 7),(R (R Z5421 u91 91) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1834,Z7026,Z1834,Z1834⟩,(R u57 Z3029 57),(R (R (R Z4147 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4518 u102 102) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R Z5712 u102 102) u106 106),Z1114,Z1114⟩,⟨Z2402,Z7232,Z2402,Z2402⟩,Z3386⟩,⟨⟨(R u7 Z316 7),(R Z4828 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z6764 u80 80),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2619,Z7513,Z2619,Z2619⟩,Z3608⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5146 u20 20) u84 84) u102 102),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1659,(R Z6897 u44 44),Z1659,Z1659⟩,⟨(R u56 Z2834 56),(R (R Z7750 u28 28) u44 44),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3833⟩,⟨⟨(R u14 Z771 14),(R (R Z5459 u91 91) u102 102),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u7 Z1992 7),Z7060,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3107,(R (R Z4187 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4567 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R Z5810 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2451,(R Z7294 u80 80),Z2451,Z2451⟩,Z3452⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1495 u125 125),Z6810,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2658,(R Z7591 u28 28),Z2658,Z2658⟩,Z3651⟩,⟨⟨Z586,(R (R Z5171 u20 20) u84 84),Z586,Z586⟩,⟨Z1713,(R Z6927 u40 40),Z1713,Z1713⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z7782 u40 40),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,Z3877⟩,⟨⟨(R u65 Z854 65),(R (R Z5522 u100 100) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2078 u100 100) u102 102),Z7084,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u126 Z3206 126),(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4623,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u56 Z1197 56),(R Z6519 u44 44),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2503 u80 80),(R Z7359 u28 28),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3505⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1574,(R (R Z6844 u28 28) u44 44),Z1574,Z1574⟩,⟨Z2694,(R Z7649 u28 28),Z2694,Z2694⟩,Z3715⟩,⟨⟨(R Z647 u78 78),(R Z5225 u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1773,Z6986,Z1773,Z1773⟩,⟨(R u121 Z2952 121),(R Z7828 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4014 u107 107)⟩,⟨⟨(R Z938 u20 20),(R Z5592 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7132 u28 28) u40 40),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R Z3259 u125 125),Z4371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4464,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,(R (R Z5673 u100 100) u107 107),Z1079,Z1079⟩,⟨Z2332,(R Z7168 u44 44),Z2332,Z2332⟩,Z3339⟩,⟨⟨Z270,(R (R (R Z4759 u20 20) u84 84) u107 107),Z270,Z270⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6742,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2585 u58 58),(R Z7468 u80 80),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3569⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5126 u20 20) u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1633,Z6885,Z1633,Z1633⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7723 u40 40) u44 44),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3778⟩,⟨⟨(R u7 Z720 7),(R (R Z5433 u91 91) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1894 u53 53),Z7041,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z3033 57),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨Z35,(R Z4524 u102 102),Z35,Z35⟩,⟨Z1121,(R Z5727 u102 102),Z1121,Z1121⟩,⟨Z2415,(R Z7251 u28 28),Z2415,Z2415⟩,Z3424⟩,⟨⟨(R u71 Z320 71),(R Z4844 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1447,(R Z6775 u44 44),Z1447,Z1447⟩,⟨Z2632,(R Z7525 u28 28),Z2632,Z2632⟩,Z3614⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R (R Z5150 u20 20) u84 84) u106 106),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u1 Z1674 1),Z6901,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2862 117),(R Z7758 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3859⟩,⟨⟨Z811,(R (R Z5475 u91 91) u107 107),Z811,Z811⟩,⟨(R u7 Z1997 7),(R Z7064 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3119,Z4203⟩⟩,⟨⟨⟨Z88,(R Z4587 u106 106),Z88,Z88⟩,⟨(R u7 Z1148 7),Z6030,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z7299 u80 80),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,Z3458⟩,⟨⟨(R u7 Z337 7),(R (R Z5068 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1499 u125 125),(R Z6814 u44 44),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2662,Z7612,Z2662,Z2662⟩,Z3661⟩,⟨⟨(R Z593 u80 80),(R (R Z5178 u20 20) u84 84),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1726,(R Z6937 u80 80),Z1726,Z1726⟩,⟨(R u57 Z2939 57),Z7801,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3881⟩,⟨⟨(R u26 Z882 26),(R Z5530 u100 100),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z7100,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,(R u126 (R Z3210 u125 125) 126),(R (R Z4331 u91 91) u106 106)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4648,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1222,(R Z6695 u44 44),Z1222,Z1222⟩,⟨Z2507,(R Z7379 u44 44),Z2507,Z2507⟩,Z3521⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1581,(R Z6852 u44 44),Z1581,Z1581⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7669 u44 44),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3733⟩,⟨⟨(R u14 Z653 14),(R Z5253 u100 100),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1787,(R Z6995 u28 28),Z1787,Z1787⟩,⟨(R u121 Z2957 121),(R (R Z7844 u40 40) u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4023⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5624 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z2212 u44 44),Z7139,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u126 Z3291 126),(R Z4383 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4483 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1100 u30 30),(R Z5682 u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2342 u125 125),(R Z7191 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3353⟩,⟨⟨(R Z296 u102 102),(R (R Z4763 u20 20) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1355,Z6746,Z1355,Z1355⟩,⟨Z2598,(R (R Z7475 u44 44) u80 80),Z2598,Z2598⟩,Z3575⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z5132 u20 20) u84 84) u100 100),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1643,Z6889,Z1643,Z1643⟩,⟨(R u62 Z2792 62),(R (R Z7736 u28 28) u40 40),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3818⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5443 u91 91) u100 100) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1919 u102 102),Z7047,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u121 Z3055 121),(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4532 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1126,(R Z5768 u106 106),Z1126,Z1126⟩,⟨Z2430,Z7265,Z2430,Z2430⟩,Z3433⟩,⟨⟨(R u71 Z325 71),(R Z4862 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1470 u30 30),(R (R Z6788 u40 40) u80 80),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2643,(R Z7542 u44 44),Z2643,Z2643⟩,Z3618⟩,⟨⟨Z551,(R (R (R Z5156 u20 20) u84 84) u106 106),Z551,Z551⟩,⟨(R u65 Z1694 65),Z6919,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2869,(R (R Z7762 u28 28) u40 40),Z2869,Z2869⟩,Z3863⟩,⟨⟨(R u1 Z830 1),(R Z5498 u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u71 Z2013 71),(R Z7073 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4595 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R Z6131 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2481,(R (R Z7303 u44 44) u80 80),Z2481,Z2481⟩,Z3488⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1547 u78 78) u90 90),Z6823,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2666,Z7620,Z2666,Z2666⟩,Z3674⟩,⟨⟨(R Z598 u80 80),(R (R Z5186 u20 20) u84 84),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6941 u40 40) u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u57 Z2943 57),(R Z7812 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3886⟩,⟨⟨Z909,(R Z5545 u106 106),Z909,Z909⟩,⟨(R u57 Z2095 57),Z7112,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3233 u64 64),(R (R Z4336 u91 91) u107 107)⟩⟩,⟨⟨⟨Z194,Z4671,Z194,Z194⟩,⟨(R Z1232 u120 120),(R Z6716 u80 80),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2535 121),(R Z7405 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3530⟩,⟨⟨(R u65 Z424 65),(R (R Z5109 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1594,(R Z6864 u40 40),Z1594,Z1594⟩,⟨(R u117 Z2749 117),(R Z7691 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3739⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R Z5266 u102 102),(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7003,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R (R u121 Z2964 121) u125 125),(R (R (R Z4131 u20 20) u84 84) u91 91)⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5653 u100 100) u102 102) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),Z7150,(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,(R u126 Z3303 126),Z4399⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23132 ok23132)
