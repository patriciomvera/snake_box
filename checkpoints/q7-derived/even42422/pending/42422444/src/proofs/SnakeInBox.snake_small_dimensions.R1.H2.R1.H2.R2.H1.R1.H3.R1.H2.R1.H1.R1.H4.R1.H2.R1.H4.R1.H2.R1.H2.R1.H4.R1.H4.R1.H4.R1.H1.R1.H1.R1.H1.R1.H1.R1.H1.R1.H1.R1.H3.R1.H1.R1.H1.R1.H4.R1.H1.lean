import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s35492 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771235328007) (lf 972878686393663536) (lf 90117)) (node (lf 29140078370853) (lf 1026940568519524392) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724082829) (lf 126451891126374) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324327) (lf 1044909887320539144) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 221195) (lf 116557293273172) (lf 8781695125257353756746) (lf 221195)) (node (lf 103915460059277) (lf 1026915281094344748) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307530389) (lf 1103500666028621846) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753864851644) (lf 675621310113693716) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1543675923) (lf 116555346771992) (lf 1543675923) (lf 1543675923)) (node (lf 104465954029718) (lf 119859653066816) (lf 104465954029718) (lf 104465954029718)) (node (lf 1826911) (lf 1103509464806129726) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 101165136642070) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236565) (lf 8043735265026314502172) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 112158642733132) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132901) (lf 792708304429383688) (lf 130307766132901) (lf 130307766132901)) (node (lf 3539285) (lf 828753601907441700) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204359) (lf 196615) (lf 8781695110963702595632) (lf 1204359)) (node (lf 10846892702916925472774) (lf 983080) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7449731143) (lf 1103473177297993736) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 6051198665889813790732) (lf 974931) (lf 974931))) (node (node (lf 95118293049477) (lf 983047) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 981896874993221684) (lf 4228259887) (lf 4228259887)) (node (lf 5973385289) (lf 1103486373316771876) (lf 5973385289) (lf 5973385289)) (node (lf 3416479) (lf 1044916484389994516) (lf 3416479) (lf 3416479))) (node (node (lf 46732801155093) (lf 868376) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548445) (lf 116561655005256) (lf 1548445) (lf 1548445)) (node (lf 123160269373646) (lf 1103503968455868496) (lf 123160269373646) (lf 123160269373646)) (node (lf 3440941) (lf 7969930271034297679894) (lf 3440941) (lf 3440941))) (node (node (lf 846763051944411276) (lf 123155772080156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933703852103) (lf 1026937271729553492) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407277777063) (lf 8560027915313891016712) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375461) (lf 1044936279626416164) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630618117) (lf 109955994943499) (lf 999913478834339920) (lf 4630618117)) (node (lf 57727649128485) (lf 109962706092076) (lf 57727649128485) (lf 57727649128485)) (node (lf 123709085573321) (lf 1103464381473275916) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007157) (lf 8781325796003048243212) (lf 2007157) (lf 2007157))) (node (node (lf 1302673) (lf 94560953106456) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 1008926169741606964) (lf 16040452263) (lf 16040452263)) (node (lf 123709622493385) (lf 1103496269055787046) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211535) (lf 855765297758978068) (lf 3211535) (lf 3211535))) (node (node (lf 1677910035) (lf 7527046286976412385308) (lf 1677910035) (lf 1677910035)) (node (lf 1564831) (lf 109959619477576) (lf 1564831) (lf 1564831)) (node (lf 12986944727638820388896) (lf 7674476113383164837896) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277119) (lf 1044925280483049504) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 954857684640038952) (lf 12819095703) (lf 12819095703)) (node (lf 119311039013001) (lf 1026940569861783642) (lf 119311039013001) (lf 119311039013001)) (node (lf 57731273269289) (lf 8191120055436793167880) (lf 57731273269289) (lf 57731273269289)) (node (lf 3162479) (lf 8781442903887011250214) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1237127) (lf 1138740) (lf 1044949469739221060) (lf 1237127)) (node (lf 26941055131685) (lf 8265123224305089069100) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 1103486372243030036) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583272) (lf 101164465569804) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473613) (lf 8053489688) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 125352782102580) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 1103496269726875696) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 101165136347158) (lf 3490073) (lf 3490073))) (node (node (lf 10330573015638421454856) (lf 85769960456220) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1153027620096901296) (lf 8412724216084984234060) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504023779) (lf 675614713043927048) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 1044939574134423584) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 12885426216) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 1035951068054077536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609002) (lf 1044936277747367944) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3187075) (lf 1044926379994955814) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 9060728843) (lf 855780690921766960) (lf 155659)) (node (lf 55528894275589) (lf 1026943867054456872) (lf 55528894275589) (lf 55528894275589)) (node (lf 114362968260748) (lf 126452293894246) (lf 114362968260748) (lf 114362968260748)) (node (lf 13503516619794991923246) (lf 7969930263337716285448) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269899) (lf 14630871130) (lf 8781650096957661364312) (lf 1269899)) (node (lf 130304007577741) (lf 94566053920812) (lf 130304007577741) (lf 130304007577741)) (node (lf 134154915848340) (lf 134701314785312) (lf 134154915848340) (lf 134154915848340)) (node (lf 14093884496544902398014) (lf 675621312529612820) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10134659219) (lf 1008926169741606936) (lf 10134659219) (lf 10134659219)) (node (lf 135252682260630) (lf 125357211287616) (lf 135252682260630) (lf 135252682260630)) (node (lf 8523620447) (lf 134704670638148) (lf 8523620447) (lf 8523620447)) (node (lf 3260711) (lf 1071957876451164182) (lf 3260711) (lf 3260711))) (node (node (lf 10477894764999764770828) (lf 954848890023739420) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 97926681115941660810297348) (lf 981901274113589332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820260004) (lf 936823494652723208) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359067) (lf 828755800930730020) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 9060679704) (lf 118759604551748) (lf 1335435)) (node (lf 10847144907794593103878) (lf 954857684640104492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730831) (lf 1103486371437723656) (lf 16040730831) (lf 16040730831)) (node (lf 1007667) (lf 828743704692031500) (lf 1007667) (lf 1007667))) (node (node (lf 6346382602072256233604) (lf 1106046) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 112157300195380) (lf 7449468971) (lf 7449468971)) (node (lf 8120967257) (lf 1103500666968145956) (lf 8120967257) (lf 8120967257)) (node (lf 3178761) (lf 6494001592850987663380) (lf 3178761) (lf 3178761))) (node (node (lf 83417800140907063963435012) (lf 8456699928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564735) (lf 119860189937736) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 1103509466550960216) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211569) (lf 101165404782618) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 1026906484061798428) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964745) (lf 116556689129556) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365787996386) (lf 828753600028393480) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3506533) (lf 972867685371658276) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10000343173) (lf 9060679720) (lf 1071978769453793374) (lf 10000343173)) (node (lf 10920940888539839889416) (lf 8043699245025388494892) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 123709085524113) (lf 101164466003980) (lf 123709085524113) (lf 123709085524113)) (node (lf 958517) (lf 76970511826956) (lf 958517) (lf 958517))) (node (node (lf 1433739) (lf 327704) (lf 1433739) (lf 1433739)) (node (lf 35737416622121) (lf 14630469684) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564360392) (lf 1103512761730449446) (lf 14564360392) (lf 14564360392)) (node (lf 3326223) (lf 999880487445495828) (lf 3326223) (lf 3326223))) (node (node (lf 86871553228934) (lf 774704904928591900) (lf 86871553228934) (lf 86871553228934)) (node (lf 175926223028256) (lf 8486457149184428113996) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345441489) (lf 666607513789169672) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408193) (lf 999890383049900064) (lf 3408193) (lf 3408193))) (node (node (lf 53328528793625) (lf 11543085096) (lf 53328528793625) (lf 53328528793625)) (node (lf 118761216090248) (lf 1035947769519194202) (lf 118761216090248) (lf 118761216090248)) (node (lf 66527500509225) (lf 7674638242969750470664) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342703) (lf 909828290939273254) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40133852274697) (lf 1008916276754251848) (lf 1044957166320730180) (lf 40133852274697)) (node (lf 59926672416805) (lf 119858310889516) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569875) (lf 1103496267847827476) (lf 14698569875) (lf 14698569875)) (node (lf 1007723) (lf 1044936278015803404) (lf 1007723) (lf 1007723))) (node (node (lf 5435957257) (lf 1008916274136809496) (lf 5435957257) (lf 5435957257)) (node (lf 3557187603) (lf 868404) (lf 3557187603) (lf 3557187603)) (node (lf 120410617757850) (lf 16443179076) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277083) (lf 972859988789952534) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 8412616103305648078876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 1008918475173527628) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 828744803935240200) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 122052099473440) (lf 3244363) (lf 3244363))) (node (node (lf 3422871587) (lf 1008918473160097832) (lf 3422871587) (lf 3422871587)) (node (lf 981897982089117834) (lf 15033368672) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 7969849198544423469064) (lf 1941613) (lf 1941613)) (node (lf 3416479) (lf 8781695105466144456742) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 9060122648) (lf 999895880608284720) (lf 548883)) (node (lf 94569074278532) (lf 15301640232) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 1032312) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 8560262102494514708488) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 42334217805837) (lf 15033491552) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 94566456688684) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5570617367) (lf 16442245152) (lf 5570617367) (lf 5570617367)) (node (lf 3162371) (lf 8559964871516177481748) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 119854821228568) (lf 14161207443) (lf 14161207443)) (node (lf 12819194011) (lf 105561572966464) (lf 12819194011) (lf 12819194011)) (node (lf 8523604059) (lf 134704133701702) (lf 8523604059) (lf 8523604059)) (node (lf 3522857) (lf 936831191234412566) (lf 3522857) (lf 3522857))) (node (node (lf 10478164982626875768844) (lf 8265123215508996046876) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6912811079) (lf 8412724220483030745172) (lf 6912811079) (lf 6912811079)) (node (lf 61029942616103) (lf 6125057697579801018376) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 792723699068698660) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 954848891969896476) (lf 111063023042630) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 94565113954348) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978771065200842) (lf 1103496267042521096) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 111830139851395718072385586) (lf 7453151215494289850380) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 385041) (lf 900805692213133336) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 981901273039798324) (lf 11879702699) (lf 11879702699)) (node (lf 8120901657) (lf 1103512761596231716) (lf 8120901657) (lf 8120901657)) (node (lf 3293449) (lf 792714902975676436) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670533) (lf 954848888546983964) (lf 117108525670533) (lf 117108525670533)) (node (lf 11732696719620923834398) (lf 1008916276150272072) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332690018337) (lf 1071984262515638376) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 84667093516314) (lf 3375413) (lf 3375413))) (node (node (lf 4228112411) (lf 10469851164) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 8412724223781565628506) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365787996326) (lf 7969741112153366380552) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3211625) (lf 8781623046772594769956) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11074183301) (lf 1026915282100977708) (lf 999903577189679166) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 112161729380396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1008921229322190992) (lf 1103509461450686476) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523817079) (lf 828753600296828940) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695879) (lf 954857684640038936) (lf 1695879) (lf 1695879)) (node (lf 11215841098488869093392) (lf 1035951066443415604) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232909840411) (lf 1103492970789290026) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326229) (lf 1044916484390305812) (lf 3326229) (lf 3326229))) (node (node (lf 18143619768329) (lf 900805692213329948) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389105) (lf 954875279644983372) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589619408) (lf 828743704423596040) (lf 140752589619408) (lf 140752589619408)) (node (lf 3547567) (lf 1044931877552914464) (lf 3547567) (lf 3547567))) (node (node (lf 35736342732817) (lf 119852807651368) (lf 35736342732817) (lf 35736342732817)) (node (lf 58829979623499) (lf 14630715482) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108541542600) (lf 8781442887394336833544) (lf 128108541542600) (lf 128108541542600)) (node (lf 3252619) (lf 1044936279760633894) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605864921497911300) (lf 13422911560) (lf 1044949469739221062) (lf 79791760605864921497911300)) (node (lf 11068532859376786292748) (lf 8486511174787770613804) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 51133264076821) (lf 134700240994326) (lf 51133264076821) (lf 51133264076821)) (node (lf 893021) (lf 936825693676290060) (lf 893021) (lf 893021))) (node (node (lf 9731940489) (lf 954875276826345496) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461588500) (lf 1032244) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869901) (lf 134704671424600) (lf 6241869901) (lf 6241869901)) (node (lf 3440925) (lf 8191093041535610290198) (lf 3440925) (lf 3440925))) (node (node (lf 10537361555) (lf 8043699236229295472668) (lf 10537361555) (lf 10537361555)) (node (lf 42336097181763) (lf 1026932873280389196) (lf 42336097181763) (lf 42336097181763)) (node (lf 59930430971941) (lf 7674521149379438624776) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211601) (lf 118753161953312) (lf 3211601) (lf 3211601))) (node (node (lf 15235063971) (lf 112158239719464) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 1035953267077333092) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 936823494653018120) (lf 7315693645) (lf 7315693645)) (node (lf 3539325) (lf 909828291207708714) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 116557292929048) (lf 1044931877553094704) (lf 1138821)) (node (lf 1026915284114751620) (lf 126452293746728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 1103463281693196296) (lf 5302214727) (lf 5302214727)) (node (lf 958563) (lf 8781695088973470040072) (lf 958563) (lf 958563))) (node (node (lf 81000834017453136398098442) (lf 15301640203) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709976289488437388) (lf 981894675969933364) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12618104422856315781142) (lf 134705744511008) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3252619) (lf 81368424120340) (lf 3252619) (lf 3252619))) (node (node (lf 29139004465171) (lf 123153356161048) (lf 29139004465171) (lf 29139004465171)) (node (lf 12617859226) (lf 112163608428616) (lf 12617859226) (lf 12617859226)) (node (lf 8523603999) (lf 134706147213382) (lf 8523603999) (lf 8523603999)) (node (lf 3309867) (lf 936831191234428950) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 981870488727535644) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120453701) (lf 1008922873220038740) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798886) (lf 738665110243147784) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440993) (lf 101166076182564) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483101701) (lf 10469212171) (lf 127555697705030) (lf 2483101701)) (node (lf 26940786663433) (lf 8412580083304722071596) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396576851988690042896) (lf 1103512759717183496) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023651) (lf 8559955859918876213260) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 85769020735512) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 116555346772020) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 101166210834470) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244301) (lf 936849887495585812) (lf 3244301) (lf 3244301))) (node (node (lf 116558232961156) (lf 10469310492) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575583) (lf 126457259802696) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 5682227753418909384712) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506485) (lf 792723697592205344) (lf 3506485) (lf 3506485))) (node (node (lf 6375858207) (lf 85770363666460) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852041) (lf 1008926171754922074) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273498697) (lf 828755799051681800) (lf 57731273498697) (lf 57731273498697)) (node (lf 3441003) (lf 828755801064947750) (lf 3441003) (lf 3441003)))) (node (node (node (lf 188423) (lf 116557292929076) (lf 122052099489860) (lf 188423)) (node (lf 11611234467) (lf 8412670155297269645356) (lf 11611234467) (lf 11611234467)) (node (lf 696403) (lf 1103472078591655956) (lf 696403) (lf 696403)) (node (lf 1040503) (lf 792710504929165324) (lf 1040503) (lf 1040503))) (node (node (lf 7600842271574581133446) (lf 116553870114840) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 123153758814260) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584816600607743361050) (lf 134702523875376) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277079) (lf 8781623037976501747732) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233365) (lf 1008892084880834588) (lf 48930482233365) (lf 48930482233365)) (node (lf 141300197695665) (lf 981896876067078220) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778806339) (lf 7969660047360073564168) (lf 6778806339) (lf 6778806339)) (node (lf 3342661) (lf 122058139484192) (lf 3342661) (lf 3342661))) (node (node (lf 53330676293657) (lf 7113965608) (lf 53330676293657) (lf 53330676293657)) (node (lf 113813212455107) (lf 125359358771296) (lf 113813212455107) (lf 113813212455107)) (node (lf 15638249672) (lf 909828288926007304) (lf 15638249672) (lf 15638249672)) (node (lf 3449251) (lf 999890383050145830) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900799099506311300) (lf 112159246712908) (lf 1044957166320730182) (lf 900799099506311300)) (node (lf 97318390292621) (lf 1008900882987483180) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400632852) (lf 134702523662358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105533) (lf 1071933684510670860) (lf 2105533) (lf 2105533))) (node (node (lf 14026940553) (lf 13690830872) (lf 14026940553) (lf 14026940553)) (node (lf 12416508055) (lf 112163071557696) (lf 12416508055) (lf 12416508055)) (node (lf 6510321693) (lf 134702925643838) (lf 6510321693) (lf 6510321693)) (node (lf 3211553) (lf 747680006079299606) (lf 3211553) (lf 3211553))) (node (node (lf 14698143899) (lf 918820093004709916) (lf 14698143899) (lf 14698143899)) (node (lf 55531042021443) (lf 112158239965260) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280612) (lf 828747002958528520) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375445) (lf 972891874627551264) (lf 3375445) (lf 3375445))) (node (node (lf 1017906985415508131) (lf 14227767336) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 59928820162629) (lf 15301804132) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 909801896486158344) (lf 15906676909) (lf 15906676909)) (node (lf 3441023) (lf 101166881472560) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155653) (lf 85770966892555) (lf 999900284157935664) (lf 155653)) (node (lf 55528357437477) (lf 1035947767908483112) (lf 55528357437477) (lf 55528357437477)) (node (lf 130305886871693) (lf 126452293779558) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324303) (lf 7674755336560062316552) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 352267) (lf 14630469639) (lf 8191327260602071187536) (lf 352267)) (node (lf 130303739125901) (lf 1026915281496997932) (lf 130303739125901) (lf 130303739125901)) (node (lf 134154915848402) (lf 1103509462121775126) (lf 134154915848402) (lf 134154915848402)) (node (lf 69826438225983) (lf 6051207677487115059220) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812111379) (lf 14227767320) (lf 1812111379) (lf 1812111379)) (node (lf 135252682408102) (lf 981890279936835648) (lf 135252682408102) (lf 135252682408102)) (node (lf 6510338139) (lf 16442245188) (lf 6510338139) (lf 6510338139)) (node (lf 3162407) (lf 101165136658454) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 8265096193911231774748) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021381) (lf 8265123246295321624660) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008067021611234) (lf 101164196823048) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3359063) (lf 747687702794911780) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335431) (lf 1105944) (lf 12348604484) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1032232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 1103475376321282056) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 6124985642184786214924) (lf 974899) (lf 974899))) (node (node (lf 112710479093893) (lf 1106040) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449485359) (lf 1008918473160097844) (lf 7449485359) (lf 7449485359)) (node (lf 8120901717) (lf 134701180813348) (lf 8120901717) (lf 8120901717)) (node (lf 3449251) (lf 6125057704176870785044) (lf 3449251) (lf 3449251))) (node (node (lf 29139004465157) (lf 8456585240) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953559213) (lf 954873080219074632) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 1103509466014089296) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457325) (lf 8191327228716233981974) (lf 3457325) (lf 3457325))) (node (node (lf 103364630315148) (lf 1008892086491807772) (lf 103364630315148) (lf 103364630315148)) (node (lf 57729796874311) (lf 126458065109076) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805324288167) (lf 8781388844198808289288) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391845) (lf 1071957877390688292) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 126452897726504) (lf 1044949475108126800) (lf 4630683653)) (node (lf 57727112224777) (lf 900814491527741484) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085556937) (lf 1103473177566429196) (lf 123709085556937) (lf 123709085556937)) (node (lf 991349) (lf 828747003226963980) (lf 991349) (lf 991349))) (node (node (lf 1433745) (lf 3489988632) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 1026940568519524404) (lf 16040583343) (lf 16040583343)) (node (lf 123159866671304) (lf 1103500667102363686) (lf 123159866671304) (lf 123159866671304)) (node (lf 3244303) (lf 81368558632980) (lf 3244303) (lf 3244303))) (node (node (lf 2080579607) (lf 7822194192156302082076) (lf 2080579607) (lf 2080579607)) (node (lf 1581121) (lf 8043735291414593568844) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 7969624018563054534664) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309887) (lf 792724797103849504) (lf 3309887) (lf 3309887))) (node (node (lf 14966579351) (lf 981879282806915112) (lf 14966579351) (lf 14966579351)) (node (lf 128107132035209) (lf 1026940570264436826) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500738633) (lf 828759097586614280) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244399) (lf 855785095410728998) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1368199) (lf 9060728884) (lf 999917870841004100) (lf 1368199)) (node (lf 26941055131661) (lf 8412697176895033917484) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 134700107071508) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 909828289194442764) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957261) (lf 8456142872) (lf 5435957261) (lf 5435957261)) (node (lf 105564995960976) (lf 15435874356) (lf 105564995960976) (lf 105564995960976)) (node (lf 122060489244874) (lf 1103500667773452336) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162395) (lf 82467935748118) (lf 3162395) (lf 3162395))) (node (node (lf 10330573015638421438472) (lf 85770363109404) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1597507) (lf 1008918473831350348) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 6051207670890045292552) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 4698177568) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 954873077803057192) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 15033253984) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261412394) (lf 1071957875511640072) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3219847) (lf 7969930279830390702118) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 85770966892568) (lf 96761721421872) (lf 286731)) (node (lf 88255274378863047984037892) (lf 123152416636968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129756131049612) (lf 983146) (lf 129756131049612) (lf 129756131049612)) (node (lf 13503584176538181550126) (lf 8191291192222633558024) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1400971) (lf 119855828156506) (lf 8781695136252470034526) (lf 1400971)) (node (lf 103915460010125) (lf 94566456573996) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376071239) (lf 134701985955872) (lf 6376071239) (lf 6376071239)) (node (lf 14093884496544365527102) (lf 675621312663830548) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10403094675) (lf 1026940568519524376) (lf 10403094675) (lf 10403094675)) (node (lf 1573049) (lf 12885770304) (lf 1573049) (lf 1573049)) (node (lf 6510338079) (lf 134705073340484) (lf 6510338079) (lf 6510338079)) (node (lf 3309863) (lf 855766397270605846) (lf 3309863) (lf 3309863))) (node (node (lf 10478164982626875818004) (lf 116558702215196) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 97926681115943860034904068) (lf 119860995244116) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1099008067021611172) (lf 972852292208558088) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3391835) (lf 8560054952304818077732) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 9060728856) (lf 122058139484228) (lf 1335443)) (node (lf 11745419427) (lf 981879282806980652) (lf 11745419427) (lf 11745419427)) (node (lf 14966972619) (lf 134699301765128) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 7010429357724455305228) (lf 811091) (lf 811091))) (node (node (lf 7526974222789667537028) (lf 1032203) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 13690830900) (lf 4228243495) (lf 4228243495)) (node (lf 6510288921) (lf 1103503965503078436) (lf 6510288921) (lf 6510288921)) (node (lf 3211529) (lf 828753600833699860) (lf 3211529) (lf 3211529))) (node (node (lf 83418980732527781374738436) (lf 774704900767809564) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823350956079) (lf 981894678385999944) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610177917086) (lf 1103512765085892696) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244337) (lf 84667093221402) (lf 3244337) (lf 3244337))) (node (node (lf 4228128799) (lf 125354795368476) (lf 4228128799) (lf 4228128799)) (node (lf 57729259986953) (lf 14228062292) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266394278) (lf 747672309497905160) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539301) (lf 1044925280483328036) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074084997) (lf 9060728872) (lf 1071984267011932264) (lf 11074084997)) (node (lf 10920940892388331913224) (lf 8265060173910305767468) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1008921229322191048) (lf 1103486371706159116) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007269) (lf 1044912086343483404) (lf 2007269) (lf 2007269))) (node (node (lf 1695883) (lf 94561490010136) (lf 1695883) (lf 1695883)) (node (lf 35737416605737) (lf 119854821228596) (lf 35737416605737) (lf 35737416605737)) (node (lf 15034163400) (lf 1103478677137915946) (lf 15034163400) (lf 15034163400)) (node (lf 3178773) (lf 936830091722801172) (lf 3178773) (lf 3178773))) (node (node (lf 18143619768341) (lf 94568469331996) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926222913568) (lf 954875278302806092) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709958062288) (lf 6051198663690790535176) (lf 123709958062288) (lf 123709958062288)) (node (lf 3440961) (lf 93463186325536) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293663) (lf 94566053412904) (lf 53330676293663) (lf 53330676293663)) (node (lf 127557309112456) (lf 14630600794) (lf 127557309112456) (lf 127557309112456)) (node (lf 13282128667113555558440) (lf 7969786148149640167432) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3482023) (lf 936849888703545382) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926082057) (lf 13422362631) (lf 1071984262045827140) (lf 40134926082057)) (node (lf 59926672416781) (lf 981879284820557868) (lf 59926672416781) (lf 59926672416781)) (node (lf 981901281160872082) (lf 936830094608564244) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007707) (lf 855760899712466956) (lf 1007707) (lf 1007707))) (node (node (lf 3288604689) (lf 13422362648) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703204) (lf 8053932084) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999919527894007962) (lf 16443179078) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293467) (lf 999881586956828694) (lf 3293467) (lf 3293467))) (node (node (lf 10404368998033136959498) (lf 109961632350236) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161633475) (lf 8486529206778466173004) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 675614715459846152) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260747) (lf 127550328700960) (lf 3260747) (lf 3260747))) (node (node (lf 6644097059) (lf 1026932871938015272) (lf 6644097059) (lf 6644097059)) (node (lf 1679437) (lf 15033417824) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 8560145008904202862600) (lf 7315742821) (lf 7315742821)) (node (lf 3441021) (lf 792726997603581994) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 109960223064088) (lf 936845484885590064) (lf 548899)) (node (lf 125355869642914) (lf 125352379449384) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 134699302215688) (lf 5436465223) (lf 5436465223)) (node (lf 16040706222) (lf 8781623031379431981064) (lf 16040706222) (lf 16040706222))) (node (node (lf 80999653353768227677749252) (lf 123154362990688) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 12885426228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375923735) (lf 134704133701664) (lf 6375923735) (lf 6375923735)) (node (lf 3187075) (lf 828747003763834900) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 119855223881752) (lf 14161240211) (lf 14161240211)) (node (lf 12752224426) (lf 7822338331533634011208) (lf 12752224426) (lf 12752224426)) (node (lf 69825364451407) (lf 134704670638150) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 972859988790247446) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 8412697168098940895260) (lf 86322065875085) (lf 86322065875085)) (node (lf 6912794691) (lf 8486511196778003169364) (lf 6912794691) (lf 6912794691)) (node (lf 57731273252903) (lf 6272631650169745866760) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277151) (lf 7969786163542802956324) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1089541) (lf 1008892084880637959) (lf 114361557975110) (lf 1089541)) (node (lf 26940786663461) (lf 11543150636) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712209) (lf 1103500665089097736) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 7674512144379207122956) (lf 2023669) (lf 2023669))) (node (node (lf 647185) (lf 918820090991050776) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 1008922871206674484) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 1103478676869480486) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 101165002424340) (lf 3326217) (lf 3326217))) (node (node (lf 85771907383428) (lf 981870486713860124) (lf 85771907383428) (lf 85771907383428)) (node (lf 1432213954964602910) (lf 8486529204579442917448) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 53332689952801) (lf 1103512766159634536) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 936833390257684506) (lf 3391797) (lf 3391797))) (node (node (lf 6375596059) (lf 85770363551772) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745221) (lf 1008926170412744794) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720846502) (lf 8191102041038283653128) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309929) (lf 8560289139485441769508) (lf 3309929) (lf 3309929)))) (node (node (node (lf 738671712145571973) (lf 11543830572) (lf 972881979022819390) (lf 738671712145571973)) (node (lf 90068884478223274941366282) (lf 918828890037256236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322158224) (lf 1103512759985618956) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147495) (lf 747674508655378444) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 1026915279751708696) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 123152416636980) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 104576584825608357357961290) (lf 1103503965905731626) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162391) (lf 7674755343157132083220) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233367) (lf 918820090991247388) (lf 48930482233367) (lf 48930482233367)) (node (lf 141300197744825) (lf 8265123241897275113548) (lf 141300197744825) (lf 141300197744825)) (node (lf 1859683) (lf 666607516205088776) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 12348588064) (lf 3178821) (lf 3178821))) (node (node (lf 53328528777233) (lf 123151745187880) (lf 53328528777233) (lf 53328528777233)) (node (lf 99739700883462732043010058) (lf 14630764634) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638249700) (lf 855785093397463048) (lf 15638249700) (lf 15638249700)) (node (lf 3375481) (lf 1071957877524906022) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79791760605869319544422404) (lf 13691314252) (lf 999917870841004102) (lf 79791760605869319544422404)) (node (lf 11068532857727317475340) (lf 1008900881645305900) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933972254741) (lf 1103472078725873686) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711434936395595868) (lf 972854491232124940) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11879456909) (lf 981896874993221656) (lf 11879456909) (lf 11879456909)) (node (lf 12819308711) (lf 8456699956) (lf 12819308711) (lf 12819308711)) (node (lf 6241869853) (lf 134705074077790) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 8560027923010472411158) (lf 3490077) (lf 3490077))) (node (node (lf 120407060603027) (lf 8265060165114212745244) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734143692867) (lf 1026932873683042380) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731139018789) (lf 7969669054559328321544) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 122052099489824) (lf 3244369) (lf 3244369))) (node (node (lf 11476983971) (lf 981901273039798312) (lf 11476983971) (lf 11476983971)) (node (lf 51132458688581) (lf 15301689444) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315693613) (lf 972852292208853000) (lf 7315693613) (lf 7315693613)) (node (lf 3359103) (lf 1044936280029069354) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 119852807421959) (lf 7969930285327948841008) (lf 1204357)) (node (lf 125355869642884) (lf 868392) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 1103464381204840456) (lf 6375989323) (lf 6375989323)) (node (lf 958547) (lf 5534689831825006821388) (lf 958547) (lf 958547))) (node (node (lf 95118293082253) (lf 15435874315) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 13422362676) (lf 1433647) (lf 1433647)) (node (lf 12618104422856315682838) (lf 1103473179177041956) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 3318163) (lf 81368558338068) (lf 3318163) (lf 3318163))) (node (node (lf 46732801122323) (lf 123153758814232) (lf 46732801122323) (lf 46732801122323)) (node (lf 12752076954) (lf 918844283200045128) (lf 12752076954) (lf 12752076954)) (node (lf 105785658228184424664121374) (lf 1103509465611436106) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326251) (lf 972859988790263830) (lf 3326251) (lf 3326251))) (node (node (lf 86321998758028) (lf 981870489130188828) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933166964805) (lf 1026937270387376212) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777123) (lf 738665110377365512) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490145) (lf 909828290805055524) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 10470121500) (lf 130854232637510) (lf 4630585349)) (node (lf 57727649128487) (lf 864785693569187884) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396644407632502259728) (lf 666609718516678668) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 8781316788803793485836) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 10469212184) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 14227767348) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769417) (lf 134701315031078) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 972878684514615316) (lf 3293453) (lf 3293453))) (node (node (lf 954848892909928580) (lf 85769960357916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575599) (lf 13422641224) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517664) (lf 6272523563778688778248) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522869) (lf 101166075904032) (lf 3522869) (lf 3522869))) (node (node (lf 10671579287) (lf 94561490010152) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874249) (lf 8486529214475047567450) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498665) (lf 765686708007419912) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457387) (lf 828759099599880230) (lf 3457387) (lf 3457387)))) (node (node (node (lf 319495) (lf 119855827861556) (lf 127550328717380) (lf 319495)) (node (lf 11745452195) (lf 954857686116761644) (lf 11745452195) (lf 11745452195)) (node (lf 6107603027) (lf 1103473178103300116) (lf 6107603027) (lf 6107603027)) (node (lf 974951) (lf 8560081960708442816524) (lf 974951) (lf 974951))) (node (node (lf 1187857) (lf 119852807651352) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 125351439925300) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825607806998102042) (lf 1103486374122078256) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293463) (lf 8560289130689348747284) (lf 3293463) (lf 3293463))) (node (node (lf 48929945329673) (lf 1026906483658752028) (lf 48929945329673) (lf 48929945329673)) (node (lf 9445602264933595545776) (lf 119860458373196) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6778806307) (lf 8191020976244990836744) (lf 6778806307) (lf 6778806307)) (node (lf 3162439) (lf 127555697704992) (lf 3162439) (lf 3162439))) (node (node (lf 87045020344130017658339344) (lf 426024) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 120410416455883) (lf 1026943868396666976) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638233288) (lf 936849886690279432) (lf 15638233288) (lf 15638233288)) (node (lf 3473785) (lf 936839987327451174) (lf 3473785) (lf 3473785)))) (node (node (node (lf 109960357789828) (lf 112159246762060) (lf 1071984262045827142) (lf 109960357789828)) (node (lf 130304007577771) (lf 8486529189186280128556) (lf 130304007577771) (lf 130304007577771)) (node (lf 102762974708232082422267924) (lf 134700241289238) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007277) (lf 8560289126291302236172) (lf 2007277) (lf 2007277))) (node (node (lf 14027202705) (lf 112158642372632) (lf 14027202705) (lf 14027202705)) (node (lf 12819161239) (lf 918839885556187200) (lf 12819161239) (lf 12819161239)) (node (lf 6241820749) (lf 134702925660222) (lf 6241820749) (lf 6241820749)) (node (lf 3244321) (lf 747680006213517334) (lf 3244321) (lf 3244321))) (node (node (lf 14698111123) (lf 112160655638556) (lf 14698111123) (lf 14698111123)) (node (lf 46734412161093) (lf 112158642618444) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076771388835266596) (lf 7453178234893030866952) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391829) (lf 1044957166320730144) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 116556286296104) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 15301853284) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 936823494653034504) (lf 15906480301) (lf 15906480301)) (node (lf 3473791) (lf 101166881488944) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 286725) (lf 9060024331) (lf 1044936280431722544) (lf 286725)) (node (lf 55528894308389) (lf 119853881704488) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323533) (lf 15436021862) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324271) (lf 7969903241739952013320) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 614411) (lf 14630838362) (lf 8781695128555888640080) (lf 614411)) (node (lf 97318390243469) (lf 126455380754476) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098997070630109332) (lf 134700509741082) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 14093884496544902529118) (lf 6493929535256949604372) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3422724115) (lf 116556286296088) (lf 3422724115) (lf 3422724115)) (node (lf 135252682408086) (lf 123158187999296) (lf 135252682408086) (lf 135252682408086)) (node (lf 69825498701915) (lf 134703730999364) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 972878684648833046) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 8412670146501176623132) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 8412697198885266473044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229092) (lf 74771354353672) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424599) (lf 8560036937906308562980) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597575) (lf 196619) (lf 111063023042628) (lf 1597575)) (node (lf 10847144904496058220550) (lf 8456699944) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027448523) (lf 1103478674856214536) (lf 14027448523) (lf 14027448523)) (node (lf 1007715) (lf 6272559594774731063308) (lf 1007715) (lf 1007715))) (node (node (lf 112711552835717) (lf 983051) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 1026932871938015284) (lf 3154468903) (lf 3154468903)) (node (lf 5973385241) (lf 134701180829732) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 6493992585651732906004) (lf 3514795) (lf 3514795))) (node (node (lf 46732801187861) (lf 983064) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559197) (lf 954873080621727816) (lf 12953559197) (lf 12953559197)) (node (lf 123160269373598) (lf 1103512764549021776) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522861) (lf 8560289131788860375062) (lf 3522861) (lf 3522861))) (node (node (lf 1302559) (lf 1008892086894460956) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 14227947604) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526567) (lf 6272640657369000624136) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424613) (lf 1071946878650187812) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 1105960) (lf 1044953873154637912) (lf 4630814725)) (node (lf 57727649128457) (lf 900814491930394668) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724066449) (lf 1103478675124649996) (lf 114912724066449) (lf 114912724066449)) (node (lf 958565) (lf 693631313126834188) (lf 958565) (lf 958565))) (node (node (lf 1695889) (lf 123151745089560) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 1035947767908483124) (lf 1450033) (lf 1450033)) (node (lf 123159866671304) (lf 1103503965637296166) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260687) (lf 936830091722784788) (lf 3260687) (lf 3260687))) (node (node (lf 10256524826167014998022) (lf 8043555121041219354652) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356162593) (lf 8265096220299510841420) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490649) (lf 8190984947447971807240) (lf 141302345490649) (lf 141302345490649)) (node (lf 3350935) (lf 101166210138144) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 1008900880973791272) (lf 14966841503) (lf 14966841503)) (node (lf 128107668906121) (lf 1035947768177016922) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500738601) (lf 792708305771692040) (lf 66527500738601) (lf 66527500738601)) (node (lf 3285391) (lf 101166210383910) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 105562176946240) (lf 1044953867785797700) (lf 1122313)) (node (lf 24741897609229) (lf 8486484153190006341676) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 134700107087892) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988130267224) (lf 936849886958714892) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 2214731785) (lf 12885426200) (lf 2214731785) (lf 2214731785)) (node (lf 105564995944592) (lf 126451891093556) (lf 105564995944592) (lf 105564995944592)) (node (lf 122060489244826) (lf 1103509463866605616) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195163) (lf 82468069965846) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 123158993305676) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 6124994647185017716744) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 114354578554912) (lf 3162443) (lf 3162443))) (node (node (lf 2885984291) (lf 13422362664) (lf 2885984291) (lf 2885984291)) (node (lf 981897982156300426) (lf 123153356243040) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 109412288167125515646877738) (lf 855758700554993672) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375485) (lf 8191327237512327004198) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548875) (lf 9060024344) (lf 936845484885573680) (lf 548875)) (node (lf 125905692565667) (lf 15033172008) (lf 125905692565667) (lf 125905692565667)) (node (lf 129756332400780) (lf 1032298) (lf 129756332400780) (lf 129756332400780)) (node (lf 16040902862) (lf 8560226073697495678984) (lf 16040902862) (lf 16040902862))) (node (node (lf 1663115) (lf 1026943867054456843) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 11543707692) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376071191) (lf 16443179040) (lf 6376071191) (lf 6376071191)) (node (lf 17248821441) (lf 7674521155976508391444) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161191059) (lf 119853881704472) (lf 14161191059) (lf 14161191059)) (node (lf 12819341467) (lf 12885884992) (lf 12819341467) (lf 12819341467)) (node (lf 69825498701903) (lf 134705744511044) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375401) (lf 8560145016600784257046) (lf 3375401) (lf 3375401))) (node (node (lf 10478164982626875817996) (lf 954848890963263516) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4899528771) (lf 981901275053113428) (lf 4899528771) (lf 4899528771)) (node (lf 1892455) (lf 999873890375434248) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 828759099465662500) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 774704906874748956) (lf 127555697705028) (lf 1597587)) (node (lf 15503515811) (lf 1008900880973856812) (lf 15503515811) (lf 15503515811)) (node (lf 16040714443) (lf 134699301781512) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 666609715228344332) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 1138814) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 112158239719476) (lf 7449468967) (lf 7449468967)) (node (lf 8120901705) (lf 1103509463061299236) (lf 8120901705) (lf 8120901705)) (node (lf 3227913) (lf 747678906701889556) (lf 3227913) (lf 3227913))) (node (node (lf 83418980840614172431630340) (lf 85765396955164) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 69823350956063) (lf 123158724870216) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 1103509466953613406) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 828753601236353050) (lf 3309873) (lf 3309873))) (node (node (lf 6375612447) (lf 1035913683316555804) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852101) (lf 14228111444) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071984270166999206) (lf 747672309632122888) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3424615) (lf 1071946878650204196) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000375941) (lf 900814492534374444) (lf 104458302816318) (lf 10000375941)) (node (lf 1400875) (lf 8412634126500250615852) (lf 1400875) (lf 1400875)) (node (lf 8265082710607389065360) (lf 134699570216972) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007253) (lf 8560027917512914272268) (lf 2007253) (lf 2007253))) (node (node (lf 1302663) (lf 864785690750451736) (lf 1302663) (lf 1302663)) (node (lf 35737416605713) (lf 119855223881780) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794139) (lf 134701583466538) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 972858889278636052) (lf 3195157) (lf 3195157))) (node (node (lf 13745439023113) (lf 774704905868115996) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691421881) (lf 116561923440716) (lf 106115691421881) (lf 106115691421881)) (node (lf 140752589668568) (lf 6124985639985762959368) (lf 140752589668568) (lf 140752589668568)) (node (lf 3506497) (lf 101166881308704) (lf 3506497) (lf 3506497))) (node (node (lf 35736342732825) (lf 94566456066088) (lf 35736342732825) (lf 35736342732825)) (node (lf 127557845983368) (lf 119854821359706) (lf 127557845983368) (lf 127557845983368)) (node (lf 13282196222757367775272) (lf 8191147077034557440008) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3359091) (lf 972878685722574886) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79790579942186610048679940) (lf 13422878792) (lf 972891874627551302) (lf 79790579942186610048679940)) (node (lf 59926403915789) (lf 981879285223211052) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 1103500665894404116) (lf 1744981) (lf 1744981)) (node (lf 1007725) (lf 76970512121868) (lf 1007725) (lf 1007725))) (node (node (lf 5436088337) (lf 109959216431128) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461703188) (lf 8456585268) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321755) (lf 134703731900490) (lf 6510321755) (lf 6510321755)) (node (lf 3326235) (lf 1044917583901622294) (lf 3326235) (lf 3326235))) (node (node (lf 10671595675) (lf 900805695837372444) (lf 10671595675) (lf 10671595675)) (node (lf 15235375299) (lf 1026932872340865100) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 675614715594063880) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 111055641034784) (lf 3342667) (lf 3342667))) (node (node (lf 11208532131) (lf 112157300195368) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 123153759010912) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 74771488866312) (lf 7315742797) (lf 7315742797)) (node (lf 3473789) (lf 8560081977201117233194) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955994812427) (lf 972874282441424944) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 125352782102568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 134701181263908) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 8560289124092278980616) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000833945388945089052676) (lf 123154363039840) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 105561572507700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7986536471) (lf 134704670638112) (lf 7986536471) (lf 7986536471)) (node (lf 3195139) (lf 738671705165398036) (lf 3195139) (lf 3195139))) (node (node (lf 945840594210685075) (lf 1026943867054456856) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12752224410) (lf 8265060189303468556360) (lf 12752224410) (lf 12752224410)) (node (lf 69825364451359) (lf 134705073340486) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195179) (lf 999881586957123606) (lf 3195179) (lf 3195179))) (node (node (lf 103914386186389) (lf 981870487788011548) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217785703672605851654) (lf 123159530176596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 6493992579054663139336) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 8560081973902582349860) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 10469212167) (lf 118759604551750) (lf 872488965)) (node (lf 22542605918217) (lf 94566053478444) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750395977) (lf 1103503963624030216) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007267) (lf 7969660049559096819724) (lf 2007267) (lf 2007267))) (node (node (lf 385055) (lf 954848888546885656) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 1026937269984591924) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332377) (lf 101166210785318) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 101165002440724) (lf 3178765) (lf 3178765))) (node (node (lf 954848892909928580) (lf 1008892084880736284) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581247) (lf 125357748158536) (lf 1581247) (lf 1581247)) (node (lf 53332555735073) (lf 5460866824533992112136) (lf 53332555735073) (lf 53332555735073)) (node (lf 3424565) (lf 972862187813519386) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 10469965852) (lf 4228112407) (lf 4228112407)) (node (lf 48933166948361) (lf 123159932829786) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841)) (node (lf 3359083) (lf 8781650068370359042084) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1105927) (lf 11543863340) (lf 114354578571332) (lf 1105927)) (node (lf 10994736874783114616842) (lf 918828890439909420) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1008921229187940496) (lf 1103464382010146836) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 991351) (lf 8560054939110678544396) (lf 991351) (lf 991351))) (node (node (lf 1695903) (lf 11543085080) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681310224) (lf 15033172020) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 104576584825608357357961242) (lf 1103509463463952426) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211543) (lf 8191327227616722354196) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346057) (lf 954848888547082268) (lf 48929945346057) (lf 48929945346057)) (node (lf 141300197744817) (lf 8412697194487219961932) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913040483) (lf 666607516339306504) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 12348604448) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293661) (lf 125351036878888) (lf 53330676293661) (lf 53330676293661)) (node (lf 99740291179273090748661770) (lf 119855224127578) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108541542600) (lf 101164197117960) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408249) (lf 91264163282982) (lf 3408249) (lf 3408249)))) (node (node (node (lf 79791760605869320014209030) (lf 13690830859) (lf 1044953867785797702) (lf 79791760605869320014209030)) (node (lf 11068532859376786243596) (lf 123156845821996) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51132995510293) (lf 1103473178237517846) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105589) (lf 999876089399001100) (lf 2105589) (lf 2105589))) (node (node (lf 14026940557) (lf 1008918473160097816) (lf 14026940557) (lf 14026940557)) (node (lf 12819308695) (lf 109964048269376) (lf 12819308695) (lf 12819308695)) (node (lf 6510321749) (lf 134705745166440) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 8781388851895389683734) (lf 3522845) (lf 3522845))) (node (node (lf 14698127515) (lf 8412634117704157593628) (lf 14698127515) (lf 14698127515)) (node (lf 55530236715075) (lf 126457528238156) (lf 55530236715075) (lf 55530236715075)) (node (lf 59930162274341) (lf 8191029983444245594120) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260753) (lf 127550328717344) (lf 3260753) (lf 3260753))) (node (node (lf 15235080355) (lf 1008922871206674472) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 125352379498596) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 999873890375729160) (lf 7315497005) (lf 7315497005)) (node (lf 3383707) (lf 936842186350706730) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 123154362794008) (lf 8191327243009885143088) (lf 1335429)) (node (lf 1368103) (lf 8053932072) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 134699301470216) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 5682263784414951669772) (lf 1007735) (lf 1007735))) (node (node (lf 112710479126669) (lf 126452897923174) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 109959619084340) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 1103478676735262756) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 936830091722489876) (lf 3326211) (lf 3326211))) (node (node (lf 29139004497941) (lf 15301640216) (lf 29139004497941) (lf 29139004497941)) (node (lf 1581245) (lf 8043735289215570313288) (lf 1581245) (lf 1581245)) (node (lf 123710025195727) (lf 1071967769841221706) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375405) (lf 999881586957139990) (lf 3375405) (lf 3375405))) (node (node (lf 103364630364308) (lf 8412724189696705167388) (lf 103364630364308) (lf 103364630364308)) (node (lf 57729259987013) (lf 125358553464916) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643239) (lf 7969732104954111623176) (lf 128108608643239) (lf 128108608643239)) (node (lf 3514795) (lf 972878685588357156) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 85770967695388) (lf 936859785516154954) (lf 1409392645)) (node (lf 57727112241161) (lf 105564659515436) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858317001) (lf 1103463281961631756) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 675616914483101708) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 85769960259608) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 116556286296116) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769369) (lf 134701315047462) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 1044936278552674324) (lf 3326221) (lf 3326221))) (node (node (lf 116558702747780) (lf 774704901304713244) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953575583) (lf 13422755912) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600452128) (lf 630578719186059272) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162431) (lf 90164651393056) (lf 3162431) (lf 3162431))) (node (node (lf 12819095707) (lf 864785690750451752) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745161) (lf 1026940568922259546) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755017) (lf 765686708141637640) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506539) (lf 792724798580326438) (lf 3506539) (lf 3506539)))) (node (node (node (lf 581639) (lf 1105972) (lf 972891874627551300) (lf 581639)) (node (lf 783720904639398026) (lf 116559775957036) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 745555) (lf 1103478675661520916) (lf 745555) (lf 745555)) (node (lf 2023655) (lf 8781442889593360089100) (lf 2023655) (lf 2023655))) (node (node (lf 1140957193) (lf 125351036878872) (lf 1140957193) (lf 1140957193)) (node (lf 105564995961004) (lf 15301640244) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245066955) (lf 134701986119728) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 693636810550755350) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233353) (lf 1035913683047710748) (lf 48930482233353) (lf 48930482233353)) (node (lf 1153027620231151800) (lf 981896877006602316) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181492323) (lf 8559955857719852957704) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 130854232637472) (lf 3211591) (lf 3211591))) (node (node (lf 87046200935750735069642768) (lf 8053489704) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 120410282221763) (lf 126458870415456) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076604459) (lf 972878683709308936) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506553) (lf 972868784883286054) (lf 3506553) (lf 3506553)))) (node (node (node (lf 109960827576454) (lf 14227767307) (lf 8191327257303536304202) (lf 109960827576454)) (node (lf 95119232770189) (lf 1026915280154820652) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726246480931749908) (lf 134700241305622) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007229) (lf 8781650055176219508748) (lf 2007229) (lf 2007229))) (node (node (lf 936845489248239752) (lf 981901273039798296) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16577454231) (lf 116561118134336) (lf 16577454231) (lf 16577454231)) (node (lf 6241820701) (lf 1103496270666399806) (lf 6241820701) (lf 6241820701)) (node (lf 3277089) (lf 8781415873493153955862) (lf 3277089) (lf 3277089))) (node (node (lf 8043492070650799079562) (lf 918820093944234012) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55530505183301) (lf 13691191372) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304034852) (lf 738665108095631368) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424597) (lf 1071978764487606304) (lf 3424597) (lf 3424597))) (node (node (lf 55528088969251) (lf 116556688949288) (lf 55528088969251) (lf 55528088969251)) (node (lf 51132458639373) (lf 125352782266468) (lf 51132458639373) (lf 51132458639373)) (node (lf 130307430383788) (lf 972852292208869384) (lf 130307430383788) (lf 130307430383788)) (node (lf 3539327) (lf 909828291610361904) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 548869) (lf 112159246352395) (lf 1071957878195994672) (lf 548869)) (node (lf 55528894341157) (lf 14630469672) (lf 55528894341157) (lf 55528894341157)) (node (lf 129756332400842) (lf 15436071014) (lf 129756332400842) (lf 129756332400842)) (node (lf 69826438291535) (lf 8191264170624869285896) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155211) (lf 14630469643) (lf 8560289168072744091736) (lf 1155211)) (node (lf 130304007577765) (lf 11543593004) (lf 130304007577765) (lf 130304007577765)) (node (lf 134154714497172) (lf 134701180551200) (lf 134154714497172) (lf 134154714497172)) (node (lf 14093884496544902529086) (lf 828744804740546580) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812127763) (lf 116556688949272) (lf 1812127763) (lf 1812127763)) (node (lf 135252279607446) (lf 1026926275271098432) (lf 135252279607446) (lf 135252279607446)) (node (lf 6510338127) (lf 134704133701700) (lf 6510338127) (lf 6510338127)) (node (lf 3227943) (lf 1044936278686892054) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 8486457122796149047324) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 8486484175180238897236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099005867797004452) (lf 74771488571400) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490135) (lf 8781397866791225835556) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204363) (lf 1138712) (lf 114361557975108) (lf 1204363)) (node (lf 10847144907794660253702) (lf 918828887084269612) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14966989007) (lf 134702523547656) (lf 14966989007) (lf 14966989007)) (node (lf 1007699) (lf 6493920523659648335884) (lf 1007699) (lf 1007699))) (node (node (lf 112711552966797) (lf 1138808) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 1035940071326974004) (lf 4228243499) (lf 4228243499)) (node (lf 6510288969) (lf 1103492970386636836) (lf 6510288969) (lf 6510288969)) (node (lf 3383707) (lf 828752501322055700) (lf 3383707) (lf 3383707))) (node (node (lf 46732801122309) (lf 1032216) (lf 46732801122309) (lf 46732801122309)) (node (lf 12684992669) (lf 8265123239698251857992) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 1103503968992739416) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 8781650060673777647638) (lf 3178801) (lf 3178801))) (node (node (lf 2214846491) (lf 8486529180390187106332) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745223) (lf 116556286476372) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726941351) (lf 6494001586253917896712) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457381) (lf 936838887815823396) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9463472261) (lf 327691) (lf 1044957171689521246) (lf 9463472261)) (node (lf 10920940892388331929636) (lf 7822338316140471222316) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 123709085556881) (lf 134702523580428) (lf 123709085556881) (lf 123709085556881)) (node (lf 958549) (lf 101164465258508) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 125351036780568) (lf 1302667) (lf 1302667)) (node (lf 35737416622125) (lf 119853881704500) (lf 35737416622125) (lf 35737416622125)) (node (lf 15034163412) (lf 1103509463195516966) (lf 15034163412) (lf 15034163412)) (node (lf 3293455) (lf 972858889278619668) (lf 3293455) (lf 3293455))) (node (node (lf 10671546515) (lf 8412490002516081475612) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028272) (lf 8412670172889455689804) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 5534689829625983565832) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375425) (lf 91264163037216) (lf 3375425) (lf 3375425))) (node (node (lf 35736342749213) (lf 1026915279751708712) (lf 35736342749213) (lf 35736342749213)) (node (lf 127557846040777) (lf 126458467762266) (lf 127557846040777) (lf 127557846040777)) (node (lf 57731139051561) (lf 792708305905909768) (lf 57731139051561) (lf 57731139051561)) (node (lf 3309935) (lf 101166210400294) (lf 3309935) (lf 3309935)))) (node (node (node (lf 40133852209157) (lf 105562176995392) (lf 1071975465952673860) (lf 40133852209157)) (node (lf 26941055082509) (lf 981879283881033772) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 936830094205911060) (lf 14698569923) (lf 14698569923)) (node (lf 1040507) (lf 999900281742016524) (lf 1040507) (lf 1040507))) (node (node (lf 3288473609) (lf 954873077803057176) (lf 3288473609) (lf 3288473609)) (node (lf 3557187619) (lf 126452293746740) (lf 3557187619) (lf 3557187619)) (node (lf 122060489179290) (lf 1103512762401538096) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244315) (lf 936831191234117654) (lf 3244315) (lf 3244315))) (node (node (lf 10404098780955983101962) (lf 8043681221830785957916) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5033730115) (lf 1008918474770874444) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 6493929528659879837704) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 118753161936928) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 954875276826345512) (lf 2886000675) (lf 2886000675)) (node (lf 981896882577490058) (lf 123153758896224) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 109412288176132714901618730) (lf 855758700689211400) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391869) (lf 8781650069469870669862) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 94567060045848) (lf 972874282441408560) (lf 286739)) (node (lf 125905692565637) (lf 123153356161064) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 8456700010) (lf 1695823) (lf 1695823)) (node (lf 16040902830) (lf 8191327221019652587528) (lf 16040902830) (lf 16040902830))) (node (node (lf 1155085) (lf 123152416636939) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 11543756844) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973270551) (lf 16442228768) (lf 5973270551) (lf 5973270551)) (node (lf 17248813248) (lf 7969669061156398088212) (lf 17248813248) (lf 17248813248))) (node (node (lf 10403111059) (lf 14630469656) (lf 10403111059) (lf 10403111059)) (node (lf 12684976283) (lf 12885934144) (lf 12684976283) (lf 12684976283)) (node (lf 69825498701855) (lf 134706147213380) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457321) (lf 82468070260758) (lf 3457321) (lf 3457321))) (node (node (lf 10478164980977407000588) (lf 954848891365916700) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302198343) (lf 981901275455766612) (lf 5302198343) (lf 5302198343)) (node (lf 61029942616135) (lf 1044909887320227848) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473755) (lf 792723698934480932) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597603) (lf 85770967089180) (lf 130854232637508) (lf 1597603)) (node (lf 15503581351) (lf 1026915279751774252) (lf 15503581351) (lf 15503581351)) (node (lf 16040845519) (lf 1103492968507588616) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 666609715362562060) (lf 679987) (lf 679987))) (node (node (lf 7527046286980775231620) (lf 9060728952) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 112158642372660) (lf 7449600047) (lf 7449600047)) (node (lf 5973286937) (lf 1071946879120293924) (lf 5973286937) (lf 5973286937)) (node (lf 3260681) (lf 7674593213570546450452) (lf 3260681) (lf 3260681))) (node (node (lf 117108525670547) (lf 918820090991149084) (lf 117108525670547) (lf 117108525670547)) (node (lf 1432179870104141854) (lf 1008916275747618888) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 53332690018385) (lf 1071978764957499486) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326257) (lf 101165405077530) (lf 3326257) (lf 3326257))) (node (node (lf 2080595991) (lf 126454307012636) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874309) (lf 116556689244244) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108013067185963174) (lf 7674593206973476683784) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3457383) (lf 8191327236412815376420) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 1008900880973791243) (lf 972881979022803006) (lf 11074117765)) (node (lf 58826892337187) (lf 918828889097732140) (lf 58826892337187) (lf 58826892337187)) (node (lf 941365585509941392) (lf 1103500665357533196) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 8781388846397831544844) (lf 2023543) (lf 2023543))) (node (node (lf 1433735) (lf 900814488306286616) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 1026943867054456884) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52233044189259) (lf 134701583482922) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227925) (lf 999880487445512212) (lf 3227925) (lf 3227925))) (node (node (lf 48929945346069) (lf 774704906270769180) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691421873) (lf 954875279242330188) (lf 106115691421873) (lf 106115691421873)) (node (lf 140752589668560) (lf 6493920521460625080328) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522881) (lf 96761721258016) (lf 3522881) (lf 3522881))) (node (node (lf 53328528777241) (lf 112155286732840) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 119855224012890) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 8560081958509419560968) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391859) (lf 999900283486847014) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760533807327459983364) (lf 13422362635) (lf 999913472794427462) (lf 79791760533807327459983364)) (node (lf 11068532859376786292772) (lf 8412724198492798189612) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133264076869) (lf 1103509461987557396) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007709) (lf 1071933684510654476) (lf 1007709) (lf 1007709))) (node (node (lf 5436219409) (lf 109959619084312) (lf 5436219409) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 983092) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241869909) (lf 134704134553680) (lf 6241869909) (lf 6241869909)) (node (lf 3391773) (lf 738672806824542230) (lf 3391773) (lf 3391773))) (node (node (lf 120407194837147) (lf 7822338307344378200092) (lf 120407194837147) (lf 120407194837147)) (node (lf 124258908455107) (lf 125358016593996) (lf 124258908455107) (lf 124258908455107)) (node (lf 59930430971973) (lf 7453160220494521352200) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178833) (lf 114354578571296) (lf 3178833) (lf 3178833))) (node (node (lf 11476967587) (lf 13690830888) (lf 11476967587) (lf 11476967587)) (node (lf 59928820162635) (lf 126459138850916) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742765) (lf 909801896486141960) (lf 7315742765) (lf 7315742765)) (node (lf 3506557) (lf 101166478819370) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 109960491499544) (lf 999895880608301104) (lf 1106053)) (node (lf 125355399856260) (lf 15435874344) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449747535) (lf 1103458883646619656) (lf 7449747535) (lf 7449747535)) (node (lf 131407076245678) (lf 8781650052977196253192) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000834017446539126980612) (lf 15301640199) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 918844280247222324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104422856315781190) (lf 134705073340448) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3227907) (lf 101165002129428) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 15033171992) (lf 1220629) (lf 1220629)) (node (lf 104466222497946) (lf 8412634141893413404744) (lf 104466222497946) (lf 104466222497946)) (node (lf 8523604047) (lf 134705744511046) (lf 8523604047) (lf 8523604047)) (node (lf 3244331) (lf 1044917583901917206) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186381) (lf 119857237147676) (lf 103914386186381) (lf 103914386186381)) (node (lf 1646665) (lf 1008922872817385556) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 828752500516749320) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408225) (lf 8781442902787499622436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409359877) (lf 10470088732) (lf 122058139484230) (lf 1409359877)) (node (lf 57727112241189) (lf 94566456131628) (lf 57727112241189) (lf 57727112241189)) (node (lf 101553310987325458780586000) (lf 1103509461182251016) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 8191020978444014092300) (lf 2007251) (lf 2007251))) (node (node (lf 647199) (lf 1026906483658555416) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 1035944469373550644) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865737) (lf 134702523793446) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 909828289731313684) (lf 3195149) (lf 3195149))) (node (node (lf 116558702747794) (lf 1026906483658653724) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953575599) (lf 1026930674257133640) (lf 12953575599) (lf 12953575599)) (node (lf 53332287299617) (lf 5534653800828964536328) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473717) (lf 747687700647411744) (lf 3473717) (lf 3473717))) (node (node (lf 6375596055) (lf 10470015004) (lf 6375596055) (lf 6375596055)) (node (lf 57729259970569) (lf 1008926171352268890) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 8781397851398063046664) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391851) (lf 8781695104366632828964) (lf 3391851) (lf 3391851)))) (node (node (node (lf 73735) (lf 109960223064116) (lf 118753161953348) (lf 73735)) (node (lf 11745468587) (lf 8043735273822407524396) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 134700106776596) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 792710504794947596) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695919) (lf 112155286732824) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 123153356161076) (lf 106114751783085) (lf 106114751783085)) (node (lf 104576584825608357357895706) (lf 1103512761998884906) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227927) (lf 8560262109091584475156) (lf 3227927) (lf 3227927))) (node (node (lf 18143619751945) (lf 981870486713958428) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115557171377) (lf 8486484170782192386124) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181475939) (lf 7674512142180183867400) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 118759604551712) (lf 3227973) (lf 3227973))) (node (node (lf 53328528744465) (lf 126450682724392) (lf 53328528744465) (lf 53328528744465)) (node (lf 99740291233317385788735498) (lf 1026943867457142880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108541542600) (lf 101164197134344) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424633) (lf 972868784883269670) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79174032212100) (lf 13691347020) (lf 1071975465952673862) (lf 79174032212100)) (node (lf 97318390292645) (lf 1008900882584829996) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632900) (lf 1103478675795738646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105581) (lf 1044912086343794700) (lf 2105581) (lf 2105581))) (node (node (lf 11879456905) (lf 112157300195352) (lf 11879456905) (lf 11879456905)) (node (lf 16577454265) (lf 918839884214009920) (lf 16577454265) (lf 16577454265)) (node (lf 6510321741) (lf 134706147819630) (lf 6510321741) (lf 6510321741)) (node (lf 3178785) (lf 828753600967917590) (lf 3178785) (lf 3178785))) (node (node (lf 10671579283) (lf 8486421093999130017820) (lf 10671579283) (lf 10671579283)) (node (lf 55530505150531) (lf 13691076684) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076773038304280644) (lf 8559964864919107715080) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342673) (lf 130849266253856) (lf 3342673) (lf 3342673))) (node (node (lf 15235113123) (lf 1026937269984591912) (lf 15235113123) (lf 15235113123)) (node (lf 51132727140421) (lf 125352782151780) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676941) (lf 1044909887320522760) (lf 15906676941) (lf 15906676941)) (node (lf 3408255) (lf 8781695107665167712298) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 126452897726488) (lf 8781650074967428808752) (lf 1597573)) (node (lf 56627600613411) (lf 8456585256) (lf 56627600613411) (lf 56627600613411)) (node (lf 6375989319) (lf 1103472077786349576) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 666609712812425228) (lf 974947) (lf 974947))) (node (node (lf 112711552868493) (lf 868363) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 954875276826345524) (lf 3288719399) (lf 3288719399)) (node (lf 6510288981) (lf 134702523777060) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 972858889278324756) (lf 3350935) (lf 3350935))) (node (node (lf 46731190542357) (lf 15435874328) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548461) (lf 8265096218100487585864) (lf 1548461) (lf 1548461)) (node (lf 123710025195679) (lf 1103500669920936016) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391789) (lf 1044917583901933590) (lf 3391789) (lf 3391789))) (node (node (lf 103364630364300) (lf 1008892085552283676) (lf 103364630364300) (lf 103364630364300)) (node (lf 40136939708425) (lf 1026937271326900308) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726957799) (lf 8191093033839028895752) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539297) (lf 999900283352629284) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483134469) (lf 94567060045864) (lf 1044946176573243466) (lf 2483134469)) (node (lf 26940786647049) (lf 8043681230626878980140) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085573325) (lf 666609718919331852) (lf 123709085573325) (lf 123709085573325)) (node (lf 135256306630866) (lf 675616914617319436) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 1187975) (lf 85770362912792) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 116556688949300) (lf 12819226791) (lf 12819226791)) (node (lf 66526426767385) (lf 1103492970520854566) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 1071957876316946452) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 7379472334386467536924) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 13422805064) (lf 1564847) (lf 1564847)) (node (lf 12986944728738332016672) (lf 630578719320277000) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244351) (lf 999889283538255904) (lf 3244351) (lf 3244351))) (node (node (lf 14966579355) (lf 918828887084204072) (lf 14966579355) (lf 14966579355)) (node (lf 128107668971721) (lf 125358956118106) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500754985) (lf 7969759126551875895304) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539307) (lf 8560081975002093977638) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1122439) (lf 425995) (lf 999913472794427460) (lf 1122439)) (node (lf 1417261) (lf 954857687458938924) (lf 1417261) (lf 1417261)) (node (lf 679955) (lf 134702523645972) (lf 679955) (lf 679955)) (node (lf 13872496543863466164312) (lf 101164465553420) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731789) (lf 426008) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409680) (lf 125352379449396) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245066907) (lf 134701986136112) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424537) (lf 693636810684973078) (lf 3424537) (lf 3424537))) (node (node (lf 10330573015638421454868) (lf 10469408796) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1153027620231151792) (lf 981896877409255500) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6913024067) (lf 5682272789415183171592) (lf 6913024067) (lf 6913024067)) (node (lf 3227975) (lf 104458302767136) (lf 3227975) (lf 3227975))) (node (node (lf 87046201075363972919787536) (lf 8456142888) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 120410416439491) (lf 1035951067651424352) (lf 120410416439491) (lf 120410416439491)) (node (lf 109412288176133265261609034) (lf 999900281473581064) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539321) (lf 999890383050162214) (lf 3539321) (lf 3539321)))) (node (node (node (lf 106507) (lf 14228217940) (lf 8781650089261079969866) (lf 106507)) (node (lf 130303739125925) (lf 125355869110316) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726248130400518164) (lf 1103496267982045206) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1941693) (lf 8781695091172493295628) (lf 1941693) (lf 1941693))) (node (node (lf 1204243) (lf 1026937269984591896) (lf 1204243) (lf 1204243)) (node (lf 16577257623) (lf 981890278997311552) (lf 16577257623) (lf 16577257623)) (node (lf 6241755165) (lf 1103500668712976446) (lf 6241755165) (lf 6241755165)) (node (lf 3195173) (lf 792716002353086486) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 918820094346887196) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 13691240524) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425509) (lf 747672307484590088) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490133) (lf 6494001601647080685604) (lf 3490133) (lf 3490133))) (node (node (lf 55528894275619) (lf 1008926169741606952) (lf 55528894275619) (lf 55528894275619)) (node (lf 130306155323595) (lf 15435907174) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 999873890375745544) (lf 1957999) (lf 1957999)) (node (lf 9059893259) (lf 936849889374634032) (lf 9059893259) (lf 9059893259)))))))
set_option maxRecDepth 524288 in
private def p35492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47c606282e2a3df1ab438b51dd81ce10648ee51eb8822015c1b491eaa3db015c8f5c3a507291b0e36180baa3d3009406c51e7885a184a8f2c2bd0c251b0e36186ad00e11b2636480baa3c7030406982de87af17741eb51e18a66431a8efc6ad0ee5477612283ab0ebf015c3af474181761b143e28741065d476e05d86c50f8a1d0419951a382a2468a8ecc6bf0175475e10d82228f9f1fa43e78630a3ab0ca418451d380ae08d401c806ca3a305440728239053e1c2a8e7c58d0c2d473602b803b076e01ba8e5c34505a94726299843aa2bb0354069913b8b42185a385c05722ba1e543858221001e001489d515d80ae1ac436d915ca38f097c16d51c5856a0c0a8a1c0150176450c34a47198f2a1c628e1c0610292070418151c1821246f28dfc533082a431a8dec061038605228dac1b1010246d23abc7d10ead46ee0f78294a3730d7c18547638e8a1d8a8dbc35105c546d619781670e861e543755153a2a602ea13ec04f04fa46ce0f782108d831b0405d5145817645140b350c7817610ec86386bea36346641a551af86a20c228bec05122f946b602b80dd012601bc8d5c6ad0d7146a60838144a34f13b422e850309a9468606991a084a3020c1284247848e1c3c3ed51898c8646228d2c2cb0695468e02b80e50352076c0a286d70df5468606082e2a1db017c02490eca33f03cc8c9519d8eee1d1435e519b85660b8a8b6c08701e60a148b651998fae1d2a8cbc2f306bd46568ca811d024226228cac901024a22e28c9c28505bd4646330918f8ce61f543f487e68e1f1f2c387518d818203348ad46638c86116c25c84ef0cc51a96352877ea317115429d51898ca219828c3c7f70f171fa43c547d78fb21f5a8c2c6c701751dee3f4877a8d13196428486888d431a8433951838852184a3f9c7f50fe64442366c6cd0fc61aaa8c0c42901b11a7e078869ea2ff0b0c309517d83da0842890c0c1018e4482303c05b0d8a1c2405d860704511c4e3f08712a1d7012c875517b83ce165411447078fa21c1a8bcc6fb0d5b1f44356517380b608e48b9517780b205128bac64905d6443c3305173806e01b235bc7e30d6d449689282d0a17318c433990b90f9945c63538688a2df190c3539110a2db013c054469981761b0c34c8707044d457e041805b03ce457c12987050e2b1f8c38a516b80b6457a8b4c1a7030602ec04a91538d7e1f8435a470381c2099c168469f810e011c054469b8ec602ec34f86c88d271c0c38586930d361aa43b09152a2cf1b0c05d475f81761afc36186930d321aa43af9153a2a601c28b2c0bb072a1b0c8b1c7d10ebd458638587950ec1457e0f38222a2bb01b40018144a19b012c86647298d6e1f8c394515b809201da8acc08d084a03628abd15501751b5e3e886d6a2ab1b1436c81448e5b1a6c3965153800e0e52369c7e10da545461028a32a29f01b4891c0bb22461aa2374c7c50dd1453605d86c30d321c1c1105137a26e1c0a8a5c1af028945263f087028dcb1f8c3725147885614aa3adc7e10eb5451637291438fc61b028a0c6e90f8a1daa89fc6f703b944f60788076a277051403691398da644de3f086a8a26b1be4899c7e30d99436604690d8a2631a6c385512f808e01da896c7f70f6f1fa43db512b856a44a607982de84371c2c05d869b0d8d084e109801d0435449e0f38220a24b02ec39391238fc21afa890c04d015101ee02f807aa23f018c15f81ed0461447632886872237427c32f5119803e00bc10846a78fe61a9c3f2c7e50ce5428632890a08907193424141f583ea18fa331c4790efe198c352c6a50fb9445e3268680a22b13e40e7853aa227027420651118ca24412887c7d50e671fa439946a38fae1a8c3a58346a21b0b141a3510b8d261dbc21c51078cb60e4424b453d8ce614f488387e683e307c4018510983b20d22883c7e90f2d44163338688a1b70bb439ac67321b61cd2881c6430cc51df63ec877c8dc31a9437051018ef21e263fa87888f071fd43c150ff8fb21cd22b5c02b005a15aa87ec09d033d43ee15c825ca1f317dc20350f78cbe1e6629c84558fae1f643cc444b8896031422a50f58c8e128422c8476a1e707bc18c50f1862a0c6404581ef05760972877c05f21db03dc03b50eb80be0f1403d50e996de2df42db8b74a1cf04cc0158216a1cb0c7c18c50e381820314291473d8fc21cf2870c3230d011b663e286d8a1bf032c0688030a1bb19cc3d290db8fb21faa0f8c1f10c7d436621583e8a1af0c7c54650d5885e0362869c10d08d5434602f8076a19f042409a50cd80be0f0c03c50cb884e114a864c05f01ee01e2863c7e10edd431615b86148a4b151c34045218a4a035429050918ce60d1c3f387e90e911a863f586a30e6a1f9c35087d52121430e1938680a1830c9434050bf89e219ac1e885ed217b134c85dc6730f1242e63fa87e4a16f19ac2f683d10bc542d632186610af242ce3ea87a38fd21e8a858c66b09e217d4857c26f0e4719cc39187cb0fd942b62fd8680a15719ac27883d109b142a627684d4a14f0434089819ca14b110422480d8a147190c32886670b5e16cc2da85ff21431984343909f8fa642763fa87f2a137190c32a84b10cc54266089817ca12f12a484ac4a31729424e231846500614246331862305d5423e2f78a1aa11b13b4335850308ba134a32fc6430cbd) (ReplayFast.packedGroup 6 0x4b0e00d8210a583014410b52bf872a482403852bd807a016406f92bb028a1b4c35a52bb830e024a95cc2a1068a0cba95bc64b042d4ad601d80e7048a0edc03852b385420d143a052b180760e7c1ca920900dd4abe8079015076a402a807c39f0752403a956c04701554aae15b84290c214aa62fd840aa54f137c84c52a5818a030c30952a38b1e1822950c1b522ed4a7e071804107f6025a94ec04b078a01e294dc6a900e14a661e0807ca52f03ec16f5295807201c2949c4cd0a454a462138528a28b020c1539144a26f44dc111528f856a0d44942528d884e0f04229429385120a4a945d16d050a067419282e4a513116c269528783c6474c89b8220a50b03ec17152838306076a940c4150f3949fe03081c101b149f63e5927b805604ca93cc3570d0149de01a83b107f649d603791aba3560252939c01b21a149c61908318a4df0adc16d526d856e0b7a935c33901b149a615a81c52425499e0e290d4a4cb14dc21b47e780be1f9a91fc1c100c248fa931c1dd012a1adc37c52618446004c1ca525f885e185292ec2fd0c7d435616190d4a4b71b3c35c5259838245ba92bd17903b9476635686cf23b201ba92ac3fb0129494e29b81dca4a30a34145868086a70d4c340513f8f3a44fa927c573041518561618614a49b11cc095524ba1e60842924c3652285491e0118210a48b01c489b9126a4871ab403851fb809643428fac59323db0d941ca4293880a02b2147c2930cfe0a3a8eec76f086d4766250812aa3af19cc3a78348a3a306cc3ce514b80da44e48a551cb882e10e28e4c4f10f8146b602490d0a2f71fac3cd8538a2e304248c68148a2df04240a45169872e132a8b0d1610729454e03f9152a2bf016c8eb469980b61a628adc66722e1181e1568606a25f037c8b4511d810a477234dc4190d351a4e02e8692a1cf03a48fd50a9882a4722850c2a123950f5e04283d68feb01748bd47f18cce45ba3f7c07f23591fb633390a08fd301448734145835205123f3c0f7225d1f8e0d491d08fc3104c8f647d980fe47d23e8c2a522bd1f2e02882108f93199c88e407180ae01c2036c05700d901ce02b807280df015c037407580ae01d22f3c6690bcd178e33485e28bcb19a42f245e18cd217822efc6690bbd136e33584da89af19ac26b44d38cd6134a2bdc6450af5059e04081668443016c110409780fe025a129c08304a505a6040816882d702040b5439580ba0e52049c07f01250f5604283d4844b016c112422980b608a2111c05b0445089e02d822687a702141e9409580fe025204cc07f01310bbe32482ee85db192417642f18c920bc223dc64708f511fe323847e88fb191c23e44798c8e11e2175c64905d5198632186608d0b199c34244d98cd6136226ac66b09a91f1e33590a88ccb190c33244778c8e11da343c6670d0d1a2e333868a84ab020c12a457d8c8a15f22bbc6450aed15e632285788f8b01848ad47ad8fb21eb23c2c7d90f091b7e3ec86de8f4b1f643d247c18fd21f9a38fc7e90e3d1bbe3f486ee8d2f1f4434b47018fa21c02367c7d10d9d1e763f091d88d231f8434847658fc21f023a8c7e10ec91d3e3a8874e8e771d4439d47258ea21c92388c7510e211bd63a886f48f371e743cd47918f3a1e423c3c79d0f0d1dfe3ce877e8de71e7437947bb8f961eea3d7c7cb0f5d1e9e3e587a68c631fd431847b58fea1ed23a2c7450f911dde3a287768eb31d143ac47958f2a1f1a3d9c7950f651e4e3e287928dfb1f1437e46958fc61a523aac7e30ea91bfe3f186fe8ce71fc433947eb8fde19ca3f3c7e70ce51f363f686728d3b1fac33946318f9a18c200ac69d00291a5e34b80148d2b1a5400a46918d220052920c1b1054e0cba893c05b224d452e0838059229548de0d39236a34f19ac8d346898cce1a2287dc08b21f50f8604683e0815f021c05740ad810e02b22c2c64b0b090f8e04683e287cf02341f3423180c608c212ec08b04b901f602f807c8157021c05540a9810e02a20a4c0610291160e32585828b17192c2c545878c96161a2c4c64b0b1112263268488890b193424244878c9a121a03cc05f00f14266044909882fb02240be50c980964322866c0f9219948fe1619180a47b1bec0ed523b8bee1a0291cc15d03b90dbe2b1836ea46f0204081818102cd45ce0739172a46b17ec1485233854203ac1a282cea27b011c030913ca4631a3419190aca45f17ec20351a98362016c8d4473f8dae1cfa3a1c7950e8548b60da870a8edb1d143b646e38fc21b8a915c07f01c2099c01f8092828b04040a58144a4530a5c07982e2a44f02240df9212a44b081485a522385660b7a910c1ed042d487e060921d818a14aa90dc04b21dd486615e86168d8b017c025807881771b1405d5217808e017c89e521588ba42fa909c0fb2423109c06c40778046007403b5153a2a6025a907c0d9004e0522906c2b705c5455602b80bb00ae4552905c25f05a1442e1a281da8d7f02ec88586bea4131d6c354469b80ae021434d91eaa40f0fac22746c781761b1c3ca87c70d06182a1ebc36907ad449e1529126a40b03ec90052038eba1d9e3f18766a403022c15880d887cb02341f243e9811a0fa28ffca171436180451151fd80c60acc06c51fb876210da8fcc0c501ae0b7a8fbc42f0a5547a68f483e8a3eb00d404b51f381761b1c3ca87c70c15)) (q (ReplayFast.packedGroup 6 0x51e60308ee5029a3a6aa3bc6510d0951d6253947100be45a46fe54738bf6029c206547187420e641d2839700be132c6f9546f8c760c22a36c36907a551ae3ea94698e660baa92dc09524b604aaa19d4331045519e1d283991ba95196a2d8dd6a8c7018c0308306a8c31dec3cb84f50a754afe0098005257d50e61909438a8bf0e1c3aa86aaa79317cc9e4545d87623c3a6a9cd53074a0ec47614d5380be35541cc8d52a887018402f9442a8b70e941d89022a8b3085ca2bc5f90d0151560a88f70a8a7116423b52b186ca4ac2a28c06300be36b47c1823f1f7921a6031805f07420ee46d6481da76e0baa409c813095612bc4344813903a129c409544fa50a4072a26c63d0905512e3aa8384a02f4a1480b544980c2017c7078d75091e37faa23cddd02a635a2a21ce8728863544030805f288b052c6b4544380c23a1c02f8d829d0f510c0a881571d0d510e74b814d1dc151066b8814b1aad50fe010801702711ff63a787fca87b08cc6e7543b802e008c2fb85fb04314cce1939332a87305d40ce54378e660bb2a1ac15102ae3a32418c0cf017e0b8a40cc83110312146100820510a150ce030805f1e06375c0a88f54a86308e411a8f8ca85f17e42c5542d8ac216ba7ccc05f1bae08d47cc542b81a202fc229542982424cb29cac67d2729509e1e2807ca57306ac95c5425853e457aa11c6930445508631e81f8a83f0974a0ec31f0629506e0dd8148a833078ca0bc2ad044550561ca80b90445490e21b92430ee5504e02393fe8ed30f4c1c287570ed1504615c827b05bd503e062940d8186185aa05c2a301c2459aa04c0a9280f0c84340540589a205aaa01c36d0c7d50061528228a7ff03c403c53fd80a216229fdd2e30cc94fe61e784e6a7ef111c2a753f5813a111c20653378f761e3a46ec149061122de18e933690b3216446e88b70242261246ec11d024a23fa42cc8dd12b6047c55a48199016206409288109063216441781211061216608f811d10b1483e030920ea7e7018c118802901b14fc63ea87a30aed4fbe18e8680a7db194c32f53e38be24f8a870c68d21c14fae024807aa7d318b417753e786fe4f962ab8576a747188431193a2a7c70df42e18576a7c319fc9efc67706bd4f76328865ea7b70dfc988532b89ea4caa9ecc67f033e067402680aca79715849e553d78cee10342a48482a7ab13b428284d2a05f40bc6f1839f20754f4e6d493d19f8a0e7c7e35137a26e01c29e7c78309314f3627e811f274d4f2e2e78582a793080c2be534da69a14ea9e3c4430aa14f163bf8476a78713ec96953c187a242329dfc2c504e13a4e74b8e93030638a29dec2ed0e761f7c88152f3822e4bca9ddc4c109054ee62bc93b78f4e1cda9dac32527394ece2ab8578a5e713d432184b30fd61a743bf92f2a7630f442ef53af87a2134a9d6c4b52757116c23c53a9827206829cdc08d01124e6a9d3c459094a11e29d2c3d10bc94e8e23c93a185da4e7e39d8780a73b021c044819ea7371184274539988ba42aa9cbc59b0c7d4e5695b8296a7271f343d38576a7231eec2f0538f852a032405e82e2a71b00640148216a7174b742f05389850e0b7a9c3c50509a94e163528478a707032405e82dea5ef4bdc34e5381a63611da9bfc6430cbe1f543d187c10c4a15e29bec2b903e608c29bdd1cd227344e48bb537985664daa9bbc6490e661f0413682f0a6eb07dc31f53738cf219d49b8c63f03ee0c629b7d08d0952140c3c587970a754db6041829d23094dae0f68230a6d34c7419380aaa6cf016c0f18690a6cb021420d879ca6c703cc13c80aca6c3195c343535f85620b7a9aec5c316714d6e2de85b716691fce3f987d2a6b342cc33053578aae15ea9aac3f107da38b28c3d18709a900563b68014a6a713441e9535180a204e29a7c5dd07a9059e0d7810702cd4d363cd87eaa49b010c926534b81160aec06c46cd876a11cc366806ea69304040838e1c8d9b1b3409551efa3de09429a3c26303ce09429a2c5672687197431f5341853a07941308252a67f10842c78394a67b178499dc329049a0c4a172c0f301590b7617280c305b94ce687f874aa66f0cd418953358a26180c3425333814e068a998caef13b6171456e532f8aaa15e2996c459093e11e2995c459093e1a2423c877d0ff14ca62e2865e827b19443314137827a006c09b532786521a22992d30909054c8e28e83e2a6431184241531f8c921f3298ec0f501594c6e3bf87eaa633141498bc4ed0a754c562308484a62717ac96a53118ef61e8c2bb862b08ed136e28884daa61f1184243530d814e05d40d0530b8f9a1eec2f253098c7a160a38ec7b50e394c1e28084e4a5fb128c97e8478a60b0ca418a53038de61faa980c17509c94bfe28284d6a5fb1dfc97dc7dd22054be63c692f78efa11e297ac651220548ee325923aa5e71f5c23c862122054bb697682eca5e304c424352ef8aca158c018418d89f20632976c62322054bae2198538a5d312cc23c811703454b9e23084e2a5cb0c7c34052cb89de4b2a971d19906914b86092818ea5bf128c96952dd8f761f3296dc6730c3a440a96cd18f0cbd4b5e0f7825ca5ab021404192cca5a7463c881418d810201fc0ea818ca5a3469c967c78d0fae440a966c5570bc94b2e22d84d8a593016c3b0916322624b1e8b3800b04454b16042841d0f39) (q (ReplayFast.packedGroup 6 0x340a0f5cc6b1022175442481eb1c0a15441cb839f075221246cecd0901a2033c05f9029250a36742274e05902217540f583a9073e018c0308f671e263f5c3f1900e9be3079c8af4d57872e355a6f7c3a9073e37361d2905c83d720442ea81eb1b9a0ed41dc90549b9b41b41d890569b370a948b541eb8baa20440308d9b1e3631ac0f58f7102a2039468980631fba40d44249487019e008c82b803b1b9a474c0368fa904721f2c96092af0bf236ec3404dcd80c23c6c7b881a902a203940318fdd019e1abc37e81df06864a143f190149b37366ca194dc1846a4a1a6cdc5d5076a31ac4088849072e034406780bf089e3d8c6818d9b255e4a146cec357215a0b7a6cdc0611e1e018c3f18fd49b330b1411c94509093033c3468849109636642a390169b3320c480983b92029212e34680cf074a0ea442585471062406a425d44f210521260318849074a0e7c1d4884b20c621a603085471e423de2425cfe50a8e3f8a424c06310923f7c2a3886890930a7c11c8d9901ce21243f18f7090930ef40aa922d109635144244d9980c23c6c78e83b90a8e3c622eac81100be17546cc8dfd1bf60eb46f64d9980be366470483991be5366602f8d9387420e6c6f84d458fe646222eac81100c2017c2ea8dd71ad2123c6ee45d5872e034405f85d5089d21e6700839b1bed175663581eb1022512443c85d49a7b02fc00b925a90f3017c619883f985a0e6c61545d59a8a0fac2a38397019e02fc030805f00aa008c2ea8dfd1ae6362c6ce8df30352011441f86811d8e17ec2028e0505be09746a184191b96364c06f887922a520fe02f8d9d00c636c40678dbb1a7a372a2eacd450a8e033c02f85d51b3620fc2928d991b8e36ee1ab92849b33018c02f8dad1a7b08cc422483f80be366c0318dad019e02fc01185fb080a0b7c12e8d3f1b8e21e4119883e8bab0e5c06780bf00c6018402f839b074e36ac6b58d851b3237dc0f181a91d921a0476385f70bf610146f785d505be34f404284190b1a371406f8db3846650926d2c021002e04ca6a2c021002e008ca1d87cb256e35142924d9380c6017c14f829d1b49356e01080171a8b0c9c099487984c6099c6c9481198d607ac1cb805f102221e42a185491bbe37fc6c68d451c2a0e746fa4d4580be30d40678d451b9a4a14a4b92789a8b018402f8d75035230d406880bf0042005c075830b089e37d4a5083eb00be018c6d9829f1bfe033c02a80231d8e17ec2028e0704ba351420c8dc10082098c8a948799022017c6ad88791c160e646fa487983d631ac4088d5b1eca0e5c2a288790732017c8288dbb1ba94146031805f1b5536ee6dd9051285721ec9f0c021002e5242828c0bf00be005c6fb85db0bee17e42c080ad1b3200fc69e4dbb80c2017c8288df71ad636140d480ed0826017c02a93e11b76020c152879d0d6a176c06880bf00be009400b85f70bf2160405683e31b3234f46f7826507e2025a9f0c0cf004609742fc85daa0a321ec764868090f7008400b887a9d93008400b8e03864204ca6a0c0cf017e0b7a43dc64d027121e6635854503d6204402f8021002e30c46ed94911ab6204402f8f651c1a0e5c7468d5b1022017c0f58f65287e37c42408ec90cfe017c0108017026621e443d84e10326380c1fa8d4090f7034401283e309d121e643c887b23121f4c84e9111065240460ba83149ecb017c767c3a3293d356e408805f1bf6356c1d78dec9d9b13bc9d54ec981a203342954d5b80be20440f58dd718d637fc70083970a8a0c2c02f8c2d0042005c09983250d02525c19a93e090231274635806300c2356c1d883b7073e3b247ed8f191ede03940a881a91052195432f87d50fa61ccc84e8783290220ac88282ab0e1608d417788109d93127403085431e3a3dcc0a8947c9d8f034405f83ff089d356e6358d5b10453b167b183a51ec93b0e828928f20213abe2278e8d8bee176a6adc0611ab60e94a3d8f0e9ab7356c78881511ec9356e2a18f1502a23da26a9d0270a8640aa635d4871121319e31182ec90d3018c7ee88691fb507ae0f58c671aa63b2a633c05f03d6355476788130a863b341da8ec290270e5ca1541eb90260e5c0f5942b073e0e9476241eb90260e7c1d483ab074a01847648d5b1d3a0394a1a8c6718d6018c75780611d1a01543ff88290722124424a838f0cbe1f4c0f481eb055a0aac3e4882a9ab7150c7634d5781a202fc227481380be356c1cb8d571026132c6ac4d5780be01846a3848f1ab2150c6a98d5683d706a48c29131045107a60f581e90c61521e2969486a9431a041928132a90f129ca43549f873a37c2a48d4910d01521ea389487072e034405f805f08a6132c704549d8aae17ac2bc549b8ac21612a1ed43d1b6952662ed85d90ac21622a4bc0cf017e176c2fc82dea92b44c41105493810244baa48c133291f0c941855487a2d2521aa46c7670e09522e2aa8576a9130aac3854f218fc63c82a43d48707520e7ca38839701a202fc229905ca90f129ca38839701a202fc229906c8b631ccc17845ad8b6218e42d654858352386aa41c3a9207151d61cf9026a4b706640544f2b830e496a722ce451e5606147244e45830e06047225471a8ea0ec41dc9471072e132c82b54818c5e188c24b547f8da645daa3ec8290caa19943ea87d30e661e0c40882ed0c5e125aa3dc1511ec5) (ReplayFast.packedGroup 6 0x32147ed8f19202645cc11c90150a5a21cc405906c990b356c0f5815701ca018c1d88d9903ba1bec356900b22e63f5241bcd5b190a20dca2d4d998a5a51c241bc39703d6356c2ea8c85077620dc0308c7d1ef23c7a642c5d5061a356c0f580611e3220de08088310686468a405c1a90202055c07280370d561abc89986fd02560774236852d098517561868d5b03d6055c07280bf00c6018400b817f030e06042ea8fdb1e3239c479981a90152097c405916d04f23e9c7fa91d303c60a948f7480b80c23c640318fdb2026202c81145d59ab601841d88f0f1ab60ec40318fd503d605fc6ad83bb030e0e5c2ea8e611cee31347bc87e31cb117561868d5b017e005c05580a90bf620dca2d85d51ee120de1d887e32015202e14f82ab054a40241888fea8f0f45cc14f91228df3195424b878725f5065e05f8017032e380a186c0610df206a40d381ab1dbe3c2c18686f9035201840d68f1d18fa356c0f58157022e0e5c40985251b5a36d40d1880a8df30e5c06880bf08a6356c0f5815701ca00dc08b80bf002e38fc37d86ad00da1be46428dab26d220dc06780bf002e008c99982df042236626d5cc850d5a055c0728037072e018c0308dab1df632f408091d91bf23f726d5cc8502ae039408b839701a202fc8b991d31b5637e4405844f019e02fc99982df255d36ae00b8023256e329237ccd5b03d6055c08b86f9034636b440546f99ab607ac0ab80e5006e1bec35686f90d6e0e5c06880bf1c0a36ac90380949b333664a2891d31f21394e00b92469b5719f433f80cf00c6398472991731b563962702c157019e02fc03181871ca645cc18e831f1c0938fe2968d5b03d6055c07280cf017e07740ef8187068632147228dad063e0c3473583451c0b0b6c72c4dad83d6356c6428187072e381473683b5076e39cc73b85431b5938160308e3f189a14943408e750a9212347394c85830205fc1cb80cd017e01840108017015610147028c8502fa3a246818f0f0a4a37e482c848d20ad3a2605f8017015610041da8e890c6e344c2a184e29d13045c1cb8df909122062642c397190a3cc46fc83b51e69381605f817f002e380e18f80a89b5f061c6d74dbd8106079c34a4daf81be02526d2c6d7028935e60c392629ab7017c0308d6d03d6361c6aac14b104534fe01e80df1e5531962c188938c7a121a439c4a7095a224a3e5c05f1b0a36241cc8d8683d738148b487cb03d6017c4398d8700be01842498d6090e71f2c0f5887318c934f61888d7898cb017c6eb8061092635a2439cc650f9638140f5839700be36bc6d28ded1aaa356c7008ec900be37b469e8d3f0082037c0d6850110e615246de868090e7017c69f8ded0a9e37ec33b83fb081a21ca69ec5011a7a37e42a78677202d37e62a48db50d01356e02f8397075e37ec2a48df91a7e36d43408d3d9ab634f26fcc05f075e37ec2a481ad072e037c02093e11b7b034406780bf00be0154011844f07d617ec1ff825d1bf236f420d82a522a6098c16f8dc69b4b38143e581eb1b4a124c4074db581a202fc202844e9ae3018402f8d6b073235c26d7c05f0042005c3268139183136b633b8eaf0a9d203e1cb806100be306c6b58399073a35c46bb8549101d3696030805f0926351ca478da49b573d949424c658f9638141cb806300be008400b8dad1a9a36ac1cc839d1b5e36d42a48e0300be018c610880e8f9738141cb806300c23a2477783b1076e31947e38ead1df63f6c65e8fe1099615247a381510f96203e75786808f97018c65e867f1ab61f2c69e8d41101e3e0c72982671f793196777803b1d1238140f58f751d96406429685491d3606b46328eb519d61a046d280611e06039400b802302fe0c9c80a82111f3131962a4806128563a2c7588c651eca406a758c0611d16054476080e5019e4a14758902384721c2a80dc7e31d613a6e01080171d3632447018680a033204c765cf751dde0edc1d88e891c0a0e5c8198ecb0baa41c480bc7cb293140560a8925700d91f2e011830b0f9643842654f759dde0edc7448061202a3c7c7ba8151019e02fc4068239046a40649c48faaa02b38140f58397202a3abe06880bf1d5d405633b85010a9e132a7efc267012d3bbe7448f6300c23c3c0a888229d1b1f6c3324e89874a0e7c0f580611d12124c7884e899dde0e7c0308e8d1d12054474c4e8d9c0a40542a48fdf1dde019c1d5839f03d6124c1f5841f072e018478b8ee31d1a01840318ef910f6015401080170d02356c0998d3d1a82065471e8eff1dba01fc14f912ea02b45a47024eef9fbe0e941cf81eb1c0a0e5c24980d1017e018c0308021002e31ec7888e891df2114c29685491dc603940d6813302fe077437d83210d5a1a048e9943b1ddd3f7e1cb839f074a034405f80611fbe113c7884fdf892607aa7d4c06100be06b40db8d609ef3525c7b8c8311ecb0d6493c4ec180c63ab414f82ab1d623b04790c35110613c6e39d82f09bab37546eb83b5204537561d48dd49d8f19548814e0580c23814763839f07523c4c0f584931d8f38140308ec71e360ed47874ec79c0a208c0aa94549c0f198488782ec9c0b07ac030805f1c0a37f42498d729c0b38140f543b3874e0ecc6f64e0580c2017c245848d1ad937561cd8dd49093212482b83bd20b521261da83b720e920461cf83ab075241922eacd110762)))) (q (q (ReplayFast.packedGroup 6 0x20c427888d0e3a223a738ce451cd602b2736c84f040e2232735c01d003e398612e80d707c539662ca8dac9caf18ac26c4e5382ea139a724c1750631391606180c504ba00bc1f14e3f885e0af406c4e3d840e09ca702c6a52135380e2438df9822e0bc26f7c1751aa51c76139871d25a9377e09093a69ba713049904dcb8b76080c2f9932e825b11cc0964dbf8056006c10b4225a57e08926dcc151291136d60738dac9b6709849194db1885a48626d6d2bf284536ae0f394009b4b014409d4d7989de35e26ced03f209617747f94d9987024d5a6bdcd7b17e617c45bb4d7b8bda17ac5b74d7989fa13ec4b84c098cb6195432c8c089ae3144490a4d6f874a0cba6b4c65d0ac216a2599cb3726b62cca6b2c05f01e243526b1c04707864ffa6afc3c12825356e0f182ab0441355e07892ac9aab01248674d5388c213926a1c0e3082e454a69cc569006134de328911b0d0931ae1b383ed07a5251e0f990fa925b01141d78573070d203e21584e10a4d1f2e3e5880f127a08144a3480f8402080c4ad47cb925624dc103892c8c1f023403082ff03ea18fc1b680308c1b183406b860e8dff18e431a863d03ea1a5615982308bab0a8407790c68a8f1bfc3824373894a12ac2588b9686e3104c1fd80410286454a187c0f7284d0b6e329855527e219820cbc595282d05160308197028a0b6c18783a9073e3c4a187c06100be35cc1cd8d6a832f065c63541eb830e0dc20cbc14505b607ac1cb8373061e0e7c0cb8547006e150c296806101a202fc6fc8ee31e2a38f40728157035a481c6bc454780c231ea0cbc39f0a8601840cb8547035a3c522a3c0611dc5065e1cf80611dc60eac1cf8543072e018c030805501ca055c2a38f151df23c5c71e841f0d2a065c77f8edd053e45cc04091228a8f055c07280370a5a35e41f58d56861f0dcc2a1806100be051416d81eb183635846ba8fa90a8e1b5c3e5830f0baa34da3e5c41f00c2017c05f801726d2065c6b583eb0802357c1b28d6f0206060426883d3228205a22eac06100be05141b982db0a8635d47d4841f1ac207ac1cb803d01be061c2ea8d77073a35aa2eac05f00c2018c6b280550d2a359c14f86c10d6e0dc40498d6304be394a2a3c67f101d0e3e35c870104150dce16d814500c235c41cf83a51e21051616d87cb073e051469c8ec4828b05141cb84cb03d61f2c0a682db073e05140808373019e018c02a852d0a92150c6a180e51aa63f641c785d50a8d354e24982da9a87124c7b447cb828a07ac16d882302961f2c8b44d418732382a3e5c7cb00be150c2498d8c9a7b13bc22d84769a7713941f44d399aaa07aa642c68510e7427c8814869807a35e2425c1e31b6520de7b2830a8d471a8c3324813a262088a405c5432525201e270817c8fff08442c447878c9a130a36bc5490d010c3e040807f0106017c36b8d39061e34ea36bc081010a02fc02f8017032e4da42008d7a8dab094438c936c8d2b034406780bf250a525c22985db05be192c8704547835204042a386d70df607740ef818706864a1472b45d58a5a06a407280cf017e005c2a386d70db21bec35781dd03be474c0bf834301520b8c66e92511f1d151e24992a11d850e3e0d480e522e608e414f86a90d5a45241c8838f258d05162ea82db028a0e941d4854700c63f8c24990830aa20b6c1d283a910d2212a2a3c5d503d605140a682db09261a542a387ff073e0ea41cb806300aa0e3c7eb8d9d1ece403c07281a90f0d1aee3549149044d1a5616d83a9073e418a2eac39701a202fc22982db1bde05160a2848f05b5051616d838f0baa017c0f58d8b06e60b6c3ff81a900be018c6d88101019e02fc02a81450daa1a548ab80df01d6350c6e58df306ca010c6de8dbf04f20b7a34ac06300be36c414f82ab1b963c846f445d580be07ac0a58d8a86e707ac08b944306e6017c2ea8ddb05b6104c0f580611ad201546c187ff01da36646d2805f00c235a40d480631b52015437d916703ba0aac15281811ba634f46dc45d5872e034405f845300be01841b98d6905b6123c6ee84930a86377a1b9c2db074a0e7c1d4806120523c041b984931aa50dce16d839f074a204c813437184ce024a197c32f07620edc838432fa0aa0eec82d430d876e340a16dcd5b03d60c347aa83731e9e0b6c6a0828919223dc216dc0611dca04040318f47022e51e401b80551c9201fc06e82db065e1ae4049809504be394c79e91d303c61aac1b88694865f01847728101022e51e436b92a11ebe4a3c7b183b11edd0b6e72480dd00c23b9408080631e8e045ca3c8037019e02fc72286bb1ebe06d415592a10e161b6c11a87431e7a0cbc1a182db04be09dc2ea8f4a8d77033c05f835106223d2c8e385d580c63d1c0f382a501ba01fc02a82510e2e1c6434b86bb0fb20dc61b88f6286e707ac030830d1dca04040318f47022e356ca3c9173053e1aa438986d325423d7c1b985d51c92391418893471e9517560f58d5b061a0dcc0bf811728f2018c7a391730d621cb414f823901ce02fc00b920b01510dce0308ee50202045ca3c80631e8e45cc35486ab22661adc073803700aa04ac2ea8f6f1ec60dec1b980951b7a39247a5827d1e7a4d9c042880708023db22eac43307623b12186cd5b00c20c342ea8837101606a4a2e8f189017356c0f5815701ca00dc1cb806300c2) (ReplayFast.packedGroup 6 0x80450454ada72a39d2a55c20313a552a608b8486a7734ee417854a7867e0c4aa51d4a309ee13e44ba54a589fe24d2a51cb6109fe2672a50d4a116d213fc4d254a189ee13e44bf549fa93e2a8c27f8958a93f13dc27c895292b72a9427f895aa92f1184a48c051090d523e282878d0ff23ac4a43d11102ca4c125c3cb8709e22d22a3ec601261a44b49b0547b971e13c45a84fbd9f7a0972a3cc6490f814e8610393a0a8e31fac3c8908ca6b317ac9ac93e4a8d74c348969448a8c319ac96953c58be61f02804c4ef20111ea69f293c50f5126f61038205137940261c09008a4c7498c32f545d89de13ec5aa545b89de4e22a2ac7950ec1514609092469f7b15947de46a1a8a2191c5e78aed1516303c5f3866b0be6081c25986a0a8671ceca19545189de13d45d9544f89de13ec5af54498c02195c342544388b64d5aa1fc381262150ee10190b4a867188c175542b89de13ec27a8b52a85313bc27a8bb8a84b048486a5423849a0a5aa0dc0d7005e0972a0bc2072515502e08f88e2a80b18cc31a85a8a80738bca00c4931c6d4e8610089f688ff4e8423f53ff8f661d829f8c69d21fe4c6a9f6c20513994f9e1a0934aa7c3142434253b7872216f425691030fb64eb63d78596a01f0c548818329201e1f4a7ebc55d0c023f5a886c32922194ea610289c0a72b4edc17853898cce194495653818b8a27f29b7c50922b54da6190817509ca18f49aed0f10b114d6e32e8306a6af191c9c04475a2061f543d187331cea11d41785347928e0c0a572caf30c022b92765c5c31d954cb62398e749c930c84724532986d6500a78dcf1b0ce54c6e10382f0949b17ac526530d8aba18042ef4e6b8bde17b45134e619cc239ac738832102ea4ea25b6c31d066a0c52527cb6d0be617c45274b6d94fa17d45b64a4d8bde17b45264e61805600b4730530b89664bfe09290d493074bfc985896f09ee260a985c4f909fe2d1297fc4fb09ea13f44b952fd931a13fc5a751d783aa475a974c7a90f561cec3bf92e905dd4bee2db93eca1ab4e8c86a52e98c5e11f296ac6390b054b3e234817b09c94b3621283e2a58f023c14c52bb8e721cec3bf86730c4e11f2957cf3508f94ab632492d2a54f1424a30888ea5474c6c23f49d9893e2f6a4ebc9d713be27643009360a5430d04189528b8cd2155c2f59287a1ba15e293cc36b0226437c1f45277884a120c231846107d1498e3ea878b2119496e2128452a4af12a45d95255877e132a923d0172205490e84984828f9340643e44ff3981a3fcc5e552398a22134a916c5c315352c1e32c851122b526a658389a8a44b0fa4212840c960f3f7c58352238f721e949f25215821604ca905c6430c8a2b7a454c8a90a1222428f7d4990b15476609984869e27195478951d3805a007c09c4e578966395c33251b1a7da2b9a8c7c11705d945ce22280d8a28300948a0516ba362440a331c1210cc545a62f592cca2a718bc17549d18fae4ca44e8514582da067a8a0c0d107d144be1b683e89caf1f543bd92e88c371dfc3d446199cae186430d85e522374cdc26c4e578fca3d9c3c48e56a02b194425992cf20293e3e7c787f8a21f12dc5965101860a43ee0dd810f02f943568818f3d8faa1ccc3bd8f3ca18f4234880888ea15b51ac3324f6d8cce3db2854c7d50cc141463339050a1431f5433250838f821a743ea90ff18ce198283ac32902ca5072832c1d50321417609282f0a0b74c6c23e5051a1764052801c7b91fff43fc1784f4d9ffe3d342999002a07f180459c50238c022f7280dc601174522fe0928121117d40663008ae2a02f16c43ea501588b64f52804c45b20124b2a807d09d0d11402688084769feb180469b4ff38a2235127f5c5c31a893f8e07786be9fc317149124fa988b23ea27efc1d526dd3f7600f82169fb718cc340445588aa19927ecc7f322053f5e1c885968bcf157430085e69fab142429d4fbd83de16227d4c1251f4f195497e487390e61a227ccc68915d91fee3dd87fb0d0d3e4610785889f1f1f5c8c44f83936a04945d54f79a1fe0bb27bac6430c8e2af27b8c1fb05e13db63e087d523113da62c98d369ecf19a49854f638cce1f043ea93dc90af051442b4f5f8faa197a78cc1d50315325e2d985d28a5f3c642978537192d3d3e2f58b9c9e970ca41af4f338cd217ac7994f4795c618045784f3d88f23cd631782ec9e67155c9854f318cce3cae32892d29e43463c3324f19992a14cc6934f158cce19a45764f1389524b4a788cadd0bd62ba2787c0e924853c2e0d891449e0703cc945412d808604b216dc5b705b507ae07581ea90d3037c4344f018cf64e5277fc07f28150b5607782d49df7039491c4ef9854e0cca777c42125451a6e074869a9b3317ac6cc4d6f886635ba6b2c0871ac93b9601f8fde9d9f13d4a144dbd80b636f2424c3ab1d9d204640888489dbf13bc9d64edd83665012765c5eb27cd3b262db935c9d87038c92a4ec1807a4aea26dc45d09b53ac627692fe9d5f0c849864ead81c649da74dc2a704a13a2e07690a89d1303ac85043d788320f5a3fac2a90fe91fbe01a87ee8fdb190c3f64c6b882231aa407c1bf101d39de0df88069b5f00f46d74e758bd64d5a739c10f283539b607b9222911f13d4996488d81ea4da2149c0f505251f6606e87d88dff167437f484f837e4a9a38ece6d00fe)) (q (ReplayFast.packedGroup 6 0x1a0434794ed29e253cea5985ed16b553c62f494f3081553b62f494eca9b7133ca7894db0c922d6c27b84a91e61536e28284ed0cce192419086730fca1fc439d878929b553c61ec84cf0bee2524205868f29e253ce05185f7110a52daa78c5f729db0c84a7654ef893a1222a76c5050ca2149c3ea87d30e661e2c84e910529b70ca48c794cd0f8d463e22b862f231d133e2678beaa99b059418a44cf899e2ed246ec33511b9530610082ea899f2f8c2678be8a96f021c5b688b703263ef4243825b2125133e26794078bde29d29b9c4570905133e1ec94b726e619442fb840b0a4e199c32487d50fa61edc3e0909d0bee133c2b094070b11133e8118bdd28ee133c98654b78d1e25249b9541b8a2251da9b9c6670c924dcca04c4f116c94dce3398f311eda4dcc39d849d0b6a18f424485871ee3045c7b8540784fa22da293d1030cc212742da932487b30c841ec842b101e149c9f8c1c50629319e2fb93ca9293192c2fb940687b3319c4a48def06420f6453684ed1cc22a44325868f0d0217dca0483e687b3319c4a48def07b229a46f783210c960f3c73086490d1e1a042f4923989da48e2633c3d918ce252291cc6690fca1e243e687bb0a0a3ac49ea81650c5618842f2915b049a52da69bc509095234da633cdef1cc217bc190864b0cd2192434786810bee0f941f380d7005e0dac1b6825d0c7e0c4c327832924724dbc6338c10a473192c34786810bee13dc2768b5a929337bc1ec8e611291463e8c784869cc322dc73083e528360f9a730c5f716da22dc7de80c301ae0fa41b5836d090653042c183bf08a5252653a8def079e2524730519582ca1362828c36b090d3ffe22e92389cc319a432485ef0fca1e243e687bb0c962ed45f5930d17ba158432e863f08ae48e2390c321299909c619087210e960d1c194831303460934047827097af3ffc39049499bde192c5da84f116ca17dc347940687b34144730925707b22e945eb9195151613d4324866712920494a6d519587b239848288ba517ae13d492b864917e6465460682070cce1a7487f877d05de18bc23c84b318152f3e333866b179d2f5e92b864914e62f9c4cf8bd70cce13f409293f0a9d7045c0ce5051879e0f64730925717c62e9427a83210c923034828866702ea53a63f2909d260a1a22a21c66b288553963a4834aa9ab0754a6a81909cc32f8c73083d929ca53a460552a7893e4a9aa74cba50ce212cc8ca90d4a9cf1a7c1e554e597c60f647308ba509ea19248ca8c0d0cce536e34e877d111d533e2b090158b6a161a730c3d9202a39267248e6126d317dc9b45015a02a302a828c64920a1533618a831302da05c4a665051a99e2e945e59051181940561ec901517c5533e27a84ed171140561e78ba51796405460653478bee16220c7d4d5031d1e7e45b8335268d0f6660683d908c2121c08b84831bde13945f18165299e12744d894db0dea24843cf94e38a124452a70c26705e1536e4d8818b039e2482a67c4f9136152ce5bb85f5150d52be27c84f712f10f661ec8c0aa8c3073c9a64a3b97e6170c59d49a982ca2db21eccbe307b226a451d831d0c920f3c5e5946129ae523c3eb94b2a8c319aca384a3b89da2f2a4d4c9a91af60f9c51d836b26e7121c2418117093a2ee24d4c9a9090e120c08b849d179613b45dc925797e617cc54349a98c920f3c23183e9018a10944d485e924ae12a432a94611795495e27694db179e495ca6749a9881a4dcc051804d091212744d48c0ca6e71934a704ff38caa4ab21eccbe307b252bc2fb831d1fe6121c2418117093a4dcc24385f70aca0db47bc83e90216035421294c102f93fce2fb831d0c7a118c2c183e90b6a035c7de831306523fca1eccbe307b252be1f38a3b28130dac1b684870906045c24e93730bd22ee65dc861d0c524ef29b9c58926e6160a1ecc5f707b20fa41b5836d090e120c2c48583022e12749b9c1fb0b6a3f7a8a0c2fb06350f662fb8425081a0f6406291410c9a0234a7184870906045c026849d295e5024054812f03264dcc01854e38bee109420680c50c9a18f42c4804f29c31a3ca0454dfa31251a685a87d50c5a51a240ec623103941be02680a8a0bf1e442f887ea9c17417c837839f1c15537608b849d1fbf405c3324a3b89ee13b45ac49a9a9b64e24a6d89a90be628ec5338fdf129126a6a6d89a91779536e27c84ed1329533e328846307d20354232863b22061f4ca67909d264d53660e7818aa9af2a2c2f98bf69bf337e498a54d58c921bc437a90ff0ce618a41764f1989f23c62a69c4f709da2d52a68c207040a2712a67c321062653364a388dca99719742b4863ea993081c10289caa98b53145db84f31345531627684f913312b4633894c528fa2b42a63c947062552ee31e863b29752b4656884ed1589531656684ed15b1530e051840ca98310340c984869ef30c6418a82bb04b92b067bc895909e62b027bcc4ed09f2255a5dcc6431ef12d7e5dc84ed09ee2d7aa5fc64325a52ee65b484f117712d865b084f1176152d62f58557296952a631794a8a97b13b449954bb845a16caa5cc24d1ecd4b6632192d8a96f0ca418b4c678c861a7487f8483090e127408b8c67255952d63288fe113fd52ce32884a9220552c68c59102a95343fca5482ee9ef34ab434e86231ef152be31c864f0b12440c0fd90169413) (q (ReplayFast.packedGroup 6 0x4e4299cd10926720bb25a2c321168a3de2a99c42d26520fa28b9c43d22e554c699b85dea51711f430d93e4949f081c5344a4d949a293a86ec64525153666334864721ba3662a97c19d033e013409c509fa206427c34352d18caa4b42a96c42f0a454e9e9d38499029614eaa95c6431e61549e26383ccaa3710ac1f2550f884a0f92a85c78909a953f6335866916b153ce5e9933d178d53c627a8b8aa85753ac23c53c185e60c4a982c56125e717dc2c150bfaa1613a27dec4ed17152d1600e802b2a352a8e7bc801d2a35292ea248bdc87b3292c5778aa307b20c845a281751f7a292c78a94b3217e2aea965c0c50a512a8e1ec8fbd14962b4c3348ab3154613ec7ba94b325bd43d63e087f70d0942fe979819c9497292c85f90f5168946c63338669181d43d61ec8bab064205d418a8329033a045c9958c10a17f292c5f4501188560f8a724c37b21e92ece27d8b6494970c845a281751f7a0f645d9850114963b7c1948e4929662e0c3f88bac9dbf0c848084a4ba8562d9427d8beb149605d419093050fe1392625984f529d643525d9c1751c92139a5c1c4f716992d167de83d9168a2e0c7ba8e6b1dbe2b2c1ec8bb315613d9e7988acc9dbf0f645c18edf157a3ef45568ad71eea116ca7e8aea9dbf3ef45c183d91eea3b7c19091b09dbf0f645a28ab31cd62ecea8792de972f048476f4b839f7a2e0c5e88b9717663d9c22d8649093e2d9c5f690158a2242fa7b3c49f17c92f2654483150652441431182eb040228725d9cb9707b22d1432494ff29e21fac3bf845b08f2045c3c88be9259605948944b9787b22d14a7f864929e21fac3c88b97174e4f045a74b839f7a3d9c5c1471783ca1a5c38b825097070f645a294f317062ecc1ec8b4529e612cc3248bcf0d3a1f5c87f95272a56188c3298bc90ac24052a95cbcf2559549e32494f31e612ece1ec8b8a97072ecc1ec8b830c924b7a8adc4b928493d9e7de8f6722b551c63488753070d3d9e7b383d9168a51c280ac665202a0baaa86c5610b0d51c6a5984b308b619ac32487eb0efe1e4423c81172a4e44a296fc65525bd3d9e1ec8b450cd6192452587eb0f22543422d832128e20f448558165063209347b3862d064253ac86d5471a8e22da2a86cbe707b22d14525947189464e228add50d28560f6452d866b0c922d14190915b07a251c28adc66b0c922ea432885050fd6456c3c8952986520c54a93c165234d54361ec8b4ca8570f645ca4b45a8562d1280ac1fb20291e663cc910294b754342fa85ed14b554365a585ef148d4d5e0b294ea9cd739aca868a30a5974e1c9658b8107a2303a5d9c66b0cd22eca5a2cb4509ee13b45a14b45968a13c45c146218c424d5a58fc64b0ac24d0a589cb1309ee2c7a5e7c669179d4b6e96d873b05d618a431192d2aa4b1404a24538788b64e1a525d5250bda17bc525552596c617d45395523974a17bc52e55218cd619a45c4551f8bee007c0519224aa3b2e6425e8906aa3704e4894551585960d1a9b4c2f3298d3ef61908fbd02ea4da49f885f72a2a14a2a8cc6651a8a1f4c5738a9d0f06441aa8ac42707b6101a887d10f093e12a41b98904a21f54648879514aa332e5c2568b1eaa2f02240148f78aa2b12845974fbd8bee1ffc7de551382920c027dec9490d1e17dc9128087014622dc7de80cf04b654223ffc02f003e158c3ff551189522b2aa87c66b0cd22b1aa5bc4cb09050f6619094b707b1542e2158528a4f314242818acca36352cc5558ac915d248e457844d989522b521ecc4d907b22bbc78a94b30c862b54a8587c10faa426c46f512986420672790c31306be0ac48944e6193b6172454d4ad18c863c8226cc3210bee136473085830b16158c5684e6192921a3c26c91b10906132c2fb83bf1cc2101a8d8c5f7064218f4231858915a343c40c9922489b317dc1ec83210912121c265849d08ae18f42318c670b12160c87892250b6a0efc0b280a3080e0f3c93c81ef06260ca45748aef15a246c43e487d5159a1e2c26c550d8bea2aa28d8d3dd2361542e27b84ed154124462558910aa130c84018950782e23de2474c4b1095a23a2436c14510d954168d38a6aaa0715940fc50db8c92436aa80c7e50f12469aa7fc66b0cd22f32a7ec503217d4b6e3ef92daa44b489420554fb85620972095c12b226a0772a6dc7e50f1242aa1ecc32107b252de2308def02ea4d76274842b27e214a291cc3d124710f66a6d84cf07b1149e29385ed0bde2952293ca8b0bea2dea267cc0d0bde2a3a1ecd4db099e0f645af8bd30c92149c9ae849d0906115c28184ab217e23ea9aec4ab1245149e3248c0d0a4e19ac3f287891352469a293c6490cd61f943c48503211a4d341e88afb03b223ea1ecc52707b22f54276866b0c921fac3cd850326b9149e606852716be12a43348ff28a4f17dc1ec840b12921a3ca5b8c0d0cd2192434e87d70caa149aa5bc0a30bee13b444594b6a9f3045c5dc54b3a96617b42f78a509e6b3cd426a54ed8c9213dc798533d8aba180499e9360a9b7536ca7a94eca9ef2f2c2f78a68a9eb302c2f78a8ca9e353c42f685ef14a553c654485f516f153b6a7694db17a153b6a6d84cf07b2141427686670c920c843f5879b26ba302c91c83d116f94d7619085f721f2102c2198539093a120c244863d03264d72a6dc4cf07b20c8432594db0bd2) (ReplayFast.packedGroup 6 0x14fc5f447858bd61fdc3fc87a30f0a4ecc5728e748f8f11743f58b070f220ca4a6684d4870711d429f87c714e6081c2f9838317ce1944a6f85c514151f1e29f847507061fc45658ad30bd6155c3e34ad38bd619a43228b9914f250a434e90ff0f4a4cb2565c53f08ea0e0c2f587f1159617ac2ab86511fc253444fa847127112b2e3228a79285255423f8c5570bd60e0c23a853f064205d418a8319065209343f88acb0f8f19447f087c713e92b2e2518b988fe32b2c32887f0959729e4103865511b523163c1909d08ba144424c9105027e47523e3c4b9118913662888a3088eb11d426c87c688eb14fc56987c70a7e28b432a84748f8f2b5c29fc7c7095214fa562c2f1022e122242dc45d14cd14fe42d853f0f8e0f64276866b24ae3fca533ca312205299622d8a318faa1f4c3c5909d290e1352501c7d50fa61f743bd87830f364e9a42dc85b0a7e1f1c4e8cb6d02ca297a3d8c5570bd61ec24e1c0ed0d7d216e3e384a90a7e1f1c322885b146217cc276866b1e562bb2471c6511fb1216e29f87c70bd6191442d84cd24f217ac276866b0c8a2a549a681d911c5216e2768f308d433a342bc453f8a7e1f1ca8383d9138629b492b8ac90d4212a445b8b6d128e05b446e865d10b6299c5e282070aaa16dc97d90b30af1216e32885571fc2216caa982070a123fd4532485b8b6e280a3f8d1030c071f543e987b7213a45a488883cf0a02139a29fc7c70fe21a8432889c314da14fc53385eb0aae216a29fc7c70952274427b87f1040e17cc35089c314da1f1c3288b012206537c92387d50fa61f743eb85c3022e1ccc3db909d0f061e6c13882eb058e0b343178bcb262619442848689092e51dc196834500ba180c35f853e93a31fc42f986a10f8e12a49c449c38f8e1a8432886670fe2270c25489d114ce295c2f584f52559274625494f10be64b4a4e1c7c7064205d418a8873865212a4328887291b753ac923485b9fc2270a350c6a114da2f4a3f8c7c70642545c56587f10c9a29b442d9511158e14244e892f111b61f4c84e9449158a2e3e9a294cb2a11236e84d88da93a3194422b863b13a21fe434483290626251c1849103027e2ae69e787d28fe32b2c3e386450fe228aca8895390be63d9a3f8c7c7064205d49ae83150c7618f419487f1145253aca9f47f1864205d418c8947049a0c5419485f30fe213d455c85090d1617fc30085b3156d1fc633386450f821f343f887f70f7614047cc93f922d12b2e3508a6d159124a687f8e028f8f2b2caac87c716da0594276866b172d1f1e56584ed0cd613341c195590c8a0c845c7869d0fca1e2449485051b320594a8287c7040e115ca544d998c8a0c8418a8329160d24a656584ed0cd65564494816509da19acaac8b978c8a5402494c64506420c5458883290ce61d3c8848928971f19acaac86452a522bca572c39d092d2b2e1c18bd114db11849ae4a5f89524b423d8c5c528751a861c186430f622f3c5c78a5f0d4217ac33987cd0e761e9c53690a115e129b6536932d1599297e5c7864314be2ea455f9381282d1ec61c1864307b22eb427a84b30f622a2ca6b955115d91ec61c18bad096613d419081750632093432186690bd61a74799877d079e13a422b942a87070f645fc8be9151a1ec45d584f52ab219148d88b03172e0e0c5e687e50f1226a49c34383aab22e5ca8391b1064205fc2ab88b7049a251c5658d9907052b2e5b6816d02ca22dc12684f515964e1c3c787bb0bc22b945e4c65d11b90e0e103864509ea1f343d38e7507060de41bf87e50f6a1e24339873b0e4a155c79985e11c7a09bc30180e1012a1ad435e86e30ea21ddc1e984390a0a4e1c29e923705e12e5e27a864523622bcc5ea869d0efa2e5c4944b0382ea2db23d8d5590c8a46c41908b450f622a44a948a6a8f63556432291b1175613d43f287890ce61cec3e087f7168a0c843d88c0f15d62f34282938702ca2f223d8c321175655645a28c111b3219148d884f50fca1ed43e087f7267a1f343d387890ce61c940bf923902ca4e1c5658b03040e505c73a837f07061ec4126932706251ec610395451c7a09bc2e680e1012a1adc3d8523997563044aac91b129d1366627a8645247236641038acaa9d3191427a832129d155662f985eb151144b689685e0aaaf0f645ec532d8c8a17cc103931b265a4b6aa21d19d086d428625984f50c8a4b6c3e094430ae64282aaac0ef0871554610392daa95b1d4435a4e8d8f4e3a32911d22317ad52aeaa886648dab0a7436a44758bd6274ca5585c52aa511c623a846f08e252b2aa9c65f2aa342cc9d952d38c8a4b4aaa7c24d0bc955362138522a30f0ca48c354ab840e52aaa63d4c7060550a6a148b98a30f196422e8511230e4412a83c3210056541aaa5cbb509de2e52aa4c0a3034547a604691e8a047408c5f553ed840e4fb25c7c4f509da2e3aaa3c16503394fb69f68a368d172f5c896868aaa8b081c165826eaa5313b43e087e50fee1e24a948688a4af495c2f785eb14fd550e8d38bd28ff71fec5ebc5570bc12a163008a8484e7081c5eb8272a6e34dc47bc535d82ea0c849ae9300968b05d45a2536f974219649b7554189ea2972a9fd32b146d54f6201819e9f7b13d47de553b89ea13b45c2553989ea13b455848c38406230aa9bc207040a2722a9ac66b0cd22ef29c8c7cd0aae))))) (q (q (q (ReplayFast.packedGroup 6 0x120409884c124ae193446286a1040e27140a2884c938b0b34240813109821934535860d0ba20c2c8258a85151d2316764886d14d51e16574809d059a11c4260922d059a120409884c10c9a215c535860d0ba20c2c7a3904a8e6309343c2427382ea13a210ccbcf15522b1c5658aec813b495c2388645064209cc2018a8908e20274244832124ae46c4139847108062bbc5219507013a0b3408b8131138a05940b681490e623e7410c81ed1a720c1a398c4030642191417887310906115c31d8a6126d223145e849c586420c540cf8341263a02b490e854a88070b34190846102ea3de4017840284e711c404e8489059a11c492b8adb15de027408b827302da064c4e2848308c648924e2c677138909ce1908319033e0934047827315192b6e166832102ea37bc18a8f79063243f4539851d00464d2a4e2c9c50a9929865ea871d1701100e6f7932309d10276190809d2a0e100c18a41f7829207da3c2c3cf0bc9100e0b681490626251c0fbc30b0601027623882cd2ab21914190809d0cee15242a28def03ee100c3c28a8914c2121a544d1b1151129863c28def03ee059422b95590c8a2f4438e8b7c8f0b121ca61833f0642228ca8b83292ab2424c20383cf23ce52ec5308c0a88070c8416684710a8a37bc45191b12ab219343228117026212043c28a6b08062a265e68c0f15962de2201c471236255641908aef1486100a535c3212a2e2e3a521c6451636081c5358acb1521100e322892905e21a7439b87a7276643a42788bd083ef0ca4aac864d06423de418c819d03ee093424084030c7d1e16240819327ad0276190951708e20b3432686810bfa02741a0833f10b61e1418c88a309ae121c0c9854f228e10223c2c33f065255643268321049a0c4412e93710807532c3278c0b18221fec3008c04813b0b34238864d06421a042fe950706525564260846308c21204894816d06220cfc0d18b9b0146027420185010a56437c170842f29761744185878515122bac60782070cb22b6a3c2c3210346504ca8381490f0a30046ce8a430bba15cc7f74a6194c2304269cc63b090530067848f5d205e3afc0a588ec96372c6c5294a43a06237647fe90251fe20e7c1308a42978b3e247d185dd1f352f0e2ab85de95b744143fb87a315b62a2450e8dcb18012b6e9d98b3d0b7316e460248c58cb22312533c5c30b8a27923c2c4571822301459e865b0f0a5122530d47d180911c62389507059a1a3419088b7066a0d7c158825d1e42180e00e8139034511c6533832124ae180c5e78bc314c211c45748c0d28b62f2a530ca8f0ca22b6a238c64514c2081c23892da94c319145788a6115912f0e5e18b8b175a2e9452e887d04e22aea5e1cbcf0c8a2bf45808b0f09de3caa56dca3314d213bc95648dba15a18b43504603a4ae299c1908175062a3de418c8adb065207dc1268947011e236c5e18bc525ea1f54301871f15d238f45434bc595e22a3c606820708e319542384bc397864e2457486510c061fec33285ff203216d432e85aa978719145789551151d236e5d68a5d1576081c32888da977b199c3348ba897772e2c2788b4c974317144f047f187021fc25cdc681080a153a5ccc32102ea54f42744b9782ea54ba5a2c20727512c6e10189f095cb2a341038aee95b7541c1908f790342007409c4ad385963e4a565c4f107b12a8e39d915294e70c840b693f094e32e9c6078a61179929b6a8587e494cf30448d895590c8a0c845d58b4517a2298627783d894170c840ba8aa294070c840ba8315067e0d0442d49c58a5610fc2a8485b8642545c16681751ef243f401180d907b61474729481d903a13bc2788b4e903b2e3427d8b5c8fe30dfc58d47c786fa171c9e444d7888e10fc06c43d98a221f1a166c2cd2aae0b341ec84d717ea12a43f884ed09ea2ef45368b9a8fe30f6416684d717ea195456d87f114da54d492b92ac8fe30f6416684d717ea2fdc3288b9b0642116428487f114ce2ef23f8c4d7059a0f645cd845917ea0c840ba94eb1f4d1f3e501909a89af135c16683d906421f3c33884ed0fe229b45e186510952440c3ea87d30f6e427499e868917760ca432e87208fe313d416683d9064212a4a9d8ba102ea194480747cf89ae0b341ec83210f9e29b43f885ef1506298c28486510952216a3f8c4d70cd214fa3e7c4d70cd20b341ec832109521fc43e785ef14b22a0c53184590ca2142453347cf9fe61f3a3f8c3d9059a0c840ba831506521fc42f78a59150653ac99547f1864205d418a832926ba115c1ec82cd09ae12a432186690fd64dbc3bf942a8f9f190c7958ae08a7f190c78944d787b20b345fc4475953a4f8c55743838bbe4cdc26b42cd8a7e2f8c2ab853f07060b3453683d924ae541c45b8b6d049a251c0b688dd0c9e197423a8a6114f229c42888601225a1a1223ac3d907060b3492b84750a7e22dc4a3950716da05b446e865d0c76093410385572046178449487b8859b14fc1668be28e3b19a427894da892f20742bc42cd8fe211d429f85eb0aae282c3288fe1138a1fc423a8a0b070629b429f94b5160a11d42f5853f07b21c7413882c78962245a138c51108ba081c32885570bd619a43229103248e1f543e987d7022e1e8c3e7909d0f0609c473a82e705d24cd48888497058e0b34021832d00ba4922505c53f17d51fe62b38d388fe3) (ReplayFast.packedGroup 6 0x193c068806300c2017c32e889d10ce14a44318809105607640a28eeb1e923dcc6c6916b0282164c1c9814d0472039c8318fde910b0c8418a48818842078c7d147cf9122228c3e7888113a2222a440c8810f9e22a444888a31046238c56382af0686193c442909b0fba1e6c88a87d30f06117452f8499028246d2440c8a3103f12a444847cf9122228c25480d1019a14a431d87cf0042005c98091d88f9f034406685291152224445187cf0cba018c030805f0042005c09c84c71fca3c8c70790731daa05347b4881e8f9f193c440845909ea1f3c4154803a602200a859c1511ee53da62ca8f68a14303940ed917900dd41861cf9060912b22442848894915f1424457509f89ea12cca584d8f829a052c6c7506780c6018431c8306a0c700e49b3929aa0634e1432f502f8faa1deca29501f80c60184809c65d0611403e2fc88930b11403632e85b29ffb0af49ba941e83d700f40f542d585460b5277cc1b11df13fd605392a8978717ac5e14bd78bd62f5a7f9c68d0a9d3fc62fd8f909fdf17ac9f24d65838a3592772c0e11dc93b0606f8ec09d7f17e475f4fe78c92482a1b8c05906e13f6602c91569f4f06ac9594fa38b2a45840cb4f9d876200ec0374f9b9f3609ae336826b26ee53927cdc7c10d3a1d2487f94e106953e6632293c49f27191c9514f8f85b20b5c06c4f8989e21a7203cc04900f13dd6260854c9c9313ec7244f6784ae0c5a7b1d2e30cc13d7608e93bc9e8f075427c853a9e67302c2f68b7c8fe71fcc9ee4f31916e0cd413b835e9e57021c046840a9c23022404684e8973720446f98b9b1c213c9e31d81149e43022404592709e2703c40564f098ac6160a6b3c1570296359a774c6e50d55169e2d3863e962b0c940d14b13962613d427d8b149d8719742d7453f89ee14fa75fc565041a161274fc1a3033e042c9a84d438082350a747c50922f53a1e7438d83288a3542746c463090d39d62f694ec9ca702240458318937b413c831868320cd05ce0b989bc9c7b045c7ef4e0380823b0a6ecc02b2585372e3218f629ae7158c2c44d599ae63a7c6ac81511d1d35ce6c58d7302ae3ba26c5c14b029a362a129c5dd04a537261b583e09b3b470c1834d998c7a16226b8c461296d2ede2888509176d34e63248f74990b407c7be8fe71c2e1f8c7934c0187ba101a5e6cdc9201a0e7c8094b9b873a37f25ccc46902e62e6480884e89733138c27283e302e6437a5c7c45d08b22e325bcc16f09c92c6e2fa827494d729ac6cb94311f0123a625488e895db0c1c575c1110c7d2aa61d183bb1bad29ae5548a6a95cf35dc2498e0095b70b041184acb8ca2427a563c65119092aa611f82331b51225644a850311152a266f0900504723f42542c45d0a22441a538c5090a222422489c503122529ae7dd94311b852916086863e948704849534a3b91fa3eec11e8dc293af13c458349c58136067a4dec46909c923f611d82451b51236e32184a3278523467c79476919f0cdc93547b1a89e51ea350c4a30d410f6604e849d07b20b3423a92570f62215c32a884d10b6299c530485b895a2a6a426c4ad167d1ec6166809d093a0f6423a8b3d095e2492238c20727710f6692b809d093a11c4322832107b21e145e78a7087b302741ec884d094619543d889f887b3495c1ec809c8f0b128c3c24471859a0c840ba847121fa0c647bc8315087e008c9f343d9893a19a41908bab10b62f4427783d91821216e166832102ea11c487e8319062a228c21f93e68d4312c447e4471864205d418c8f790d42096c42d427188e2129413848c5975612944924857895a12c4467484d894612c4468472189461c823c2c4b112011c86258890287b319141ec46a1859a0c849f8854a88eb4c8423a4471920a12bc5914271894223b204ec2cd064211c4326809d0d1a1a042fe82cd08e21934190809d0d1a1a0413888b716da0cd40b6835f05620b7c062852b27ed09c62308b988433155c9f1409d84320274390925704e2155ca9b86a084e308643909257118a027210cc09d08e20864390925704e2100c24481170f0a19445dc9247040e29a42788a508f0b53e45bf84f117a509c604e847104321c841668adb08ea28ec1388a428e43086404e847115d21c84201864515e22b246b88aaa8e43122409882cd15b611d491683212a2e120c22b863b08c61c841948341067e215ca8484d70a961404295842f2976546223ac4430906118c2a88677080e43642a54219a4ae027423882cd09821e144eb821914d6155c20189bd04e2236c33282070faa1f4c3d1909d138a1944243863b0e420ca44264219859a11c419089d708061e142609257013a191410c922d0cca1f4c84e87d50f46100c2ab84750ca2121c31d8721065244142888ac893af1e1423882cd0982495c04e89d7148a29ae51d88c5918a236a530c20729bd29162ab8adb137a09c433286a10fa6081c84e84870c761c8419493ed0ca22136882851114d109c62e1884d165221bc1388b3e937b155c52189bd0d41290e2e18af493af1e1423882cd0982495c04e8ae9245a19943e9909d0faa1e8c1909517276607ec243863b0e420ca442b81a3033a028c1889093284208b43e48ae713ae372c51b49c594aa4f8c522484d8b8629023c2c471059a130404e8785109a28ec08b8fdf118b081c543484d8aae1e1404e8471059a)) (q (ReplayFast.packedGroup 6 0x28b63258a2d1566128c5ed8205141d28b6325864d093e12a4516448d98fa123468952f9a5f216442c98d18a5f333242c78cbc95af128c56b519da33a10e27c2d37d26f20a5a7bfc30b184d365e6cb8fa11fa208d46f04d979efe08f411b8d969eff3e041218da89b4f43940de8312947728ec54448bf917e502c4b14da3a25a36426cac237047a368a269c45b25f2134a6c8cf851b4e3dfc6c88f851b4e3dfc6ca53f181f201e26d3cf850482090c11b8da69b2308ec6c85309864a04da46dc3a5073237da453c0f700f9222627e84ff16911c762f6871c90ff184c6b448778caa236a42ac459094611e2136c26d10c120ee08e8bb885c34c249dd426d914e209c258883b114e21fc170826c9077021c04481170336511a170d39b1112021c04484f309e220ec43b929b1e5509b6453887f27362224335826d0e761f7c97a88ac84db032405e80270032022c04482f105da07ec311941706324394170832110aa52fc099826d27e121fe4138087004e0064044813910fe066c25c81211df620eaa23c827023a20eaa22c4c1091150f61858304a87716ac2e3543187a217b4a9884d2a857021c04586770cf20a5aa14c2a71fb1505e18e8e52a18717ec86151d789f2475a197c5b507560cba7bfc23d048a090c7bf53f98bee3caa9fbc08b011243929f8c0870116389471082611c4d4f9e71085731c594f9605e801921a14f3e0c181dca78b458c1ca53c38112022c18d53bd8116022418f8316a7670c7418b53a985c60a3a9d3c5c5040a405c8c453a191264d1a9cfc6690bda13fc3e05391863e09e415a8319037a03629c2c6711f7f17147df5381863e45fc12c8312a2ff45fc018537f87b614742714f918bf23e429bbc29701e602aa9bac565041a4d1a92ac64b0bf24b9405394731fea49dc2a4936f244a4954784536f814e0c7c0ba819e82330ba408c82eca6cf13e43e0532d8c964cb299bcc37266e348a9aed21b06c1246e3268aef12362eaa99bc3a51a2d4cd62c685d2959f03a40738ce094df47f42d54a2d973e08144fd49d393a62b3c1018a2c941353445048a6ea65b0a14109532b8c5a0baa991d32b0c96193499189c0a657192c32693a0a64f192c2ed5323840a296298bc20314512ace325864d172227d41028ab2a59317cc96448138ec2078c14f88128447078c14f82229a431adc6d74c93893a14bc6908c92a2371d6c3a94d218a6214dc6904d1581d23e72538c98d0242258248dc1211249207e021881e891b123c2468d14922729c4489891a87070e0c1e890b70c56446a1c1c5ed07a213c41c153018c9a430a97dc20329394b8e1b584dd07d14b4e5228030a5a31934576c303060e07045768148a593081c24b52c384b24392959c04d015d3efe10284969f0b3e14a1e8da09f0b3e1411c82351f293e167c2823f1f7d4a8e02b92a2a55b0b9c17652a380b201746b6529b8cfe067a94cc321062543de0f692c094c319442f98a608257195428190f6820304040d4812a9e27011c7895287809e4c7293cc45d275d4996028813322ff05ec18a4e43885e45fa0c2d265030a390a93ac5f70b1549ae085810d09c949960c38e42a4a718ec1814e5988423962924c03b06ce0fd4a2f80dd00e148e60d580ed0d913e8e7d18fa1200a08cc7e84fa39f46090411b8fba9f473e3411d8f809e53191c27e87c09c8f38b47118e2f0842078c1b2839b1f45390e72381811c8506160c28f288b8f482c2e38a20a43b284c4ee820713954846100820315bd482e9058a110b6e285a905c5bf0b8a2fba2e3cbf90b7630121c7c5c717f100fe01f8267071e3b928f3c03900dd3c16a23815d02a23c128eac0350125041e0838168a3870c940cf51b58352054485051b183e61684118517b899a05f28b0c36908320e528afc03500dd455e06080d5089d454e1e784e29acf480445b48099012359c6a7514783c6088a35ec7590d7944b607c9298a20f012c10b821121d317e42c150df81da494a86cc0490271418e9648395001a004c8af502f8dfe4de42c44f73874249927b4c5ef0c113d661b685869e9351543044f238846105c29c44979e46187c24b4f23a8d2198277ec1251df713f486a4eeb8a064c5a774c41108713a16322937f0c3e187494346538ca61804342436d8c7a1394274836d2021390677e82651c8136d632184ff1ed927463229390925b128c81792f4915f134479648a9853e36d2451ca1b113b17b44f746c380ae1b0a44ac0370206060407281691dd201ba448c3ed1259222e07c805f038a4842433c3b507ea49d2432c531035a3bea41ec10f1ced1b3601b86cc903f0d941cd8473070920260ab81511d091f3e9cf888e83ef039c038418d8bf24f2a012c02528c60334031802111ba0c2a0a2c02111b90096012881f004a22442558828804b1f3c012814501a203342948865112220a40ec830b1eb1051601288af112100963e7802503ee22442848866804b07dc012889480ab131c6ac4025912207dc01281d500aa2242012c1f71122009427c889103ee01562848501101220f2012c64f1122440c3ef874f06961f743cd854101de01541a482a10372105431d85010faa1bbc0c684e3028a034401286bf10070fac1f1418d831a200a431c4f70f81202631d930088bf040422f849883ef202406687cf00c60084471832903ed20263e780cd1122) (q (ReplayFast.packedGroup 6 0x38d489683651c66104c2e5515d8182007486881bd9c3e386c69a8151037a38ec9bd915c837b34d40a89545037a00e4a9c8e20837b054403b80e5034a06f40368009227106f6828805700ee0694072914b229e387415781bd1c5501dea2d80771a6a54fc8f9407780ee387c060953d0b4238ec717947b2aa7054c03e83c51c6951ee0608e1f28f603b4a9d8e2b038a5002a9ec13f1c723b4c713824123f6388203bc0c101a601dc11851f381a634d48f9936b1c425344a9e8e1aa3e7554c71c8d3500ae06942c685a11c7638bc210953d1c3607040dd81c31c56387471b8e1f055e1a0c04080e523e554f6a9a8e37038a54f470f5557855e545aaa9ce2905f2554a463c0d30462168471c8e2f0182231caab955d9c6e556ea2a95598926386aaabc1c32aa7386c9bd8e1e918f38e4868804b2a1a4f9c4635551883e38ba8aed15d1c71414682894c39c6a057470f50519c3e054470d8e29298655140a88e1b1c5e03940d28057038238ac15781bb1c3a020405d879322ce458c0e18e370d06554482883970ba9414671b8e1d034a035426584c90a5a354c28d84d11c6241441f455518b2a38baaa2c4211c5d54fe0a88e1eaa7b4dec71c8d3501ca38ac8ae8e3b1c5e54ee0d282af0842124c71b81bf1c3a4d240408fd8aa734dec71c8d3501ca034c9b58e2f0b1a168471d8421256238b29bdcd3501ca069471784931c6e06fc9a4937aaa6f38740df9402aa6b124c717553184ee0b7a9bdd37b1c5954a68688d34aa3309b499f9517a72e38aaa88d4551da54cfe15082af1c4e38ec07d842923f908961d5823d0b260892769c0f721a2386c71c801f0066012c9f395111c5a38e471983af01ee38bc2098365267e1d743aa838707d63b4c8089400aa2344b4a85ce35091e38ba37fc6ff082603a41d295112952542aa88c05d187a1aa4356875b072a16349be8e2505f60bfc31f8e2b29b606e40d88e371c3a4a64427550b874a03a4209805d28c639cc70e80812a1216342d083951c76458c17d8e2b055e06c48b35509a6f253447104e4788220d9c1ea45379c3e03b41cb83c51c6a38b472385372a0f0d94076841300ba1dcc3bb9163072a16349be8e2501060aa4a7c86c8aa0b0edc716489186ce2242a80c0d701a61a0c71b85290a5a150c70f8e35068a054c0ef47458572389404182b31c4e0b0471d80590536035c06980ef082e1b2436087450dca182430585dd0d0638c471b852b099a138470e934902d5451e11a9146a9f306a470d81ab05f638aaa78c0fb1c6653b47178e1f01ee34d40a881a90106015c07d8e3301b60e9424991e71c6e1aa4356879d29b60aa4715925f1c7553b62098e2ea9d74e5c71154e980be03dc06c54e59c4a538613b82dca9bf06ac150879ca9b7020c1539166a40b0a7c1528e27240a3892a6bc4290a8614a2a68c235299b38a4a61c2f91c4552a601d8e2ca67f0e5499f858d0b2638ec711807715b547869b694a923c2389aa54d4a91c6e03dc18790d11c6a006c24794b7a37a386aa54c48b061e38d28f0c41101da017404291b1295238dc0d691e0a95352a40d481a71c3652d67398e1ca95346c402e8085082203b436087670f3a1dbca5480ed0a6e38d2a54c3c51c5e52a4296807d1c5a0304062929318d546c614d829d053e0a8c7128e23236238eaa58c29f08260174077842f085a38dc71880851c3e06b4299879d29531dbc9b6841326ab4d5421b42d19c4e08fc07782a326fa0b441308e24a90f0d44714428f9c4a3884713828f04c209044e3488b883e222c71b547b9c6651a61e1807ca8c703a403845cb8b960e52a2fc0ef08754db61cc8e2c8f870e8471180ef0f86458c3ca842100ba4ffc2c6937d26d6389415f936d1c5606d4a2dce1b28ab0be471453ff8eca1f822e5d3ff0b95513e21592e2a72f0bcc7144df1810637c289bc083010a3894718842526951afe11d8233047238e47108d350742433471943a18b2a1084077800d1c723da469a90eb1c6a387c29b83a10d7e1dca7b4c0ef055a08e47abc3a51cb13bbe1cf8e2c911710642098e311c6602344454e09a12e28823d9c2f51c51002e000800b226d1cbe19081a28d7f458c2eac7650729173671582fb1c350cb69be8e24801b0a8c077841300ba0e8c397832d05aa08ec7148e2305e6387c71581ab0b9a4cfc1b1800d06d2175435f8e310a660fac70445cd8e5e0cb416a8e291c3e08ec71182f31c5606ac07782a305a6097c209805d22c6459c04189471c490cb6196823b1c52388c1798e1f068a38aa196c72f0b1e0e8c15180ef0826017461d8c3f05a21d941ca876122c61ecc3ca87730b961734777860b1ed2555421d84f71f321f943fb87b52626459c196850f22211d961b28e2c8e5f163c1d182a301de104c39587270e5e458c3b28777267e182caaa843b06c60da428483eb1c6238268088e369be708dc90d8e208b3f167c9cb4dcd9c1237346f94e0987320e7c7044e938be617c452a4b91897212f45c84185830a3a4a770cf571b0605547704e8182aa056c0ae8e809b4f0c7c6d34907917e241a769d44f1da60fd4719544f87f60fb4718544786ca4cfa910c64b244114de2098537074210eaa14c0832851502e32684c69dd334cc68b8595198d04ee026813a95af0fb47744ab38616317a516c64d145a2acc24f84a915792ace5168ad71565) (ReplayFast.packedGroup 6 0x1ba43c981690a36074c70f4ffd9c76551471794551c46165402d810f1c3a020417f81b1230a44c4194802b1b561bb6a0f8e24865b00ac11842ff8dda0bfcaab8e3a85ff52d42178e2f1c6e55643768c3d021e044417f82fb1c563ff419654b585361bb40158c3d296a169e11885a50b4d52d603b811108d2386c71784930a5638da902d41d128e0c6a376c29b1c460ab471d86131c460ab471d842d1c6210bc71b8021240a38cc1528e25055638ac07f83111c3a134476e86ed0eda31ac7165205855a38ec03b8429240951ee2349342a5c7052470d45cd836e06e42e651bf835a46fa36ec5d30b8e38e2369d4bb29950cb61538e24802306d43568059034a536c71286a90eb604fc00480110f3a0aac1508e231c4e0cb469a92e326f90cb69be85a11da5001e0da8059034a054400386a90d5a1d6c3699177002238bc20987e129b616341964007834a06f2001c1b5000e000c01c91771c421b749bc876325c716343f08e2ea47338ac8fac1b51c3606c4a5a471380ee0522128c6a90eb60e5c9478e2b1c5e38b415583651f3a38940f38251056e38ec2108595072909467ce8e250d521c4c94b825f04a13e76158947a9b7b08e40fb46ff9c5e0e5c37f85951c46541c74546ff9c5e0d942098397072a458c3b98e8a8c1f38b47178365082601740468397034a01dc2158dbd1c76387c307805f01ee53a48fe9201056a388c7128e2b0b2a06ac9e294da8c1f02342158dbd1c76387c7178e2d072e10cc03b8c3d1a6a0f2c37f858d0b2a388c9bc82b323fa3884029937d0462389401594f125c6183c70d46ff86ca104c02e81a525620e540a887631c52386c37f8e731c460bd470e82ad1c56020491c4dbd885638bc7168397086601dc15b94e90796387c03b842b056e53a469a8413034a30f46de858d2562054470d91bd0222167a6dec03b06ca104c02e81a51b62497c7128e2b010606ac15386c322ce1b043568f9d02a2386ca8491bd1c4603fc6de51e58b1a164c71c83c50bb146a61e180fb00f9460615b9180a18b08cc11d8e21219a38e2828ce1f1f0b03940ae806e9b7736ec6f9c1ad1c3d36ee1d281a50842017415480830f3a1aa46dd8df30b2a388c9bc8e21007201c4a8495589be7020c15484211b7601740d2918522620e943af84931c3654243fa8e229b7706941d280770b1a1d7c2498e1b02920444a688b1f1b7e388212ac2b305be097c171842b1ab638c48f5875d0e2a36ec71282a90bba09526ddc42b1c6247ac3b186b3074a069413b8e2100720cd40388e2b29a20abc70d81b50d35094e15482529ab716346ad8e2305660b8c16f83231f0a17e42e94d5b8b1a165471d842f21891c9e041826122491b6e07c807c8db344c46d545d58db21abc0de4331a2ce1ab40decf9d1c5906960768e1e80ef38bc0de8e3300ee388c02d81a501aa034c20987271c3607040dd8e2b1c3a387c155808101da459c8b183311a6a0e9436d8e3b239e175236dc1bd1c660cc469a83a500ee388c02d87271c36387c07684130376387404081a5038238ac15591670d5a458c828859500de001c1ca4331866206f471984130e4e386c0dd8e1d0102069403b8e2300b6387c07681c11c560aac8b39163038638dc36d848b1c691c9e0de8e33082601dc711805b034a123c71a8e1f01da124c71b81c5037e38ac70e9349055602048b38fd922c6054469a83310db70e5c1e28e3923ea38b2298d1e51c4906f603b8e23037a34d42988e390e4e389c6f986db037a34d41e08e351c5e122c6ad47278a6238e40de8d351c3e01dc71181a504760a7c0758727072e0f0471a8e2f0b26418c20f8d5b9c6e070c2478e1a918f164c717472780ee388c2988e3904761b6e0de8d3501821b142988e3927ce455c93a8a108c0f0f0c06a80c101a60b7c94284532462455a298c1bd1a6a0f0c198c0c100f906f671781bd118e38e403b8e23034a035406080d305560cc470d81bb0386387471b8e1f0102039430387271c4e356c36d86f70a611b6e03b8e2300b6069436d4d5b86864a12393c6070662386c70f80e5038638dc4638e39034a035406083450e4e14c60ef852d0a62114c1df8e348e4f0cc470d8e1f01ca06ec70e8081038638dc03b8e230556016c0d286f70db755443ce46078662386c70f80e50376387404081c31c6e01dc71182ab118e38e402d81a5187a4144a618e3b1c5238bc20f879d0e4e181c71382391d11181e1df915701aa030422980d31b7649b42fd86d6866354fc03b8e23066246a4a9b433180ee388c15581a501aa034c36d86d90e8644c46ad8235047238847139297250a09dc1a18e1f1c4a0cc4072808303ce36ac303858d218a38ea6adc0771c46069406994891ab6449c0738e211c4a389ca3dc277252d231e463937b81ca387a463c8c700ee388c11e81a51c5e164c1d59063055606f60de8e2a9b73387c0a88e1a918f01dc711823d0166231caa88e36918f01dc71181a50386071470d8e2b1b72387a2e5c0eb1c3d06f60e081c52802386a03bd455037a386c0608e1f00ee554c9bd4077918e38ec03b80c11c7238bc2c785cb26f6387c4638e3b1c363b4c71380eb2a76545a9bdc8c71c76386ca3d8e2ea2bb0ea471748c79c3601dc06080d322ba08c4463858d0b4238bc2e591f3aa7e34d22e5ce391c36434403e8e1f00960e5c0a98e2d27ce)))) (q (q (ReplayFast.packedGroup 6 0x451c710422980261c4a10dc1ad26c9074e07d9180822b023471884191c5d02ce20780770a52150ca854013805a38bc08a8e1d0026103c20f84190e0a38da009c5a71c460cb471b8e2f0166386c03b848f1c6a004c0d285cb092a38cc71380d70a860adc15885231c7638942ca8dab291a0f5a009c0b31c361c6471780b31c36123c71a832d1c6e086c3088e3b03a610bc8e780b31c360bfc07f8fd900b2459c38391630b4e388c71780270d3208a4384801303c638e41ca8e2100d643ac69a46118436169c711832d1c6e045470e8e2f0166386c02c82ff0042165430891670d32458c38386bf0452389c00981e3244e0e547108e33074a486c69a4611865a38dc08a8e1d005a0214718842b0c21086e1968e37022a387401680d704360214382ce310c2313841f4421b8436389c06185a71c4602cc70d805905fe006c8b387070c2238ec15e87931c49184671782ff0b2a1afc113421b8b4e388c71780b31c36016417f82b7056238ec71285950106086c6d545a7865a38dc2d382b91c4a0b0471d808305fe0acc71385cb0166386c02c82bf1c5606d4364876d07ae035c03b852a87af045470e8e2f099a13841eb8e308b4f18440598e1b0e0a169c71d870d23e5169e08a8e1d022600ac61e85a68e0b18441968e37092a02cc70d82ff01fe1c1469a8e1f03521c3471d81d31fb11c3608a8e1d022638bc059802b187a08c49a1859d1c723b4c0068e268e0b02cc70d8611065a38dc24a82ff01fe1c148aa81b52a2d1c1671783a5065a38dc08a8e1d005a01dc04280011c6201bc21584e107c21acc29183eb0eee14b421b4611865a38dc24a81151c3a38bc0598e1b05fe03fc010802700ee38cc2138e1f01b206a407c8d3502a2123c71a85430a461384718808522a91256010802700ee036c0d280d9084e38ca0e9c1151c3a00b40e9432d816654d470d41e98e7e4ae20e9c0851c6210b40bd83e8822b074c71581151c4e07a41968e23016638bc70d849501020cb471180b31c3606bc08a8e270b961c142c6884b1c4238bc17f8699091e08e411d8e351a6a43ac71c41d3822a18447134115822a38ec0598e1b035e020471782ff01fe00840138077056e074c38680d929d203ec69a8e1f1c6605442098fd88e1b045471d80b31c3638bc2179400892b222c24a47059c4e184471581151c7602cc70d8e2f09261a5692f8e368c2307a42e5832d1c463a6c71780b31c3600840138077081e104c06c8e3301f2125669a87e31c3d07a62e581151c760cb471180b31c3606bc71782ff01fe00b406b82c3057a38ac71286110ed63a6a08ac1151c4e172c0f44115822a035c717832d1c4602cc70d81af01fe01dc1588e250926123c3fa81e91c6e38d438281a50dca38cc405816a83d338bc21080b31c3606bc17f808100b21b243b1918522620cb4711859501fe3f6434c82290d7e004c0f18e27072a38841cb806b219234d208ace2f08420cb471185950166059470d81af0102016417f80ff0042009c03b8c3b187e045422b8695230a1b247ec869922621d8c24984950d7e08a471b8e270026078c0f49213072a1c34719806b0746092a34ace2f0166386c010802700ee036c0d280d91c66109ca00432d80561d1419685cb0d2a389a196c1651be20cb415f82b31c563a6c713432d8e8a0cb26f8ce2f016600840138077081e108420f8e3b1c6e0b0406c811508d2487a3a2d3971be238e43a281a50b9638cc71391a91dbb4dec69a47458b1a38ac6f88e390b3a16847178e3b084202cc70d81af0102016417f801b0042009c0158077187a4614364879d0e861d8c37b8493091e38dc71a87451dba389c909830f1c664d0c69a909323d6132477cc60f1c613b767158df11c72168471d8e2f08423a6e0598e1b010201647d38e1e8e8b06bc15c82b30e8a38947138e332a023be26f8c0b302ca16d46f885a51c3638bc03b8c3d092638dc217947b0a5537c679385a90c7a04523d9c465090d08860388005800a088238cc1a91c3d185e42386c2801708f400586988c231bac3a187190dce1c1c0f38e9b04420b2c92040b39c5e02cc30b8e3b0582388c30882bd1c4a006c06182b71c4e1e4e89382392a51184605986171c760b04711805b021e387415b8e270b96184406b808105fe03fc01687050e0e1b943b591668c2f02cc30b8e27021e0ad4158831a8c2f533430b86bf1c5d1bb67448e2a8c2f551402d85cb0c2202cc0878e1d01020bfc8c2872d2262185c7158e891c3d185e15d8e2503ce065c7174611821e38740d38e1e8a374a3c71440b381661ecc71540b3821e387407f80b30a361ba430b842f085a184471b46178a361ba405981d3021e387419494551c460444013802b187a185c2c6859f1c5e38e438486ed03620bfc07f802d1be21dae0b58419099a0fa4718470980ee08ec11e8e2729d234d230bc6170165184676e8e308a3702cc0e9810f1c3a06c4a2a8e2300b6020417f80bb29da02cc0878e1d0362020417f94551c46016c0e980bb004e008403b840f01b2554471b8709065200ac719921301f2389c69a82390c2216346cd86ec83a70084013807701b6069406c84291c6502ce0878e1d03620ca407f8021004e00ac03b8e3b1ffa036c0d280d91c66109c2128e2f1c6e38c434184d101661dac1eb86ec8167069471984271c6e109471884d10166) (ReplayFast.packedGroup 6 0x388c0058e39079e095421840cb8016045406b80d1019638e41138d3500ee016c90984251c760b7c71b8e312952097caad8e23041638847ce8e250bba1f42105d4190a8e0da412f81e31102082c1cb856d0bb508961d29462822b0454711858d1c5e16543068e3a822b1634159937926fa0454719928505be0c8c14b85f90db904562c6800b1c724df4712860d1c7638bc1138d351b76356c71b400b844e34d4136800b044a388c08a8e2f0b1e08de71d842f2ab90896463800b844e34d400580631c4608f44218e290016407c06791b6801709b41138d3500ee002c11e8e2323fa103c9bd8e2d1c5e4ac42d38e1e8017089471d826d044e34d403b830f1c460ab411b80d91dba0ad471583bb0452386c0da954500150eee11395051a690c3e136807723fa103c717830f1c66109421395191c6238dc1138d35010a0eac2e6937b0ebd0c3e1138d35075638b41d0803b0ec61acca3141f583ea08c211bc2ad044e34d420782371c5e0b561d58dac846f089c76e422584da01dc15b80d900ee09b40e98e33044e34d42168e311c5e47ac3b186b30ec244c420783bb034a0894711823728aa36e40374237844e52a469a4225844e089469a4227861e163430782270dfe389a113ce2f002601dc1138e33225a38d424792e2844f183c187858d1c5e089c71d82d51c7209b402f807708260e8c11b82c101b210b424a8e310ee60da49e2460f85aa38e407b8e2701f238cc71783a308260c3c2c6860f28be1dcc8b183a11c59183e07c8e33018a387c03b852d0a6614a471b430f9c5e0b5471c826d1c3e183c71185930d7e030c06280db01ee03e43848e271c660c3c14f841307461bb4a4290628d7f38bc16a8e390c1e388c2c982271c7609b470f805f00ee08dc35f8e26846f388c1138e3b05aa38e4136805f00ee08ec11b80d908520884719423785aa38e411d8e2f0b26089c71d8e1f057a0b0c7128e2b046e366a37fce2f044e38ec16a8e3904da387c02f80770d7f074c15b87051c66036471881a508260e8c21783691c6e0e5429991630ee64d52307c2271c76387c160937d15b64daca7c8e25003a388486880831c5e017416a8e3901b603dc07c8e271c660a741308241082644922d6c3af15ad0a3e02591b2846f1c1c3958e88844f0b5471c82270b1e38ba113c60f1c6638bc21082d51c7238b41ce8365072a1d84898828f1c460ab407c82d51c72089c6d5823b046e38947138e210acf0ac4a98428f8ace226c717842105aa38e43078e331c5a0e741b283950ec603e402e8e1f26fa389415494f90d92172c71382b326f208c41478ebf05bd159e16a85ff04da017c00985ad0d7e012c0f680310ace19742d446bf8bfe0b542d68e2f084238e4716839d06ca0e548b1805d1c3e3884a888e270b96090442394f90c230a8c8b3428f85aa38e43078e3327ce388471784211c5a0e741b283950eba1c5407c826d00ee389414781e523fa0acc2128e3105be097c129460f9c5e0b5471c800d1c4e229c71782d51c72003471383a3034a387c71683a10dfe458c71b87730c1e2b5c718430f853e104c1d1859328be1dcc8b1870724c10b5671782d51c761c4c71391b10e1a38cc0d28e1f0452386c0d480590826123c71a83c521d638b47108399061e459c8b1861107424794711430f8106210471282331c4616849be42d58e26389c1148e1b1c5e0b542478e3485ab38bc3868e33061e388c35f82d48e2709b439387131c751c9e3868e331c3e01dc3828e2f23c238c2389c8a71c5a1c347198e1f1c5e1bfc8f08ef91c6d1c361e186da8e0b10b415b94e88ddb387c00985330a6f46f471b43a188260e648f6430f878a387c8f08e3108260c3c03e807b0c22389c0628e2d003e458c1cc87731006555216ace2f0a6e388c1d085951c425064383872b05aa0d0c1858e288a6f003471c83c50a6e1cac8b18611882601f403d80c31c5a00741cc8365046216341ca45379c3e3a24a8b44959c3e104c2178e3726da14cca2f42219c5e031471182211c4252c471d8f69001a34d471c853700f9088614f805d034a103c06283a11c7610b42178e311c6e02149b68df320c646143ce859322621aa471c848b1c6a088494e8d3483e738ec2178e3700ba069420781ed03e63884712829d0b9a1c9a08ac077092a47f2003ce290c22389c15985a729f2039403182f9000e386c719811528524d249139402822b03ec03b840f022a47f2308c5a701ca1bb4a54806f0c2238b2376c6a90e7a4ae2308c39f1c5d169e0a8945a892b387c07d83d79c660cb6714800785f20bcc70d80071c55094671281ab29b5016e02d80f91a6a09447138e3908520cb47118239053e172c1eb858d1c5e1254291ceef1b59125600995511c6e02cca5b43d780b610a4a06432d818644ea02dc4291c7201dc1eb8e390852004c03b805b1c6a0efc22985431c6e38bc24992e280b738e41288e27065a51a469a829f00b6387c2e5842900ee05748ae80750d621cb4716803b092a3a24715880d01b2148c04481a71c39148e214807701b244dc08a914e892b0b0c376432d885201dc1968e230472431469a43d79c460cb616085a127e5094671c8429187a03ec15b92ab04a2113c17fce2901f64a147b285fb05bd09462d08e23235234d42c68397077e38d4716803b1c524a3c70f8e2b1f0a0aac35482512292)) (q (ReplayFast.packedGroup 6 0xd6e79c8d7d04723cda03dc04b00f50cc63d1873327d215e2196c5eb13a10c3e1878fe91f6e08d470c430f9b2a36dc1218f8685ff2db445b8335021e4df418442e38ac2173c2c342d5839a4fea168c32703390ad6332815f0dc21f72152c4fd05490ac64a39012854b047c97b4251805a007c0994237823e04844ac42298452047c090895e8453262c08e8aba8023004472d8e4d04c23952113c9b5023a2bba112c6770cfe0d6a110c4430819082e5da850917a507ce346832506b907a67078e130d0637a20f3cdcd076237f20dece73060906ce7828ee0834b17e42c4419788ba136208ac319062605948c340b988b20e0427d8476816f071429440b58bf60b32059c0f5015101de190911680db18e4181405b81d61842009c32506bd00460088fed04ca3e52008c26704c63e2a006c0ed2501002e1b3934e80132ccc7648b3c800b03cc13c935e8007002c0098e232a2e001407d8e330026388c00682291c36089c69a8e1f02a2002405c80b501b60abc0018e3b00da1aa4008947e802738a41148e1b044e34d470f8151000a036c0098e21007200241558e2b054a3894006914b06223872009c009055638ac14f8e2706a20a94a72400d8012089c69a800d1c460a7c15582a5046a389c7158e251c4238a41a894e0801b387c0048005017a089c69a8077272e38ac99f83d68017389c00482a11c560a7ca754009801238bc1148e1b0826107c0598e328013002c71193970011002e1148e1b044e34d4a9f800b0452386c00280db044e34d470f81a90e15002e1148e1b000a036c1138d3500ae08e471380fb1c66387c0a881a9001a1e74354800a801b08a470d8e1f0352089c69a81510019002e00280db044e06f469a40099c56002c7118e2d0026002400082291c3606d400280db044e34d402d8e2701f638cc70f83b102a244e4037405b802600241148e1b036a089c69a8e1f02a207a48bb40138026001406d82271a6a015c71980fb1c3e3e9c7134013844e082c69a400b8452386c71581b5000a036c1138d3500ae002ca4482391c4e03ec7198331001b001407d8e330452386c06d82271a6a00242ea9176801708a470d822723e500160028e2e800f00ec1d89462800b004c03b8005016e0032002c0051c66089c69a800b0b96001c711829f0472016c291400d8292003202dc5950b26016c71d400d800a38cc00580071c460a7c1138d350472172c70d800d0b1a045471d805b05aa107c059c0b31c6d04561138d350016001c7118e1b000a38cc14f82390b9639641cb83a9092638d471b80cb8a86432a006c00b000e388c14f82271a6a08e42e5800d1c761654210889b0d3100360028e330016001c711829f044e34d411c805b0b2644747188db11c4a366c8a486a90019001600580071c460a7c1138d350472172c03b8f6904420e942098e3b1b5a16340658e2501160af406c80611c360454402805722ce1b0c3838004822b06d40cb8e2a8197001c71182271a6a002c11c829f0826172c1d28dad0b1a3da471d82210026032c71582c3022a065c70d927f011238740d98536832f06dc34a4115800e388c0f380830826089c69a800b053e08e42e580572299032e0038e2303ce020c20982271a6a002c14f82390b96015c8fa914c801b4ad47164007844e34d400682b91c4a0afc003400d9c5e0034719806300ee556c71b842704da0362006c063001601dc0658e3904da0364717800d046d032e00582271a6a01dc61e8e2f0826032c2c685a10b46167471d82a3022a065c11f8e211c521f0c17982f90c1638ac70d86830c7e06d471b869b1c6210ac26e91e8832f089c69a94a9044904561138d350d521d6c9ff40cb9c5e002c16282271a6a01dc9b58e21007208fc11286b10e5a0b4411881f327e5002e7138115001638e461e8e2f0196069402d8e3b04a20ad4227876505fe0fac21082271a6a0ac4712819707fe38c471685dd073e0f549018394856b38b41b282271a6a38b401d83bf1c6a0e5c21083950ec61acc8284255889e48c422942519c5e089c69a8e2d073e38bc00581a51c5a0d9402d8e3b084204541138d3500ae0e548b1851b05c638ac70f82b101ca09420d2c0cb1c5e045403b8e33034a38c412a8e25011648048fe8e230776018470d82271a6a1c6434d82ab061d095612a824d116d09560d28e311c5e38cc12a919b1c45095608a82271a6a47ac3ae871503ce0a9434d920d1c7648e412982b5238d06967178e330826089c69a81a50196015c03b808d23fa388c12a83bb1c4a0b8c90682b51c7638ac91c832c877701dc418920084ab032c03b808d23fa388c717811504aa38ec2988413044e34d40d280571c520d44715923929b61c1c6d542558826089c69a81a500ae0ab412a82351c4238a41a88e1f1c5606ac2b38e25065b536c38387f4861f521c7154255844e34d40d28f5684170cb470f40cb81ae032c16f80d7044e34d410582e304f60a1c7128e21046a388c7148351000f387c0038e2a8417035c1718197987a0952065c1151c5e089c69a8c3d019638cc0cb926d241a10b471891eb0ec61acc11280391c420a1c12a4197881e38bc1138d35022a032c71981a5074a1a4c95f80d7187a38ec0cb8e23041638c42158e371b763894a0882e304ab3d94714420b881e38bc08a82271a6a032c71983a5034a4afc3498e3b032e) (q (ReplayFast.packedGroup 6 0x1a34031805f002e008c1838e8306461a042fc88531cf53a0e06780bf00c6017c00b802305be0844535430780c60184319830690a7419c06880cf00c6017c14386131b2e40342e941b39046214c0d98edd1dc2005c010817f0266018402f8eed1d423a0c6a581511d293bb608e885c9d43005c769802102fe04cc05f806300be3a8405585fb21c2306411a8c5a9d433b4c031806100be3bb445b833504f6404c7504eed9da60c8c031806121c20a6431991ae9dc33b4c754c64b1d513b764298023002e4adc76982171d5317e48704853819e02fc16f817f0042005c01182110266214c7528819a88a2062429c85d0402214a752c06300be3a8c6a582391d49353e7548d4f046a3a9276dc39f1edd3b4e18581b29ba33f0411a8dd09d9317e49804ea18ba6364274dc66b1f1114e625485389d130c9c05385fb053106ce0d988228e8b13bc3a241b390da018402f8e89036613040124e8980c2017c010801702723a1a73dc21714d5396e25892f49c1b118484c4d6f821e06ec46e43a3874638348309070874735bc1d18e0098cb17dc632488191020bb4314862f20b528260b1824305e1274e50489d29cab264428889a494cf1444599438f871e299c59a85c914210e3e59e838f144139367928f7b1cf64af476d4e478b4a01ea6e4c3fb00820e641b283a122360e1a26ec4dd0856372210dc53304352c3e54782cb161d182e20b82a30c1538fe18f83129c770f448044e3985962a3271bd093090d38d61b28e3380ba10848b24e3188e6010c1c44e2f81da46fa716c63f1c5711a423380308b4b012c86880c326d607b471585a10b4a441a715c04b21a2030c9b581ed1c0a085a714c5fb0441389e4b7897d1af22252712c9b10bda25ea5d0cb0917422c32711c4170875388602582169c3f36942c44e1d809e085a70dc4f72949386684b8be9093e2eaa709cbd90a122fea573cae71c2930fe32484fd024a3c6a5b2cc3f12f613e45b24e058b9e35a26fec42d07c516b607785ac9be7022c71f4df18102474210dc41101da086c8ee4dcd863a0c4a0dbc1ad036e3bb258bc05f00924b4a4efd3ed13be080c1028a3692d32c5c27f89689b7713fc4784db9a5fa13f427d897c9b6f08a445d812511bd36b620b8fe2965f03ec22948ed91d22cbc25588ec8e171c2c6084d9b9e3213e49814d95814e17ec9124d938be617c45284d8b8cb244126c0c46502651ca6241863d268d1c0e77287290e0535fe32190829afb0d2c8b587491ab7188ca1b4d478b9e526a69acba50bda2d32538c5610349241e0a98d4691c30d248cc9188917f17b455548bd917e241c4c7811d157d1d2e1a487490e961ccc3eb92ec823f22f4538811f023a2af245ec905117a04944704227844e249261fc4f709fe2682152c11d09fa0a9431790da97cb3a846c78eec97bf2f7c5f2944917d930f660685eb17f530ee48e85eb12410a9e15582a71f712f5648b88e503aa22ea5dbc9ab15ba2e7497f8bf897330594983480b976e2f5239ec1a710151c162f8873c8caf195c38245cb834e172a2dcc03b0b712de60e294d691b719649f044d389de134a1d1c3a311b52cce27892789657105caaa485580562152593c5f708190f662b683d8813b15b404e4475898211d256dc4fd25c12ae620c946c93a30fb472349598d1a1532488c0fb24dd239e06e915e918f0f049f848958c8e4b7a30cc66b0c311fee2f587fa8d1717ac345488b8c924b6a440c64725751ea62f587a890cb19549db485580362e62425c3231e61211e2548910829f053c6c542718d9a09c2421c5eb244521062779386906313f4985480d9656142459341f180a207c2405c0df279d2016990813686ab098c8ea434f869e0d5434046c7857a4b5a1dcc39d288d06e60dc86c683cf079c6e683a91b25079e0f383b9076a0eb46fd43b9a0aa0ee46f641e783ce415a401d46520651fd6098812f0ff11f8e2fb8443080d115625e845522291f462808dee8f87430c16647938ada174a29cd18b1d8d117e22c8655096613d4881909f0faa1f4c3ee877b0f061e6c42a94530932117c29c80430352052c09480ed0d9e48f207ec09b01f91dae9be831283f308b40fc47658f46154c2bb41118292042408884848ebf2ae432f474588b64eac9ab84d48e7f15849a3473d89f650fa152c64705491c9e08f90308e47190c7b641438bf64b920a0c1430282450a38cc64b28ad1c4e27e811f1c0a21520f3c1e720d91c2e602860118151c2621484528e0b157430085988dff06b40d587f28ddb024427f872304e91b76100820315b91b3625684b10946239a361c4f928c11afe19081751ef11af69ca932e83eb0c1418382bf03e91a667a28ef702a236a234ac643232110e620984388d2701041c286bd012918962f982070f461ccc995857882c3016402b81608c2312a4763460f898204e22eac1a903b917360ac924c8b97055c44a400b883a002a147c68d27dd09de13b828e87c310941f045b9876a21948bc8f848b4f056486f91352499159e08186cc8a8f106c9a94537833e01340ce453180a2013c0d045238d3a18942bb451b87024a2a26cd2190c2a0c4a24ac5830ac64892218c10b02f9103e02680aa87af08142e293b887ab2edc5f6400980120f542e185bd17dd0f562dc8bf88777147c5bc435b86b60eec6c082351e850eee11f82331afd) (ReplayFast.packedGroup 6 0xc2c7b68f95061204240a491e306bd3db67b683ca9eaf18e431e864b03ea04240a480d303823d5a352ca0d13b6232435289f89f532c4c2de85b52a4d3e9e1948f8e9ad335a41e54f9d82120c227cac32906a236447c7ca2323fe2b2a50fc669143d3e2e11882b305211fa62df891f15c62e8c3f48bdc9f13423c4e44f6da4ea161c2b282311ad3030c06b84508b7b16f44f285bf167116f62e485bd142d2c4e23d85b50cba15842c38f6d1ad22c4c2da83ca95a7128c5694f6d8096434472392a50b552c4e23d85610b6a43a4265847b0ac219742da8b13299e16bc79bd17d09112c4e23d85610b6a0d4c0fd858325e62c4c4748e610bd2222a1a9d4cf08f507c6325826d03e10d361a6835296272c4c2e48f3713f108be117861290ff158432e85af045e21fa6b4c5b508f63e1c7b68c6708a24a946b44f87885235a27b7c5610b6a160a7b6c5b5260a112a7b4c42f0a9d3d7e2da8f090c9609b42c1863d0c7207c24fac4a3095227d27abc565046201b25c9cb890bda2d0a4facb930b7e27d27a1c5091e8d3cee27f952a89a714442694f3989f652fa4bbc4fb12ed245648a84b311fd13ae63a84ea842b00bc00f821497e313fc5a34a19943228542df8bf0943316dc2e28a189dd7251c7754f3789ea13ec4f4498189e22602158c335059a0ac277dc0c125953bae5b6817911b90ac65b688b721f60ac272dc64d08c218fa5d0caaf09ee2b622d2c5a507952b4e25489f493530cfc1a080d891c7029491248d9837e13a241dc46309050c0e1818805837a48123fac2911c3a0a523ccc65109da14143cc471389f6456a0f8c1f1090d1bb625184b111b11a2627e915a8ae30f3c973447b88f6171a26ac8290aa111ee26a838f0ae24cc42e288c9096211ec4fc84c11192426c32e85b51ba6281c51187d3213a506c2ff944d0b5111ee22c81210caa3b1c3ea877b08f615cc92345718b8e13542e28689058e283446484f90caa4cc408e883b0ae2491a36fc33522022db2344c4d50b8a283449c86df095219542e291030fa64274511868906522db476f816514be281a22fc50908bd1b7e26a85c50cba283446484a904da2e8484d81d90fba1e6c7758a070dbe27e43268461261e1fd431f46df89aa171450688c909521fa499842c789520b1a36ec5f50dd913565fd86dd11c61b7c1c7891d096226ac3898bbf09e611742888e5b0faa1e2c4d484d48e2724744d58add100a047477d8b9c8dbb238c36f838f135624745fd8713173a12c42608805177e13cc5848a1125ea065c18f8a7f05ba084c36e8ad29e6315442a6851f10513c9e25884a311fd282627e8fa8900b1304402931491c7171c32a86df071e238c346891d15ba426c50487d5173a1e2c26089590aa214042218b6f1ba62efc5998bf291c72fec32a865d123a12c484d87d30f063c9c5df845d0a22238c24c8329027e50f2793c91d09622fec1908edf02ea0ca447185011bde4b3ca974e978a22117425184ef14623b1a500c66310e72c0c50043df8a3a138c9bf8ff307be4b3236fcbd910e61b7a504c66316062efa439ca09110a21cc5fd4a0982ca05d452f8bbe8fd313d4a1246df97b228444d584f915ba1fa41858b6d02ca247425e811d039e062c37890ff0dbe28223f4d20b0cba1fa419a81bd16d91fa64d58add14222c240ea891d097a047474b8d7d0fd2090479d4f058cce19a45fb4ef98a1212a45634eef9676155c7f089e48e4f12e4393410182960402776c51110193b861938edd814e067a769c68d00253b3e27d8722804b00946a24ea589f21a52732c11729dd398e3d087b517ad166e2d0859b25a1397e81c904709263c1a1f8ce651cc60fc41f68e5e9cc740941fd8e629ccb399481e83f5204d3a8698e85509d2b045c999412b89da04aa73dd4ab15d10d6e193835a9c6f48a41484e2d8c7a16ca352cecf0d4a1842715c6550d29005e00b8e369be7005c6f94d67802e38b263ac0171c5507c600b81f08feb005c3fa47f9802e1fe259bc01722b1074e00b81d29647005c9c84aeb802e4e02467c01722fd21ee00b92ee90db005c6b3485d802e490a429c0171f1d214600b88ce89af005c26b4845802e45ca417c017269520b600b92669057005c93440d9802e0362414c017214900c600b80309047005c8494819a2ae153a404c5eb16751c163828f5e8fe30c9c0538ff503420f3c8ca435b8bf6029c14b4307815e013424341b38bb216120a2cb230fe22cda09cc6691675034633590bc819f005c0439243027503360998137021a120a05fcaeb029101861b28384802f005c422405f8d1a0c941b040258a02256200bc01710d9008e2f693b0804308cc6104017804a208c0d98061002e045c40c80cf017e0b7c769868d1cf5005e01180170422033c05f82df00420514066813900be2172066ced301a20334260895900c74c84295405f80c6017c769835b0d1a02fc00b8b151d4a202405688510bee4fba0a2c023002e0844010882d026620bc1008ea480c33b4c183868d00c6018402f8853028a438431986350c9621ec184832906a20d6c6c885d3101220a4851882a9013018c030805f10123a0c63a823918353a0e0a8814b18310516769814504f622da0a2ced30d1a214c0a24e7b866a004a0a2c5f900c6017c6c885d30cba3b4c066814490a73b4c191801700464adca2c43079da6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a42ab93730c613fb63348feca0ab17dc502d49924e922c625688b093db27b474d8a04a0a3545454350478bee300281ec11d05e208fc0b15033839a2592818c3bf0bb52e5e42a8b96a04f504c9f581a2a03f04c4097887aa01b4e849a38131025e4fe443d4db789f22b4251ec5ef147908a66db8229120540269f89001873e37827fec1fb0ab122ce27e88b28637507c18d4fed8bde4d9a4bbc259284125c64bb897092cb25940ec89a090cf0e4481c417781ba219a013c02702ed3f8e324939e938b0c8c4e24e2381de388a1aac0dd06a904ae254812a95d703b45754fd98d1a154242ac02d10a9395e27a8e56828301640a04f9b8c923e6a7d4c6692715148e32285228a3717c428d4dad854636b2591c0871645219e020886686e3038c1b844958bee1252196c6690659159e0ad85669ee703aca6f400d835a003272cc4f12861233e9e188ce870713c41c142ad855a3962575c4131ee522a611c88a88e634ef4575455986b61cc47fa437586ea15642bb4aa189e62a827ced02d20720e6482145858bee1612716c63b1c593e3e8349079073e38525b0d4d316c1028e70c904480a7028c02947278c4e19a45de89b30e4e248a4c9c4ed09f2264a5b1c49d0aa238625acc4a3177926565ac899509e225e25acc4f309fe2d62449d4af112613fc5b14f8b847640027a7cb150216470a6bcc24d21c916fe33b867905210b9627785be850b0a141724c079e9e2e925fbcb9d0b8a27e25aacc0709fe2d52459c4fb11652d0e2fb9324930335e44c084ff09e62d0a4bbc4ed12e522265fb888912ed3e1e7c3895509f6254a7c3c4fd09fe2a7a713ce27131213ec4bc4e2789fa13fc5a549818cde35e44c08e26926f24dc27f89ea943f199c50f4f6f89fe26aa7b6c4b111bd3d7e2548a0c9eb33d644c584f917293d6627a84fd13412e0e5c18b4d09fe262a7a6c05109113d2e09980169c3749949874b8589465472275c17909d505de18f8313062a095c0bb80d896d751745a384f1170926165b5898497e3116c9d7498597e226125fbc889130d24565c8891494f3295427b8a7893d327a44c784fb12fd27a627e84ff16a124be70d89e909f224ba5b5c4fd09f625d20dcc4230371267e2f78bf6912752bc4cf4863912613f443149a7934e13fc5b5447f89fa049423f4f39963213fc4b54f37896223aa2b8c5010ae139d62fd91168fa31f445034e619cc225ec27889969cc313fc2798b5a9bf72be427f89649bdb487c2a7484981ea0a52197c32f109237b41d78dfa95532aa46ed83ab206535a681a83ab1bb9301e4c984f112e92d562798b5497ff19443434bdd826e000a5d9cb3b0bde29025c1c4fd09f625ea589c62708ed295e27d84f114ad278e1938718923f4df47c548bf90a60c8c1af47e9917e2ba2353c04f00a2068a352cbff0bda2dd22e4c5b50bee319493a812f1ebd16f627b86a711b511ee34690c086a724842f788d485c30b845c18b9485c313d45d942318cce19a460641f188f616d4118835303e216f41709445098219dc1e68551089246b20f8c47b06a608c458985f90b6a07c4a22950d22fa278a0f8c47b06a62c4c2fc85f70cba190c2da94cf0fd221fc88c807b1bb212747c381f108ae118435285c9167e2ca459d901516311a964f28a23140e212435247e98bf215842da94cf1e6e3b0a37cd30d0a02454a352c5110df116fe27d8b5a86a71a942df83531746301c32885bf15c611ec2da891f097204843318efd248e2f1c4d781fb02ea49d47ac43538d4a11ec58985e90bee17e41a98abb15e23c5455584a30ca23ce21a9c6430caa0d4c4818a5d0962426c10087d50fae491c08b87e886a70d4c0fd84a30caa491c090892711f2199c43b4b139ede11ea3f4cb4d174a34d474d939f171650e44c546a588f616d435289db13f2232425c81211436302492381fb24ea22744fa87e88d4b27d435249e38cba50b2352c6a508f6278c2f48c670fd1278e23d93cb0d4b23244f18e6108f615842da858325e61a924f1c4b9097e278a352c5e90d4927d625189f89127279c27f893090c713ec49747e993b61a964f78a2313f213ec9c4423196261fa42df8bdd09521fa458985bf180e19445ee847b0d4a08c432185b522061f544318e4711260c2c7ce8b6d261e059452f8bc69127391c0258c0717ba486c86880f91df614247a6823b1f9d218e5ff866924ea162c5ba85e910c51fa646484b113ea08c4352830b0fd2391c7ce889293eb08c43f48e470d4a23242588d688fd32c4c23d85b50d4a08c473a85870b16127431e86770cfe121c7ab8f8f061643b47a546a5962627d43f486a484632c4c2de8231093a16d41e64e75a89a161a118cb1308f63ea42da8f6d04620c2c60491031cea3e74632930f112616fc5ee8b75178e301c18e84f7032d224e23d85b516263e3c19488930b0619fc243863b1f830c2473983149f3b11ec13685b500a222dc19a91b31f3a43a27d3d1b3116d3e7631c8f9d10f539d6589823106164df445b42319eda11ec2da8b130b7a3ea47ca82311ad216fc5ee8bff16ea301c73a8ae29ad316d423d8b131f2a35a47d39253090d35a6589847b0b6a01447ab85830bf237640998fa70602544c73980c127b108c62da81ed1ad208c27cad2f31eae31927b6c47b0b6a2c4c2de8fa90b0e162c31e86390cee19fc2fc84871eae) (ReplayFast.packedGroup 6 0x1b40d2502f916e2db49be902e9307452c84b914b03e2260c39350bf916e4df45c34983930634d43f48efd284a22ea393c7270c3a42fa8a5c1b30d1a452c24e914d06760cf48a99445277611948ab514da296127434681b322a64eec990863d034a45540d9914d22a71c848a5c68d0366452c2609445277611948a9833b067a455e099801909a9454e0d9914b277618f40d284c126421a348a99155a3f2478c2958f74a2a706cc8a5914da77618f42c4867f2299453e0928e24a2973aa48a5514d8d1a0d7a8a5c1b305c63024a5981f10e4f2e0c85f8dcb0e4d451e09881a2a2772db40b68b030a5541868308bac836706cc2b081a52275450e69a87e91e7a456c45d4e1f948a387a89dc225036544e673092d8a26f0c7419a88b7128e2e1a89ac52907c64b9a817d0fb060106ce89a81b280db40bc03650bf97062b420d9c1b3116e53ec2b290bea027132c6b7c489026221720d9c1b30ac206946b74ded8d1a37b26b7c1b3044b197419a88b716da251c6b79012836744d40d982250cfe47ba112c33516da430c73983090c7242fa0d9c31d066a531c112863903653b5e2ec82291dad44d62fc91eea2630cd41af51278386354a458c4b1116144962fa8a8e914744744518694a23b283427b89eea237281c74d89eea20329449cc8a689cd739ac5648e9b155543d60d2901f201d34f65e98d3d175943ae2f68c0c9e7b04949d18f3d0cbd189e3138ad0a1d32d945684e91a9fa3a443e04b7b8c861f046e5866916f53cde2568f36a1b706fc06c50cb97061c8a23bc47714b6372c5d64b1396261f02864d37d045638da862c959077e3fca861d37d278142fe2ec8586a11753ec1a88312a0a712dc69e4d9389721c124e3cd93138d413e328866723121a543ea89c71f3217c44df4e398956538a4e3c9c70bea27aa53ad54114e92fd671c8a2097832f045fa8b3316e11d7e32a875ea09b21142064df59bea286a824c87b1acd03260458087017a03249d44bb197624faa81dd21724360a52814c4c7078d408e13d8ed2939724ec4f88091139524fe4a08e49127d38e671c8b0c9cc7398ca4e4de99b4e05f200ac369002a2ae2142c04f050937161bb871693b327645cf49ffa61e27fa6a6cf411de605446d04931926213cc27e89f2976337a4868499393262ec25e6cbcd1a9a3712804cc0b0bd62fe27ced039205a40247ce4e93858a4b1a5a3c01d015105165a3814497cb2f945be461987a218625edd435288112d65cf84b517b5015670c8054886b10d44754dc7a44a013405980a9080e03148974b879b8e0c52051c4c701452dce7498b7296af2e1c27784fb16ad406e371816a9f7b3ef4aa54f23839a062a4d1c1d9039a268a563cf230a1a2b1a5b9cb730bea2a0a76dc319254210c2762cec507623b6a7a9c0d304ba4a821ddc3bb01b1231639088c49e1b05447864d7793d22b426aec6d70a860ffc2714b1b96362a32408c8111aee35726f4c4490aa1379e1e1840c9bcb37946f38de89bcb41346f283a9209d379e1da839b1bcd3bb692d840a9b07360c7768f5297d7550c5f5500b975a406c5d24ffb8cce43d252cca590be217cc5234ff9a0462f9a7b5c5f116f93c5e9bb8290968f3c5c7b58b9e94b329642fa8b46933326645c684f313193dae1bd837f16e13c5e1be837f169d286650c8c109ddb0e7c7aa4e9189e62d4e27c8b529bd337a41cf90529bef1c2c8244de1a17e13925f2c38117552e6e6f08f5b02a23c1a58dc5f317f1202e385908b07ab0f54281880a90f3024458d481197ca055c0a88e9087672e6c40883b310f135361d883a52015352e6a582331a9937d62f58a109bab3dac6fb81511e2d363e2b08f569aef363c6bb4bfd97fa41126e3ce73060110d621a891696bb371c6d448ed970214445ae44af895e23b25ddc48327f2208a474d0c3167510d621a88f8895f23a425745939baa2eea2c8cdf50b22164c81d4df59f8e163c7e94ddda08640b41fd8e689b8f3f1c1d28fca9a8337d46a08dfe9b873fec7fc839f1b852036776880d0a062cc26e2cdc50732371a1d1c0e503bd0cbe19783a290f3204443c4ddb884e15325fed4831bc12aa65e0851117f924665548ddc9007200ca3394751bb512be25384af1231079e22581e69bbb378482183a52071082e6ee820a97772eec81446598cb23f5a861d03f167d266627e84ef133140d621a8b7c84172fac288820a9bbb140c1054bbb9bba0e7c81a42e585ca2eea40bc4b1095a205a4ffc9ff27412a8690f854a932313dc27884ff132127fe9fc85f71d1a4894027801726ea02a406280f507d243e24a1c94309fe291a4abc55d0c025124245859692ab05d419082730a6e31d24a9c95309fe2a824a2c95509fe13c44a24955928213cc52449339266255c2778954926713f42798ab0926324cc277893092e713cc2788972926b24d427989fea1831fe49a14769a2d22f5c1b3841d0ed142f632a84a925b142962219472a0db41b480745238cc21f543eb87a30a45427e0458087271d424e315847ca11f0dec09c508382ea0db283cd3a126ea41b610780168fe33b3408b87f0a0d3504c6d44ffd8aae3ff4a4e5067a9661a524c0c67113011c5e9898bc322d20aa438b4bb1976213cc4ce5063895a2c62830c4fb16fd3c662f78a3292a7254c278895697333d1c5cc8f18a0b7257c2798ac8a0af)) (q (ReplayFast.packedGroup 6 0x2e5c5b586948a7313ec29c457d80da35ea24dc10500da35ec24d857d1f7e27ba2becfbf0e4613fc49c449b96de3dbc24d45398be251e224dc6510cce35ec34a42199f7e218c39141fd8d1a01dc19a9023116d06ce1c08abe820b2bc40369331020a06cc5748aab23121f543d18fef293a01143db93130fba1e6c3e98783213a194410c837715aa276c27b81fd0952237c56388db0a1214e430086050dfe075c0a08e33093506ce08291890faa1e2c3d1868d155606cc5748219153613047ba93210a022ccc56441b38ca206ca201c4330f3106ce55d8d9311bd04160368adc812312c4493402580da0094048810516e607c49648fbf139904165788091804a04140d9806d080602441664403812207c42cd8a4d080502460f88a6123121f540488a4d0afa26fc1028331066a22dc08b8ed3000a2c522bec32503e229844e48a6123121f543d19385040a0cc42be811706fa4c3ca228197147d024653085d7137e293404845d794c217c42eb8db51255175e2f88a61012106ce0128a330bae2aac0d984f715a906ce0f8918903661f522ebc025020a2aac4ed8a3303e246243ea87a30fae190c3e38a9b09824c84735410583e246243ea8667004a01b40828a610bae271c40b45d783e2298452686be8367199c7cc4105820a07c442691890faa1e8c393410583e219445138a290e0a12e4465402580da2fec0f8806d0cce19440d98a7f0bae293456e8695100a01b446e81f123121f5439987d70d1a04142608f75004a3f64194842708923b4c8f1886c820b07c40368643020a27ac74d8872820b176c08248dd83e2247a2ebc65d03e219443338a4d0d2a2d5445b8b6d02f63baa0d9c1f100da29fc0d9806d23121f5439985d30bad20165818b608baf2b745088105864a05fc1a1820129820bc47a08105022e2c540ce8f131ce636848d18ef2836701b453f880503e246243ea87330ca2199c32185d7149a06cc34a84c1126e256c5aa82011bf1175e0368a7f03e2194433385d7149a1a5449b895b134e25a410083911f5520160f8806d100a237448fca4d0e462c0c5b548dda3121f5439986510cce261434a8a590bea2a944ba820120b921364e3866723121f54402881714c2276a40bc9bf1376270427d9478900b27ac4fb84fb209d1c9e9e48abb07022aaa35fcfbf0e4628a427d8a268c4f4e147c3459b925e413a201c7231f7e527a0d9d4a30f8102467df8723127a13fc513406d819229c406482e3019201b40d981f12966100c24e830b0cba158458f92d1102e213411688230ca21224098804d0121100e31380c90cba06cc036830b0ac24b444028329163e118c1f38947045a07c433287df0e9e1f5ca5986432a1a16242cd867f1ef2059435f872708062f14100911a880752cc201905113d91c9e33287d50f16440454346bf8c8639aa313c0c90366188632e85611cb511de230934283670324171806d019207c436685610c960c2c23b82e50d9a197457681b3045a1afa26ac4fb096e0dec310447f94ae291c2778a4888ef52cc46e86650faa1dec3138476836752cc5c181b2819311fc064832709aa1c9a352c2011f19032606482cd08fd13569ce90f488072bdc74d8afe819311fc0368727019213049dd830b0c7618f496881a50b12251c33b867f1e42531c950833f09a90326036872708fe100c06490f4880711fc39381f1181219843ed87af0fae190c20194b30d4a260c74d8b29178e3f5c5e547278e421c9a42ad0c9123d1c9e23f806d03e23c8439381a50616363c4ab47278e4e2154505498396fe2ddc58c8fd716e9255e19082d1034605c4050887a8e4f2f3ca5982e515a11a965e98b7f224a3a6a2b8cddb0aa11216185904488ff11fc0f886430ae212743528c090cc21f542429321179e1a544c88726890b127403685e90b1218f4242830b1ead1a962b8849d08fe07c460486a526422f3c444ce610d291a962f486a51b324eea352d0630bda12b459d457188fe07c433287d50ae22224352806d0bd252cc458c5890616363c807488988fe15c403681f10cca1f743cd8c09111222c433490e891632ba44498bb9297e045c9878bce911317b48758b0b1c4a3d0c5f146a596ca2dea2b8c1f108fe15c426093bb264218f46048bcf034a52cc89c457191122dfc444847f03e219943ea87b70fa64274352952b1cc22ddc5ba86530ae24c32352c8890d4a2ddc2ae860110ca2c62444c1f10cca1f543218889181a4e7c4db4889981207c433287db0f5e2224a9584ff13623ce47eb89ae911317a48f747279d2225c2048c30b20c622c442b809109fe312434a46218c861c9c3ea865f0c3a1882393c77b162511fe0f88c090cc21f543ed87d30f5e427439389831a6a11fc713888912ae27a24c1c4a30e4f07c43938671228511fe3218b590f8106ce6e58ad10c3a18a43348f15177a06cc23f89b291bb2b4430e81b38cbe1f5496c8b7b211e2ef2036c1b305c601b21acc63d203e121a036c35900da22dc5b6816d26fa05c40d2863911b90d6619a835900da06cc16691e323f221b489d84491fe50d660368ed3059901b619a806c83eb18f40fa406d83660b8c84b8359226e17e4036858a86b3425c1ab83590e32260c8a5909706ae478c8fc8b6d211600ac017913502f9425e0d982e3063a42fc171831d16da430c73983090c724f7c2c4406d8bf2) (q (ReplayFast.packedGroup 6 0x1142798769049a38fa52cc139167a2cfc0f8865110123a92521c1d914851ff61a487fd26c1295e0908b2094ab2cfc3288b351536202477742db8ef61ccc79484fd05b529368618fc0949307c45304a47a67642ba522c1f10e4516162c2806c9307260c58445698ad2247251fc5ed261928f610787309463083c106803094530174042841922cd1e4e1cc86b90eae458c1b283a1070e16343c94a278cee103250cc7770871282e0d1819f021643624b2c965039e40cc5824977a99608b44bb49fd892e39ea2cace5321811076844907d1fca41cc80e8e0f083a165445449f383e2194434a49ed8952498a4f5c64904023c6a4e7c68d247522363248f1a851b013c4469287051a14924e6ca4526a1104620883ed21cd10e61cc8438919b27344e788cc829f35647408907029e05646b049079d02241c6a449cf859623524e6c2cb11c9271e06b91f093833d4c0be8f78937f3a746c4814d1dcd26b675a8d51073e3aca029c13100a5269e7399140819349d406449a1878a120a497c63b125d2656306852107aa37da4c8cfc7083e3f3a4c2c1f10fd9260e50882cb14fd25fe2b28969277507e612c81f892f30d642c1497192e2382a4bac5210e160f5464249739d7e00c4107927492e335041d283b120b115962fc8565041a16224b4c63d1f22208a4b1ce8900d9257622185f729ce10324adc10b16d9255e2ae8fa892a30f744a84953947a2c2a0dec1bd062925462338c012522138a4a1c10b00611b7e19a902f0cba1b7a4a0c205262d24f610290dc91970b2c5194207840e45444e442078406081c4ed48c19b3a447c9b5830501a605222b5ceed089515a62b488c1040a232a05fc0bf0ad6052249bc2511d190f7e50c83de895f132c2579086926b19dc33f8360925f18f4576492b9ce6449c39349278cce3a3a059c04f0165247e5c08381175d230e5f490351679009e4d480268a77264429d472788c237822b4c207118514ee2b4853b16a517ce2f9872691f7406457448dda8261b1446dc0f90819235e0528e28917f38449bf80d8916b120c6c08488916705c418c48a3888a444a44bc1312a9122568e9922491270efca3947ef98661fbc6274873821254ba436c02f1fb9218e9288e9e903306fc40c484d92be13f455d4817888613042a84805a70a24c23e3c25701b11d9649a84f929791c5e38b84ed09e6268238bcbb509f2265a313c37f20a506ce03681b316de15de0d9806d1ede15da2bec30b060515de2bb81f10afa38aa2bbc1b300da3c12291cf27176d11f61e78716820b14440824219870211f20d9c2190366148c2be85771f7e24bc0f8859b022e4c3ca7e85748aef06cc555457583e238aa291c1b3004a01b42918d7b155e3efc0f892c915f625fc52a88fb0caa426c25885750faa1f743ef82e90f461bbc370874f0aed15d6703811d11f5148e10c81b303e200940368d7b0e4625ec6fd8523259215d4391862726423982313d1890faa1ccc08c8723270a1f7c3a787dd0dc21bbc3d1849d11f215de24b81ff04124b240e6811d05aa05841a581630652039ca0e8165031201fc3ec86b90d5a1a5c1ba80708aeb07c43919385137d148e0f891890fba1b844a98461261e045c99093bb093a2a5c46b81cd02c601ac4e74219843227a410c81b303e2148c4bf85751f7e166c09289e68aeb17ac5048b4a8a472a7c57486690bd6225210cc1b303e2148c33882191f0d148e8c487d50ef61ccc39185eb15d22d2c4bc82db824a0bc42ba92ae836717c40f881b309fe148c2bb862705b61d044ca42db85b607c43a081f1136626b48c4865d0faa1d9472d462783e217c424b8209259213c427f84f706fa0ddc1f986272942264444988330ca2462498787d5022e1edc70386bf85d21c5a313c96b09824c844cb457789fe17c40f88963293e254c8c484610faa1e8c31382db0aee1afc2a987998cba396a313c37d27762542291c62710c506ce0f880250366148c0f885f10b36045c9878bcf1c55148e2f8872312c62a54291837d153a38ac335861d159a19842309321261e1f543ee93bb093a045c377879b17322b620d9c1f1036607c42f887231f7e148c1c089fc8e8319549ac461f8b36399456841b38be23e1c39181b30a47190c291861f0c3a4e4a393c2071d091c1639188bd0b351bfe4598dbb11691afe55384ff12b9175e4a184fb09fa25022cdcd7f0c3a18a4703406389821a340e285510882018a2b4c99112e107e62b481f88a7713b44b9453989de2992275c0bd117d033e02680ce83730abc0dc426b8ce209aa063c0c709d5146e27d851a893703cc59143df9fde522c6014331896e3cf20ebd2c91391041622e8e58804b07c40eb8025020a0cc47df8a22866317c45bf41d7804a01b45fd402587be46243ea87a3020a0094191806d1af614e40eb85d70ca2199c19885571fc2228a198d1890faa19445f18a1b09ee08147f083310c56045c987820b14622f2a0ebc34316de46243ee879b17b2226444b891d1c2613dc25e8d4511a22b1c29d82af0dfe075c3a043df893600940fe853887774ed41ef83ba8a7346243ea87a3020a01b46bd859b0a7227bc102949d066223dc0908b4a8a73041424d802506462e5c2cd806d1af646243eb87d50cce14e22ebc9ef040a52745bb45398a72190c7df8e9b13e5166e0368025093635ec32886670646) (ReplayFast.packedGroup 6 0x1a62000c0570ee61dbc356800d000201ba53ac355006a517c7e54a659ce63cb252bc437100f0fec7e2459f9d56201c7e44355806a3f2c7e383991f89024ea27859f281d00d606d80f501f239446d4803514ca024c0f5d3d300dd024e07c93d31e8a295c35786fd0d561adc35486e314ca03e46d48f4501ea394407d8fbb01b6024c755818703b60d541a28fb91f860c440e3d2371e59024e0f58fcd0d561adc0e38fd301f236a407a8e51006a3d1407d8fbb01b6030453a8fc709163f3c403809324562a52403c17f03063cb4085880694eb3f247e381eb1f9a1aa43ad81c71fa603e46d4805701ea394403f8f4501f63eec20c91611ee6122c2c68fc324be3f3a0f5cf45038e3f4c54080fb1f7603d472880f91b5207ac53a8eaa83d71aac35b818703d63b0454ac3551f02097c3638fb8950306b40d58fcf16f23f0a53acfc70d5e1bf453281c71fa603e46d480571e8a03d472880fb1f76036c0608a75083226447e4854316f2203c7e18f2d068a4a0a53ac6a900fe3dcc7e18b791f9e124c8b78ef694cb03e46d48f4501822962211c69902ae470475541c7838e3f342118fcf0a863bea211cf45035a03d472880f91b52108c07d8fbb00ae3bfc35680c127a636a47a28a6191ce296634c815714b1071e7e280fb1f760a8c07c8da900ae03d4728803500fe3d1406d83b51f0a1aa40e38fcf084606b43ce41c781b603ec07c80f51ca23d147e28da9006a0ed47c281c70d561adc7dd80c314c23cb40c1835501263ee412f92d694c31aac35b86a91f8a03ec7dd82a301f236a402b80f51ca200d403f8f4501b629847b9879d1f8606a477b8a7507ea3f2441e817f06aa299253ac09704c629961888fb894c310847e341c78d621cb435586b70d5a3eec1518da900ae29ac7c081eb1dca48ac1338eab07ea05fc0c182cf1f923cb40e3810b1dfe39dc2118fce94b345bc7554a57834e06a47968a559ce63bda520cc6f0d01284e88c8dd908d50b867ac82e104be0b3227ac2cb040219c43ea87df0e3e1ccc27a827490d307c46a242e194ea3ef47ac832714260b8237cc20d041e4122329c6710df2194a388c1571b8113d6a6082f105d20b2c3a787112a2a46941258157035634fc27a886892cb25945ea401580ba021400a4a1382ea3b724f2c9e5064e4ccc76e810b24aa4d424f2c9e521ea4ccc1938edd014e17e444ac175112927960468ff493c707543a786f506963a4c832499f84b20f62440c64711011ce6422947285df0bbc97487390af61dfc849496b8e661e2c79a496781ca44fa431c8630425258e2d082c126d523ae58e8a99024a259a2a3c36707ea151ca56809491c3007493d487190f64bca437c4cd0a4121ae0e98f689013084c656862b8c564872353c6a704211b5619a831d170d04c609888228c5718ac90894c9146918ae50992111501187e4cf8a82857b415403641d1838a20ba09ccb3d03e22cfc59e8a5503a22bd459e91890fae04e44b586430c960af458c861f08f617a474d8b031651187e59682bd1632074457a8b3d167618ac30f8b288c5717b48c487d50f6e1e2c28283d11a8a4f5475883290c560594aa793b28c3f04e4581896a857b074457a8a9b167a0af40fd864b027225ac19286510bee0a3c59682cd24aa029c590910f1cae491c22d81171d5e2ca215ecb3d00da17dc32581d115ea0a3c59682bd0ac223a477c42bd967a0ad69a3806c83a32cf48c487d3213a1f543db8733027225ac43881d1056a0ca476f888502e20af4036951f0bee21ec2c442db84ae135ca3942bd827225ac194888502e23b7c5948321167a21c40fd82bd14622a6c17881171d2e3a3459042bd865204e44b58321062607bc59d825d1766251c99e82bd167238b458f42b583a204e415a852d167a46243ef874f0faa1ccc437886b0fda351447083470546108c0d680eb227e2cec59e8347058a04e44b58871207e2794a8a8a4115362c7c4b181fb041a083c178882314ad0ad659e91890fbe1d3c0e88a9b13ca192c1a1868f027225ac15a89e314810ad61a1868f167a04e44b5864304020b2ca8a832906421f0c76f831316322ca412690b083a3295459e4139953605fc59e8139036607ec0e888eb023a3cdc7ef41ff8ce650cc34a4139967a04e416d41d183e22cf209ccb3d03e205fc0e88b3503fe0ca415a81390c962cf44388bb313fe4dd408b89690906127433287d502865074377816511d63c8ca6c8af50d1a2cb215ac1d1166a17dc3258b3d09e613e45948b2d08c24c849878b3b0caa127408b86611c0e23ac3ed87d30c5a1ebc84e8b1f051e2ce459f88e915ea51242cb81cd09260ad209ccb3d0272187a16dc1f105b62cf20ffcb3d03e207fc16dcb2109fa0b6a0ffcb3d03e2074459a817f13fe045c0e88b3503fe17dc3258b3d0b3613cc27c8b29165a4c8424e88eb05aa0a3c57a41ff83a22cd40bf8b3d10e22ecc0f881ff13fe4dd408b8969090612747ef851983f6415216dc6cd1e7907fe59e86711642049436690d483a3202459e8b3f03e246243e9909d07d604e43ea82db164229645968a61222214045ff84230c9a4b2452085fb0fbe1d3c3db865110d61a5424b84f303fe2ca497390e116760f3c57a85190aae17941a4834703a21b52530c139167a2cfc0f891890faa0b6c3db87a3259229043288329167620249ac949d13e6)))) (q (q (ReplayFast.packedGroup 6 0x14b404c80751b5200ec07281dd0df61ab40f54075918e3f340398e510332018465b8fc700ea101404940759f8a231c7e680731ca23d140c98f2d034e0664026817f00c2001c65b80ad00ea0a4c049c52509163f3a03ac25f0a5a02640038cb71f7603ac0ee86fb0e02122c7e7828d084e14947c0844f050601141e18fb91fa23e8c0f2924e80e73f141f0817f00c214b400380731f9a01d477b8107118e01e47e58fc7072e104c049410782fe14b404c8da91e8a175437d86ad27a6239a03ac06102fe14b404c8007021246f47e787c51b523d140d681dd0df61ab49e888e680e7001c03a8ef7020e01cc140cf2d00c214b404c83b511ce1abc37e873d1e89041e03a8ef702fe001c7a28fc70736041c1f583fb07ea3f2c7e487c51b5216e47e784e12a1d041e0208099000e04d4039c7c51b51018604c800705020e5c0838fc500c2108c0bf807307d610047288041026a36a446387c508690fe62478ef687c3037c7a2413591ce03748d54073820e0f84030cfc5020e0a041cb8061000e3f2403981090f8a36a421d8fcd077e3f442488135009a01441fc8e5089233f1400380730f8a36a401d8fc905020e5c04c817f0922394447380dd07ea46aa248c073021246f47e78fc90132064c79684e709a2243a09dc109027510ee00380730f8a36a47e28fc906ce041c140839701323f1c20c843b1ca2239c1fa86a909161d447e783d3084e070c949443b9f920a040838fc708323f1400380730f8a36a401d8057010a0e5c043843b02fe064c7a28f2d01ca3e142dc81a70d523f3c3ce842703860a6c06c443b809a01848678073820e0a0477b8073077e01d47e640739dee3f24039843585923f321fccf811b2e15cc9244073820e3f1c20c88c71b523f4402c80851f8a124c7e7807302fe3d140b3c42704da016404c800701ca06a48e686a90dc61e7414d80d9037e059c7964073820e0a047e384191f8a231c6d4803b1fa202141cb80730d521d6c8b0858d0b222de47e18f451ee64aac7dd42c99dee01d62478fc680e736a404c807311ce28ec6cb916d1ca1000674581ad01da02643b9877500021ab437e88e700ea479c1d18e5105923e048b68fba820f3f2c00383f9020e108a218c00707d60fec2078e50820f02647e28d150d661ddc35786fd0d521b8c7a280ed05020e5c030811702fe3ab472881931e5a069c0ee85331f9e470477b810712062b5c863442380c204da140c28100c2443c7e6428180c21312071c8e90c1a3f4a030c0e31f9611b40038fc505020fac03083f9a35a36a21aac5b7124901861aa80990076018468a435587323f1a140cfc501c63f2c236809905020e5c7e3836507f2108c6d4803b06aa3452211c00723590fe67e28fc7000e0fdc1fd83ed07f23944026840f1e8a05fc0c98f2d084643446d44423834e03b404c8cb51a2a1aa435786e30dfa07742998fcf23823bdc24880d1020d0a0607182811f950d56a2586aa8503026421a40e38502038c240842306aa4b9a071c0e307c3001c1f04423813214844898fce87c31094228435591b24a42071c0e31f9a4c841aa40e387d611b47e288c71b52038c7a243559f8e123c2458ef71f9e070caa64281996e24bc24140e3a7a6039401d809900de01867e386ab0eaa018204cc0991e89036e0358138812b038c8ce80948133001c04c8da901b63bdc0a591ad1d55060e00390d081b739cc04c8da9000e036c755815903063f3210dc007030749cc7e28f2d1d5606048de8fcf03060e5c1e08fcb132203b42998093242e39420c1c00700f9036e04c8da9000e1f1204cc06501323f3c0ab8eab0d3204240728fc701b63cb410d8281026e11b46a98fc527a600ec1b2813304a2013472881830a8e1a4c1fd8fc907d60f847e542818382221210dc06514b1036e0328e730d31024e1fd94431c0501fe2e58f2c806b060c26684311e59001e00380351f96036c7e3807f1ca23d147e283fb008210e43b887670d6e024c266921e8127036c0608daf012a2ae42cf407f800e03c404c8fc501e236a47e3835501b600ec03f806f0d661ab43bb80351f963d140798fbb082601741aa80db196e2b5c21d8fc90a5a203c7968081034e016c0498fd281333d142118da880ff03c401a8355001b0f2c09c4007800e00d47e58fcf0a663d12003cfcf1f8e001c7288f4500fe017401a8fcb06aa38bc01a8fcb082a00346d480f71f760a8414e8fc31f7229d43b886b7006a3f2c06d80c3100e3b947c092d704be0c445328098801b00d47e5841506aa036c006877314ad0036032835501821ab453040079f8e01747e78355006a3f2c0798fbb1e8a001c7e48085001a3f4c1518e2e801b3f241b48f4501e63eec0788da900ba00d47e58fcf06aa17fc7e28415007610441f68f0f0ee61dc410d88fd047e1d5c3b3829d070e398c4e8400781e63eec01a8fcb082a0d5406d80070d521acc3ad8777001a10dc711836307d637f47e9400781e63eec01a8fcb082a0d54003945e801b0d5401a8fcb01e63eec7118fd301e236a43f0858d281d001e7a280f11b52017401a8fcb082a0d5406d87730ede458c00680f31f7603c46d480351f960314151829d1fa63ee400383e31c8a0d8c14087e10b1a1362003c0f31f760a747dc82a31fa603c46d480351f96027c3638fc514d6001a532c1831e5900360008df114ca) (ReplayFast.packedGroup 6 0x21c4d4400b806a3aac01e8fcd1f8a11cc7e780011f920264003800b1fa635944168e5101120fd469f81031e59002e01a8eab1f8a010c7e781c5000e024c213882f1f7200047e482a9001620ac04480871e5a066c0c28e5110020fd4a49400b80023f247dc85dd1f8a001c7dd80cb078643347c093410e361db4903800a81973ee415480011f9217747e28fd11f8e0ee42c78f48812700f47e68fcb00023f2401a8eab1f8e3f141f6813b07da207a01ecfcf007a024c065812d02022d72065cfcf007a001c065409381263f3a096c0351d56061c0c1412981be03948348e508127001c0498427007a04a4229409380023f247e3841906d200f47e2812901261dc47e580ed15ad04a67e2803d00023f247e38419006a3aac04c852d0a863f2c07683ed00ea10dc6d487710d6e36bc080d4131ca1024e3b380011f92001c0498fcb084e11341f5886f07a5024e3b3886f18d500f601e80351d563f14021839700023f247e383690832026429685431f9603b41f68075086e36a43b983c522c61d5c7e883a106aa0e1a01ec0011f923f1c20c805d010a00d47558099000e3f1401e842707820efc6d48fd101ca4ac48e6826d0b221aa4540879d053603640df81c31e5a3bdc0c08166807b3f140008fc91f8e02647e580ed07da00f41e28da91a2a2864359403d9f8a00047e48fcb07da03b41cb8fc71fa200f479681bf08721dcc3b891630ece0e846358591099a54b201ec26d00023f247e583ed01da00d4755804306d2106402e80850132001c65a8cb9020606040c18e51012616b48e5803d1f763f4c7c082b7105a22447e187531e161a447dc81e104f20972049c181034e040c1f680ed00860da402e80850ee61dc43ba91630d9e1d5c34b86e50dfa0e84094838705ce156c0b4845d0cb615bc0ee8535217100f60008fc907da001c2d691cb1f763f4c15b9192800300047288f45006a3aac0c381831f8a010c01e809902ee0fac8968da927a604d2000cfc71e8a00042008fcb07d63f140968f2d0102069c0d881c70202024c0468007053603640e28fc3054e0a847dd8279168e09720e3c035025a44a20d8c399082601744e1412d812604040df84e10a55040600084011f963d1407680351d5602647e7812d035a14cc0ee8181015a3cb2049c00108023f2c7a280ed006a3aac04c842b07b63f3c09681ad0a6607740bf81811e5a124c87d8ef680033d147e2809902023f2c076809308560002049cfc7036200d40498da91aae3c4c16884e12a35024e0808fcb1f8a06c47a280351d56026468a86a90dc6024c296880f038d024e04c81011f963f1468a86af0dfa104c02e81b11e8a03b404680351d56001c04980d90536086c79684e107c9086e04081a70302259a0d8cf4502023f2c0768fc5013200067e781ad0a6604b40ee817f1aae36a41d88000825b3f1c04c8fc50df61ab468a8da91f9e3d1401e8035015a124c083c21b1ded04067a28177007902a626683e8807b040401a8eab05023cb401e81811e8900f601e8e51036202a40538106815300d401e8e51036212247e280071d560a04796810307d610047e5812d015205fc04c8fcd249a1b443ac881f1f8d04b601a8eab1f9a11cc02183ad0132011c0278da91f023454355875522660e2c5a2812c836306c400f901083633f1426e842b006a3aac1408f2d020600f47288fcd0132001c65b80ab02fe493436586e307ca0db42668169035e06c477b925d1f850a067e682c905023f3c0df842b011a001c08789a92a2504ee3ab877315d5041e7e680351d563f142448473131504061408fce807b3f3401a8eab011e00f47a280df030e0a047e781071e5a3f14239813b1dee0404296880e82771cbc41e41079e8a041c367813a80ff00d475581bb00fe3d12140cfcd03d7122c7e341839f963f1401a8eab007a3f1c04ac41307f60e6404a4177884a001c0bb8da90782113a0bbc425006a3aac00380e502ee1abc37e818302fe061c72880ab003e0f8a0c1c425000e114404c852d0a8607740d68fce82ef039401a8eab006e109404c800700de0e5c227413b806a3aac0c0810301323f349268fc4820f00d475586e7246d038e2b38fc481bb03ac88540ad89262952049c0351d5602640e181bf1dee3d1479681810ba901d668a91df082101ce5fb8baa806b00d47e3406180763e1201ac0931f9a0fe401a8093090604347e6848b237a3f3a01ac073006a39440c1813b1ded00d60498fcd07f200d403080751f96110c0498fcd1f8a0e6c03980991aaa02b46d48fc901ba1064958858d01c500d60498fcd1f8a0e6c0398099000e103c72881071f920fd40c18ef71aaa36a40bb88e70d52122c3a88fcf15723d140e180348307024c2478fcc820f001c039840f1ca2024c7e683f9015b024c7e68fc500e635546d4848b1f9e20f4140407581263f347e28007082601d46d487c507f1024e00391ad1b523f1c0498fcb082601d47e240939f8a01847a285431f9e06b400391ad1b5203944c880931f8e01742968099073e00ec03786af0d5a124c37e8ef70746496440a8fc322ce0cac477409380c201cc260813680eb01cc030852d013210c468a91df21cd01ce030852d013205fc0398e51009a064c7a28f2d034e3f1403a8fcb01da077437d86ad1a2a060c6d440759f8a01cc7288f4503263cb40d3806102fe)) (q (ReplayFast.packedGroup 6 0x2bc40cb9188815b07c40558abb02022b242778f190159040605c87e903e202ac55d8aab09f602b205cc0ab1576128c0f88ae9017217dc325864310c2038c4af8101051e2b5457893dd0faa3fb40818a32820f0c7412b8337062d040e32585f7051e2db445b833502f605e412b810312a21cc2081c5f7003e02947f88973209a15842ec4101815602e4071884d15d219a40f8864b10c22b4478c81430d1e2bc4080817906825072080c31f020238fc12c825709ae411c46780a5164d04060f88ae90c960ca419f87f30f92135c2808561163e411c9678ff118ea28c44bb40e393ca280a05cc0ab15762b742518ec70faa1e8c3bd87b701722aac0f880e315d23c447fe809c81c702ac55d84a31d8e1f543bd895f279a237a056c72315e102ae578866701562aac0568ad509ee1fa44f940b183e24d62056cf6d015a2b24058862115e24bd43e9909d0faa1edc05580ad15922aac57180e325ce549457440e3879e28fc57440b195ba07c433287d50f4602b4564846101562aac05885530aaa1e6457140b1a7c64eec09c40ad95e202ac55584f10fd254aa055c0b101563c440568af0816302ac78880b08157038c0558af081c7040457481f10bee19340588f1921c2038a080c95f15aa12a40f886550cbe1f743cd8af11c72237a076c65503e204ac4f68433079e43e2071ca930caa19c44af86610faa1bbc5748f1910c241e44bf811710b6237c791907505a902c6578864d01c64bd4a9587d50fa6416c3db909d08c202c456e8ae90ca62b8c2b08476816302c456a80ed0982038ca95905b08c224dc46f8a9b25ea1f4c84e87d50f6e1e8c326885f10c215b4916837515d227f43298fef261e2b8c32e94cb02022c5c0814101898248b498792f50faa1e8c7f7856d11be2a6c3db885f10c204043fc80490207176c022832f0a863e3c9738d530a2e0f3c7398bc322d22b9c30281e500d20e7c0a08f1e82031974084926b0a02150c7f58329061216749f5832e81db038ca95932120b5038e065905b1489032e24e93208163257c27c84a92a5502b60f891890faa1edc3d18ae901562b74a4e8ffd040d02ae0f891890fb61ebc387865115d221842fb89e506b24d1c0fd80ab08ea2a6c46f8fd715c6276c03582490496087416288cb15261a341928ed31fb60ca485140ab93ca0b3204cc04d0216064c0994093829251ba03fc45b0fe101d61c9855f0b2d01866f281e9137a0e7c839868320ed011e6f18239200d010e6f58f0d1ec100f6109803d14fe2b741858046807b01840218207007a28cc92b8496807b010c0308075040e084c16e807f1526232c01e407f80860184964407583ae276a030c1f10085011e16e89830d4a2842021c2dd17ea084c315803d86163e3201ad40717c5003e2638e191a51002e8358e7f07ea4202003c0c3056e29ba000cf451f8e3f140008fc90016001c7e58533013201d40074007801606b40008fc9006a3aac04c8fc50086001c01e8047072e0f046d48fc701ca01bc3568a28808f3f140008fc9006a3aac0308e5107ea36bc35b80471f8d018601e8fc700c2357c9e94061800e00d47558fc50086002c0d680011f9202640948a290d5a01bc007c00f1b51011e00380011f92002c20d81ad010a017409486c0807b3f340f5800a800f001c6d48fc7001f002c01a848b015a124c0838fcc800f02c47e280011f92002c20d8099007a0e5c7e392b10916124c7e68ef7077e001c0078fd11f7609b40e98590807b01949e98138801f00047e481bb115e01fa003c00705420a741518fc31f723f4c045923e801700047e4800b08323f1a005cfc5007a3f34005839b1f8d002e0078fd300163f0c0d5803d1f9a3f3c0008fc9010a00d47558007008e36a401b80e501960a9c6f981bf1e5a06040714047801e3f4c0058fc3007a3f347e780011f9200d47558007196e011c030809305420a9c7dd8df304ee06fc7c08f2d0206060405586071fa23f142b983670b9a38c43ac86d0815700d47558fcf001e3f4c003800b1f86011c0308093054e37cc0df8f2d0302040c0d5803d1f9a3f2c2d38fc4808f3f3c01e8fcd006a3aac04c80ed01be03ac7e58e511f76021c02381d31ac60a4c0df8fd11e063e042c58fc50ae6122423988fe8127003c7e9800b1f8606ac01e8fcd00023f2404280351d56001c8b386c10f3a1d5c35b86f702023944023809302fe02ac1f58fc7103e3f12049c1ab00023f2404286c10d6e1e7437b81011ca2459c3ab809901ba437c7dd8fcb1ac63f440498fc4820306ac01a8eab0132061c0968ec101ba076c12f8fbb06862442007c00f1f89032e02b91231f09003e007806180ba3f1a007c0011f92021401e8fcd00163f0c0d582af00c236a401a8eab001e032c72880df07ea348436040cb872e504a007c0011f92021401e8fcd00163f0c0d582af00c236a400780ed01be03ac7e58e511f76358c7e880930ea61d6c1dc8fc6812700047e48367006a3aac23980431c620e142b983eb050a3e02007c0011f9202140d582af00c236a41b380351d5611cc021809922ce1b0496286cf0eae1c5437b838507d60fd472880471aae3c4c0bf825f01ba49347dd800f26c6094c7dc406180ae0ed4072912300c1002e01e8fcd1f9e00047e480351d56001c04984271f8a010c2398367001636a41da80610d561d541c283f51ca2) (q (ReplayFast.packedGroup 6 0xe8e96480ac819f0fe41d180cf100a24ca1e3cb8909e62622067c3a30ada0fe41f7849d03e212c432a84ad0cc21f543d18403117252740fd81b30272120c232863b0912193422181eb245e38a4a9980cf078e1b4c2e9440389e612c448743a387f21274251840309e62e2c2798e6107462efa201c98b1cc20e8c4d543f99e6e127499084a3175a0fe45c184a3174a100c7938c671745100e0f886010aba195414688d10fb6122c9d643f98ce227d47df810087df0fbc38b849d26420b821f7c2e1093a4c8417083ef093a12c4170890909e223d441d8d9505990fbe24e84ed2642211a1f2c50313350f866a78d4b047e08e475143d39b2202721dccee31b0a053474c43ad894e249a145c5ed0cd213c41e890b71a3a4b720ccc28b033241ba1d1c9ff0e52014445a439ba5f60272081c10311be30ec328891d0aae0cde7f0809c820714b4081868f07460e6c325833711a9040e46f83a307361e2c46a8b6d020605948d3890e8207209c581810311763f8c47c43a38ca207c4854439b8c863fb412f852d059a22ea197c20501390c5e2f589f283b31ca4036409d813a0cba076cec90bf24d442c4409d81da286c44e8a230cce027488e89f3144103b604e83171446276c4f08a0d01da27e452188c881db027418b8a2313c2283446484ab013a283407688c903b2276c08b839b0652442499c87470e9a188c84e879b220a4c643e8439b864203b408b89db013a283476f8315140e05942768505263225ac3cb4317944602745108a0d119212f458182cd140e100ca3940ed862e027450680ed13de4c3c503850314362ccc3c687d70c222882076ca21013a283419783a3140e13b44ed839b03e203b450885f326662722076c09d065e0e8c50380ed14190e8e75782cc873702747af431793b6288404e89f905c20c5a1c9c125254d0e2e2788bf080eb196c03a40dd8356037210cc4fb043107d631c81f4870f1934870413d8d1a04f21c2c4ef25110db69fc907886d302b45774367872e3e721abd3051f290d560248bb086030d5c84542d59e564132154c6670b7907d631a81f484b72e4425a413d818213aa04ec8c90552288416a825b13f223245118367051a1f543bd809d027207c446489f9097213241aa8e4919e2411475d865d13de176c2b089cd20a9027651188c904b627e41b3813d140e12e418089ef088651cc04e43678242276a180c71313b50256020809484b70c0409c8a2114460b5446484bf25ea1f4c3c1825b140e232425f8511150a21a450b83290cba0c840de425b85aa096c4648a2103e20c0409c932106aa188401e85db064e409c48c8543173639cc6a943558272285c2ec88668603288426083012642281a180ca2308ba144416a8a23119212c40f888690ebe0ca409f830506020c8432e876a813b02740718a10866f17e49724331a15609dc0b28d7885ab0c2c12dc32f13b60b544fc81fd96060cd445b81fd1da653ec12d92971bda0b7a197c2a911910b56510846d13ea0b5477e893885ab11b44fa865505aa287c3468325143607c432f87d50f461edc43b89ef247628443128ffd13910b5616a8df4862f456c46442d59d523e22164c9e30f0109a627c826704d25352154c9391442276c08e82c913f207c415489e1039a0b5450684f9097a19942cd8fdf1afa1f7c2f4826903f6272418f89e285ab288416a87d52312288a16ac9e11272276c51086ef0e660bc417681fb0c4606cc3308f6307d61f7c194874f06960a84381818902ca0c54a0e8679007a205c82a42a9944224e44ed8a23051a1f543778b6d02ca0aa408e84f929b10aa61548a0c859324e44ed868914410aa649c8a210962195434681f10cbe276c3ea811d0e661dec17893cd063a07ec4fc80251cea48ec1038a1083ff190c0ff42a78bd63ff2149cb41166225b44188b24851b07c48c4428185c20cc45ca40238aba008a03fc77b0f1601fa13bc5ed2749094e9b48fc08437213c31f41eb88864eec2608817144e1184550906e83d34c84a6e930e83cb2c3c51141dd919a232203ed41311b601f20edd3470616363a0eacc37038f345c1cf8d0c8257200c09c40c9924a12740e3865503aa24740f8865f0faa1f74377879b03b622ec095890f08c24c3c58f811703ba2e64064806d11ca0efc2fb840d01322db20eec8bb093a045c2408b9911ca0c7419a92648257195432f87d50f1619ac076812b211a23e41f78db683b712740e381d5123a07c4413832106b2237c15a81fb1c7a4c3c487954714bd075624e8655038e07c432f87d50f6e1e2c3d1839708da075445b8b6d124209340b28fef293a469c02281fb121e1da458181d787d615da0eac49d0caa071c0f8865f0fba1e6c4108825098223940ea88bb12ca13e47a3854122d64fec7ea85070a1603bc15091da83ab127432a81c703e2197c3ea87b70f4615b446f8c3b2592235449086691ffa14fc47c41c78982245a0d8c46109ca4c3ca4b9214835b0c7c99e40cda88a130402880cc834f110c20692170791066e31d84651181061e028927c830b17d434e418393be2854541820115c1060627e8f3c82ef2c445f681d5137105a618f82990b7e029412c803082cf386475d414184ae1ce209dc6490d8504d697993f906b104b608f8bdc8253504c50540df81be03847a840ad95d207c40558abb02022b2427780ad063e) (ReplayFast.packedGroup 6 0x279425181f100c22f4c18888bd1da90c46281831080c314844f281f100c21424188c28107c9018632a864b0c7e115c24887d30f06427424c910528ee04fc19485ff06124d1c72380608527148426182e1101a0a4c76a819711d5079e117837b0272192c036822f0bf20c4403d828f03cd0c46036864b045e17e418f83111c8e079c18584ba83cf130c0f34311815a01b413e865d0ac212a49fb864b041a359c18f84b903e2108c7e0865d1ace18fc18881a123a6434a211cbcf13022b4469a81811c490dee32e856127ee192c254806d041a359c11785f9063e12e424887d50ef622dc71f8329084603144e386c5052a4944347813909760bcc8518b7f1a7a0dec5d644bb90061b5c2c94423863e529c71f88b727ee197430989a90b66108c72382f3025512e624e8561015a12443ea873309720ad40fd8ac4897308bc36641ff83e207fa25ac335063a094a258c4910faa07c432187c10e4619ac5e944ad84fa102a254c20f1fe201b2253c213036512960ff861d0c5245d2251c64b1c3d128625d8b9481030204a3843f98102259a1fac0811c690fc60408e32837302040dc433981023dca02dc08100b50bbe0408dac857b0204348428d81021b2205dc0810175096e04091848493020434b40b7885e02da117c2e30b9e3814117842910fd08be2b085cf0b4a3b0a10cc65d0ac2192c57641dd8cba1e7c11782dd027209240ee82188493176c15e822e83bb087432e879f0b6a07ec8be8e470b2626b424e824904b60772124c6650fb61c3c124809c84b7055c6c1422f82722a3432e879f06d22fd416e809d04023e3410cce471b85076e32e8ec3045e16a20d8d02d200240e20d1c381040a17c4177862d0c5e15ec30d821882cf13d434a4159959229a49648bbe81bf076c9d040bd903a42944cc40a3aa5e04da039c1f1023d000e191921707f20274001935d23f6486c723804b0cee1a3405e8001086a01cc06f8017098e38647c580a281bf47ec77d80c1017a100c8b78979031a06c44ca81f11cbd01ce90b800324360c8c9ae8677086a3882001c3f9013a485c191833905b20a34868801f00923f9c03985e90bf6068c01280df023e04b475e8ea71d66000c9988205259a2dc41fa8eb681bf249490b930f288a12241f394ff093a44b41f888ed16ce1b0c4be4073a42e0ce416c90d100920a341fc809d094244b406f816702b24cc4090848900e505667ad81592089059e75e8ea718be3aec998820521c2122412d40df924a0094221933301be08a40b344a1a42e0ce416c90d100920a3400184a1124a103401240039d7a3a9c75980031d72171c2b9858d1b923ad2250d21706460ce416c90d100920a3404e84a1144e0cd41ae44a1804a12847d08ddd155a08145b844a1804a171c998858d02422eac1c3930f0a420f547cf8e67206e410481582051b910ce6191833887f3485c19188a700f60ce649a8298851b486ca174199a68e174a0cac7cf05e103b621390da81d70ce40b6888481c74f5c2a280991aa501fe03f94730f2e4baa06fc0c9091102e6470805106163aa41084085a006177a041c0eb01be392a016c5490902150c2fb864b088e10fc36b8199005a04d40d88494805b17dc205857f005a020c0d892248107065469d402d805a24dc07691188103020445281f1113e020c9894081913e22940f8808101071ee43eb83f88103020445281f1010a020c44c887500da17b40fd85e50c5a0244856885e81032294250889b0cba020404288991156158414687d50f1602e426d8886817322940718e5b107221f450480b88943021404185e7115512460f883f888ef080404e446f8982217222dc63f062a4ca4089846a88a70e6409c4451863a273a1d1c1f10745113e2528abc889b029c2b594728877412c7838e69200a3d6c8168ddd208601640d482a31a8510e65ed89be886f42743da868717ae303a21ad1bb053110ce9618030880b101401840eb81ca03ac6e74431a922085a1a9d52322b60d4a211d2851091106e8048f3313ca53d21b0d19706c1104662f8680881f07b470e440583de37a487943e59caa14241f241cf93a615a40e787ca87670ecc09c4403826e0fbe90b8a0a87af08041028a7e873708142dd86bc85df13ec10285f107020bba163d21723f60a620ecc4a10271069e6df93508163081448e4091858e024424e8721016207640fd81f123121f543998f37288a033e08b80cb85e20da2058c0b109622472058c0b1019612c42b681f1124630ec39140cb8bd619a42ba80b18e42032c067839b016213c40d3849d0ce212c447b85570912045c46f83d70139033e1cd81a7093a0fbc06781f108ea20ec09c84bf1b2a237c96488568737069c1f7839b08ea3cda1cdc1a7093a07c41cd81d9091207ec08b8f6d05e21cec3ef83f98caa19821cdc0b109e22dba058c3ef034e033c058847507f207c432a86610faa1edc3d1867108063ff41cd885681630fe40f88655034e100c05886610faa190c24e87d320ae12c43d1949d008a1edc1cd88df103623cc17483f31b89100e258890c87f3069c0f883f90962242a1fcc6550cc21f54399849d03b207ec244811705e23db20d3c6a109e213bc5a683f907de127479382710bee069a1fcc78503e20fe4237874087f30b942ab80cf0ce207c41fc86550cc242d43ea81fb0f6e15621fcc1f114ba))))) (q (q (q (ReplayFast.packedGroup 6 0x14b40a38c570822318c072803b00de0c2c357834306a21bf40ef81ab18c1051e3268228825b1934319867d098e3864678830b06a23f0208fc0650c9a04dc096811f098e386464a815718d904b63198e87235e0c2a08fc0030cea193409b812d0a9e192c33d81c3237a03ac015801b256e0c2c0a382b7085e483c42980f30442009408f8422828f192c31a8633192d04b6001864b0c6a18cc33a83bf0a9a053c0e181d3192d042633e864d1ce621ca051cc27191a19f433a864d0cf612140ab81bb0822042405140eb991a19f433a867b184e12140ab916f0821003e326800e8007000c09680eb00061284319867d06160d440f88c99028e0c248fe84a91499051e18583511a02192c33e86750cf60be40a4916f198e006c6df8a41055643bc6568c3701ca1c42075c64d000619f433a867b03e203ac09b8229148103ae07591a0825b07c467a4007990e19f43268157096631640dd81470145000e24d84a323422494250867d0cea001c096800306ba0704242412d8c9a46841a884a5025a03ac09b412d8c9619345d589252662048433e8c5718aa054c7418c6d0fce43448968a0b098e04b446b8c6318d20fec5be44a58c6619f417c8fc08947249433e86750c9a19ec64c84ad190606ec0a3952f026e047c520449b8942192c252862b0946036425485c7093512a633a864d280a10a44359028894b128425a84a301b2249433a864d094a12742b8837289470acc16b830b0945129649284a10c9619f432680d90972467c6df91fb26a23a7c0a484a5023e12a225cc64b0cea19346568ca90b8e131c4359404896b001c250c64b0186030406280f701e6128416c84b5097224943158c87183e12ee259815722de316225cc67b0971128607b80c1061633d425081f1124912861858c8d1efe055c242916f15650b7e2d785c6800f192c31a863323c647e416f84a1000e171a25cc2d5004912d6325938d10a6084a259c64b0c9a055c0a88c55034e31ca242c48518f1091e492809d048e1242256c67d0cea19ec0a8814b186e43b452044a99832054462b44a58c9a320c0398c54894718cc8e244a18c96202224dc60d0e1634ca242cc2702a2323223fc32f06d1116e5f9860117f5108e3158c5887cb0be4638407f8a0a01fa1bdcd9f1e7e0544778436f8bb204d209ec31f062604f43e340e181c2099c167428195aa0a044ce41238f8219b4334812315d10cc625b84a086230da461d915b180d0bf652e84ef14d10bde3ea849085d7132424242978cd629b214ac1fb019500d601a84b32a450a2e25b818084e707c44d580ad03022e72117c5ef136108660c285d883f321440bc831482fb37fc8598f1c80472f4c5f38be100462da2091c1f1094900569fb87b703f205f410c824d04b20054a0e832902462e944aa8d3520160f3c2f14123977a34d48058d3906221f044c289e8802b0054036817d02ea0c4200ac17d02ea05ec10c8259049a07e49fb864b03f6083c37c887b18ea193c1178d39177a12440f880910fb61f4c3d7909d002a2ea45748e271a6a4e2200ac4cd0f6e1ccc1398a9f13ce2d245a8896f248e157432b821f0c02179c08c8123002a165a139c7b70bda4e7c568898f0ca6261a10cc17d063e4fdc2fc864b15fa38fc872832902ea05ec10c820f0df2369443d82f705fa08bc0f880910d460b1414a8d571d0e237c47889010dfe17b438242199c7e0c7c2fc8291052e271c24d417d863e17e410c801b041e09cc6d390e5052e02840be4273849a0864107806d003e0f9c0fc860d20162d3c5d3828b1719086613993f705d621ec2a987b7062205c4872824d04310c465a78ba71a724e7c4c6427383f20c7c13942eb83f20c7c117827389221f4c84e86432a4209cc17582730ce22e4c2f6819716a10bae3db87c116ae4cf43d8427396962ea45c484f1032d08be0fc87b7045e18ec5a78ba7180a34e45d78bbd0bda28fc3e083cf1b7209cc40e422f83f21edc3c5831f27ee17e4325863f045e19245a78ba70cd20bac5c6846918ea119c37c8259086605d478b42eb8bda4722117c64b0c7e115c54f8ab715d215942ae8d6706622ac20fcc061157a07e41078a7083f301840fc85610cba4fdc3258d672a42192469a881d0f8108665a78ba704ee2e3206ec1ab0542037437e80ba83bb118c1b741858cba12443ea87330c961584056863f0972077412f8219045e01b40fd82f1022e284ca1c84910faa1ccc03681fb05d618a43eb81f10c862e0c0c2897b03022d32117c3e50433158410c92f303ba097c11783108433158432e82b503f6396c0ee825f03ce02b40f8821905263984252429384be52ca0eec64b0ac2197431f829303ba4fdc116c1f912d1077611785610cba0a4c15a81fb1cb602b40f881e706f6086421185e903b908662b082b506420c2c10c822d0d4d108e4a284a483bb07742c1429385260f96030837b845e4c14188c65d03ce077618581dc8527018411780ad0cba12e432585610c7e12443ea877b0e6607c403681fb05e2045c149888b14b6060488c8dd908d650e449f42938bae50e423f41dd83ba08620f3c4b50f3d018632e856109524fdc32581f91ace0c7c2fc84b90c7e08bc05681e713ca01840d2829306820cfc84c84d7063209f42064293863e116c2568e3e83f308340fc4061898617e44f284a3063e124414985210bf2) (ReplayFast.packedGroup 6 0x32c2038c00300e2337c24782fb18ed01c61cb864b047e039c14e826100e21ac439682cf068600f2070c065079a1634096406f8c9630dc99a8065186e30b40078c1f1866000c61280390c9618d4319806f1842325c16180e10466204a070c39722c2122c5168c2f186a11240e28b3680df00e41798c2680cb04e4325806f0bb60192037c64b0bb630da01cc03900de30dc1df932680df00e409f858d000618d4319806f02120e5c1df85af1a2e34346728365047e039c94a86a90d621d6c396839522c2107c68d8d2d011a038464c4109a64e33d4001867d0cea46e207ac00319be088c65e406f8072003c3259031195900e609f858d001e000c0a383970072327460f8cad194a32a407b8ca306ca016c354875b072a108465885a10212326a02dc003193a039c6de806f1936055464f82f918e500e60a38397027e16340018039184a30dc6148c2d00ba30ac1b2809d046630842d08c3908420e548b18003184a03d402d8c1c81eb06ac60e4039828e0e5c001864b0cfa19d401c815b19be33ec11f80e700e21ac4396835f01ea32420adc03900ae04fc0a38153072e163400183cd02b633e466e823f01ce01c43549149044632ec2d08d0f08420ce4647415b80720e5c2c6800306ca056c0e38235196616846738421072a1d8c35981c0838f00e41cb858d0006071c354875b22920e540a684211966168467341c7872e000c0e0cf851915056e11f809c82a70e5c2c680031a5230cc6718d13007208fc0738d0900e20d94354875b22920e542108d2b0b42330c0a6c1e32829051e32581470bb634a20a3c139107e04e41da83a91a0504fe0968c37001e32b468080f7027e326207ad23304be00f2070c00319ca34041a282a10cfa36cc0708cd518a20ae407a80ed062904fe0d5800319ca0a8411f80e71a2e019403886170d62108420c872d1a66346c6d98db119a904b632585d281ef03dc6158045183d047e97c8ee8810f000c11e823b1849004e33a82c3038a056a007c00f0b6a021c32586350c66004c08f812d0b5e43dc0a3412d825a003a08fc087001e004c2da864b0c6a18cc08f813f1831004e2da80030c9618d431986750c9a171c03985af05e6004c185413fa1ee16bc096c64b0b8d047e09f81f1124a05340a88c5703e216d432586350c6643dc2d78309180a4be4075c4290c29003e0758397010e047c09683cd1a1a00ec0078c8305f2054a0c0c7f50425054e0018ce501ce345c31a86330b5e331c11c82ad1a66054c9228cd482a710a490c400f9a2e124c6968543001d04b607580870006192c31a86330cfa19d41df938d0ba604b4185815306c20d7c2d9833b067a056e05b8f3123ed054e09f848d0926123c693412d8c9619340d3864b010e174c2c680eb072e04b46318c550076000c62e82f90212316a096c08701d60efc001867d0cea0c2c09682f506bd04b63268c8118f611cc0ad80911209047e075864b185a30dc1df8dbf1866123c60d848b237a30d2075c139264e03aa043cce90006192c31a86330c9a21b466c8c27010e33d42ed85d3077e0e5c2c68ceb19e2047c00085b3047222a420c8ced1c12110c6fe411f80063364073867d0cea19ec4b180b119ee1044210815b2561042611c829f0d7636f2043c00319b200a6122809c800700a404380030c96229c1c78c36810f00a4084406580ca021c0e34109800604e43268271099234241db8d2881ef00ec01c8ca281d70754043c087061a30b2043c39d075630aa014d3270007000c00c808b0052021c78093828163014491040a398524ac467c4037922a2762003ccff05e633c2001c67d0c9a03dc1f780f7000603ac0bf85b5072e0b1431980a306160d0c1a880b1190e307c65081ab000e091c850821d006e0c240848c58800f321c00384ba8163000c07b85b501d6028c185864d016204b408f81c102a60604227411f800603dc07580a30616192c096862b0162047c07b847f02a50606326820513f627c409084590a3628720a9c64b0cfa19345b88b9f15be13ec6ef87790f122e5c5548bc0825b03ac051830b0162192c012812d0382047c0a981810305070633a864d093a4f1c1b941818ca2192c32689d5140227da0a9c64b030619440a993230cc62c0c5274153874626ea096c17f01d6028c24887d30f061f543c5877b0616009432680b106a20d0c32586330cfa19ec31b812d0dda047c0c186510302080c4a0845908be2b5486293f50a0212643a2813f02a628aa0c0c65109221f4c3c187d50f161dec1a1817f0c9618cc33e864d0cf618dc55a845908be2b5486293f50a0212643a2813f1586054e18482b3077504b624887d50ef61934325820504023c9c08f932302423b345818a62823f224c9998c95186604240a88c80816305fc1cb864b0c9a249446f809d0ad2009410282011126029c79387ee8147192c05188df013a02c464f40eb8cfa19349968e9e8147028c07540f78006047c3268137045219d43268c1901ee509c3868b6318d9047e3268137000616d41cb82c50c96047c10e812d11be02740a98859040a091a0a9c09d11be249410e82c50c9619f433a864d0cf6315c2088ab305f20d0c1238c55040a00e48da8f27030223fa096c64d026e19f433a867b025a315c2088151028f0be462a412d829a055c1f28c8c823f193409b83970cfa19d433d811f025a)) (q (ReplayFast.packedGroup 6 0x19ec206829918a20fec1338a5080431934264864b006d001e3258021000e00cc01bc38f1a5100ce9938007872e003c0108d2b0006338c1518c81001a192c31a863300660f0c6898d091a3e03bc2e9858d0b660fd40da800680670084694864b0b8e003c0018ce31a52003431a86330b56391c014cca904820272010c021001e00343258029280a00cc01b8397281614b42e3800f000634cc6418ce51a46345c64c805903520a8c71180ef08261ddc1464037801e501432581390012348c68b83991a1900ce07c8543251900a600683c5264d00860068021225a320469384931a250086006864b004200cc014800f0c9600e468b40339a260086010864d098e19d42a74029878a176a010cc810926349a007c00d0c9619f433d800f0096084c95b801383de40ea007c013001e246a009c00d0cfa1934201867b000619f40098299001e192c211400f8c9a17fc0078501005207c44688021117900a6014800d0cfa193433d807b025201f40d9402983e200cc010802918da003c280864d0bfe003433e86750cf6290446883c30aa22e12019c00d0c9a0f140198021026d00ce33a867b0cfa07c4520400f801e0086326800d0cfa0fba009d2170019003e009800d001e00a401083c3078200cc01b8d2d1a52122c68b40378c9a01ca019c64b0cfa19d4326867b18da290401b85c51c110086009864d098e004c32685ff00060084019803b19c632546938d1f01de10542978b9515aa08dc0928833134a0374565403b8c9a11cc6498b94806700a4326864b18da324c56a8ad3006e4e9c5c240219a12324c01040298c9a04da010c64d2129003e009864d02720cc400787871a121934198864b1a3e14bc1d78b9506fe0a02007c00f0019004e00686750a9e44b42a6400f81f21c22006c09d0052004c006800f004200cc01d8c311842308c14f80ef0c96084c12f858d1efe0d0c6d587070e560b4a01dc64b0c9a08e4660803b034e316c0ab8c888077163465d8d150d521d6c1d08cbc806700a4001800d0026003c6708ccb196633742c6800319be0e8436c87608053003400780030c9600a410981ef04fa097c95b8033013a00ec6708cb3188a3374043929f07f633943c98cde8077027401481ef256e00cc325821304be09f4006800f0076091411c8cc1188632ec663929f07f61e4c65e403b801e00a413e809d03de4adc019864b0426097c0068c311842305c6158087253e0fec61b8793185900a6006809d004300a40108c1f0472326a010c23f004100a60018c25193a08d46594013801a000c32585d30b8e30dc6728cc704720272006c0030c9619f433d800d0ba6171c9be8c3719ca004c0148cad052208fc4e440298006192c33e867b03da0602009c64b04be084c0018ce5195a098466a400d8c9600ec109800d183e0da41eb809c801b192c01d803d0686084c01480130b1a003c00685a10bb601bc1cb80651a2101be07b8003001e2b3c2c6864b0c6a18cc2d485db072e0f2424e806f1a32343c65883a1241202da037c6410546105c04e823f194a305465183a125620fd43b091630e5a1e543b982d30c162cac71185f507ee143c0e4934c8077097c01480130b1a003c325803b186e16842ed8c3918620a8c1cb8c2d082603bc609864118560f241d083f5093a1d848b1872d0f2a1dcc169860b0c122cac71185ed07ee143c0e5934c807700a4009800f0c96015c01d8d111a2e16842ed8d19072e027411f8ceb194a103c17982f91a06313467d8c7d07f606d4177403b8026003c01d85a1001b4cdc006403b84be00a42c6800f0c9618d431985a90bb60e5c032806f1a1e00ec1d0875d0ec61adc359929f016e314c2078cb080df104c001800f159e00a42c6864b0cfa19d433d8369013a08fc0378c9f19d2103c05892b1188e01c4208406f84be104c32582f305f201bc6398c7b081e02c49588c4118aa01c608e809480df0a8c209864b00de32840518cf9081e0dc4625406f8546015c0da81b905de0fc41fa869b1a160fac1b190111a0901960018acf1a4a341c15183f519de0bcc17c8cfd036a31fa014c0130b1a003c0018ce519c230942d080e919be339c1d28cd905e60be466d8c77055e06d41fa8cdc8027003c001864b0cf600a46708065081e33742068013188901960018029184a3274121809c805300a40078c310c9619ec04e8241183e103c2068c171856004e1fd81f116f9003e009800f0582460a007c00f0b6a016e32580398c6a18cc2d485c68027003c2da864b0c6a18cc16f400f80ca0e5c00983bf186e003c07b800319ca32b405b86a90eb600e4326805b0a86131a02dc3bf1a2e34341b283971a5a107c1ca858d0926320c07582fb023d004e032800f0c96004c6948ca902a6174a009c06f00ca00e400780e101ee016c1cb80710d521d6c8a480e7072e000c0098cdf196633741b282350299004e1cb823f044603d465d836522c2122c1ca8cbf198a108404680131991016e0078065007201bc07080f700b6022c1798c8d01ca05746758ce92562122c2108cf3002633da038c0031f0a322c05b8c8680b70e5c03886a900b60e5c7c28003191602de11f81f680e3000c33e867b05220afc1cb875b01ce01c46668ccf09160d948b08cd3072a33440e28421011a20a405b8cd681cf0e5c6528ca306ca45842458395194e32ac210808d0026) (q (ReplayFast.packedGroup 6 0xc9b8407380064b92037c0030dad01a60018f6480cf000c870405380064942025c0030a49010e001863e803b1e5c71c89b4803305e4a0f401180220064185806e803301a401e801180d2004422180730032122499082cd000e045c109801d03e2010c0c189d30f96141422a85688087148410580911f5d00762908067000e19ac1098b1b124a18ac1ea888d1f5e12ac56a401980e601a40088443087a127400c804300ce001c33582b1063a136492b85c715a20072021c01100d2110c166401d8a42084c31583d50e163ed200cc069044a000c00880730b8e111421e939b10a24c3c00c83bf019244b40348213088624ac30692a3003a0c940978053013205bc5cd80431a9a2114948818313a60a6c97383ff07ba20dc0258031010606dc286868303c208ac12d830f292a3fa2029c461033e1004274401d88c24c3c00c895b23b1006600883bf019244b403480730426110c21e8445003a00640298851010e495c11285c7125644dc45b831d04a60c044a3864f1b46287c6a6862b13a63a943e5408780d2004422182b100d201cc1098011225a014c22183bf0b8e084c290820b1f66073c7bd40738022021c0399497009e3d341df8494810f1ca41df927480e7000c008844521a201bc21e93f910a217dc633806908860e5c1088dd903da21c41df883709064c8445a946f0a4239cc08880d32386184c2008073124a0f54385841d1c2e05747be40738a420244105841c80df319c0088357077e120c0cd872880d317ec008844300d2000c34792e480d30c8c2fd8f2b002210f42228b6d004e22dc12b8259108a07e40b6893711c63d2a025ce151e4a05447bd4011802217ec206921700960f2c2e9836d01322db40018011009617ec206921707920f2c2e984c101be1a3c928404b809600442fd840d014a48bc7959473126e22d490b83e907960354216805b00de120404c806916da0c2a037c4872976005a034c00326b616749a1404b800600442fd840d013e0294795922f08c230041ed94cb004e00c2008c01118ce089401e40118096004423a8461261e4e6c03485f71ae62c9c87c934701320f6c1ac8d3b224214a2034c01108ea4c3c2e980690796042c8c6872680d300442e9847508c24c3c1e592170092103405a91d880970044a4b930f08ea084416688e0807707a408040118006012c008806f08ea01a463385f721f20fa406b80d500b601cc9b5803b090e24bca37834d061500ee1f481fb23f2045c4ba803b092101ce2fb93f9268e4e841ac8dc680d311d403482b1007901a600880688097012c038c5f70ffd012e2318011009601a62e983ca8097000c9a2401180de11d490b840d164e10242f4867f079e01a41f4802f003e085486880c304ba485c20483e9003e43448718e8d22e2118c4d090ef225e2c9c0ed85c7002210ec025880a80d3485c00380c521a201242438fe708ae451c033806880df01bc23a82b10c1901be3068c67007901a625883d501a1019e3b294c515824e144c9406597f22b94a4e405ba2de1ecc0a4404b8616485c025802500ce434406180c105aa19fc90b90d101f2289c02d80652261019e00192170096009402d806503e2007400f804909125114987848727420f041e285210c7618f4204953307d216a406b80d5017e0974008820b1c990196877835121da39b48f1801b0126121a02dd2170bf64aa420683c124ed012e9f2804b1c8e0cd445b831d236607bc13f821712d23f044d092d480b32d34a2888f8807f356c923402d805a200a01dc7d50e66032a01cc68d004100de5fe8d69074e0ef46eb402984020b2c3248a472121001e5e58bd3006e2f44003802913ca0c9c24887d3213a1f543db8b5b0bda4cf40c28bc6806f0da4003802904be2f4424887d50f6e1ccc3d187d303e2190c5e98bcf0ca2220c5e58bbf0bd6125c2ab8fef04120c5c1538b5b05ca463c1bb83f30d7e18c2014cbd1179653dc24887d3213a1f543db8007064253cc5e881f1030a0562009d2f108dd001619a82cd03e63b4c19088b716da0c04002817103fa180a007c321228900361bf8138800f243c007800d02722f440098007019a06ca009c99715922f443448b8a800f001c26088d7116900365e889971592047432a84bf002600340e692470e9645ac8818f5d03f60a843ea87d30fba0b9c17481d70dde1ccc3c186e1207a05840b1815f007e019c03481b5031205ac37386eb0dd209243a180bb071a0ccc28b9480801b00345804013897e265c564811d001a170c24887d50fba1e8c37787330c4a16c43708119255a07ec10481d7002605840b1815f00d200a412483750ce206440c58097035e406c35a40298d721b9c3ec8189035e05aa009c1cd160100360068bb5006e1a34564801317a22f4c18e923b005100de0098bd103660c7445b803383de37644e0402994d229245df4013801e1a3400980218006050a009c00f0d1a2f4442581b2801f2ed4006c00f001a2f2a007c52d041500365e881f117a6040c22a8996800f07aca2240038c9a231432580030bb6000c003800f001a192c31a8633078a174c2d982f919e1000e00380030042004c6718d290052001c01080131a52003c006864b0c6a18cc723943a8027003432586350cfa19ec01991070026084a019c00d078200cc007805a8067003489e8cad1a1a348c0018ce50cfa) (ReplayFast.packedGroup 6 0x5c072846d00a613bc18840e3802e2fec6bd81f1002e2dbc39184fb01c9037600b8bd8817f02fc0d9407982ea01e2063c1990b0902fe2fb8011140902de00880a58bee47bc46e813903e206142ec830b036101e619085312495012e00880be802f005c2f880ad1f7e027200cd30f000d005e00b8b7f0ca2005c2b68d7b16ee155c19b80ac802f005c00c80ed027212443ea81f1012215b4321831127b62ef43e04017816e0c7c07685fb002e039c05380fa802f02b424887d5016e005c74481fb004f3a542d84017816e0c7c9fb80ad09221f542fd801703f616c408b8e8d261e121c9128465014a101200bc0b70bf60c7c88b801927ee03b414c9235014a096441180170906132c07180dd0961006605b831f01da02b40f885fb0ce2125c0fd80c70032012c7448299246a029412c801704a202dc2fd831f0532029491a8259002e027c9fb8823090601e47448073027205a401384cb087e1514071800709e625c428889b28097006405681f10ce2125c0fd80b727ee03b402580fb8bf601cc18f93f701ce029404f827921ca4a8408f8e0d080e121c07e8eda81cf102c206842524ee01bc597404b8bf60c7c1ad82591ade51cc03780fb0899006605b82e1018e02b40f88671092e07ec18f93f701da04e424887d50ef617ec073825904ae012c7448299014a027c0848c7526fe22fc4d480188213001c31383c6809702dc12b831f0bf609e4206806f087e111c025918313522e9460684b706fe26f2073c5fb05c2024c07340c7815a07c4338849703f64e1405b831f01da04e424887df0e9e1f543db87a30bf63b2c08482e101262bf40638e3f221a0a42063c2e10ce2155c2ac85fb063e4fdc126825904ae45a41e7922f0816012c26b80a5018e24c2084c4910faa1edc3388557016e02b40f8849703f615642fd8073063e4fdc07681090222102c052811f04b2208c24185490995047e45b94a72542135c34741118bf60f3c200942322d1042605b831f0bf6101c20683cf014a027c8b480fd049a3b6c87292a11c1a121a00bcf2b002d03b600880ad09221f5405b85fb01da029c99981170b6207ec1ad8257112a50741a082d481db004407640fd8bf6300439883db135103b611480ad09221f5419785b0817b038c99040b7874612443ea87a303e2081ca4e8a8680c7138c0034053899a13bc25840498022129a011cff900450096754868d00a6009490b8f4f162a0d54024860e804b03b4769810900a600e49da8063016e009408880bc816f1a3419280b6817b042407e851d00a603b4769811f00c61a345b185b50a0200e46bd832917f202f45c78be517564c443d487f71b16303a08fc0ed1da6042402993b502220f2c02940fd81da03f476993b510a10446213844910a1042602980ed1da64ed47f9844908822142076c2d705b24ed419280670512067c0848fd901da2562084c05305b20b5c19280670512067c084800702ca0a1c01c849d098200945fc810b9756302c71d8b7c82134ed40b783bb1052137c7f94053864a409c084868d02160d8402985db07a5042e0848289014504260fe8039064a1a3405b8025033e20647a79027124a0e3c2ed814502923752081c1031f365352071c46101c500ae0158016820719c413590650de21bcc87f874d05e209a41a54101a872001a07cc5b50b5d03de32487e481d707c446840e581ca03a45ce80eb01622f6418f8bf9092235c400384ed01f102c6075813901622fbc1c885d10012183422d907a816303ac32e80f700722fe45fd81f1012202c400385111a8a0ca42be40b1863e17ec5fc84910fba1b8401c8b09222e2b7409c932108c2247405885451bde26ac08e81cd1d8a058a07bc65d1af62dbc07b80071cb64c845fd9083093a26ac79d8bf881ef2dbc07b8adc81f3065c5fd40f788ba192480a8bfa81d700446bd8b6f17f207c424887d50f1603ac2608bfb2642299c00340eb8cd22f6427b90bc81d3039407480eb01ee2e540c68bab03e22eb48058d3681ef03a45d5806101d22e8c18f8bab03e212443ea87d3175a402c3db909d0fda4cf41948d351c7e1f8c12680ef879e179a075c0e5027203a45d580611746402c2ae886481d317e49fb831f01c203a40778037116e0cd45b68387049a17640b28f09146228f40858c6501d500de07085f9063e0c2c03d85d9006d03be9fb897f01de17e418f868f222d03be9fb897f0022038418f80e9116e0cd45b6824d02ca03bc075c007041603ac5be870b070503ae105800709221f543e987d70f1642745f580eb28920f445ba40f5866a03be5818e1a81d7001c1058beb291e292a074c0e1063e03a445b833526fa069431c8fc0806f04e401b891900de132a074c5f91161039e18f94a71c6d039618f8bf3174a17e407080e5041a0964a8188b710a90396073836d0022045c60583690a320392073d3f718160da403681fb01ca045c83640e5a02e1242070d3f7045a2c7a06fc1fb059103762b68c3b06d217ac8048491063e19c461e8197000e037408b811d1d5e26c206ec56d201230f41b493a70139034e053800f063e050418940438b3a168c02140d1a05640942688f2e817f06141b740038006086a05dc003106d02de0018862816b000c2ca40b180063572051c00308f5025e00187c2812b000c1a7409380060a3a045c0030da5021e00182548107)))) (q (q (ReplayFast.packedGroup 6 0x28d2029c00112c1014600089dc809f00045d5404b80023aa4804404980023cca023c00107b225245fc403f9ece036201dc001083500de0008a8c806b17dc6b9403389ca001a011c173000d005e2308006802b00442ec92f28003008c00a846d0002005c07282cc802b008c00a8049006622dc5b6817b017e4e6ca4b81ef1e9500ce01a8015009222dc18e8b6d066a1b7c9b490fb061218e401982b4806b008c236801701c9008e0248185002a22dca0b831d0046012404e937d026e08a436a8037036600d42fb86390ac60bfc93a85d9247601a40b483e10d3e379a01bc22909221f543998294806b031c0d940238092000400a832509221f543db878b05c20b345818b6d13ca01640038165006a469c0114035832e124200ac00100921a3c00a85f900e50056000801506d200dc01a95231dfa0b34117894a806f005401b94b2802b07c400a80010e4600ec01f82e1261e0b3429d403f809207c400a8723007601b40fd84910faa1ccc067403b80020b8401bc0b70091005600084910faa1ccc024809d0c86133c0f28015009e1f0405b82e0802b133c24887d50c8601b40fd812300da07ec53c8ba116be011c5bf4001809200542fb803f0442023c79580371146110c87c803b0002027424887d50e3e0da402582c503ca3b4c7f9842b10a1012e2678a8f040209d201fc1f10092061400a85d90bee024401b804b01460baa01bc03b002a012401b80010076133c04e8643007e12443ea87330f82013e31486691516530478a403f85ee19bc26789b71e522eb201dc015000201244f2806b01222eb44db8efd06d10056024801500022dfc01d813909221f543bd80171c92039201dd0eb00da07ec04888ad15e2222c4bf9060802b000400a804900da07ec5bf803f007607941b4804789221f5438f88790e660bc408b9439136d00fe0248001002a2dfc24887d500da2a2c51b8fe300f2253a01dc36909221f543998015009201b404e94c10c52024403c80010a4e0054024806d03e235dca4b8fa6802b012403681fb00022dfc1b4800721d62f3c27881fe800307c4333865100760054000803f2966222201fc001000e01240238c67088643e4008803e808f012402380a4800300ec00081b30092013c05f80b0809f000400a803b009206cc2fb82210d3e351c15a804701c500060248051043200ec0668047002a00ec027804900a2086404885cf0b02014c110869f0001013e02480510b02005401d9497009e014c110821880a707c40304051802a00ec0248057292e0144029803b012202aa030d4b32195015e04e8049007600540238057042207b416e81f1061601ec54440579ba6014e328866703e225745c19066808f00ec0f891890faa1ccc02480ad008e0bc40fd84510365011e023803b0092045c11489ff017e398418e80f4808f005401d804903e202b439194b306a600de05f818713fd005602485f90126012401d81f123121f4c84e87d50f6e199c00b805901d2005479489b1035a26ba00ac049002e03a4056809d007607c48c48059002a0fac3ed87af0ce228244d88835135e180432b821f0122435432c892d00ea046c0938080802b4fdc0f891890faa1ccc328866700da07ec01b813912fe00540238b830d29011e065914f06d100de1cb806d03e2005c056803701d22e0c1458e250e4500ee0248017007601b40fd804700ae04e4074805900a607c48c487d3213a1f543db84d516ee06b45ba405981c2018202bc047009217e41938025213e25fc01d806d03f619440f88017012202b402980591d9e03a2029c32703e246243ea87330ce2032c08b81970201011e023803b8092279401d80070096014c3f18c67007f0f3c288803e80a701240bf89e5015a00ec003804b0bee0fac0f891890ca2199c296809d0642024c28c80dd00a6548c0b38afc80a707c48c487df0e9e1f6c38786510cc6014c29c89530bde1454289905105964694195805704950376190800713ca012c17e8196808f02b40f891890fae027432194b3008e001c06e8e9b14a1037600394b303e246243eb86510cce190c34a8e9b09ea001457c4047809201e4036403f83e246243ea878b01d60e14805403b809203742fb822101ce013c048921718ce00ec228800185ba07ec30681f123121f5404e8211061607b4000804711f600fc03c822881cf037402485f70442485c633858908a2038e04e82dd061629ac0fa8947134d0376024803b0163086402485f703e2024417589cf01464c24055405780ae0fe2055c04903e206142648ed680770124230803b090e02ac0258187017d02ae0088d7100d73aa405b403b809201b40fd81f10075012600b80e31356037405881f1013a005c024813901ce001c0358a8301f62b82035c1f100d602ac07dc20103d101ae00b8a2f00d6234a073c4910fae005c782864309e6039c30f869c81cf07c492b872280d701ac24887dd0dc21f6c3d787d50e6602440f88017023a0bc40b18201039a29f432c8a39044a29ea024c0dd0162038c02440dd81c6024400b82728163039c00b8bf301c6037400b80b101ca005c4d584fd0a45037606e80e3002e26ac0f891890fba1e6c0488e13222a2472071c1f1002e038c07391890faa1e2c07680fb16da2c0c0b2800717b2210407240fb800a038a076c0250009039e00b8bfa81c700f4071936f000e) (q (ReplayFast.packedGroup 6 0x58c00780250c8a01e401389d7018d004e004816308ba0c84189800f0012058c0b681651e4201f40a1824d015a155c16d807f0f7a1e4485580c6801350747708009005e01f40a180ad0aae14040118f2100264394126825900fe208c3de804f0f220e2c0634013805e01f40a180ad0aae039c0118f210026056c0468369049a01fc3da866b009e13bc07b402f864214da009c07d001214041948143064202b405a90e501d6093434580788013003c790807d028600fc03992f11dc20234219802f002602b40048151018d0026007803f00e63c8419092f100fa0234219802f0026050c872824d016a03ac0048842811b04bc01540739dc20b4408b807280ff09dc063407380fa050c0118d7b06d20444063804f09e2220201fc34121ca093431e863b0652008c0078f2100fa050c01f807300fe118c04680970bfe031c02785b30702051a04bc143015a044412680d110860bcc07c408d81ce02b40a1812901d6196c09f87fb0f4204941ef407f80463c8419090e504b201fc05090a7086501fe0d08131021a05e2039c36b02ed00fe16d90e480470c840cf800f1e420c84050809b004605bc039816b007d01ce79080a10046026c0394023804600cc0b0843280e7003c0b781d100fd003e007816316da1a3c039800f02c60c8403f8283033d01fe0b19270801f01f40a180ad0aae003c080818900fe191406383d129724392007c07f012e1a3c136800e80ff01ec03e814300fe023403c866709da191482f408d80fe13b403c808d015901fe044807f018e01f40a1809700221a3c45b899f202501fe03c80c7009e13b424f807e811b0f447ff400f814e003c2fd8107138a51cc422856a80fb01f41b48649015a19a44f2803b018e0f4427887eb0f223ffc03c407d80fa3c841908163011a1c64347816b02de067c04d80d904ae0c62076d46b00f101f603e816316d901f645b8b6d13ca02b401d80c7049a059403e408d82c6001c0118033011a18f41b5806881a70c840b18319062a0aec166894702de184c716400782c6001a013c9e5013a0da40c580d3004e1d22069c09d13ca062c1b480a70bf6033c999811705e21cdc3d380d301da0b149608e8881db27940a1832704da0d1c194941d02da02b4189949d04ae1ce41c740d3864e096421a910d253102fe016866b0c8a0f4485d818c80d7013c99881411c32034c09080bf05c2013c0a1868f012e35ec063806b0702199c7c940bf871e050c1368b6d066a02fc16640d3809e38640a09331016e08c407382a4817f05940b180d3000102c6346805306461c62034ca310349014e03480390b8e04a40a1805b24ae014a034c1431af60274094805b07360da2030c1a3009d014e2aa806080a3014404985e900b62db41188163005a02fc05889eb00a5014605680930bd20c7402d8669226e2db49b4816500d203b40288369040200da028c17f005a0144093818e81db0da40bf8087805a2232034cb6d02e2059c04985e9063a016c4e7814300d22f242e340698aae018601b847106d1017e335873480b703b4114805b022e03ec58a805f03e60094895405b8d1a06142a7814100d21b6c02d8069022e121c00b808703fa1444030408782fa021c6ba814b1b19021e08b813902ae0ee202dc18505ea1a342a7806900b6030406a808723c63b4c07d4185830a070c02d4185822e0504244854300d2064421c8197077206142298d86832f055c0a58d6b08a635b20c8c069022e504c58a80fa80d3045ca22406180d20474030418da11a01ea0c5c143040a0da20c1c183013901b6288850300d906262769408830f0e5c1c44139873e04e20c2c3b10271060e2e0813883030e4409c417b899a14aa0bcc4cd08d505de26683e6800f139c003417589d2001a0b9c3db000d05c60bc800682df1474003416b8a3e001a0b3c17b000d058e0ba800682c3119c003415f88d2001a0aec64926cd056e19088b282b32f3409c4153949a06f205ecdd3000d01f6278861880cb366c83a91d680b3081402c402d82b60564008813902ba054c05b84f3000e11840328143090e120c39f85f700fa02e40164065816e13cc003836900ca1eac39d80fb2636057c01b4065816e13cc003856d02b202b4008838f0ada05640a980bd00c9057e0a98159017b008405e930e82bb056c0ac8011027204a40a9815d0bee024c05b8141019e0e440e680eb0c1a3dda0aec159002204e409480eb0c1a0e442e8800920f5056e06384ff016d056602784fd016d055600881390bee162c63280b906cd054e05b84f900f505461be8138829b0cb40a140a5879a0eca035c0a500ea01a40d1806a828f0bcc0684145875a04e2085cdef000d0006000810a828700045fc40658002019200ec001003905060008924827f000421b412d800205da094c0011809049e00089ca824b000448f412380023e0a08dc001118504460008be4821300044d1410180023daa07ec00117e903ee000822681eb00045ef40eb80021c2a074c00129e9039e000900881c7000486b40dd80022282067c001161903360008a52818f00045be40bf800224ea05bc001136902c6000894c815b000460540ab8002283a052c001144902460008a7681030004548407b80022fa203cc001182101d60008b8080db00045f6406b80022eba034c00115e5018600089b880b300044f840578002) (ReplayFast.packedGroup 6 0x4b5c7fb8021250e2cdc0058e7f04c60332010d1fb0795007609481830bb20034007801d013a060402d8ed127d6380406d8140803b04a40c185d90037112c08d818120e1003e001813516860554265400d801a00b42e383690286027449e80ac801b014c011400380f2003c00a800d00f60b8402786470006199c3f5877f0452223a006c00f00361144006401b801e0da4006868d00b6013c32380030286006c0168021006e014402f931a80371a3401c8046801f027400780010019003e1b4804f018e13ec323800300f2199c339873b001a00dc10082f10452016c166400d801a000c007804f016e0da40568669006e11dc61f400f801e01e200ac03f0009003e1b480cf009e000c333800f000a0c8401f80c709f6009a004c0010019000e00180ad0bde19c42f4804f006e00ec03d80b701c6002406783690452223c06f8194801302b42f78001006d000e05685ef006e012c006400180120054001825f001e002432e831f1ca6004c45b801b04f60cd45b6800122f606ec05d830480372db412f800f063e394c009800122f606ec00a813702820cd4018835f242e1a3402a400184be003c00a80090cba0c7c7298013026e08a41b48b6d02ca0cd400d810f02260c2458f80430286039c000805900720072000c143028243bc483881100d600e40004015802a0c7c004865d066a22dc5b683030056026401a8031a7be0a62015c33500121974181831f16da097c00780151ca6004c07088b7006245ec00d802a80b302b403082990bf60162030c141005a023c05b811d031d016605f80c6806339cc1b4825f001e0c7c06081bf006200d613d80ba8063050407380ad0cd20d7c33b868d058e01b40a7837b093a02dc0c5813b0155005600480e101ce097c0078369116e09645b68165005a07ec13f83870862005c03680768013002400f801b066a22dc075825f001e02b4126802d063e394c0a9863900d20532004c335116e03ac306825f001e02b41268b6d02ca0c7c0188015016200240a9886f00da18e41c180c700220664979838f095d0026114813700110056075860d04be003c00a8229026e02c40044015916e09fc018833501d602b412c824d16da059418f838702a601b410b8639070600540634031916e03ac306825f001e09645b6831f1ca6004c0b3827f00ce3d2c0998229001338642638ed88007003445b827f04b200245b6831f1ca619741148137006a085c2b08b1f0006024c0898e19098e3b54018806d02c100d60fd800906d2083c07382290462021a009c00d002605c45b64013801a004c12b88b6802700340098ea9015a050c2ab80670bd2016c01c8369116e0cd4126813d02de007400b8063090613041e7838f22d21ee43d28fef0af2054402c401d8286031c030809c800f001c0ba4013801a0da43248009005a0c7c03c8667015a02dc03d8013028617e400e8049263e05743dd87f7267a04a46a3811b028900762fc831f006a1c6400e809510a637340b982792551007618f829902d2027c0b3815f01b205cc0ba40138012199c1b480b7015a17ac0ae801d0281003600980e7046202b40a18645001200b412f80b701ba033c03c87cd0d3a1eec87f877d06d2046403f8123009e019444692af00f60824006811106f217ec221847d080d01fe0048645005a01fc22b80170a222c1c83a829680ff0cbc494401380260da203ec0b7019e01e40e687fc8027004c0048649005a02b4118804f00fa1f043f287f70f6a002405b8079187e06b40fd8a71025101f60278009016e048c03c807d283a38fc126825700fe25941c9807a80ff116402480ad001200b403f87810f7e11e40ec8c670fc603bc094407f8092059400480b7063e394c2fc86f50e762b6c065808f03f601fc205803501aa02a40b8407d80f2033c00481230092013c18f8e5306520d0419f807d0692259403fc4d70bf22c9c203809f079e03640b9842b0a961274269407d80f21d243a38733213a032c17681fb0c461a1c53880ea806700b405b80cf020601ea014cdd90e7d00963248037018e13fca598231111a1b7402d80fc802715b423680e4800f40440194005801200140678007009e003c0148368800f0da40038477001d001e004800f000e0a4c0128012800f0024012800680ef19ac324867315460a5a003c007002601f4037c4f1018d004e03b80131e421a3c008835927ea1624362806f061604aa037c0131e420d642c48077064201bc08f889703de2eea03ec07d0c920da203ec0070cd601f408b888d06d101f60038321033a059405680c708ba1c72009c013004501ce060816d27b1004e009803f00e601e2009c0a3002501ce00480730bfa001a039c0c7015a0f4427881430aae0c847ff878f0f7609dc1268114807f19dc004804680530c8400384ef0cd600ec013c0290139001e0b18006804b028c166400780120c84003863d0c72020a003c023004a0c840048027000e05d40cf8315063243c40e880f301e2390c00489470146002406980eb01fa02746e88f96804f008c01283210012009c0198a73033e0c64017c3211ce243f44178314804f008c01280090642058418c90f11ef20f8c4cf858902850096190800902de001c1e7842d062a02b401d8f790652022c094947d00f1008e00482cc8027002401e400f806e0026056807d028617ac00983290012))) (q (ReplayFast.packedGroup 5 0xd428080f50d0a04b429e4005801e00440018017000a008c085816300e605bc0ba929b005e49c2008c003001e005c000800b0022121c08b8013201a17240fd814106d20bc439b870f013a03f406d824a8027003c001801709060044265800f001617dc00180e9015a19a400b8487090624dc00a8b27081610fc2a183cf1a76059c099949127fa1cfc2a980eb0bbe1eec00940158016000c0078017090e23840a0800120de026402680c302660c6c0148329025203ac03e400f81d2003c0378369001e00542888078802b19ac07b8789015a2ccc063400f802a002c0018011016e006c094800f030216d493a8c651686050426580b9039a3d5200dc003001617dc00880010e7e03f403888dd05ba0564059840b084a02a2007c003001600442ec800e80270054016931f06d1002e004800a801b0004067400b800200f2003d4b3005a01e40a2807a8003001c32e800103cd001e306800d001602c400d800300220c8c09480eb003a1c64003942b0025001e006800b0162006c00180170032004402480eb015a15940fd820f003e001c0448942803f045c094855d000600341b481dd079e021200ec049015a000c32d806d003a07741e780ec803b0124013401b825217640c1800f0035002e001801d001616d400f868d098251141aa80a4803f002c00685b501d6183401585870c72079a005c0eb0c1a007400181290cb6002c00f80110d1a1304a22804d1d41007e00180112966007c01380170032001c0c98306803f000c008801f004602ba005c00b0062008201ac01700c500c60068581012600ae09491190006007400894b30cb6009c00b94911f4d009e056817700da21bc0c4907f1a5e3fec1e880748043000c00e8011296604a4056855d0042015c04080cd0c92041400b93bb05520242010c12900060034056855d003a0044a59865b004217843dc87bf0f5a1c942cc802b004e0da423b826e804f000c0568129003a0044a598267004e32bc7d283fd12ad00ae0568003002252cc2f087bf0e4a393c9df8e5d04660272010c56d08da093412780211c9e39bc73c804504c201741b281871cba1d4c8f191f9057a03fc0158e7d0926052472040218ada11b413282631f4a3eb47cb804100ba0d948f191f9030e1d4c15e80ff00423ec42458fb5005714a40bd80bc8043130429481491f6a124c77a400b8006007400894b3001a04a4056860d01d61574698800b04da161c7db863d06b2121c01692b31f5200dc1328e7e8017000c0089119004240848fc828507c6002c0634021a0d6000c008802107c64204013800b07da4a1c84240278006004406340218006004406b80c501aa) (q (ReplayFast.packedGroup 2 0xda401b80b708ee0092000c0050022000c00780170002001c1b4803700f2046c33380190906045c06481090065001e1b480110462004c09494b3000a00b4001800f00161924339873b000e0b8c7b8801880270044a598005005a003c00080030b1a196c1b48649015a08c4075855d01ee42743da85df079e) (ReplayFast.packedGroup 0 0x12003400880050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35492 : (runProg 6 (evenMask 217) (s35492,get4 s35492 0) p35492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h76 h80 h84 h90 h91 h93 h98 h99 h107 h110 h117 h120 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35492 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3898,(R Z7693 u28 28),(R u1 Z4 1)⟩,⟨Z875,(R Z5166 u84 84),Z875,Z875⟩,⟨Z1954,(R (R Z5864 u117 117) u124 124),Z1954,Z1954⟩,⟨Z2836,(R Z6867 u99 99),Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4586 u127 127),Z7842,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,(R Z5301 u124 124),Z1110,Z1110⟩,⟨Z2166,Z6218,Z2166,Z2166⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7038 u80 80),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4864 u76 76) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z5629 u56 56) u120 120),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2401,Z6594,Z2401,Z2401⟩,⟨Z3491,(R (R Z7249 u28 28) u98 98),Z3491,Z3491⟩⟩,⟨⟨Z653,Z5013,Z653,Z653⟩,⟨Z1729,(R (R Z5752 u124 124) u127 127),Z1729,Z1729⟩,⟨Z2599,(R Z6782 u80 80),Z2599,Z2599⟩,⟨Z3715,(R Z7491 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4037 u56 56) u76 76) u120 120),Z7732,(R u65 Z25 65)⟩,⟨(R Z938 u27 27),(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1996 7),Z5978,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6887,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z290,(R (R (R Z4721 u56 56) u120 120) u124 124),Z290,Z290⟩,⟨(R u7 Z1137 7),(R Z5365 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2244 43),Z6366,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3331,(R Z7080 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z456,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),Z456,Z456⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5669 u56 56) u120 120),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6678,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3530,Z7283,Z3530,Z3530⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5039 u56 56) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1823,(R Z5778 u127 127),Z1823,Z1823⟩,⟨Z2646,Z6804,Z2646,Z2646⟩,⟨Z3775,(R Z7529 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4143 u84 84),(R Z7760 u28 28),(R u1 Z42 1)⟩,⟨Z983,(R (R Z5255 u56 56) u120 120),Z983,Z983⟩,⟨Z2061,Z6034,Z2061,Z2061⟩,⟨Z2965,Z6916,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4751 u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5390 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2279,Z6430,Z2279,Z2279⟩,⟨Z3384,(R Z7138 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u43 Z497 43),Z4926,(R u43 Z497 43),(R u43 Z497 43)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5707 u124 124) u127 127),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2480 u64 64),Z6726,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3610,(R Z7409 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),(R Z5063 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1862,(R Z5826 u124 124),Z1862,Z1862⟩,⟨Z2676,Z6826,Z2676,Z2676⟩,⟨Z3818,Z7587,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7810 u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5285,Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z6134,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6994 u28 28) u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4797 u76 76) u90 90) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u120 120),(R (R Z5407 u90 90) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2336,Z6514,Z2336,Z2336⟩,⟨Z3437,(R (R Z7192 u28 28) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4950 u90 90) u124 124),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1658 u80 80),Z5732,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2535 121),(R Z6749 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,(R Z7459 u80 80),Z3649,Z3649⟩⟩,⟨⟨Z811,(R (R (R Z5124 u56 56) u84 84) u120 120),Z811,Z811⟩,⟨Z1919,(R Z5846 u127 127),Z1919,Z1919⟩,⟨Z2741,(R Z6846 u28 28),Z2741,Z2741⟩,⟨Z3866,(R Z7616 u99 99),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3971 u127 127),(R Z7698 u99 99),(R u1 Z12 1)⟩,⟨Z884,(R Z5172 u84 84),Z884,Z884⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z5868 u124 124) u127 127),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R Z2848 u56 56),Z6874,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4640 u56 56) u120 120),Z7850,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R (R Z5308 u117 117) u124 124),Z1118,Z1118⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z6298 u80 80),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R Z3234 u64 64),(R Z7045 u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4876 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z5640 u56 56) u120 120),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u43 Z2407 43),(R Z6614 u98 98),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3503,(R Z7256 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z673 u30 30),(R Z5017 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1736,(R Z5764 u117 117),Z1736,Z1736⟩,⟨(R Z2611 u98 98),(R Z6788 u80 80),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3733,(R Z7502 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4042 u76 76) u124 124),(R (R Z7744 u28 28) u98 98),(R u65 Z29 65)⟩,⟨(R Z943 u27 27),(R Z5198 u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2013 71),Z5994,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2944 57),(R Z6891 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z294,(R (R (R Z4726 u56 56) u120 120) u127 127),Z294,Z294⟩,⟨(R u7 Z1145 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2248 43),Z6386,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3351,Z7096,Z3351,Z3351⟩⟩,⟨⟨Z461,(R (R (R Z4903 u76 76) u124 124) u127 127),Z461,Z461⟩,⟨Z1553,(R (R Z5684 u56 56) u120 120),Z1553,Z1553⟩,⟨(R (R Z2452 u107 107) u127 127),Z6694,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3546,(R (R Z7297 u28 28) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),(R Z5043 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1827,(R (R Z5785 u117 117) u127 127),Z1827,Z1827⟩,⟨(R Z2660 u99 99),(R Z6808 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3782,(R Z7548 u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4182 u84 84) u124 124),(R Z7767 u28 28),(R u65 Z63 65)⟩,⟨(R Z994 u28 28),Z5260,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2074,(R Z6063 u28 28),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6939 u80 80) u99 99),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1187,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1187,Z1187⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z6446,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,⟨Z3390,(R Z7149 u98 98),Z3390,Z3390⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4933 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5712,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2497,(R Z6733 u80 80),Z2497,Z2497⟩,⟨Z3615,(R Z7420 u80 80),Z3615,Z3615⟩⟩,⟨⟨Z765,(R (R (R Z5070 u56 56) u84 84) u120 120),Z765,Z765⟩,⟨(R (R Z1866 u98 98) u99 99),(R Z5831 u127 127),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨Z2686,Z6834,Z2686,Z2686⟩,⟨Z3825,(R Z7591 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z159,Z4486,(R Z7815 u98 98),Z159⟩,⟨Z1089,(R (R Z5289 u56 56) u120 120),Z1089,Z1089⟩,⟨(R u121 Z2128 121),Z6150,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6999 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4842 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6538 u28 28) u98 98),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3446,(R Z7198 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z621,Z4996,Z621,Z621⟩,⟨(R u1 Z1672 1),(R Z5737 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z6754 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,(R (R Z7465 u80 80) u98 98),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z825 1),(R Z5141 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1923 u117 117),(R (R (R Z5850 u56 56) u120 120) u124 124),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2772,Z6852,Z2772,Z2772⟩,⟨Z3875,Z7632,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3986 u76 76) u90 90),(R Z7709 u98 98),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5872 u56 56) u120 120) u124 124) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6879,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z267,(R (R Z4662 u56 56) u120 120),Z267,Z267⟩,⟨Z1124,(R (R Z5312 u124 124) u127 127),Z1124,Z1124⟩,⟨(R u43 Z2204 43),(R (R Z6322 u80 80) u99 99),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3317,Z7051,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4881 u76 76) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1487 93),(R (R Z5652 u124 124) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u43 Z2413 43),(R Z6634 u99 99),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3515,(R Z7267 u98 98),Z3515,Z3515⟩⟩,⟨⟨(R Z678 u30 30),Z5029,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u43 Z1773 43),Z5768,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2620,Z6793,Z2620,Z2620⟩,⟨Z3739,(R Z7515 u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4082,(R (R Z7748 u28 28) u99 99),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R (R Z5204 u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2024 u99 99),Z6010,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z2948 57),Z6895,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4739 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z5374 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2252 43),Z6398,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3357,(R Z7121 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z484,(R Z4911 u84 84),Z484,Z484⟩,⟨(R Z1578 u27 27),(R Z5692 u127 127),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2461,Z6709,Z2461,Z2461⟩,⟨Z3563,(R (R Z7370 u98 98) u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,Z5817,Z1831,Z1831⟩,⟨(R Z2664 u99 99),Z6814,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3794,Z7563,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4230,(R Z7773 u98 98),(R u65 Z69 65)⟩,⟨(R Z1044 u29 29),(R (R Z5265 u56 56) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2080 u120 120),Z6094,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3019 57),(R Z6961 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4774 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u56 56),(R Z5398 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2310,Z6470,Z2310,Z2310⟩,⟨Z3420,(R Z7156 u99 99),Z3420,Z3420⟩⟩,⟨⟨Z551,(R Z4940 u90 90),Z551,Z551⟩,⟨Z1637,(R Z5716 u127 127),Z1637,Z1637⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6738 u28 28),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3620,(R Z7442 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z772,(R (R Z5080 u84 84) u90 90),Z772,Z772⟩,⟨Z1879,(R (R (R Z5835 u56 56) u120 120) u124 124),Z1879,Z1879⟩,⟨(R (R Z2713 u120 120) u124 124),Z6838,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3854,(R Z7595 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4504 u56 56) u120 120),(R Z7825 u99 99),Z164⟩,⟨(R Z1100 u30 30),Z5293,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2149,(R Z6174 u80 80),Z2149,Z2149⟩,⟨(R u62 Z3191 62),(R Z7017 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4849 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2356 62),(R Z6554 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3454,Z7212,Z3454,Z3454⟩⟩,⟨⟨(R u93 Z631 93),Z5004,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1713,(R Z5741 u124 124),Z1713,Z1713⟩,⟨Z2573,Z6759,Z2573,Z2573⟩,⟨Z3690,(R (R Z7470 u80 80) u99 99),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5146 u84 84) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R Z5856 u127 127),Z1928,Z1928⟩,⟨(R u62 Z2789 62),(R Z6858 u98 98),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3879,(R Z7646 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4010 u76 76),(R Z7716 u99 99),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R Z5186 u84 84) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1990 7),Z5958,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2935 57),Z6883,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z271,(R (R Z4683 u56 56) u120 120),Z271,Z271⟩,⟨Z1128,(R Z5355 u90 90),Z1128,Z1128⟩,⟨(R u43 Z2212 43),(R Z6342 u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3322,(R (R Z7074 u80 80) u98 98),Z3322,Z3322⟩⟩,⟨⟨Z446,(R (R Z4887 u76 76) u124 124),Z446,Z446⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R Z5660 u56 56) u120 120),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨(R u43 Z2420 43),(R Z6650 u99 99),(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3524,(R Z7273 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z695,(R Z5034 u124 124),Z695,Z695⟩,⟨Z1819,(R Z5773 u127 127),Z1819,Z1819⟩,⟨Z2635,(R Z6798 u98 98),Z2635,Z2635⟩,⟨Z3760,(R (R Z7524 u28 28) u99 99),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4111 u56 56) u120 120),(R (R Z7752 u28 28) u99 99),(R u1 Z38 1)⟩,⟨Z976,Z5241,Z976,Z976⟩,⟨(R Z2053 u56 56),Z6026,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2955 121),Z6899,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4747 u76 76) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z5378 u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,(R Z6411 u28 28),Z2258,Z2258⟩,⟨Z3375,(R Z7132 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1582 93),(R (R Z5699 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2475 u64 64),Z6715,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3569,(R Z7400 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5056 u124 124) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1836,(R Z5822 u127 127),Z1836,Z1836⟩,⟨Z2669,(R Z6819 u28 28),Z2669,Z2669⟩,⟨Z3805,(R Z7568 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4274 u90 90),(R (R Z7800 u98 98) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1054 93),Z5271,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6114,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6985 u99 99),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4789 u76 76) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,(R (R Z5402 u90 90) u127 127),Z1222,Z1222⟩,⟨Z2320,(R Z6494 u28 28),Z2320,Z2320⟩,⟨Z3427,Z7169,Z3427,Z3427⟩⟩,⟨⟨Z559,(R Z4945 u90 90),Z559,Z559⟩,⟨Z1650,(R Z5728 u117 117),Z1650,Z1650⟩,⟨(R u57 Z2515 57),Z6744,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3641,(R (R Z7450 u28 28) u80 80),Z3641,Z3641⟩⟩,⟨⟨Z777,(R (R (R Z5084 u84 84) u90 90) u117 117),Z777,Z777⟩,⟨Z1898,(R (R Z5840 u56 56) u120 120),Z1898,Z1898⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z6842 u28 28),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩,⟨Z3861,(R Z7609 u98 98),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4546 u124 124),(R Z7830 u99 99),(R Z190 u84 84)⟩,⟨Z1105,(R Z5297 u127 127),Z1105,Z1105⟩,⟨Z2159,(R Z6194 u28 28),Z2159,Z2159⟩,⟨(R u126 Z3203 126),(R Z7021 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1375 91),(R (R Z5605 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2364 62),(R Z6570 u98 98),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3470,(R Z7219 u98 98),Z3470,Z3470⟩⟩,⟨⟨(R u93 Z641 93),(R Z5008 u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1720,(R (R Z5748 u117 117) u124 124),Z1720,Z1720⟩,⟨Z2582,(R Z6769 u28 28),Z2582,Z2582⟩,⟨Z3707,(R Z7479 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R Z859 u89 89),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1936,(R (R (R Z5860 u56 56) u120 120) u124 124),Z1936,Z1936⟩,⟨(R u126 Z2816 126),(R Z6863 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3883,(R (R Z7689 u28 28) u98 98),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3899,(R Z7694 u28 28),(R u1 Z5 1)⟩,⟨Z877,(R Z5167 u84 84),Z877,Z877⟩,⟨Z1960,(R (R Z5865 u117 117) u127 127),Z1960,Z1960⟩,⟨Z2839,Z6869,Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4637 u56 56) u120 120),Z7843,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R Z5302 u127 127),Z1112,Z1112⟩,⟨(R (R Z2183 u98 98) u110 110),Z6226,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3231,Z7039,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5630 u124 124),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u43 Z2402 43),(R (R Z6602 u98 98) u99 99),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3498,(R (R Z7250 u28 28) u99 99),Z3498,Z3498⟩⟩,⟨⟨Z654,Z5014,Z654,Z654⟩,⟨Z1732,Z5761,Z1732,Z1732⟩,⟨(R Z2607 u98 98),(R (R Z6783 u28 28) u80 80),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3716,(R Z7494 u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4038 u56 56) u76 76) u120 120),(R (R (R Z7741 u28 28) u98 98) u99 99),(R u65 Z26 65)⟩,⟨Z940,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z940,Z940⟩,⟨(R u7 Z1997 7),Z5982,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6888,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z291,(R (R (R Z4722 u56 56) u120 120) u124 124),Z291,Z291⟩,⟨(R u7 Z1139 7),(R Z5366 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2245 43),(R Z6370 u98 98),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3333,Z7082,Z3333,Z3333⟩⟩,⟨⟨Z457,(R (R (R Z4900 u76 76) u117 117) u127 127),Z457,Z457⟩,⟨(R u126 Z1541 126),(R Z5670 u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2449 u107 107),Z6682,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3531,Z7287,Z3531,Z3531⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5040 u124 124),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1824,(R (R Z5780 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2648,Z6805,Z2648,Z2648⟩,⟨Z3776,(R Z7530 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4170 u84 84),(R Z7761 u28 28),(R u1 Z44 1)⟩,⟨Z986,(R Z5256 u124 124),Z986,Z986⟩,⟨Z2067,Z6050,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5391 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2289 u107 107) u124 124),Z6434,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3385,(R (R Z7145 u98 98) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u43 Z500 43),Z4927,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨Z1606,Z5709,Z1606,Z1606⟩,⟨Z2485,Z6727,Z2485,Z2485⟩,⟨Z3611,(R Z7412 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z749 71),(R Z5065 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1863,(R Z5827 u127 127),Z1863,Z1863⟩,⟨Z2680,(R Z6829 u28 28),Z2680,Z2680⟩,⟨Z3821,(R Z7588 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4310 u90 90) u127 127),(R Z7812 u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5286,Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R Z6138 u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6995 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6518,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3441,(R (R Z7194 u80 80) u98 98),Z3441,Z3441⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4951 u90 90) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1659,(R Z5734 u117 117),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6750,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R (R (R Z7461 u80 80) u98 98) u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),(R Z5128 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u117 117),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2743,(R Z6847 u28 28),Z2743,Z2743⟩,⟨Z3868,Z7623,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3974 u76 76),(R (R Z7705 u98 98) u99 99),(R u1 Z13 1)⟩,⟨Z887,(R (R Z5174 u84 84) u117 117),Z887,Z887⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R (R (R Z5869 u56 56) u117 117) u120 120) u124 124),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R Z2850 u56 56),Z6875,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4646 u127 127),Z7852,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R (R Z5309 u117 117) u127 127),Z1119,Z1119⟩,⟨(R u43 Z2194 43),(R Z6306 u80 80),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R Z3235 u64 64),(R Z7046 u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4877 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u43 Z2408 43),(R Z6618 u98 98),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3505,(R Z7258 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z5018 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1738,(R (R Z5765 u56 56) u120 120),Z1738,Z1738⟩,⟨(R Z2612 u98 98),(R Z6789 u80 80),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3735,Z7510,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4046 u76 76) u127 127),(R (R Z7745 u28 28) u98 98),(R u65 Z31 65)⟩,⟨(R u91 Z954 91),(R Z5200 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u71 Z2018 71),(R Z5998 u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z6892,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z295,(R (R (R Z4727 u56 56) u120 120) u127 127),Z295,Z295⟩,⟨(R u7 Z1146 7),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2249 43),Z6390,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3352,(R Z7097 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z462,(R Z4904 u84 84),Z462,Z462⟩,⟨Z1562,(R Z5686 u127 127),Z1562,Z1562⟩,⟨(R (R Z2453 u107 107) u127 127),Z6698,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3547,(R (R Z7300 u80 80) u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5044 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1828,(R (R (R Z5786 u56 56) u120 120) u124 124),Z1828,Z1828⟩,⟨Z2661,(R Z6810 u98 98),Z2661,Z2661⟩,⟨Z3783,(R Z7550 u99 99),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4186 u84 84) u127 127),(R Z7768 u28 28),(R u65 Z64 65)⟩,⟨(R Z996 u28 28),Z5261,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2077 u120 120),Z6066,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6944 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4768 u76 76) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1193,(R (R Z5395 u90 90) u124 124),Z1193,Z1193⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),Z6450,(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨Z3412,(R Z7153 u99 99),Z3412,Z3412⟩⟩,⟨⟨Z547,(R (R Z4934 u56 56) u120 120),Z547,Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5713 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6734,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3616,(R (R Z7427 u80 80) u99 99),Z3616,Z3616⟩⟩,⟨⟨Z768,(R (R Z5071 u84 84) u124 124),Z768,Z768⟩,⟨(R (R Z1867 u98 98) u99 99),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R Z2689 u56 56),Z6835,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3830,(R Z7592 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4501 u56 56) u120 120),(R Z7817 u98 98),Z161⟩,⟨Z1092,(R Z5290 u124 124),Z1092,Z1092⟩,⟨(R Z2131 u107 107),Z6151,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7002 u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5413 u90 90) u117 117) u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),(R (R Z6542 u28 28) u99 99),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3447,(R Z7199 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4999 u56 56) u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1703 65),Z5738,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),(R Z6756 u98 98),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3666,(R (R Z7466 u80 80) u98 98),Z3666,Z3666⟩⟩,⟨⟨(R u1 Z827 1),(R Z5142 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1924,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1924,Z1924⟩,⟨(R u62 Z2777 62),Z6854,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3876,(R Z7636 u99 99),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4002 u76 76),(R Z7713 u99 99),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5181 u84 84) u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z5875,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6880,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z268,(R Z4666 u124 124),Z268,Z268⟩,⟨Z1125,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1125,Z1125⟩,⟨(R u43 Z2207 43),(R Z6330 u80 80),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3318,(R Z7058 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4882 u76 76) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z5653,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨Z2415,(R Z6638 u99 99),Z2415,Z2415⟩,⟨Z3517,(R Z7268 u98 98),Z3517,Z3517⟩⟩,⟨⟨Z683,Z5030,Z683,Z683⟩,⟨(R u43 Z1779 43),Z5769,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2623,Z6794,Z2623,Z2623⟩,⟨Z3754,Z7518,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z35,Z4093,(R (R Z7749 u28 28) u99 99),Z35⟩,⟨Z971,(R (R (R Z5205 u56 56) u90 90) u120 120),Z971,Z971⟩,⟨Z2030,Z6014,Z2030,Z2030⟩,⟨(R u121 Z2949 121),Z6896,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4740 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R Z5375 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,Z6406,Z2254,Z2254⟩,⟨Z3359,(R (R Z7129 u28 28) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4913 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1579 u27 27) u29 29),Z5693,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨Z2463,Z6710,Z2463,Z2463⟩,⟨Z3564,(R Z7378 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5053 u117 117) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1832,(R Z5819 u117 117),Z1832,Z1832⟩,⟨(R Z2665 u99 99),Z6815,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3799,Z7564,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4242 u56 56) u120 120),(R Z7778 u99 99),(R Z87 u98 98)⟩,⟨Z1046,(R Z5266 u124 124),Z1046,Z1046⟩,⟨(R Z2081 u120 120),Z6098,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3020 57),(R Z6964 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4778 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1206 u56 56),(R (R Z5399 u90 90) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2316,Z6482,Z2316,Z2316⟩,⟨Z3422,Z7158,Z3422,Z3422⟩⟩,⟨⟨Z553,(R Z4941 u90 90),Z553,Z553⟩,⟨Z1639,Z5725,Z1639,Z1639⟩,⟨Z2507,(R Z6740 u98 98),Z2507,Z2507⟩,⟨Z3632,(R (R (R Z7445 u28 28) u80 80) u98 98),Z3632,Z3632⟩⟩,⟨⟨Z773,(R (R Z5081 u84 84) u90 90),Z773,Z773⟩,⟨Z1893,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1893,Z1893⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z6839 u28 28),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,⟨Z3858,(R Z7596 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4542 u56 56) u120 120),(R Z7827 u99 99),Z165⟩,⟨(R Z1101 u30 30),(R Z5294 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2151,Z6178,Z2151,Z2151⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7018 u99 99),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4851 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1372 91),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2358 62),(R Z6558 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3456,Z7213,Z3456,Z3456⟩⟩,⟨⟨Z632,Z5005,Z632,Z632⟩,⟨Z1714,(R Z5742 u127 127),Z1714,Z1714⟩,⟨Z2576,Z6760,Z2576,Z2576⟩,⟨Z3691,(R (R Z7471 u80 80) u99 99),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z849 65),(R Z5149 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1929,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1929,Z1929⟩,⟨(R u62 Z2790 62),(R Z6859 u98 98),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3880,(R Z7650 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4017 u76 76),Z7723,(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z5962,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2936 57),Z6884,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z287,(R (R Z4699 u56 56) u120 120),Z287,Z287⟩,⟨Z1129,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1129,Z1129⟩,⟨(R u43 Z2214 43),Z6350,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3326,(R (R Z7075 u80 80) u99 99),Z3326,Z3326⟩⟩,⟨⟨Z450,(R (R Z4888 u76 76) u127 127),Z450,Z450⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5661 u124 124),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2425,Z6666,Z2425,Z2425⟩,⟨Z3525,(R Z7274 u99 99),Z3525,Z3525⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5035 u127 127),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1820,(R Z5775 u117 117),Z1820,Z1820⟩,⟨Z2640,(R Z6799 u99 99),Z2640,Z2640⟩,⟨Z3762,(R Z7525 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4112 u56 56) u120 120),(R (R Z7753 u28 28) u99 99),(R u1 Z39 1)⟩,⟨Z977,(R Z5243 u117 117),Z977,Z977⟩,⟨(R Z2055 u56 56),Z6029,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2956 121),Z6900,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2259,(R Z6418 u98 98),Z2259,Z2259⟩,⟨Z3378,(R Z7133 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4919 u84 84) u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1584 91),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2477 u64 64),Z6719,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3570,(R (R Z7401 u28 28) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5057 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1837,Z5823,Z1837,Z1837⟩,⟨Z2670,(R Z6821 u98 98),Z2670,Z2670⟩,⟨Z3806,(R Z7578 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4282 u90 90),(R (R Z7801 u98 98) u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1060 93),(R Z5273 u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 Z2089 57),Z6118,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6990,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z334,(R (R Z4791 u76 76) u90 90),Z334,Z334⟩,⟨(R Z1229 u84 84),(R (R Z5404 u90 90) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2321,Z6498,Z2321,Z2321⟩,⟨Z3428,Z7170,Z3428,Z3428⟩⟩,⟨⟨Z561,(R Z4946 u90 90),Z561,Z561⟩,⟨Z1654,(R (R Z5729 u56 56) u120 120),Z1654,Z1654⟩,⟨(R u57 Z2516 57),Z6745,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3642,(R (R Z7451 u28 28) u80 80),Z3642,Z3642⟩⟩,⟨⟨Z779,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z779,Z779⟩,⟨Z1899,(R Z5841 u124 124),Z1899,Z1899⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z6843 u28 28),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩,⟨Z3862,(R Z7613 u99 99),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4550 u127 127),(R Z7832 u99 99),(R (R Z191 u76 76) u84 84)⟩,⟨Z1106,Z5298,Z1106,Z1106⟩,⟨Z2160,(R Z6202 u98 98),Z2160,Z2160⟩,⟨(R u126 Z3204 126),Z7034,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4858 u76 76) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1384 91),(R Z5607 u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u62 Z2365 62),(R Z6574 u99 99),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3471,(R Z7220 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z5009 u56 56) u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1723,(R (R Z5749 u117 117) u127 127),Z1723,Z1723⟩,⟨Z2585,Z6773,Z2585,Z2585⟩,⟨Z3708,(R Z7486 u80 80),Z3708,Z3708⟩⟩,⟨⟨Z864,(R (R Z5155 u84 84) u124 124),Z864,Z864⟩,⟨Z1937,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1937,Z1937⟩,⟨(R u126 Z2818 126),(R Z6864 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3884,(R (R Z7690 u28 28) u99 99),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3903 u84 84),(R Z7695 u28 28),(R u1 Z6 1)⟩,⟨Z879,(R (R Z5168 u84 84) u117 117),Z879,Z879⟩,⟨Z1966,(R (R (R Z5866 u56 56) u120 120) u124 124),Z1966,Z1966⟩,⟨Z2840,Z6870,Z2840,Z2840⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4638 u56 56) u120 120),Z7848,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R Z5304 u56 56) u120 120),Z1114,Z1114⟩,⟨(R Z2186 u98 98),(R Z6266 u99 99),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z3232 u64 64),Z7042,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4866 u76 76) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5635 u56 56) u120 120),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2404,(R Z6606 u98 98),Z2404,Z2404⟩,⟨Z3500,(R Z7253 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z657,Z5015,Z657,Z657⟩,⟨Z1734,Z5762,Z1734,Z1734⟩,⟨Z2608,(R (R Z6785 u80 80) u98 98),Z2608,Z2608⟩,⟨Z3719,Z7499,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4039 u56 56) u76 76) u120 120),(R (R Z7742 u28 28) u98 98),(R u65 Z27 65)⟩,⟨(R Z941 u27 27),(R (R (R Z5192 u84 84) u124 124) u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u71 Z2007 71),Z5986,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2942 57),Z6889,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z292,(R (R (R Z4723 u56 56) u120 120) u124 124),Z292,Z292⟩,⟨(R u7 Z1141 7),(R Z5367 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2246 43),(R Z6374 u99 99),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3337,Z7084,Z3337,Z3337⟩⟩,⟨⟨Z459,(R (R (R (R Z4901 u56 56) u76 76) u120 120) u124 124),Z459,Z459⟩,⟨(R u126 Z1542 126),(R Z5671 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6686,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3534,Z7290,Z3534,Z3534⟩⟩,⟨⟨Z705,(R Z5041 u127 127),Z705,Z705⟩,⟨Z1825,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1825,Z1825⟩,⟨Z2652,Z6806,Z2652,Z2652⟩,⟨Z3778,(R Z7545 u98 98),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7764 u28 28),(R u1 Z45 1)⟩,⟨Z989,(R Z5257 u127 127),Z989,Z989⟩,⟨Z2069,Z6058,Z2069,Z2069⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6925 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4761 u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5392 u90 90),Z1182,Z1182⟩,⟨(R (R Z2290 u76 76) u107 107),Z6438,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3386,(R Z7147 u98 98),Z3386,Z3386⟩⟩,⟨⟨(R Z514 u27 27),Z4929,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1614,Z5710,Z1614,Z1614⟩,⟨Z2486,Z6728,Z2486,Z2486⟩,⟨Z3613,(R (R Z7413 u28 28) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R Z5066 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1864,(R Z5828 u117 117),Z1864,Z1864⟩,⟨Z2681,(R Z6831 u98 98),Z2681,Z2681⟩,⟨Z3823,(R (R Z7589 u28 28) u98 98),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,(R Z4462 u124 124),(R Z7813 u98 98),Z141⟩,⟨Z1082,Z5287,Z1082,Z1082⟩,⟨(R u121 Z2119 121),(R Z6142 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6996 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5410 u90 90) u124 124),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6526,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3443,(R (R Z7195 u80 80) u99 99),Z3443,Z3443⟩⟩,⟨⟨Z599,(R (R Z4988 u56 56) u120 120),Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R Z5735 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6751,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,(R (R Z7463 u80 80) u98 98),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u117 117),(R (R Z5848 u117 117) u124 124),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2744,(R Z6848 u98 98),Z2744,Z2744⟩,⟨Z3873,Z7627,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3978 u76 76) u84 84),(R Z7707 u98 98),(R u1 Z14 1)⟩,⟨Z897,(R (R (R Z5175 u56 56) u84 84) u120 120),Z897,Z897⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6876,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4651,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R (R (R Z5310 u56 56) u120 120) u124 124),Z1121,Z1121⟩,⟨(R u43 Z2196 43),(R (R Z6310 u28 28) u80 80),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3306 126),Z7048,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4879 u76 76) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1476 93),(R (R (R Z5650 u56 56) u120 120) u124 124),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2409,(R Z6622 u98 98),Z2409,Z2409⟩,⟨Z3508,Z7263,Z3508,Z3508⟩⟩,⟨⟨(R Z676 u30 30),(R Z5019 u124 124),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u43 Z1767 43),(R Z5766 u124 124),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2613,(R Z6790 u80 80),Z2613,Z2613⟩,⟨Z3737,(R Z7512 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4054,(R (R Z7746 u28 28) u98 98),(R u65 Z32 65)⟩,⟨(R u91 Z958 91),(R Z5201 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2019 71),(R Z6002 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),(R Z6893 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z296,(R (R (R Z4728 u56 56) u120 120) u127 127),Z296,Z296⟩,⟨(R u7 Z1148 7),(R (R Z5371 u90 90) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2250 43),Z6394,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3353,(R Z7100 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z464,(R (R Z4905 u84 84) u90 90),Z464,Z464⟩,⟨Z1563,(R (R Z5690 u56 56) u120 120),Z1563,Z1563⟩,⟨Z2454,Z6702,Z2454,Z2454⟩,⟨Z3550,(R Z7322 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z714 7),(R Z5047 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1829,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1829,Z1829⟩,⟨(R Z2662 u99 99),(R Z6811 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3787,(R Z7551 u99 99),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4206,(R (R Z7769 u98 98) u99 99),(R u65 Z66 65)⟩,⟨Z1023,Z5262,Z1023,Z1023⟩,⟨Z2078,(R Z6074 u99 99),Z2078,Z2078⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6957,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4771 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1196,(R (R Z5396 u90 90) u127 127),Z1196,Z1196⟩,⟨Z2295,(R Z6462 u98 98),Z2295,Z2295⟩,⟨Z3413,(R Z7154 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z548,(R Z4935 u124 124),Z548,Z548⟩,⟨Z1633,(R (R Z5714 u56 56) u120 120),Z1633,Z1633⟩,⟨(R (R Z2503 u80 80) u110 110),Z6735,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3618,(R (R Z7434 u28 28) u80 80),Z3618,Z3618⟩⟩,⟨⟨Z770,(R (R Z5072 u84 84) u127 127),Z770,Z770⟩,⟨(R (R Z1868 u98 98) u99 99),(R (R Z5833 u117 117) u124 124),(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R Z2691 u56 56),Z6836,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3833,(R Z7593 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4502 u56 56) u120 120),(R Z7823 u99 99),Z162⟩,⟨Z1095,(R Z5291 u127 127),Z1095,Z1095⟩,⟨Z2136,Z6154,Z2136,Z2136⟩,⟨(R u62 Z3181 62),(R (R Z7009 u98 98) u99 99),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4847 u76 76) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),(R Z6546 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3449,(R Z7200 u80 80),Z3449,Z3449⟩⟩,⟨⟨(R u93 Z628 93),(R Z5001 u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1704 65),(R Z5739 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z6757 u99 99),Z2560,Z2560⟩,⟨Z3670,(R (R Z7468 u80 80) u99 99),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5144 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,(R (R Z5852 u124 124) u127 127),Z1925,Z1925⟩,⟨(R u62 Z2780 62),(R (R Z6856 u98 98) u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3877,Z7641,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4003 u76 76),(R Z7714 u99 99),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R Z5182 u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),Z5899,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6881,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z269,(R Z4670 u127 127),Z269,Z269⟩,⟨Z1126,(R (R Z5351 u90 90) u127 127),Z1126,Z1126⟩,⟨(R u43 Z2209 43),(R Z6334 u80 80),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3319,(R Z7068 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z436 u89 89),(R Z4883 u76 76),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),Z5656,(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨Z2417,(R Z6642 u99 99),Z2417,Z2417⟩,⟨Z3519,(R Z7269 u98 98),Z3519,Z3519⟩⟩,⟨⟨Z684,(R Z5032 u117 117),Z684,Z684⟩,⟨Z1788,(R (R Z5771 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2632,Z6795,Z2632,Z2632⟩,⟨Z3756,Z7520,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4109 u56 56) u120 120),(R (R Z7750 u28 28) u99 99),(R u1 Z36 1)⟩,⟨Z973,(R (R Z5206 u90 90) u124 124),Z973,Z973⟩,⟨Z2041,Z6018,Z2041,Z2041⟩,⟨(R u121 Z2951 121),Z6897,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4741 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R Z5376 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2255,(R Z6409 u28 28),Z2255,Z2255⟩,⟨Z3372,(R (R Z7130 u28 28) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R Z488 u76 76),(R Z4914 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5695 u56 56) u120 120),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2469,Z6713,Z2469,Z2469⟩,⟨Z3566,(R Z7379 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5054 u56 56) u120 120) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1833,(R (R Z5820 u56 56) u120 120),Z1833,Z1833⟩,⟨Z2666,Z6816,Z2666,Z2666⟩,⟨Z3801,Z7565,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4244 u56 56) u120 120),(R (R Z7798 u98 98) u99 99),Z88⟩,⟨(R Z1047 u29 29),(R Z5267 u127 127),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2082 u120 120),Z6102,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6980,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2318,Z6486,Z2318,Z2318⟩,⟨Z3424,Z7167,Z3424,Z3424⟩⟩,⟨⟨Z555,(R Z4942 u90 90),Z555,Z555⟩,⟨Z1641,Z5726,Z1641,Z1641⟩,⟨(R u57 Z2509 57),(R Z6741 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3633,Z3633⟩⟩,⟨⟨Z774,(R (R Z5082 u84 84) u90 90),Z774,Z774⟩,⟨Z1894,(R (R Z5837 u124 124) u127 127),Z1894,Z1894⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6840 u28 28) u98 98),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3859,(R (R Z7605 u98 98) u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4543 u56 56) u120 120),(R Z7828 u99 99),Z166⟩,⟨(R Z1102 u30 30),(R (R Z5295 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2154,Z6182,Z2154,Z2154⟩,⟨(R u126 Z3200 126),(R Z7019 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4852 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1373 91),(R (R Z5595 u56 56) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2360 62),(R Z6562 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3458,Z7214,Z3458,Z3458⟩⟩,⟨⟨(R u93 Z635 93),Z5006,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1715,(R (R Z5744 u56 56) u120 120),Z1715,Z1715⟩,⟨Z2579,Z6761,Z2579,Z2579⟩,⟨Z3692,(R (R Z7472 u80 80) u99 99),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z853 65),(R Z5150 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R (R Z5858 u117 117) u124 124),Z1931,Z1931⟩,⟨(R u62 Z2792 62),(R Z6860 u98 98),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3881,(R Z7668 u99 99),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4022 u76 76),Z7727,(R u65 Z22 65)⟩,⟨Z917,(R (R (R Z5188 u84 84) u117 117) u124 124),Z917,Z917⟩,⟨(R u7 Z1993 7),(R Z5970 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),Z6885,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z288,(R Z4706 u127 127),Z288,Z288⟩,⟨(R u7 Z1132 7),(R (R Z5362 u90 90) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z6358,Z2242,Z2242⟩,⟨Z3327,(R Z7077 u80 80),Z3327,Z3327⟩⟩,⟨⟨Z452,(R (R (R Z4891 u56 56) u76 76) u120 120),Z452,Z452⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5664,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2429,Z6669,Z2429,Z2429⟩,⟨Z3527,(R Z7275 u99 99),Z3527,Z3527⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5036,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1821,(R (R Z5776 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2643,Z6802,Z2643,Z2643⟩,⟨Z3763,(R Z7527 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4118 u127 127),(R Z7754 u28 28),(R u1 Z40 1)⟩,⟨Z980,(R (R Z5244 u56 56) u120 120),Z980,Z980⟩,⟨Z2057,Z6030,Z2057,Z2057⟩,⟨(R u121 Z2961 121),(R Z6909 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4749 u76 76) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z5380 u90 90) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2261,(R Z6422 u99 99),Z2261,Z2261⟩,⟨Z3380,(R Z7135 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4921 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1585 91),(R (R (R Z5705 u56 56) u120 120) u124 124),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2478 u64 64),(R Z6723 u98 98),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3606,(R (R Z7404 u80 80) u99 99),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z745 71),(R Z5060 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1838,(R Z5824 u117 117),Z1838,Z1838⟩,⟨Z2674,(R Z6822 u99 99),Z2674,Z2674⟩,⟨Z3808,(R Z7581 u99 99),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7808 u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5274 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6126,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6991,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4793 u76 76) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2332,(R Z6502 u98 98),Z2332,Z2332⟩,⟨Z3430,(R Z7180 u98 98),Z3430,Z3430⟩⟩,⟨⟨Z564,(R Z4947 u90 90),Z564,Z564⟩,⟨(R Z1655 u80 80),(R Z5730 u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2518 57),Z6746,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R (R Z7452 u28 28) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z780,(R (R (R Z5086 u84 84) u90 90) u124 124),Z780,Z780⟩,⟨Z1902,(R (R Z5844 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2735,(R Z6844 u28 28),Z2735,Z2735⟩,⟨Z3863,(R Z7614 u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4579 u56 56) u120 120),Z7837,(R (R Z192 u76 76) u84 84)⟩,⟨Z1108,(R Z5299 u117 117),Z1108,Z1108⟩,⟨Z2161,(R Z6206 u99 99),Z2161,Z2161⟩,⟨(R u126 Z3206 126),Z7035,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4860 u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u91 Z1386 91),(R (R Z5614 u56 56) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u62 Z2367 62),Z6582,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3472,Z7237,Z3472,Z3472⟩⟩,⟨⟨Z647,(R Z5010 u124 124),Z647,Z647⟩,⟨Z1724,(R (R (R Z5750 u56 56) u120 120) u124 124),Z1724,Z1724⟩,⟨Z2586,(R Z6779 u80 80),Z2586,Z2586⟩,⟨Z3710,(R Z7487 u80 80),Z3710,Z3710⟩⟩,⟨⟨Z868,(R (R Z5156 u84 84) u127 127),Z868,Z868⟩,⟨Z1942,(R (R Z5862 u124 124) u127 127),Z1942,Z1942⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6865 u99 99),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3886,(R Z7691 u28 28),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3931,(R Z7696 u28 28),(R u1 Z7 1)⟩,⟨Z882,(R (R (R Z5169 u56 56) u84 84) u120 120),Z882,Z882⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z2842,Z6871,Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4639 u56 56) u120 120),Z7849,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1115,Z1115⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z6294 u80 80),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R Z3233 u64 64),(R Z7043 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4867 u76 76) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5639 u117 117),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u43 Z2406 43),(R Z6610 u98 98),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3501,(R Z7255 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z663,Z5016,Z663,Z663⟩,⟨Z1735,Z5763,Z1735,Z1735⟩,⟨(R Z2610 u98 98),(R (R Z6786 u80 80) u99 99),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3722,Z7500,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4040 u56 56) u76 76) u120 120),(R (R Z7743 u28 28) u98 98),(R u65 Z28 65)⟩,⟨(R Z942 u27 27),(R Z5197 u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u71 Z2012 71),(R Z5990 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2943 57),Z6890,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z293,(R (R (R Z4724 u56 56) u120 120) u124 124),Z293,Z293⟩,⟨(R u7 Z1143 7),(R Z5368 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2247 43),Z6378,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3341,(R Z7085 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z460,(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),Z460,Z460⟩,⟨(R u126 Z1546 126),Z5680,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2451 u127 127),Z6690,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3545,Z7291,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z707 7),Z5042,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1826,(R (R Z5784 u117 117) u124 124),Z1826,Z1826⟩,⟨Z2657,Z6807,Z2657,Z2657⟩,⟨Z3780,(R Z7547 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7766 u28 28),(R u65 Z62 65)⟩,⟨(R Z992 u28 28),Z5258,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2071,(R Z6062 u28 28),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6936 u28 28) u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4762 u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1184,(R (R Z5393 u90 90) u117 117),Z1184,Z1184⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z6442,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨Z3388,(R Z7148 u98 98),Z3388,Z3388⟩⟩,⟨⟨(R u91 Z531 91),Z4931,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5711,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6731,Z2488,Z2488⟩,⟨Z3614,(R (R Z7416 u80 80) u99 99),Z3614,Z3614⟩⟩,⟨⟨Z761,(R Z5067 u84 84),Z761,Z761⟩,⟨(R (R Z1865 u98 98) u99 99),(R (R Z5829 u56 56) u120 120),(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨Z2682,(R Z6832 u99 99),Z2682,Z2682⟩,⟨Z3824,(R (R Z7590 u28 28) u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z156,(R Z4466 u127 127),(R Z7814 u98 98),Z156⟩,⟨Z1088,(R Z5288 u117 117),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z6149,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6998 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4839 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),(R (R Z5411 u90 90) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6530,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3445,(R Z7197 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R Z620 u29 29),Z4994,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1666 1),(R Z5736 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6753,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R (R Z7464 u80 80) u98 98),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),(R Z5138 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u117 117),(R (R Z5849 u117 117) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2745,(R Z6849 u99 99),Z2745,Z2745⟩,⟨Z3874,Z7631,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3982 u76 76),(R Z7708 u98 98),(R u1 Z15 1)⟩,⟨Z909,(R (R Z5176 u84 84) u124 124),Z909,Z909⟩,⟨Z1977,(R (R (R Z5871 u117 117) u124 124) u127 127),Z1977,Z1977⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6878,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z247,(R Z4659 u117 117),Z247,Z247⟩,⟨Z1123,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1123,Z1123⟩,⟨(R u43 Z2198 43),(R (R Z6318 u80 80) u98 98),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7049,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1481 93),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2411,(R Z6626 u98 98),Z2411,Z2411⟩,⟨Z3512,(R (R Z7265 u98 98) u99 99),Z3512,Z3512⟩⟩,⟨⟨(R Z677 u30 30),(R Z5020 u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u43 Z1770 43),(R Z5767 u127 127),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2619,(R Z6791 u80 80),Z2619,Z2619⟩,⟨Z3738,(R Z7514 u98 98),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4058 u90 90),(R (R Z7747 u28 28) u98 98),(R u65 Z33 65)⟩,⟨(R u91 Z961 91),(R Z5202 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2023 71),Z6006,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),(R Z6894 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z298,(R (R Z4730 u124 124) u127 127),Z298,Z298⟩,⟨(R u7 Z1149 7),(R (R Z5372 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2251 43),Z6397,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3355,Z7102,Z3355,Z3355⟩⟩,⟨⟨Z473,(R Z4910 u84 84),Z473,Z473⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z5691 u124 124),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨Z2459,Z6705,Z2459,Z2459⟩,⟨Z3551,(R (R Z7354 u28 28) u98 98),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5048 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1830,(R (R Z5788 u124 124) u127 127),Z1830,Z1830⟩,⟨(R Z2663 u99 99),Z6813,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3789,Z7561,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4227,(R Z7772 u98 98),(R u65 Z67 65)⟩,⟨Z1030,(R Z5264 u117 117),Z1030,Z1030⟩,⟨(R Z2079 u120 120),Z6086,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3018,Z6958,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z328 71),(R Z4772 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,(R Z5397 u90 90),Z1203,Z1203⟩,⟨Z2297,(R Z6466 u99 99),Z2297,Z2297⟩,⟨Z3415,(R Z7155 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z550,(R Z4936 u127 127),Z550,Z550⟩,⟨Z1634,(R Z5715 u124 124),Z1634,Z1634⟩,⟨(R (R Z2504 u80 80) u110 110),Z6737,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3619,(R (R Z7437 u80 80) u99 99),Z3619,Z3619⟩⟩,⟨⟨Z771,(R (R Z5077 u84 84) u90 90),Z771,Z771⟩,⟨Z1871,(R (R Z5834 u117 117) u127 127),Z1871,Z1871⟩,⟨Z2695,Z6837,Z2695,Z2695⟩,⟨Z3835,(R Z7594 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4503 u56 56) u120 120),(R Z7824 u99 99),Z163⟩,⟨(R Z1098 u30 30),Z5292,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2147,Z6162,Z2147,Z2147⟩,⟨(R u62 Z3182 62),(R Z7015 u98 98),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4848 u76 76) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1312 u28 28),(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2354 62),(R Z6550 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3452,(R Z7207 u98 98),Z3452,Z3452⟩⟩,⟨⟨Z629,Z5002,Z629,Z629⟩,⟨(R (R Z1706 u98 98) u99 99),(R (R Z5740 u56 56) u120 120),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2572,Z6758,Z2572,Z2572⟩,⟨Z3689,(R (R Z7469 u80 80) u99 99),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1927,(R (R Z5854 u56 56) u120 120),Z1927,Z1927⟩,⟨(R u62 Z2781 62),(R Z6857 u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3878,(R (R Z7644 u28 28) u98 98),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4004 u76 76),(R Z7715 u99 99),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z5954,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6882,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z270,(R (R Z4681 u56 56) u120 120),Z270,Z270⟩,⟨Z1127,(R Z5352 u90 90),Z1127,Z1127⟩,⟨(R u43 Z2210 43),(R Z6338 u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3321,(R (R Z7072 u28 28) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z440,(R (R (R Z4886 u56 56) u76 76) u120 120),Z440,Z440⟩,⟨(R (R u93 Z1497 93) u125 125),Z5657,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u43 Z2418 43),(R Z6646 u99 99),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3521,(R Z7270 u98 98),Z3521,Z3521⟩⟩,⟨⟨Z686,(R (R Z5033 u56 56) u120 120),Z686,Z686⟩,⟨Z1818,(R Z5772 u124 124),Z1818,Z1818⟩,⟨Z2634,(R Z6796 u28 28),Z2634,Z2634⟩,⟨Z3759,Z7521,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4110 u56 56) u120 120),(R (R Z7751 u28 28) u99 99),(R u1 Z37 1)⟩,⟨Z974,(R (R Z5207 u90 90) u127 127),Z974,Z974⟩,⟨Z2052,Z6022,Z2052,Z2052⟩,⟨(R u121 Z2952 121),Z6898,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4745 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z5377 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2256,(R Z6410 u28 28),Z2256,Z2256⟩,⟨Z3373,(R Z7131 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4915 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1581 93),(R Z5696 u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2472,Z6714,Z2472,Z2472⟩,⟨Z3568,(R Z7398 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1834,(R Z5821 u124 124),Z1834,Z1834⟩,⟨Z2668,Z6817,Z2668,Z2668⟩,⟨Z3803,Z7566,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4266 u90 90),(R (R Z7799 u98 98) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1051 93),Z5269,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2083,(R Z6110 u80 80),Z2083,Z2083⟩,⟨(R u57 Z3029 57),(R Z6984 u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4788 u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,(R (R Z5401 u90 90) u124 124),Z1210,Z1210⟩,⟨Z2319,Z6490,Z2319,Z2319⟩,⟨Z3425,Z7168,Z3425,Z3425⟩⟩,⟨⟨Z557,(R Z4944 u90 90),Z557,Z557⟩,⟨Z1643,Z5727,Z1643,Z1643⟩,⟨(R u57 Z2512 57),Z6743,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,(R (R Z7449 u28 28) u80 80),Z3635,Z3635⟩⟩,⟨⟨Z776,(R (R Z5083 u84 84) u90 90),Z776,Z776⟩,⟨Z1897,(R Z5839 u117 117),Z1897,Z1897⟩,⟨(R (R Z2716 u84 84) u124 124),(R (R Z6841 u28 28) u99 99),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z3860,(R Z7608 u98 98),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4544 u56 56) u120 120),(R Z7829 u99 99),(R (R Z188 u76 76) u84 84)⟩,⟨Z1103,(R Z5296 u124 124),Z1103,Z1103⟩,⟨Z2157,Z6190,Z2157,Z2157⟩,⟨(R u126 Z3201 126),(R Z7020 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4855 u76 76) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1374 91),(R Z5604 u117 117),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u62 Z2362 62),(R Z6566 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3469,(R Z7217 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u93 Z637 93),Z5007,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1718,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1718,Z1718⟩,⟨Z2581,Z6762,Z2581,Z2581⟩,⟨Z3696,(R (R Z7473 u80 80) u99 99),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z856 65),(R Z5151 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1935,(R (R Z5859 u117 117) u127 127),Z1935,Z1935⟩,⟨(R u126 Z2815 126),(R Z6861 u98 98),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3882,Z7687,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4030 u76 76),Z7731,(R u65 Z23 65)⟩,⟨Z921,(R (R (R Z5189 u84 84) u117 117) u127 127),Z921,Z921⟩,⟨(R u7 Z1995 7),Z5974,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R Z6886 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z289,(R (R (R Z4711 u56 56) u117 117) u120 120),Z289,Z289⟩,⟨(R u7 Z1135 7),(R Z5363 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2243 43),(R Z6362 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3328,(R Z7078 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z453,(R (R (R Z4895 u56 56) u76 76) u120 120),Z453,Z453⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5665,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2431,Z6674,Z2431,Z2431⟩,⟨Z3528,(R Z7276 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5038 u117 117),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1822,(R Z5777 u124 124),Z1822,Z1822⟩,⟨Z2644,Z6803,Z2644,Z2644⟩,⟨Z3764,(R Z7528 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4122 u84 84),(R Z7757 u28 28),(R u1 Z41 1)⟩,⟨Z982,Z5250,Z982,Z982⟩,⟨Z2058,Z6031,Z2058,Z2058⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),(R Z6910 u99 99),(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4750 u76 76) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z5381 u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2262,Z6426,Z2262,Z2262⟩,⟨Z3382,(R Z7136 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z493,Z4925,Z493,Z493⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R Z2479 u64 64),(R Z6724 u99 99),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3609,(R Z7408 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z746 71),(R Z5062 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1861,(R (R Z5825 u56 56) u120 120),Z1861,Z1861⟩,⟨Z2675,Z6825,Z2675,Z2675⟩,⟨Z3809,Z7586,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7809 u98 98),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5276 u127 127),Z1076,Z1076⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6130 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R Z3092 u64 64),(R (R Z6993 u28 28) u98 98),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5406 u90 90) u124 124),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2334,(R Z6506 u99 99),Z2334,Z2334⟩,⟨Z3434,(R Z7181 u99 99),Z3434,Z3434⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1656 u80 80),(R Z5731 u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2521 57),Z6748,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3645,(R (R Z7454 u80 80) u99 99),Z3645,Z3645⟩⟩,⟨⟨Z783,(R (R (R Z5087 u84 84) u90 90) u127 127),Z783,Z783⟩,⟨Z1908,(R Z5845 u124 124),Z1908,Z1908⟩,⟨Z2740,(R Z6845 u28 28),Z2740,Z2740⟩,⟨Z3864,(R Z7615 u99 99),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4580 u56 56) u120 120),Z7841,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,(R (R Z5300 u56 56) u120 120),Z1109,Z1109⟩,⟨Z2162,Z6214,Z2162,Z2162⟩,⟨(R u126 Z3208 126),Z7036,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z387,(R Z4862 u76 76),Z387,Z387⟩,⟨(R u91 Z1387 91),(R Z5628 u117 117),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u62 Z2368 62),Z6586,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3489,(R Z7240 u98 98),Z3489,Z3489⟩⟩,⟨⟨Z652,(R Z5011 u127 127),Z652,Z652⟩,⟨Z1726,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1726,Z1726⟩,⟨Z2590,(R Z6780 u80 80),Z2590,Z2590⟩,⟨Z3713,Z7490,Z3713,Z3713⟩⟩,⟨⟨Z873,(R Z5165 u84 84),Z873,Z873⟩,⟨Z1953,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1953,Z1953⟩,⟨Z2825,(R Z6866 u99 99),Z2825,Z2825⟩,⟨(R Z3895 u76 76),(R Z7692 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35492 ok35492)
