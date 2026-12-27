import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s29109 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123158188318816) (lf 90117) (lf 90117)) (node (lf 837764100167843978) (lf 1026940573351444570) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119860928987282) (lf 1026940570264436826) (lf 119860928987282) (lf 119860928987282)) (node (lf 69826975227999) (lf 882806691967041556) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 112711552835717) (lf 1026906483658555416) (lf 112711552835717) (lf 112711552835717)) (node (lf 9224218816401005428890) (lf 119853881704500) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025179297) (lf 138001058545686) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522869) (lf 999890387479543840) (lf 3522869) (lf 3522869))) (node (node (lf 18143619768341) (lf 1117004865827602456) (lf 18143619768341) (lf 18143619768341)) (node (lf 8412634141899923931268) (lf 136352327729236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 138002266636362) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359079) (lf 118760544862278) (lf 3359079) (lf 3359079))) (node (node (lf 10805829783) (lf 7527172387765978988572) (lf 10805829783) (lf 10805829783)) (node (lf 130305886871693) (lf 8412697194487219961932) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056419) (lf 118761215451216) (lf 2056419) (lf 2056419)) (lf 136347495104523))) (node (node (node (lf 1335431) (lf 5772050443) (lf 1335431) (lf 1335431)) (node (lf 12819226791) (lf 1116994970222805044) (lf 12819226791) (lf 12819226791)) (node (lf 136354476007624) (lf 1035953267077333092) (lf 136354476007624) (lf 136354476007624)) (node (lf 3252619) (lf 999917874464931860) (lf 3252619) (lf 3252619))) (node (node (lf 1695879) (lf 12885327896) (lf 1695879) (lf 1695879)) (node (lf 106115691405471) (lf 1035933479894564922) (lf 106115691405471) (lf 106115691405471)) (node (lf 9445746396616225063072) (lf 137999850618906) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3162439) (lf 107764488896580) (lf 3162439) (lf 3162439))) (node (node (lf 120407060603027) (lf 1026940568519524376) (lf 120407060603027) (lf 120407060603027)) (node (lf 1035937878814244998) (lf 125357211500644) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13355992209000575549514) (lf 1130517867088445482) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3359091) (lf 972885284402790462) (lf 3359091) (lf 3359091))) (node (node (lf 1297089471455674392) (lf 9150566931048665137180) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 5436465223) (lf 136347495612500) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 138004683096174) (lf 8121147479) (lf 8121147479)) (lf 1116978477548142603))) (node (node (node (lf 10000375941) (lf 1008926169741606923) (lf 10000375941) (lf 10000375941)) (node (lf 12819308695) (lf 981894675969933364) (lf 12819308695) (lf 12819308695)) (node (lf 9224371956382669815962) (lf 134701315620876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 999890386808455190) (lf 3260687) (lf 3260687))) (node (node (lf 5570256915) (lf 102260353220632) (lf 5570256915) (lf 5570256915)) (node (lf 1153027620096901280) (lf 1035930175722405946) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 195720855199812) (lf 138001058627616) (lf 195720855199812) (lf 195720855199812)) (node (lf 3260753) (lf 108864000540742) (lf 3260753) (lf 3260753))) (node (node (lf 1279038238836817932) (lf 105564660269084) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128107668906181) (lf 1117002666804412488) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438324303) (lf 138004682702958) (lf 69826438324303) (lf 69826438324303)) (node (lf 3416479) (lf 1071975471858434118) (lf 3416479) (lf 3416479))) (node (node (lf 11476967587) (lf 11543593012) (lf 11476967587) (lf 11476967587)) (node (lf 14966972615) (lf 126450951569492) (lf 14966972615) (lf 14966972615)) (node (lf 141303956185305) (lf 8781316788803793485836) (lf 141303956185305) (lf 141303956185305)) (lf 102258474123275))) (node (node (node (lf 614411) (lf 125352782102539) (lf 614411) (lf 614411)) (node (lf 16644571321) (lf 123151745450036) (lf 16644571321) (lf 16644571321)) (node (lf 123710025195727) (lf 101165002874900) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375389) (lf 127557845565462) (lf 3375389) (lf 3375389))) (node (node (lf 83417800140907063963435012) (lf 12885770264) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1613893) (lf 1035937878343729224) (lf 1613893) (lf 1613893)) (node (lf 1612353545167495266) (lf 16443572388) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3539291) (lf 122060287557726) (lf 3539291) (lf 3539291))) (node (node (lf 8117414157133615939732) (lf 85769020932124) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 927853687049044106) (lf 1035937872572366920) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007715) (lf 1103496271203270726) (lf 1007715) (lf 1007715)) (lf 9060122648)) (node (node (lf 125355869642884) (lf 109962706206792) (lf 125355869642884) (lf 125355869642884)) (node (lf 123709085524113) (lf 1035953265466703958) (lf 123709085524113) (lf 123709085524113)) (node (lf 25502367860) (lf 1044917586854330388) (lf 25502367860) (lf 25502367860)) (lf 136348770959412)))) (node (node (node (node (lf 548875) (lf 12886007934) (lf 548875) (lf 548875)) (node (lf 130303739125901) (lf 123156845903968) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531287650685190164) (lf 1117012562409242714) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 14093884496544902529118) (lf 118759605043220) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7527046280383705464964) (lf 85770362912792) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685107357) (lf 1035951066443415604) (lf 12685107357) (lf 12685107357)) (node (lf 123709890961617) (lf 1130514567211335702) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473723) (lf 127555698163744) (lf 3473723) (lf 3473723))) (node (node (lf 1261025489527685140) (lf 125351037141016) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1630279) (lf 126456722931798) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 16846094502) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359083) (lf 936859785516154954) (lf 3359083) (lf 3359083))) (node (node (lf 12819095707) (lf 918820091528314908) (lf 12819095707) (lf 12819095707)) (node (lf 121510062301325) (lf 9150593979034708475980) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 138004280246352) (lf 1859763) (lf 1859763)) (lf 85765396856843))) (node (node (node (lf 1597579) (lf 136348502523988) (lf 1597579) (lf 1597579)) (node (lf 3959857203) (lf 12885590068) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844703002698) (lf 1117019159479009382) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178761) (lf 7305604289999667413014) (lf 3178761) (lf 3178761))) (node (node (lf 7600842271574581133446) (lf 5771788312) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819325087) (lf 7527172404258653405242) (lf 12819325087) (lf 12819325087)) (node (lf 7181492323) (lf 1130511268944838682) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 122058140057694) (lf 3342663) (lf 3342663))) (node (node (lf 6862900449933387776138) (lf 1035951066443415576) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 44535120453701) (lf 136352327729258) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176132714901618730) (lf 138001461477438) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3252619) (lf 1044946177378304068) (lf 3252619) (lf 3252619))) (node (node (lf 106113677893777) (lf 9150620974244193681436) (lf 106113677893777) (lf 106113677893777)) (node (lf 6375989323) (lf 1035947767908483156) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 738671712144621580) (lf 16712130791) (lf 16712130791)) (lf 11543150603))) (node (node (node (lf 13221666949) (lf 119855223881739) (lf 13221666949) (lf 13221666949)) (node (lf 12819259559) (lf 1117002666804314164) (lf 12819259559) (lf 12819259559)) (node (lf 15101305037) (lf 999876090942701580) (lf 15101305037) (lf 15101305037)) (node (lf 3227925) (lf 118759605059606) (lf 3227925) (lf 3227925))) (node (node (lf 14161191059) (lf 1035930175722176536) (lf 14161191059) (lf 14161191059)) (node (lf 5033746499) (lf 981886980462428218) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132901) (lf 1130514567882424352) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424597) (lf 122058140074078) (lf 3424597) (lf 3424597))) (node (node (lf 121506840682651) (lf 94568469839900) (lf 121506840682651) (lf 121506840682651)) (node (lf 1044949476249747652) (lf 1035937872303800392) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040706222) (lf 1130517868430622782) (lf 16040706222) (lf 16040706222)) (node (lf 3539325) (lf 1044957172897398858) (lf 3539325) (lf 3539325))) (node (node (lf 12013854883) (lf 900822191598796858) (lf 12013854883) (lf 12013854883)) (node (lf 1712209) (lf 8456585300) (lf 1712209) (lf 1712209)) (node (lf 9445854497302812360920) (lf 7674521151578461880332) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 9060384820))) (node (node (node (lf 1663115) (lf 136347495776267) (lf 1663115) (lf 1663115)) (node (lf 34638576050203) (lf 136347495596084) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373598) (lf 1130514567077117972) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522845) (lf 882806692369694746) (lf 3522845) (lf 3522845))) (node (node (lf 10470203538) (lf 109956800512024) (lf 10470203538) (lf 10470203538)) (node (lf 55531042086981) (lf 1008918479602712652) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 138000119152682) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342687) (lf 118760007991358) (lf 3342687) (lf 3342687))) (node (node (lf 1302559) (lf 837755298235498524) (lf 1302559) (lf 1302559)) (node (lf 1679437) (lf 1117002667207360584) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 138003206422598) (lf 811059) (lf 811059)) (lf 12886007832)) (node (node (lf 1400875) (lf 109962706534472) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 126450951569494) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056381) (lf 8191075026037589147668) (lf 2056381) (lf 2056381)) (lf 102260219002891)))) (node (node (node (node (lf 9518817198302440800260) (lf 109956934729739) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1062952877763674276) (lf 136350985551978) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12618104422856248672326) (lf 9150612004428334268512) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018081) (lf 7453367392674450538516) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302673) (lf 109962706092056) (lf 1302673) (lf 1302673)) (node (lf 1564735) (lf 1117018059967332404) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 134704671146006) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277119) (lf 972886381901168672) (lf 3277119) (lf 3277119))) (node (node (lf 50031738707987) (lf 8456405016) (lf 50031738707987) (lf 50031738707987)) (node (lf 12027664488512367419458) (lf 1035947773948379226) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 136904835899593) (lf 16846225574) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506539) (lf 999913478834339920) (lf 3506539) (lf 3506539))) (node (node (lf 14966841503) (lf 1008892084881096732) (lf 14966841503) (lf 14966841503)) (node (lf 8707854109071898132676) (lf 1026932873683042380) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958565) (lf 134705074339934) (lf 958565) (lf 958565)) (lf 918820090991050763))) (node (node (node (lf 7158066364012550996100) (lf 119855827861590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550824099) (lf 125357211287604) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825607806998102042) (lf 16845684853) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326217) (lf 8191075027137100775446) (lf 3326217) (lf 3326217))) (node (node (lf 114359947894924) (lf 126450682724376) (lf 114359947894924) (lf 114359947894924)) (node (lf 106115691389089) (lf 900822188511789114) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789635) (lf 1130517866014703642) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 127556906156106) (lf 3342667) (lf 3342667))) (node (node (lf 8043618172539877081226) (lf 125352782102552) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 114912455614661) (lf 918844280918343752) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307430383788) (lf 138002669437008) (lf 130307430383788) (lf 130307430383788)) (node (lf 3449251) (lf 127557845942340) (lf 3449251) (lf 3449251))) (node (node (lf 1008894837821505680) (lf 1116978477951549468) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7449862223) (lf 1026943867054456916) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161204) (lf 7010429357724455305228) (lf 206716307161204) (lf 206716307161204)) (lf 11543429131))) (node (node (node (lf 1368199) (lf 123152416636939) (lf 1368199) (lf 1368199)) (node (lf 16577454231) (lf 981896874993221684) (lf 16577454231) (lf 16577454231)) (node (lf 53332690034775) (lf 1130485979774369812) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 7453367393773962166294) (lf 3277079) (lf 3277079))) (node (node (lf 12013756563) (lf 109964048269336) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 9150620990736868098106) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 1130525562998865952) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359063) (lf 936856485773312068) (lf 3359063) (lf 3359063))) (node (node (lf 88521223348365) (lf 105563585675292) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 8265123239698251857992) (lf 1663051) (lf 1663051)) (node (lf 24696963152) (lf 1103496271069052996) (lf 24696963152) (lf 24696963152)) (node (lf 3441023) (lf 8781650092559614853200) (lf 3441023) (lf 3441023))) (node (node (lf 8338730055520019054755) (lf 12886310998) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6510223433) (lf 1035947767908483158) (lf 6510223433) (lf 6510223433)) (node (lf 9445854496202495295672) (lf 101166210973708) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 5771788299))) (node (node (node (lf 9887797112474035109892) (lf 94568469200920) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 105016045559963) (lf 125351037157428) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 138004279754772) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 1044942876024799258) (lf 3277089) (lf 3277089))) (node (node (lf 1237015) (lf 1117002666804314136) (lf 1237015) (lf 1237015)) (node (lf 125907571876035) (lf 1117004870659801164) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805324288167) (lf 16845832358) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490145) (lf 909834889216999492) (lf 3490145) (lf 3490145))) (node (node (lf 6375612447) (lf 837755301054070812) (lf 6375612447) (lf 6375612447)) (node (lf 44535388872717) (lf 1117004865827668044) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 1103512763877933126) (lf 2056437) (lf 2056437)) (lf 5637341195)) (node (node (lf 1342130966965346314) (lf 126455380754516) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 5839167571) (lf 8456585302) (lf 5839167571) (lf 5839167571)) (node (lf 2105533) (lf 936838892379308052) (lf 2105533) (lf 2105533)) (lf 102261695397899)))) (node (node (node (node (lf 1335429) (lf 112157300195339) (lf 1335429) (lf 1335429)) (node (lf 1062952877763625100) (lf 900822184887795764) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15034163400) (lf 1035951068054077536) (lf 15034163400) (lf 15034163400)) (node (lf 3162371) (lf 1044943975133790228) (lf 3162371) (lf 3162371))) (node (node (lf 1433739) (lf 11543592984) (lf 1433739) (lf 1433739)) (node (lf 174830805049374) (lf 136347495776308) (lf 174830805049374) (lf 174830805049374)) (node (lf 8302034753247350751392) (lf 138004279771158) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178821) (lf 108862792564806) (lf 3178821) (lf 3178821))) (node (node (lf 87421711769747) (lf 126450683002904) (lf 87421711769747) (lf 87421711769747)) (node (lf 127007083520195) (lf 1026943873228505184) (lf 127007083520195) (lf 127007083520195)) (node (lf 136355080077512) (lf 1130507971483648042) (lf 136355080077512) (lf 136355080077512)) (node (lf 3408241) (lf 130856380727406) (lf 3408241) (lf 3408241))) (node (node (lf 53328528777241) (lf 1116978477548601372) (lf 53328528777241) (lf 53328528777241)) (node (lf 8707854107422429315212) (lf 123151745466452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007269) (lf 134705745477726) (lf 2007269) (lf 2007269)) (lf 85770967367708))) (node (node (node (lf 565253) (lf 7114244107) (lf 565253) (lf 565253)) (node (lf 169332575739924) (lf 12885934132) (lf 169332575739924) (lf 169332575739924)) (node (lf 9224371956933029675210) (lf 138003608412254) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326221) (lf 101166211055638) (lf 3326221) (lf 3326221))) (node (node (lf 3422724115) (lf 105565598990360) (lf 3422724115) (lf 3422724115)) (node (lf 1153027620231151800) (lf 102261695610938) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1035953273856082082) (lf 1130534358689366042) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457357) (lf 127558248333406) (lf 3457357) (lf 3457357))) (node (node (lf 15944730714125) (lf 136347495776280) (lf 15944730714125) (lf 15944730714125)) (node (lf 128107132035271) (lf 1008916274136907848) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960527) (lf 138003608961118) (lf 7449960527) (lf 7449960527)) (node (lf 3187075) (lf 1044946177512521798) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 11543429172) (lf 1335331) (lf 1335331)) (node (lf 16040730831) (lf 123153758814292) (lf 16040730831) (lf 16040730831)) (node (lf 141303956300009) (lf 7674512144379207122956) (lf 141303956300009) (lf 141303956300009)) (lf 136350985551883))) (node (node (node (lf 1138699) (lf 125351439925259) (lf 1138699) (lf 1138699)) (node (lf 1107986675349635222) (lf 1117004865827602484) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825364451415) (lf 137999716352020) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 8191246163922941165590) (lf 3162395) (lf 3162395))) (node (node (lf 29139004497941) (lf 119859653066776) (lf 29139004497941) (lf 29139004497941)) (node (lf 14161600707) (lf 1116994970625966138) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 16845684900) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 118760544714822) (lf 3391835) (lf 3391835))) (node (node (lf 121506840682637) (lf 85767678754844) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291233317385788735498) (lf 8486511190180933402696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007735) (lf 134705745264708) (lf 1007735) (lf 1007735)) (lf 85763786211339)) (node (node (lf 125355869642914) (lf 126456723505254) (lf 125355869642914) (lf 125355869642914)) (node (lf 123709085573321) (lf 1035951066443415638) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007707) (lf 127555697999884) (lf 1007707) (lf 1007707)) (lf 125351036878859))) (node (node (node (lf 112710479126669) (lf 85767544340504) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816351084699) (lf 8456421428) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457250336) (lf 137999716368406) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391797) (lf 101166076919840) (lf 3391797) (lf 3391797))) (node (node (lf 1252047977422454807) (lf 981896874993221656) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 125907571875973) (lf 123158187999316) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941351) (lf 138001863983172) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 127556503666756) (lf 3424613) (lf 3424613))) (node (node (lf 4228112407) (lf 981890282352754716) (lf 4228112407) (lf 4228112407)) (node (lf 1495239061920055308) (lf 1035940071327055948) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056439) (lf 138003206455370) (lf 2056439) (lf 2056439)) (lf 125353386082328)) (node (node (lf 102816082649251) (lf 11543593046) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107586627) (lf 1008926170412744794) (lf 6107586627) (lf 6107586627)) (node (lf 1941725) (lf 936839991890935828) (lf 1941725) (lf 1941725)) (lf 102263037575179))))) (node (node (node (node (node (lf 155653) (lf 126456723202150) (lf 155653) (lf 155653)) (node (lf 837765199679471754) (lf 1117012565899018330) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1531287650685304900) (lf 1035947768177016922) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 69826975227967) (lf 891813891221798932) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 112711552966797) (lf 1035913683047514136) (lf 112711552966797) (lf 112711552966797)) (node (lf 9224227823600260169882) (lf 1117012562409111604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345490641) (lf 1130507970141470742) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 882806692772347936) (lf 3359035) (lf 3359035))) (node (node (lf 1677910037) (lf 112158642372632) (lf 1677910037) (lf 1677910037)) (node (lf 1026930679425286276) (lf 12885934164) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8781695141208057757862) (lf 134704134406224) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408231) (lf 999907981276201030) (lf 3408231) (lf 3408231))) (node (node (lf 12819112095) (lf 900805693018800156) (lf 12819112095) (lf 12819112095)) (node (lf 121510062301381) (lf 8486484170782192386124) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056403) (lf 999913474338046032) (lf 2056403) (lf 2056403)) (lf 9060728856))) (node (node (node (lf 1597575) (lf 119852807913483) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 102263037575220) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 1117018059967381604) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 127557845549076) (lf 3350935) (lf 3350935))) (node (node (lf 1433759) (lf 109955995041816) (lf 1433759) (lf 1433759)) (node (lf 12953575599) (lf 105565599383610) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 1130496975293464602) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 108864000524358) (lf 3211591) (lf 3211591))) (node (node (lf 120409073885339) (lf 1117012562409111576) (lf 120409073885339) (lf 120409073885339)) (node (lf 1035941177416278150) (lf 126456722964582) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13355992209000575549482) (lf 1130525563669954602) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3391859) (lf 1044942878440718398) (lf 3391859) (lf 3391859))) (node (node (lf 106113677910173) (lf 8412724189696705167388) (lf 106113677910173) (lf 106113677910173)) (node (lf 6376005711) (lf 8456421460) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 5534689831825006821388) (lf 8523800679) (lf 8523800679)) (lf 85770967695388))) (node (node (node (lf 11074117765) (lf 119853881704459) (lf 11074117765) (lf 11074117765)) (node (lf 16577454265) (lf 1026930672914726964) (lf 16577454265) (lf 16577454265)) (node (lf 15101305051) (lf 137999850504204) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 882806692101259286) (lf 3293455) (lf 3293455))) (node (node (lf 10134659219) (lf 981886979388424216) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 102261695627322) (lf 1597507) (lf 1597507)) (node (lf 128108474425541) (lf 1130507970812559392) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342673) (lf 111063023796298) (lf 3342673) (lf 3342673))) (node (node (lf 88521223397525) (lf 94568469659676) (lf 88521223397525) (lf 88521223397525)) (node (lf 128107668971721) (lf 981894675970048072) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040902862) (lf 1130512370872401982) (lf 16040902862) (lf 16040902862)) (node (lf 3441021) (lf 1044957172628963398) (lf 3441021) (lf 3441021))) (node (node (lf 12013838499) (lf 136350985551924) (lf 12013838499) (lf 12013838499)) (node (lf 16040714439) (lf 1117019159478976596) (lf 16040714439) (lf 16040714439)) (node (lf 141303956185273) (lf 747680010911006732) (lf 141303956185273) (lf 141303956185273)) (lf 12885327883))) (node (node (node (lf 1155211) (lf 126450951569419) (lf 1155211) (lf 1155211)) (node (lf 1531963) (lf 125351037141044) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 138001058529300) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391773) (lf 1071984264730230806) (lf 3391773) (lf 3391773))) (node (node (lf 83418980732527781374738436) (lf 136352327729176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 46734412161093) (lf 109964048547912) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777123) (lf 134706147655790) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162463) (lf 15571026086) (lf 3162463) (lf 3162463))) (node (node (lf 8117414157133615939724) (lf 1116978477548339228) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 981897982156300426) (lf 1035937873914544200) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1007699) (lf 1130517868967493702) (lf 1007699) (lf 1007699)) (lf 9328558104)) (node (node (lf 15503515811) (lf 981894681473007688) (lf 15503515811) (lf 15503515811)) (node (lf 1008921229322191048) (lf 125351439925334) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105595) (lf 828747003763834900) (lf 2105595) (lf 2105595)) (lf 9060728884)))) (node (node (node (node (lf 286739) (lf 12885934091) (lf 286739) (lf 286739)) (node (lf 103915460010125) (lf 1117015864433901664) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641470535) (lf 119855224012890) (lf 52232641470535) (lf 52232641470535)) (node (lf 14093884496544902529086) (lf 999900282278887444) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 148439304486922) (lf 11543150616) (lf 148439304486922) (lf 148439304486922)) (node (lf 12953559213) (lf 123152416636980) (lf 12953559213) (lf 12953559213)) (node (lf 123709890961569) (lf 936831193717538838) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522875) (lf 1071957877122252832) (lf 3522875) (lf 3522875))) (node (node (lf 1269787) (lf 126450682986520) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 12885770326) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835916005) (lf 134705073930334) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391851) (lf 999910180299456586) (lf 3391851) (lf 3391851))) (node (node (lf 14966579355) (lf 8486421093999130017820) (lf 14966579355) (lf 14966579355)) (node (lf 130306155323533) (lf 1008918475173527628) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 1071971068376105040) (lf 1728691) (lf 1728691)) (lf 85771235524636))) (node (node (node (lf 1335443) (lf 136347495596043) (lf 1335443) (lf 1335443)) (node (lf 1532083) (lf 12885606452) (lf 1532083) (lf 1532083)) (node (lf 12765696389844703002650) (lf 1117019159881777254) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211529) (lf 747685509140316182) (lf 3211529) (lf 3211529))) (node (node (lf 10805715085) (lf 119852807651352) (lf 10805715085) (lf 10805715085)) (node (lf 864796144299262110) (lf 900822185693216826) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913024067) (lf 1130512368456482842) (lf 6913024067) (lf 6913024067)) (node (lf 3162443) (lf 15570763940) (lf 3162443) (lf 3162443))) (node (node (lf 8043492070650799079562) (lf 1117015860944044056) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4899528773) (lf 12885934186) (lf 4899528773) (lf 4899528773)) (node (lf 15906676941) (lf 138001998348358) (lf 15906676941) (lf 15906676941)) (node (lf 3375481) (lf 972891881875308612) (lf 3375481) (lf 3375481))) (node (node (lf 123705863938193) (lf 1035913684658733084) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449731147) (lf 119853881704532) (lf 7449731147) (lf 7449731147)) (node (lf 2040055) (lf 747678911399362572) (lf 2040055) (lf 2040055)) (lf 12886311051))) (node (node (node (lf 13221798021) (lf 1026943869403299936) (lf 13221798021) (lf 13221798021)) (node (lf 12819259543) (lf 109959619084340) (lf 12819259543) (lf 12819259543)) (node (lf 15101304989) (lf 1130525561656688652) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 999900282413105174) (lf 3162391) (lf 3162391))) (node (node (lf 10403111059) (lf 102261695397912) (lf 10403111059) (lf 10403111059)) (node (lf 5570650179) (lf 9150566947541339553850) (lf 5570650179) (lf 5570650179)) (node (lf 128108474179749) (lf 936836691275677728) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473749) (lf 15570763942) (lf 3473749) (lf 3473749))) (node (node (lf 86322065875085) (lf 1116987276057837596) (lf 86322065875085) (lf 86322065875085)) (node (lf 1044953874296258756) (lf 109958277021768) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 131407076245678) (lf 1130525565012131902) (lf 131407076245678) (lf 131407076245678)) (node (lf 3359103) (lf 127557846040656) (lf 3359103) (lf 3359103))) (node (node (lf 15235080355) (lf 1116994973712973882) (lf 15235080355) (lf 15235080355)) (node (lf 53331750395977) (lf 136347898544212) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445854497302812360888) (lf 828747003226963980) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 5637570571))) (node (node (node (lf 1155085) (lf 8456585227) (lf 1155085) (lf 1155085)) (node (lf 32439015923739) (lf 8456405044) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008928926708908190) (lf 1130517865612050452) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178785) (lf 891813891624452122) (lf 3178785) (lf 3178785))) (node (node (lf 10000416900) (lf 1026930672914726936) (lf 10000416900) (lf 10000416900)) (node (lf 97926090784102505085681668) (lf 1026932878112227404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777095) (lf 12349390965) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375457) (lf 999903583229689918) (lf 3375457) (lf 3375457))) (node (node (lf 2214846491) (lf 8486340029205837201436) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921925) (lf 1008918473160163404) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 999907976779907142) (lf 679987) (lf 679987)) (lf 109960223064088)) (node (node (lf 58827831861283) (lf 1008918478260535372) (lf 58827831861283) (lf 58827831861283)) (node (lf 1008921229322158224) (lf 1117019159478976598) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105589) (lf 1044923084412551188) (lf 2105589) (lf 2105589)) (lf 102263641784378)))) (node (node (node (node (lf 1106053) (lf 1008916276754251848) (lf 1106053) (lf 1106053)) (node (lf 1062944631225090188) (lf 11543756906) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12618104422856248672278) (lf 1026943868799320160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018049) (lf 7674728321559367811092) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433745) (lf 11543412760) (lf 1433745) (lf 1433745)) (node (lf 69823216705567) (lf 125352782102580) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345441441) (lf 138003206029334) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309887) (lf 1044949473497317408) (lf 3309887) (lf 3309887))) (node (node (lf 85231410240267290920763402) (lf 119852807929880) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736546106405347394) (lf 119859653197914) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 136355080093924) (lf 134706147672174) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539307) (lf 127557308973136) (lf 3539307) (lf 3539307))) (node (node (lf 1318945) (lf 1026906483659014172) (lf 1318945) (lf 1318945)) (node (lf 8117504253868195217548) (lf 1117004865827848268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958549) (lf 16443572440) (lf 958549) (lf 958549)) (lf 85770967351324))) (node (node (node (lf 1089541) (lf 119852807929867) (lf 1089541) (lf 1089541)) (node (lf 12550824083) (lf 126456722931764) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 138000118751274) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 1044923084546768918) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 7113965592) (lf 1204243) (lf 1204243)) (node (lf 141300197744801) (lf 918836587021303866) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 138003206062106) (lf 15369789603) (lf 15369789603)) (node (lf 3375437) (lf 118761215787088) (lf 3375437) (lf 3375437))) (node (node (lf 1286173) (lf 126450951569432) (lf 1286173) (lf 1286173)) (node (lf 119310502125765) (lf 8486421118188385828936) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 16443441336) (lf 1957999) (lf 1957999)) (node (lf 3473785) (lf 1071975471724216388) (lf 3473785) (lf 3473785))) (node (node (lf 1008911880453079196) (lf 12886310964) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14027448523) (lf 1035951066443415636) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161204) (lf 7231790286609372577804) (lf 206716307161204) (lf 206716307161204)) (lf 125355869397092))) (node (node (node (lf 1630343) (lf 1117015861950873696) (lf 1630343) (lf 1630343)) (node (lf 855785096216887446) (lf 1008918473160097844) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 69825498701915) (lf 1130488178797658132) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 7674728322658879438870) (lf 3293463) (lf 3293463))) (node (node (lf 14161240211) (lf 112163071557656) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 1035930177333149754) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 138004279853088) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424599) (lf 118760410497092) (lf 3424599) (lf 3424599))) (node (node (lf 103914654638229) (lf 900805692213329948) (lf 103914654638229) (lf 103914654638229)) (node (lf 58829979623499) (lf 8486484168583169130568) (lf 58829979623499) (lf 58829979623499)) (node (lf 974965) (lf 134704671522884) (lf 974965) (lf 974965)) (node (lf 3473791) (lf 1071978771601277022) (lf 3473791) (lf 3473791))) (node (node (lf 125905692565667) (lf 119859653738586) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396644407632502292552) (lf 1117012562409111638) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2056315) (lf 891803995080278028) (lf 2056315) (lf 2056315)) (lf 119852807651339))) (node (node (node (lf 1207006482449645572) (lf 837755296490422296) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015911276715) (lf 126450683002932) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332689952801) (lf 1130534358286712852) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326241) (lf 1044943975536443418) (lf 3326241) (lf 3326241))) (node (node (lf 47830836387863) (lf 109959619084312) (lf 47830836387863) (lf 47830836387863)) (node (lf 125907840311491) (lf 112163071967308) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 134702926446654) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 936856486981271620) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 900825489059938332) (lf 2080595991) (lf 2080595991)) (node (lf 1495239061920104516) (lf 112158642438220) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007267) (lf 1130534361642156102) (lf 2007267) (lf 2007267)) (lf 9328820248)) (node (node (lf 10994736881380117200906) (lf 136350985551956) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6107603027) (lf 136347898544214) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 127554355888148) (lf 2007277) (lf 2007277)) (lf 1116994971229945914)))) (node (node (node (node (lf 1597573) (lf 1117004865827602443) (lf 1597573) (lf 1597573)) (node (lf 11745452199) (lf 102260219002932) (lf 11745452199) (lf 11745452199)) (node (lf 16644833497) (lf 1117015860944126048) (lf 16644833497) (lf 16644833497)) (node (lf 3187075) (lf 7674755343157132083220) (lf 3187075) (lf 3187075))) (node (node (lf 1695883) (lf 136350985551896) (lf 1695883) (lf 1695883)) (node (lf 1432213954964701214) (lf 8456585268) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 9445746397716005191840) (lf 1130534358420930582) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195205) (lf 14496874660) (lf 3195205) (lf 3195205))) (node (node (lf 102815008792731) (lf 136347495612440) (lf 102815008792731) (lf 102815008792731)) (node (lf 127007486189767) (lf 1035951072483262560) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076801099) (lf 1130511270018580522) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457393) (lf 127558248497246) (lf 3457393) (lf 3457393))) (node (node (lf 1297054836638056472) (lf 85770363371548) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 8707854109071898083468) (lf 125351037157460) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 1071978764957499486) (lf 2023543) (lf 2023543)) (lf 981870486713761803))) (node (node (node (lf 1409392645) (lf 136348502523990) (lf 1409392645) (lf 1409392645)) (node (lf 12819308723) (lf 918844280247222324) (lf 12819308723) (lf 12819308723)) (node (lf 9224371956933029675162) (lf 1103463281961631756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 882796796496609302) (lf 3162383) (lf 3162383))) (node (node (lf 5570207763) (lf 900822184887795736) (lf 5570207763) (lf 5570207763)) (node (lf 9445602264933595545760) (lf 1116994970223018042) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 134701315784736) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 101166479622186) (lf 3178833) (lf 3178833))) (node (node (lf 18143888187405) (lf 8456585240) (lf 18143888187405) (lf 18143888187405)) (node (lf 128107668906183) (lf 1026930672914825288) (lf 128107668906183) (lf 128107668906183)) (node (lf 8523735143) (lf 16443572408) (lf 8523735143) (lf 8523735143)) (node (lf 3219847) (lf 972891882009526342) (lf 3219847) (lf 3219847))) (node (node (lf 3422904355) (lf 119858310889524) (lf 3422904355) (lf 3422904355)) (node (lf 13893198023) (lf 125351439925332) (lf 13893198023) (lf 13893198023)) (node (lf 136905775456473) (lf 972858892767887372) (lf 136905775456473) (lf 136905775456473)) (lf 136350985707640))) (node (node (node (lf 106507) (lf 1117018060974129252) (lf 106507) (lf 106507)) (node (lf 1107989974287171734) (lf 112158642372660) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 105784551419033653416149022) (lf 134701315686420) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 7674755344256643710998) (lf 3195163) (lf 3195163))) (node (node (lf 46731190542357) (lf 123158187999256) (lf 46731190542357) (lf 46731190542357)) (node (lf 15235342531) (lf 918844288031883336) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365639) (lf 16845832356) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440987) (lf 127556637737030) (lf 3440987) (lf 3440987))) (node (node (lf 103914386137229) (lf 981870486713958428) (lf 103914386137229) (lf 103914386137229)) (node (lf 120410416455883) (lf 9150593976835685220424) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 1103512763743715396) (lf 974947) (lf 974947)) (lf 85771235328024)) (node (node (lf 1026915284114751620) (lf 136352328155256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709085556937) (lf 123152416637014) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007675) (lf 828744804740546580) (lf 1007675) (lf 1007675)) (lf 7113965579))) (node (node (node (lf 112711552868493) (lf 85767678558232) (lf 112711552868493) (lf 112711552868493)) (node (lf 9224227824150620029098) (lf 1008926169741606964) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 193520556703776) (lf 134701315702806) (lf 193520556703776) (lf 193520556703776)) (node (lf 3424565) (lf 101166211137568) (lf 3424565) (lf 3424565))) (node (node (lf 1252047977422446610) (lf 1008918473160097816) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 125907840311429) (lf 125357211287636) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 134703463317574) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 1071964475802632260) (lf 3457381) (lf 3457381))) (node (node (lf 6375596055) (lf 1026926278626541596) (lf 6375596055) (lf 6375596055)) (node (lf 114912724082885) (lf 1117004865827684428) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 999910175803162698) (lf 2023651) (lf 2023651)) (lf 126452897726488)) (node (node (lf 6862972516324592599178) (lf 136350985551958) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107586579) (lf 1008926171754922074) (lf 6107586579) (lf 6107586579)) (node (lf 1941693) (lf 118758397083668) (lf 1941693) (lf 1941693)) (lf 109964048785480))))) (node (node (node (node (node (lf 548869) (lf 12885770251) (lf 548869) (lf 548869)) (node (lf 95119232770189) (lf 119858311184474) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287650685304852) (lf 9150621008329054142554) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 69826975096895) (lf 909828289731313684) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 6346382602072256233604) (lf 85769020735512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953559227) (lf 119855223881780) (lf 12953559227) (lf 12953559227)) (node (lf 123710025113761) (lf 1103490770423824406) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391803) (lf 891813892027105312) (lf 3391803) (lf 3391803))) (node (node (lf 2214797335) (lf 5772050456) (lf 2214797335) (lf 2214797335)) (node (lf 1026932878448541828) (lf 119859653066838) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076843046387410583718) (lf 138002669289552) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424615) (lf 127556637884486) (lf 3424615) (lf 3424615))) (node (node (lf 14966595743) (lf 900805693153017884) (lf 14966595743) (lf 14966595743)) (node (lf 130306155323589) (lf 9150566957436944203852) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056371) (lf 1130525566220091472) (lf 2056371) (lf 2056371)) (lf 94568469200907))) (node (node (node (lf 1204363) (lf 126450682986507) (lf 1204363) (lf 1204363)) (node (lf 16040583343) (lf 109964048269364) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 125352782151780) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 1071975468502990868) (lf 3482023) (lf 3482023))) (node (node (lf 1695903) (lf 112155286732824) (lf 1695903) (lf 1695903)) (node (lf 12953575583) (lf 1116998273187381306) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 138001058578458) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 114361558663248) (lf 3227975) (lf 3227975))) (node (node (lf 120409073901723) (lf 119855223881752) (lf 120409073901723) (lf 120409073901723)) (node (lf 1035941177349128326) (lf 1117019164310962278) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355992209000575352874) (lf 138004279935018) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3424627) (lf 972886384317087812) (lf 3424627) (lf 3424627))) (node (node (lf 123705863954589) (lf 1026906485403975708) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449747535) (lf 1008926169741606996) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 5682263784414951669772) (lf 8523800663) (lf 8523800663)) (lf 85770362912779))) (node (node (node (lf 13221601413) (lf 1117012562409111563) (lf 13221601413) (lf 13221601413)) (node (lf 12416508055) (lf 1035937872303685684) (lf 12416508055) (lf 12416508055)) (node (lf 14832853197) (lf 1130496974353940492) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 891813891356016662) (lf 3326223) (lf 3326223))) (node (node (lf 10403094675) (lf 1008908577555300376) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 8412697184591615311930) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 1130511269347491872) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375445) (lf 114361558679632) (lf 3375445) (lf 3375445))) (node (node (lf 88521223397517) (lf 1026915283510263836) (lf 88521223397517) (lf 88521223397517)) (node (lf 8560262142083443769540) (lf 1008916274136924232) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040902830) (lf 1130514569895690302) (lf 16040902830) (lf 16040902830)) (node (lf 3473789) (lf 1071984267951456326) (lf 3473789) (lf 3473789))) (node (node (lf 15235063971) (lf 11543756852) (lf 15235063971) (lf 15235063971)) (node (lf 16040845519) (lf 126452293746772) (lf 16040845519) (lf 16040845519)) (node (lf 141303956054201) (lf 7231799293808627335180) (lf 141303956054201) (lf 141303956054201)) (lf 109960223064116))) (node (node (node (lf 1269899) (lf 126452293746699) (lf 1269899) (lf 1269899)) (node (lf 34638576115755) (lf 126450682986548) (lf 34638576115755) (lf 34638576115755)) (node (lf 123160269373646) (lf 1130507970007253012) (lf 123160269373646) (lf 123160269373646)) (node (lf 3440925) (lf 828750302701420570) (lf 3440925) (lf 3440925))) (node (node (lf 85771907383428) (lf 12885934104) (lf 85771907383428) (lf 85771907383428)) (node (lf 55530505183301) (lf 109964048711752) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643271) (lf 138004682539118) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277151) (lf 130856380579950) (lf 3277151) (lf 3277151))) (node (node (lf 8117414155484147122316) (lf 85770363109404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 981896882577490058) (lf 1117002666804592712) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1007667) (lf 134704671539270) (lf 1007667) (lf 1007667)) (lf 102263641554968)) (node (node (lf 15503581351) (lf 1035937877001551944) (lf 15503581351) (lf 15503581351)) (node (lf 8265082710607389065360) (lf 1117018059967332438) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056429) (lf 828750302298767380) (lf 2056429) (lf 2056429)) (lf 8456142859)))) (node (node (node (node (lf 548883) (lf 109960223162440) (lf 548883) (lf 548883)) (node (lf 130303739076749) (lf 123156846067808) (lf 130303739076749) (lf 130303739076749)) (node (lf 65427317907527) (lf 1117012562812010586) (lf 65427317907527) (lf 65427317907527)) (node (lf 14093884496544902398014) (lf 127555698065428) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1187979) (lf 102266124582936) (lf 1187979) (lf 1187979)) (node (lf 12953559197) (lf 1117015860944044084) (lf 12953559197) (lf 12953559197)) (node (lf 123709890896033) (lf 1103496267982045206) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162431) (lf 1044942876427452448) (lf 3162431) (lf 3162431))) (node (node (lf 50031738724379) (lf 7114227736) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687883331) (lf 1008926176184107098) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608659657) (lf 138003608813662) (lf 128108608659657) (lf 128108608659657)) (node (lf 3441003) (lf 127556906319946) (lf 3441003) (lf 3441003))) (node (node (lf 12819095703) (lf 85767679016988) (lf 12819095703) (lf 12819095703)) (node (lf 121509793800333) (lf 8486529206778466173004) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056518695862450) (lf 1103512764549021776) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 837755301658050588))) (node (node (node (lf 1597587) (lf 9060728916) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 119859653066804) (lf 1466531) (lf 1466531)) (node (lf 12765696389844702937114) (lf 136347898544234) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227913) (lf 828750302432985110) (lf 3227913) (lf 3227913))) (node (node (lf 14026940557) (lf 123151745187864) (lf 14026940557) (lf 14026940557)) (node (lf 106115691421881) (lf 900822185827434554) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913024035) (lf 1130514567479771162) (lf 6913024035) (lf 6913024035)) (node (lf 3195211) (lf 130854233079918) (lf 3195211) (lf 3195211))) (node (node (lf 8043618172539944263818) (lf 123153758814232) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5436416071) (lf 136352327778424) (lf 5436416071) (lf 5436416071)) (node (lf 15906676909) (lf 138002266783818) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 1044949475913236548) (lf 3408249) (lf 3408249))) (node (node (lf 123708011454621) (lf 1116978477548781596) (lf 123708011454621) (lf 123708011454621)) (node (lf 6375989319) (lf 1117012562409111636) (lf 6375989319) (lf 6375989319)) (node (lf 2023655) (lf 6272559594774731063308) (lf 2023655) (lf 2023655)) (lf 11543830612))) (node (node (node (lf 882795696851353733) (lf 1035951068658057312) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12013854871) (lf 112155823800372) (lf 12013854871) (lf 12013854871)) (node (lf 14832738461) (lf 1103512759985618956) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 127555698081814) (lf 3211543) (lf 3211543))) (node (node (lf 12013723795) (lf 1116994970222805016) (lf 12013723795) (lf 12013723795)) (node (lf 6644392003) (lf 981886981804605498) (lf 6644392003) (lf 6644392003)) (node (lf 130307497435301) (lf 138003206111264) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490133) (lf 130854233096302) (lf 3490133) (lf 3490133))) (node (node (lf 103914386186389) (lf 94568470003740) (lf 103914386186389) (lf 103914386186389)) (node (lf 1044953874766045382) (lf 1117002666804428872) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131407076245678) (lf 138004280098878) (lf 131407076245678) (lf 131407076245678)) (node (lf 3383707) (lf 1071975472529522768) (lf 3383707) (lf 3383707))) (node (node (lf 12013887651) (lf 109964049088584) (lf 12013887651) (lf 12013887651)) (node (lf 5436448841) (lf 1008926169741606998) (lf 5436448841) (lf 5436448841)) (node (lf 9445854497302812229816) (lf 828750301761896460) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9328820276))) (node (node (node (lf 42333143932933) (lf 136348502573176) (lf 42333143932933) (lf 42333143932933)) (node (lf 11585104751532957909018) (lf 119852807929908) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123160269275294) (lf 134704671129620) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211553) (lf 936849887898239002) (lf 3211553) (lf 3211553))) (node (node (lf 85771907383428) (lf 1035937872303685656) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926681079912863791333380) (lf 1035940077366984780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 16443179174) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408225) (lf 127556101013566) (lf 3408225) (lf 3408225))) (node (node (lf 2214846487) (lf 837755299711893532) (lf 2214846487) (lf 2214846487)) (node (lf 44535388921869) (lf 1026932871938080844) (lf 44535388921869) (lf 44535388921869)) (node (lf 111830139851395718072385586) (lf 1130525565549002822) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 112155286503435)) (node (node (lf 1342104577679573002) (lf 11543429204) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1008921229187940496) (lf 126452293746774) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105581) (lf 91270472171540) (lf 2105581) (lf 2105581)) (lf 981886979388424203)))) (node (node (node (node (lf 1138821) (lf 109958276907019) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674252) (lf 136350985601144) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 136904298930377) (lf 1035951066711900256) (lf 136904298930377) (lf 136904298930377)) (node (lf 17248821441) (lf 972885281584218132) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695889) (lf 119858310889496) (lf 1695889) (lf 1695889)) (node (lf 174826577149982) (lf 1117019159478976564) (lf 174826577149982) (lf 174826577149982)) (node (lf 141302345375905) (lf 1130525562327777302) (lf 141302345375905) (lf 141302345375905)) (node (lf 3350935) (lf 999917875270238240) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 123151745466392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736550504854519879) (lf 1117012567241195610) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 128108541542600) (lf 138004682555502) (lf 128108541542600) (lf 128108541542600)) (node (lf 3285391) (lf 122060287705182) (lf 3285391) (lf 3285391))) (node (node (lf 53328528793629) (lf 1035913683047972892) (lf 53328528793629) (lf 53328528793629)) (node (lf 8707800064226900869260) (lf 112158642618444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958517) (lf 15571026043) (lf 958517) (lf 958517)) (lf 85767544340491))) (node (node (node (lf 106501) (lf 123154362794070) (lf 106501) (lf 106501)) (node (lf 169332575739954) (lf 12885770292) (lf 169332575739954) (lf 169332575739954)) (node (lf 122610245001371) (lf 138001460928574) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 101166076837910) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 136347495333912) (lf 1543675923) (lf 1543675923)) (node (lf 106115557171361) (lf 102260353433658) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007363) (lf 1130525562596212762) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 127557308809296) (lf 3391821) (lf 3391821))) (node (node (lf 18143888236565) (lf 1117019159478976536) (lf 18143888236565) (lf 18143888236565)) (node (lf 128106595147973) (lf 9150503904843137646664) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960551) (lf 16846094520) (lf 7449960551) (lf 7449960551)) (node (lf 3506553) (lf 1044957172494745668) (lf 3506553) (lf 3506553))) (node (node (lf 1008911880453079184) (lf 109962706092084) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14027448519) (lf 123152416637012) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161204) (lf 7305577262904345001996) (lf 206716307161204) (lf 206716307161204)) (lf 11543592971))) (node (node (node (lf 598041) (lf 1117015860944044043) (lf 598041) (lf 598041)) (node (lf 1107989974287270054) (lf 1026932871938015284) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825498701911) (lf 1130491477332590612) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326231) (lf 1044942875756363798) (lf 3326231) (lf 3326231))) (node (node (lf 7748434236364146507923) (lf 12885590040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235326147) (lf 1116994970223198266) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 1130534359092019232) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490135) (lf 999906880556613700) (lf 3490135) (lf 3490135))) (node (node (lf 121506840682645) (lf 918820090991247388) (lf 121506840682645) (lf 121506840682645)) (node (lf 99739700883462732043010058) (lf 981894677043822664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958563) (lf 138003206406212) (lf 958563) (lf 958563)) (node (lf 3506559) (lf 130857454731374) (lf 3506559) (lf 3506559))) (node (node (lf 125905692565637) (lf 123158188621920) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912858317001) (lf 119855223881814) (lf 114912858317001) (lf 114912858317001)) (node (lf 1040507) (lf 882806691430170636) (lf 1040507) (lf 1040507)) (lf 123154362794036))) (node (node (node (lf 1207006483456303114) (lf 105563585478680) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 105015911276699) (lf 7114244148) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818512) (lf 1130488178931875862) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195179) (lf 1044949473094664218) (lf 3195179) (lf 3195179))) (node (node (lf 1252017190694215698) (lf 112155823800344) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 125907840344261) (lf 12885606484) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 138001461329982) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375461) (lf 118760410644548) (lf 3375461) (lf 3375461))) (node (node (lf 4228112411) (lf 105563585937436) (lf 4228112411) (lf 4228112411)) (node (lf 1495239061920104460) (lf 981896874993303628) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007251) (lf 936859781019861066) (lf 2007251) (lf 2007251)) (lf 9060401176)) (node (node (lf 102816082665643) (lf 11543756884) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107619411) (lf 8412724223781565628506) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 101166211039252) (lf 2007261) (lf 2007261)) (lf 1116994970222805003)))) (node (node (node (node (lf 1138823) (lf 112158642372619) (lf 1138823) (lf 1138823)) (node (lf 12819226795) (lf 981886979388424244) (lf 12819226795) (lf 12819226795)) (node (lf 16644776136) (lf 123153758896224) (lf 16644776136) (lf 16644776136)) (node (lf 3195139) (lf 972891878654083092) (lf 3195139) (lf 3195139))) (node (node (lf 1302663) (lf 11543756824) (lf 1302663) (lf 1302663)) (node (lf 12953575611) (lf 136347898544180) (lf 12953575611) (lf 12953575611)) (node (lf 9445746397716005126304) (lf 1130491477735243802) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227973) (lf 15570616484) (lf 3227973) (lf 3227973))) (node (node (lf 120407194837147) (lf 8456421400) (lf 120407194837147) (lf 120407194837147)) (node (lf 927851487757353094) (lf 123158188245088) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076604459) (lf 1130512369530224682) (lf 61030076604459) (lf 61030076604459)) (node (lf 3482023) (lf 1071978769453793374) (lf 3482023) (lf 3482023))) (node (node (lf 10625756950164884652056) (lf 1026906483659030556) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1695823) (lf 126450683002964) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 1130534363252768862) (lf 8523817079) (lf 8523817079)) (lf 85769020735499))) (node (node (node (lf 4630618117) (lf 9060728918) (lf 4630618117) (lf 4630618117)) (node (lf 12416606375) (lf 109956800512052) (lf 12416606375) (lf 12416606375)) (node (lf 9224371956933029609626) (lf 1130484879725854732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 936839992025153558) (lf 3211535) (lf 3211535))) (node (node (lf 1812127763) (lf 918836583665713176) (lf 1812127763) (lf 1812127763)) (node (lf 1153027620231151776) (lf 102263037788218) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1603345245797105732) (lf 137999850668064) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3211601) (lf 104465954029630) (lf 3211601) (lf 3211601))) (node (node (lf 1279039888305635348) (lf 136347898544152) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 119311039013061) (lf 1035937872303784008) (lf 119311039013061) (lf 119311039013061)) (node (lf 8523735119) (lf 16846225592) (lf 8523735119) (lf 8523735119)) (node (lf 3375485) (lf 1044949476047454278) (lf 3375485) (lf 3375485))) (node (node (lf 6644129827) (lf 123156845822004) (lf 6644129827) (lf 6644129827)) (node (lf 14966972619) (lf 1117018059967332436) (lf 14966972619) (lf 14966972619)) (node (lf 136905775456441) (lf 8191020978444014092300) (lf 136905775456441) (lf 136905775456441)) (lf 11543756811))) (node (node (node (lf 221195) (lf 1117018059967332363) (lf 221195) (lf 221195)) (node (lf 1107989973884518550) (lf 5772050484) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 105785658228184424664121374) (lf 137999850569748) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 1044949472826228758) (lf 3244315) (lf 3244315))) (node (node (lf 46732801155093) (lf 125357211287576) (lf 46732801155093) (lf 46732801155093)) (node (lf 14161633475) (lf 109964048367688) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780423) (lf 134704134389840) (lf 65428391780423) (lf 65428391780423)) (node (lf 3473755) (lf 118761215803472) (lf 3473755) (lf 3473755))) (node (node (lf 6936696433977169445004) (lf 1026906483658752028) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 120410282221763) (lf 1008916276150272072) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 1130514570432561222) (lf 974931) (lf 974931)) (lf 11543830552)) (node (node (lf 125355399856260) (lf 12886311038) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724066449) (lf 1117015860944044118) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056411) (lf 972859992816402452) (lf 2056411) (lf 2056411)) (lf 136348502523956))) (node (node (node (lf 95118293049477) (lf 981870486713761816) (lf 95118293049477) (lf 95118293049477)) (node (lf 9224227824150620029082) (lf 1026940568519524404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025212113) (lf 137999850586134) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473717) (lf 891803996422455328) (lf 3473717) (lf 3473717))) (node (node (lf 10671546515) (lf 1026932871938015256) (lf 10671546515) (lf 10671546515)) (node (lf 1026932878649893058) (lf 126456722931796) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805189808295) (lf 138001998200902) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506533) (lf 909835988728627270) (lf 3506533) (lf 3506533))) (node (node (lf 6375858207) (lf 1035933477881298972) (lf 6375858207) (lf 6375858207)) (node (lf 114912724082829) (lf 112158642454604) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 1130525565817438282) (lf 2023635) (lf 2023635)) (lf 7113736203)) (node (node (lf 783720904639398026) (lf 11543756886) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569923) (lf 1026940568922259546) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 999890386674237460) (lf 1810621) (lf 1810621)) (lf 12886007894))))) (node (node (node (node (node (lf 155659) (lf 136352327852152) (lf 155659) (lf 155659)) (node (lf 130303739125925) (lf 1026943871886327904) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544308434414017740820) (lf 1035947769519194202) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69826438225983) (lf 936849887495585812) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7526974222789667537028) (lf 1116978477548142616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685107373) (lf 1026943867054456884) (lf 12685107373) (lf 12685107373)) (node (lf 141302345490593) (lf 1130512368188047382) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440955) (lf 936849888300892192) (lf 3440955) (lf 3440955))) (node (node (lf 2214797333) (lf 119852807913496) (lf 2214797333) (lf 2214797333)) (node (lf 1026932878649892996) (lf 123158187999318) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266164902) (lf 16443441318) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457383) (lf 1071965575314260038) (lf 3457383) (lf 3457383))) (node (node (lf 10671579287) (lf 8486403079600620503068) (lf 10671579287) (lf 10671579287)) (node (lf 114912724033677) (lf 8412724216084984234060) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 134705745363024) (lf 1859795) (lf 1859795)) (lf 85770967089180))) (node (node (node (lf 1335435) (lf 7114227723) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 112163071557684) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 1117018060370149476) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 1044957169273520148) (lf 3383707) (lf 3383707))) (node (node (lf 1695919) (lf 5637570584) (lf 1695919) (lf 1695919)) (node (lf 12819325103) (lf 105565599547450) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 1130507970409906202) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 14497022116) (lf 3260743) (lf 3260743))) (node (node (lf 120409073868947) (lf 1026943867054456856) (lf 120409073868947) (lf 120409073868947)) (node (lf 1646665) (lf 126456723128422) (lf 1646665) (lf 1646665)) (node (lf 13355992207350703931434) (lf 1130534359763107882) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3506547) (lf 1044943978355015748) (lf 3506547) (lf 3506547))) (node (node (lf 123708011454623) (lf 1035913683316555804) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302214727) (lf 1026940568519524436) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 5903624713299868942348) (lf 7986798679) (lf 7986798679)) (lf 11543830580))) (node (node (node (lf 11074183301) (lf 119855828156506) (lf 11074183301) (lf 11074183301)) (node (lf 16577405095) (lf 109958276907060) (lf 16577405095) (lf 16577405095)) (node (lf 14832853149) (lf 1130507969470382092) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 936849887629803542) (lf 3195157) (lf 3195157))) (node (node (lf 12013707411) (lf 1026922976333217816) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 8486484160886587736122) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132933) (lf 1130512368859136032) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391829) (lf 14497022118) (lf 3391829) (lf 3391829))) (node (node (lf 103914654638235) (lf 1035922482765021212) (lf 103914654638235) (lf 103914654638235)) (node (lf 972891882211819716) (lf 1026930672914841672) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131407076245678) (lf 1103496270666399806) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506557) (lf 1044949476315889738) (lf 3506557) (lf 3506557))) (node (node (lf 11476983971) (lf 105565599924282) (lf 11476983971) (lf 11476983971)) (node (lf 8781650092566125297862) (lf 136347495776340) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136904835801273) (lf 7453160222693544607756) (lf 136904835801273) (lf 136904835801273)) (lf 112155286732811))) (node (node (node (lf 1400971) (lf 136348502524010) (lf 1400971) (lf 1400971)) (node (lf 34638576115739) (lf 7114227764) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008928926708908190) (lf 1130512368053829652) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490077) (lf 101166211088410) (lf 3490077) (lf 3490077))) (node (node (lf 85771907383428) (lf 918844280247222296) (lf 85771907383428) (lf 85771907383428)) (node (lf 55531042054213) (lf 112163071623244) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 134701584269354) (lf 128108608643239) (lf 128108608643239)) (node (lf 3318163) (lf 127555698245674) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615890572) (lf 7379535384781250838556) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 981897982089117834) (lf 109959619362888) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811091) (lf 118760544362566) (lf 811091) (lf 811091)) (lf 102258473893899)) (node (node (lf 1035923583015338118) (lf 109962706370632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 941365585509941392) (lf 125352782102614) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056413) (lf 972865490374623252) (lf 2056413) (lf 2056413)) (lf 102263641767994)))) (node (node (node (node (lf 548899) (lf 109960223178824) (lf 548899) (lf 548899)) (node (lf 846771849111306380) (lf 126455380951142) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232641372183) (lf 1026943867457142880) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544365527102) (lf 1071957876316946452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1187975) (lf 12886310936) (lf 1187975) (lf 1187975)) (node (lf 12684992669) (lf 123153758814260) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441489) (lf 1130517865746268182) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244351) (lf 8781532972581023940640) (lf 3244351) (lf 3244351))) (node (node (lf 50031738740763) (lf 136347495596056) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630687948871) (lf 1026940574693621850) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915977) (lf 16443572390) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457387) (lf 118761215950928) (lf 3457387) (lf 3457387))) (node (node (lf 14966579351) (lf 981870486714220572) (lf 14966579351) (lf 14966579351)) (node (lf 130305886822541) (lf 9150611993433217990732) (lf 130305886822541) (lf 130305886822541)) (node (lf 991349) (lf 1130534362313244752) (lf 991349) (lf 991349)) (lf 837755296490422283))) (node (node (node (lf 1597603) (lf 8456405003) (lf 1597603) (lf 1597603)) (node (lf 1466515) (lf 123158187999284) (lf 1466515) (lf 1466515)) (node (lf 12765696388194831515674) (lf 137999045009434) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260681) (lf 972865490508840982) (lf 3260681) (lf 3260681))) (node (node (lf 14027071633) (lf 125351036878872) (lf 14027071633) (lf 14027071633)) (node (lf 106115691421857) (lf 900822187169611834) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504023779) (lf 936833392740794394) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 127556637720646) (lf 3244363) (lf 3244363))) (node (node (lf 8043618171440365453450) (lf 1117018059967332376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5436416069) (lf 918844280784126024) (lf 5436416069) (lf 5436416069)) (node (lf 15906480301) (lf 134704134553680) (lf 15906480301) (lf 15906480301)) (node (lf 3424633) (lf 999917877686157380) (lf 3424633) (lf 3424633))) (node (node (lf 864779649745649808) (lf 85770363551772) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7449731143) (lf 119855223881812) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 828743704692031500) (lf 2039929) (lf 2039929)) (lf 11543830614))) (node (node (node (lf 1237127) (lf 123154362876000) (lf 1237127) (lf 1237127)) (node (lf 12819161239) (lf 112155958018100) (lf 12819161239) (lf 12819161239)) (node (lf 1826911) (lf 1130534357749841932) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 7305766419586253045782) (lf 3227927) (lf 3227927))) (node (node (lf 14161207443) (lf 102263037575192) (lf 14161207443) (lf 14161207443)) (node (lf 13356277955) (lf 1035930175990972474) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 999887086058979360) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3539285) (lf 891820489499525188) (lf 3539285) (lf 3539285))) (node (node (lf 103914386186381) (lf 837755296490618908) (lf 103914386186381) (lf 103914386186381)) (node (lf 1044953874766045380) (lf 109959619199048) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 909393) (lf 1130534361105285182) (lf 909393) (lf 909393)) (node (lf 3408255) (lf 1044957173300052048) (lf 3408255) (lf 3408255))) (node (node (lf 15235113123) (lf 12886310996) (lf 15235113123) (lf 15235113123)) (node (lf 6510223437) (lf 1026940568519524438) (lf 6510223437) (lf 6510223437)) (node (lf 9187586568371679461560) (lf 882795696313892876) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 9060401204))) (node (node (node (lf 1206980094170578948) (lf 136347898544139) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11585104749883086422042) (lf 123151745466420) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610177917086) (lf 134705744871444) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244321) (lf 127555698114586) (lf 3244321) (lf 3244321))) (node (node (lf 10470203524) (lf 109958276907032) (lf 10470203524) (lf 10470203524)) (node (lf 112713432342723) (lf 112163071803468) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805324288199) (lf 12349390971) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440993) (lf 891820490707484740) (lf 3440993) (lf 3440993))) (node (node (lf 4228128799) (lf 9150422815860589019164) (lf 4228128799) (lf 4228128799)) (node (lf 42336231399437) (lf 1035940071327039564) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 134705745281094) (lf 2023669) (lf 2023669)) (lf 9060384792)) (node (node (lf 1342130965958639626) (lf 123156845822036) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1728595) (lf 136347495776342) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 101166076821524) (lf 2105565) (lf 2105565)) (lf 1008908580172857402)))) (node (node (node (node (lf 1204357) (lf 112155958018059) (lf 1204357) (lf 1204357)) (node (lf 8707709974640019669132) (lf 105565598990388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136354476007624) (lf 9150621011627589025888) (lf 136354476007624) (lf 136354476007624)) (node (lf 141303889002688) (lf 972886381095862292) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1302667) (lf 125355869110296) (lf 1302667) (lf 1302667)) (node (lf 1432213954964701214) (lf 126452293746740) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 9445746397716005191888) (lf 134705744887830) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3547567) (lf 12349391012) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 125351037157400) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027736550504854511682) (lf 119859653361754) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136355080093896) (lf 138001058709546) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375473) (lf 15571026104) (lf 3375473) (lf 3375473))) (node (node (lf 53328528793625) (lf 85769021194268) (lf 53328528793625) (lf 53328528793625)) (node (lf 8707854109071898132620) (lf 1117004866230616140) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2040053) (lf 134706148081774) (lf 2040053) (lf 2040053)) (lf 85771235786780))) (node (node (node (lf 172037) (lf 123151745466379) (lf 172037) (lf 172037)) (node (lf 1387172460461703188) (lf 136352327729204) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 120410684874907) (lf 138001997799494) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 127554355904534) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 8456142872) (lf 1812111379) (lf 1812111379)) (node (lf 869299194305118368) (lf 1008908577555513402) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504007331) (lf 138004279803930) (lf 15504007331) (lf 15504007331)) (node (lf 3440973) (lf 15571026084) (lf 3440973) (lf 3440973))) (node (node (lf 18143888236557) (lf 126452293746712) (lf 18143888236557) (lf 18143888236557)) (node (lf 119311039013063) (lf 109956934828104) (lf 119311039013063) (lf 119311039013063)) (node (lf 8523735147) (lf 122058139721822) (lf 8523735147) (lf 8523735147)) (node (lf 3539321) (lf 1071984267817238596) (lf 3539321) (lf 3539321))) (node (node (lf 1008911880453062800) (lf 11543412788) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14966989007) (lf 1117015860944044116) (lf 14966989007) (lf 14966989007)) (node (lf 25233924212) (lf 7453151215494289850380) (lf 25233924212) (lf 25233924212)) (lf 11543863402))) (node (node (node (lf 145140366901252) (lf 123154363039840) (lf 145140366901252) (lf 145140366901252)) (node (lf 1107989974287270038) (lf 1035940071326974004) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332690001951) (lf 134701181468692) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522841) (lf 8781532967083465801750) (lf 3522841) (lf 3522841))) (node (node (lf 1220629) (lf 12885606424) (lf 1220629) (lf 1220629)) (node (lf 13624729795) (lf 102263037968442) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041038983332) (lf 16443031716) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359067) (lf 936857585284939846) (lf 3359067) (lf 3359067))) (node (node (lf 103914654638221) (lf 85767544537116) (lf 103914654638221) (lf 103914654638221)) (node (lf 99740291179273090748661770) (lf 981894678385999944) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958547) (lf 1130525565414785092) (lf 958547) (lf 958547)) (node (lf 85770966892568) (lf 1071984269562069086) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 94569074278532) (lf 125357211877476) (lf 94569074278532) (lf 94569074278532)) (node (lf 123709085573325) (lf 1026943867054456918) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007723) (lf 891813890684928012) (lf 1007723) (lf 1007723)) (lf 123154631229492))) (node (node (node (lf 95118293082253) (lf 900805692213133336) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015911211163) (lf 136347495612468) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818464) (lf 1130491477466808342) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375413) (lf 91270472269856) (lf 3375413) (lf 3375413))) (node (node (lf 10256777031044749778962) (lf 112155958018072) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 112713432342661) (lf 119859653066836) (lf 112713432342661) (lf 112713432342661)) (node (lf 127008828350631) (lf 134703329099844) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391845) (lf 999906881764573252) (lf 3391845) (lf 3391845))) (node (node (lf 6375596059) (lf 105563585953820) (lf 6375596059) (lf 6375596059)) (node (lf 1495237412451287052) (lf 1008918473160179788) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007219) (lf 1130517869235929162) (lf 2007219) (lf 2007219)) (lf 119852807421963)) (node (node (lf 102815948431523) (lf 126455380754518) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839151123) (lf 8486511200076538052698) (lf 5839151123) (lf 5839151123)) (node (lf 2007229) (lf 891803995617148948) (lf 2007229) (lf 2007229)) (lf 102263642112058)))) (node (node (node (node (lf 1204359) (lf 9060401236) (lf 1204359) (lf 1204359)) (node (lf 16040452267) (lf 1008908577555300404) (lf 16040452267) (lf 16040452267)) (node (lf 136354476007624) (lf 1117015861346893920) (lf 136354476007624) (lf 136354476007624)) (node (lf 3219847) (lf 1044949472692011028) (lf 3219847) (lf 3219847))) (node (node (lf 1433735) (lf 102258474123288) (lf 1433735) (lf 1433735)) (node (lf 106115691405487) (lf 981890284366020666) (lf 106115691405487) (lf 106115691405487)) (node (lf 9445746397715736690848) (lf 137999716401178) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3342661) (lf 104465954013246) (lf 3342661) (lf 3342661))) (node (node (lf 102814874558611) (lf 1008926169741606936) (lf 102814874558611) (lf 102814874558611)) (node (lf 8486430125394151096454) (lf 1035953271506518116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 58830516477995) (lf 1130514568553513002) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506545) (lf 130857454469230) (lf 3506545) (lf 3506545))) (node (node (lf 1297089471455674396) (lf 1035913683047989276) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 5436465227) (lf 7114244180) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 134706148212846) (lf 8121147495) (lf 8121147495)) (lf 1116978478555529244))) (node (node (node (lf 4630683653) (lf 8456421387) (lf 4630683653) (lf 4630683653)) (node (lf 12819308711) (lf 109956934729780) (lf 12819308711) (lf 12819308711)) (node (lf 9224362949183415074970) (lf 1130491476795719692) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 118758397100054) (lf 3244303) (lf 3244303))) (node (node (lf 3422773267) (lf 102260219002904) (lf 3422773267) (lf 3422773267)) (node (lf 1153027620231119008) (lf 1008908577555529786) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 195720855199842) (lf 1130496975696117792) (lf 195720855199842) (lf 195720855199842)) (node (lf 3244369) (lf 107764488912964) (lf 3244369) (lf 3244369))) (node (node (lf 1279039888305635340) (lf 94568469397532) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 128107132035269) (lf 109958277005384) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438324327) (lf 130854232694894) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391869) (lf 127557845958726) (lf 3391869) (lf 3391869))) (node (node (lf 11208532131) (lf 126455380754484) (lf 11208532131) (lf 11208532131)) (node (lf 16040714443) (lf 125352782102612) (lf 16040714443) (lf 16040714443)) (node (lf 136905775325369) (lf 1044916486805815308) (lf 136905775325369) (lf 136905775325369)) (lf 102263641554996))) (node (node (node (lf 352267) (lf 125353386295396) (lf 352267) (lf 352267)) (node (lf 16711688377) (lf 119852807913524) (lf 16711688377) (lf 16711688377)) (node (lf 105785658223678075989245982) (lf 1130496974890811412) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326235) (lf 999917874599149590) (lf 3326235) (lf 3326235))) (node (node (lf 46732801187861) (lf 126456722931736) (lf 46732801187861) (lf 46732801187861)) (node (lf 15235375299) (lf 109964048384072) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219142) (lf 16443441316) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490139) (lf 127557308825680) (lf 3490139) (lf 3490139))) (node (node (lf 8117288054694580748428) (lf 1035913683047710748) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8043708269824413548682) (lf 9150611991234194735176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 936857581996605510) (lf 974899) (lf 974899)) (lf 11542921227)) (node (node (lf 1026915284114751620) (lf 109962706190408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709085556881) (lf 123153758814294) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056379) (lf 8191029990041315360788) (lf 2056379) (lf 2056379)) (lf 136347495333899))) (node (node (node (lf 112710479093893) (lf 1008892084880637976) (lf 112710479093893) (lf 112710479093893)) (node (lf 9224227824150619963546) (lf 1035947767908483124) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025179345) (lf 1130496975025029142) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506485) (lf 118758397181984) (lf 3506485) (lf 3506485))) (node (node (lf 86871553228934) (lf 1035940071326973976) (lf 86871553228934) (lf 86871553228934)) (node (lf 918844288368394372) (lf 12885770324) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394310) (lf 134703731753034) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539301) (lf 936857586492899398) (lf 3539301) (lf 3539301))) (node (node (lf 10805829787) (lf 1116998271174115356) (lf 10805829787) (lf 10805829787)) (node (lf 112713566560397) (lf 8265123241897275113548) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 1130534361910591562) (lf 2023603) (lf 2023603)) (lf 136348502523928)) (node (node (lf 837765199746654346) (lf 1008926174841929818) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14698569875) (lf 9150612001129799385178) (lf 14698569875) (lf 14698569875)) (node (lf 9445858999802391134396) (lf 127554490105876) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 12885606411))))))
set_option maxRecDepth 524288 in
private def p29109 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d443850a5a03200ac00b823f03ae3362851c2250a9142860629018a13f06fc0eb50878b2a421a84ec5e90bce17742ef8895111a043443880eb02c1426e1ce8548a13333240b68c88a10f08a4843509782d232fc0b5816d1946402c63f50958bba347c7d98d1ca12731fc62f9083820603d282ac66f0c5b1ca4316462184821edc82a871b0bba31f4310816d02f632f46868f83212541562ef805900ba017c6508ce903124152310c7b718fa1c6c847808b0c7e18843279083197a060c80d82b1012606d468484912127153c6825083820a420c07a5091820a066a847c5dd07560ebc846cd011f6633f2845c08b208e03ea841c0b3017a420a844c5dd081e11bc6865087846a072c13646838e9a1a0a842c0af092206d2841d019194142062c285792036096283fc73b0c693dd62b685e11eea1c8283ec6270c1941ee2c786271fcd41e67af86f4a0ef358c8398d84a0eb06b416050738782415a838c16b026e41be045807120db18ec39c8632a0d7177c5698537159d404e1d99012a0d30eac1d78d5c8c471aa404586230c89419e31090658c7e022a831c54f1a41418604583130c7e417e39486a4a0bb090469c501380c61774809505b8b0a15e412c50598592103c18b50578bba11ba82acff1043a414e0158202a02b0874101500b80ca402a7fecfb31ad91ede7fe902d202a08fc3db8d16a09f193c07a4cc1816602f480c8ca28f6f1c6c11f82210bd2178c2ef805f0f6e0b04155824f02d206440c48cc0a09b02f482447b78e363ff411f902d0442060c1278c8100a241340b980bd00be1edc82780a9073a022c31f86210c9e03ec2a78d31076e0ed469c9051881e34aa827c0af0a9e34c23dbc0690f6e1474696504d994a3fc400b802b03ae336a81bc069076602a27fec23f04421c6c7fe8169032206340c48183206d412e823808aa09340e4045503b8e52193a81bc063206e40ea823c64f0e5218fa81dd03f198332046608ca52076041405e90398c823e8c07a4ffd84423ff481c81bf00c640dc028871b0bd2178c2ef82ab01520b041279033207e079c8238ca51a7a0e742798c81017a022c695863f0c42193c07d854f081e34c41db8d38a08f32040b98ca4a08b153c6585043a08232d40bd8c74a08305cc0bb8c94a07f017402f8ca2a00b018c0a890048c971ce43255009a01218a281ec40f01f540ee69c83b1011540e611f8cda9ffb17a42f185df012202ac7fe50378bbe071c101503582e603d2819c145203d40c639d865aa05b17a42f285df042a0864033821d205940be10c902d8382080a815c3bd08dd1a8639c86a08c370e840bb808b0c7618fc30d86210d761a941e98451062140a632d90278e7618f2812c61f0229408e335819ca0434024335501f8bbe177480ec0650259406e2ef818305620aaa80cc1891fe1405e336873b0c8d40562ef81e180ce0782809c37d06c540463a7870b8e821c2a805c5df0bba402a0f0c21d03fd07660ec801903c1403e032900aa01b11bc6ce500b819604c2804c7390c75187e32d861f200f18f4045500580820212801c5dd075a0ea4800cd731f6635fa7ffc051044206fc0f3471b9a8208fc68a46258c4a1c6a7fec2c105553fee2ce860b1ec33d842d84ff980a60b3c1904ff7803600bc0eb4ff588b227ea7f9c5a30e97182c313c74b0c4e1cf639e85e09fe3177c2ee8fef80ca04c27f6c3c108dd3f4e05282aa83973f4c34141c98392072c2c64feb833211da7f4c10d02793f9e2ce8fd49f973f2c3414fe5846e1cb47f1c7410cf13f862c983f108093f7e2d3830b08213f76053846c9fb716ac2cb861304be17327ecc1c50061076e0e0804303b53f5e36387410dd93f562ea860c9fa71d3433b4f99846e19ee2f08f990cf53f461858f408e4b1c942b64fcf8cca1b2639886c89f9b1b1436bc74d0dad3f2e3a6872a9f9315b436d87310e491b463a686d09f8f177c13e827f046207f27e2c6651f871cc433d4fc1805600b425c4fbf889a01e40d581629f7b0a342ff46ef843607f21f6c72f0e621bba1f1c3e3012a0fb27ddc59307e2100a7dcc017005a0bfa7dbc1c303823eba7dac27d1f5e019c0e0821d03f93e1616b8f849f6701a41dd82d706cd3ec6072802b03b90a062ef828705013ebe2ef82809f5b024404a84668d1b1ce43464fab851617fa7d4c095014a06c27d3c05306393e963538fa38e2a19427d0c4e509de16327cfc09b014200c27cec59109823e6e2f086f91f331cc43a141c5838607142c64f9780a60eec18e4f958b8e10827c9c3c501513e460c284669f1f16a42e74f8d805a03b2371c7390dc53e2e06180e6836f11241cd41b3836e02440d945d1882a17427c4c4851f0f0edc1f54f8580d20eec1af4495892a12342ff4483890611f42ff4f81876e0fac048846a88d301a41688f8088cb11a405284649f07061424283b708d53e061bd83b306bd15d629785830aea3dfe226828f0bfd3df622685fe9ef717641a98f7988523dde2f086d71eeb1d3439e4f738bb20d4c2924f718b1e16cc25f8f6f8e5a1bde3a086f69edb11242ff4f6b8b1615f40c3818904ad3da62ec8353085d3d9e06480d302c13d961ec83e101513d8e2c7859d0baa142429985b30c163d863958f5f8e9a1d2a2dac58f0b4216d27aec0d302553d6e2ec845107ea10a22d8c58f0b613d661e683d11711) (ReplayFast.packedGroup 6 0x2caa64fc105193d31e631f8d290e52320c327810518f141a68348d73074e35fa869c63b0115409e8098d449a5309146944b17814a028c2a48b169ffb17741d483ad1a8a3ecc6a14b179a2a437c58b8d0c9aaf3ff46be4cbda1a6355a58bd027030206342f485dd0bc60af465e90e721c233d46808607084a2c5a873c651194132f63288cbd1941438605280a3012e17742ef8367005e080c6744cbd876205a402e808b0c821c54348863d0e761ab431d87390c66409c0c0818d014a025c2ee90e106c60d9c1b490e705a2404c65e805d19f2310c01c813700e1439e8138181197a409c04b85dd014a06341d8816900ba022c31e873b0d5a190438a869121c20d8c1b48fb30c761ce435d90e51a92350c239832d07a5438602e83b102d217742e985df21ca30d46a284250a3a2b24605835904d6180487050e58c0e09a414d50e38a3a2b22813d02718f9438616582cd1ee9437e2c285790322063c12e50cd8bba0eac1d790cca1bb06140c88cc28e471d04391856ca1b732d40c28c9ca0b70cdc1f55027a04e03c405280a320b6152431050d9859e0bfa86ac04701c9409e07890aa993309a414a4c55814a028c2a44c5389b21532328c5850af2402c0c4825d193205fc0c580a50146427c8138c3f21aa194261fc5e70bc6017c02d8061197e311468f90952026103c24e8d2108e620da328cc9902fe402c0b480970bba177c3288c53020a30fc62a8035018a022c097863b02661ce4319806e8ca332640b4865100064122328cc9902d2025c2ee85df0ca204bc0599048a13b190404546518266409c0b4808b21b232640bf81690bba18ec31f86410e721ca438a866b0c9e03d407c80b5187e19440ce8455124930fe61f909d18a943660b4906da0da01ba813d09f193205fc0c5816919a2348c02f90d9011618ec31f87390e5219ac3279026a1b3062c05280a30bba43646be8fb31ada0ebc2a48d9ca1b3029405183a7075635b46ce90d789f61532846c5dd211943561d885492005434e1958312a19713640f34c99a016062c64a90cb0312320c63e909f18fe05a402f808b0c821c5434882991932181c64d90d1814a028c276854ca19f0ec480150cd99923ecc66346518ce219440b480970bba177c08280f501f202cc228812f02660672813c169012e17742ef810501ea066c0599026a043022c81081a0a19717741d483ad19123ecc6435027826604ba30ec0110116409c30e50c9809e03fc0c68254a18f030c86250c3a18632e2862c04f031e03fa861c2691a4d286e06d80d9143542e602780c321711a76394869ca183070410a50bf809e42e60c080fe8d531a5435450b7818603aa836d06d011540a602182050382075a323c269011640a408940e1806e04d402b864701c1427e033899698a7040c6295087847e0af27f8c047213d3f960818c6299a701bc02b8cb78c5a18da63cc0bd01e931661fa8451085530be2288c12825b19e40968c2f201601942f485850af217940bf9033205a32da44cc58f216d04b633c900b19a631e461780650bba177c0bf812d02863164081889899a719e466981d7201616142bc802b037e406412e4cd380ca17a42f385dd0bbe005c0238043025e04c40bf8166996f09744cb8214992717a42f28218932f177c4cb4c2f8cf2324c0c490b9185d1a163a08684996742ec85b473f8e821cfc2f04c9f82da066c07a903b0cdd324e617867918a222cc2ef88cb0bd2174c2f182bd0522421a628c5e900ca17742ef812d0bce3fc4062816700d6402c8288c5118a7041c63b4c2f8cf2402c2c285790bbe30bc12b8259031208841554c2f8cf223848058ac399262b0c85f8cd29587041485f8c988cf317a42f18679193a3294650823f048a0af463a810511c119e66528679196e30bc2ef8cb30b8e314c5618bef17e229d485b82291fc9314e65b8ca51966171c650824518ea17746298465083e32d419d840f1955314e652867918a6327c65b85c704c2011c0d680eea17f171c13046c38d861a5431c431d80a60ed4167831c92c3011c0754679994a19e44b088e0932f071c10d82028cf3329412f8c2f0bbe258449d88cb116624e433c87410e5a42da33cc229185e19e411a4961820631d41228ca0910b22144598a6701b62582442c88501b203744cb4885921a037c44250bd88e211922d9c5b32177178439687410e7d40261968ccd8116402402b4c939926041466650b98bd2178c15e43ed87da11da85bc59d0b6542d63a786d98e821b62859c33907cd1cbe398872e8c87190c04550b1994e402c6414c819902402c65250af8daa1bcc3aa46c78e821b1a856c595045208da855c5850af20972306c5a508aa1832854c2290469429e6a283ab1a9d429603285df040207fc01580a31fe1402e0c3900aa13b01942ee85df018a052c097500581564012828c105020631548198c3c9feb0894651c3b90a91191e323873b0c5527f6651851d195915c62b887b7213a33c22b8d09d19e2089484e8291049e151427d84ed214a320469c857120a227f22b8d0a51a7215e42b885e30b9614cc2ee90a71fea280a853c5d31ff542961e285489983348c68e8cc1207b05ec81e509d8c420894120901b214a429c11f8c7d197a32840828cd9008e075c015909ca11b0eb41d4908ca14f0894120901b047e17a42f3816118fa32f46508c5d0202)) (q (ReplayFast.packedGroup 6 0x1d4234909f0f6e3462234c07508d219e410e8cf48cf311a408780750c8a19442ee80690bbe080c017836506d20d9c1d981ff0af23ecc2c08509219e05dc02e808b0c761ce43198cf918860dfc04186790a6e14ec835810d134d191638d8d4e88d301d42ee86511f66043c867817700ba3464833864f198231fc1208d1680eb1944034810f219e05dc02e85dd08d2029c1b1836706d20b0c1688075213e326468d90cd00721914100c08b0c761ce4319807280eb194403485dd08d2029c1b3802f0bbe33a4100810f0af217743288fb30b021424034836705a20d8c86781770bbe3454303867920262b4c02e808b0c761ce431980690bba0d8c1b4810d00ea310a33cc5e70bca177c1cd80831a5a26aa234c65100d2043c867817700ba17746648051213e32640458ff508d20ecc68d867906cd3fd684f8d2119cb153c6934cc9821e15e42ee86511f6616042848069219e05dc02e85df1992181c67481ff040600bc1b28ce51a5b0434569cad70a6a2b4a67cc03500e533961b4808b0c761ce431985790b02142403a8c43010626ae4d785351355332603485df1a4e080c0e08ce48ca3043c867817700ba022c08784251992347c3288d450f6e3402328c6410e2a1a443284cc9884a409a328cd7f02ee4392087c10f0ca233248754651821e3324651810f0ca233261118d0c8ca319442a44cc7873e0b2464ec32d062519460878d7d1b0a0f0c6b68c9d1a96194482e90408ca30cb40878d7d05920e7c3288d7d073e01743114c9d821e0f0c6b6832d05920e7c02e8175011618fc39486a50ca30c4c30dc4d90a89043e30d810f0446029c04c842502ee01742ee86511f660d8c1bd83670586150c26c8cfd075a419c3528313065633e2328c2231a01186e0878223014e026421285dd1a023ecc1b1836706d20b0c68290cd19f9043e651810e8223177c033820300421942087d0eb022210940bb810f00ba35dc1d1808b0c7a18fc39d87290cea1a942a48d770746028430d46518bd217942ef806703fe080c05481c121cd186e1e18d5d03db0cb40f681b9001e0c4c8658d008223109482790e121b64252087c10d02223fd4087861b044a41bc6a5461b992a41bc6a58c9f19a2406c69c410f821a043c02e86510c360f24664822518723ff401a906c8c37194402e85e70bba17946638069077e0d8c1b3836905860b441cd806b1992089461c861b193933268758cc78ca210947fa8111021a331c6a28225193e332480d8d2c8ca310942ee85df04d241c4010801d0046027c05082030ca13fd67fa906f20ba352a837c2691a46019c4cb8d0c9feb013c8388ff5193a08948764ff5809e41c4212810d021e01742ee83ad21d20f241dc8ff5187241bc6a250e9884a013c83885e70bba17948748069077e0d8c1b3836905860b441cd806b21da08948668c38a1db109487490eb877e1522874cd45048234b2838c42504d241c464c8067132e438468050e7815a0862870c5df00ce087c101802f0bba0efc1b3507184d21094086810f00ba17741d6907121c20f241dc90df1a3e1914837c06906c600d41b4906ea1c3109413585e70bba17948278069077e0d8c1b3836905860b441cd80ab219a02a410f8d20a0e30eb4212805d0bba436c1e483b921be347c65f864500d20d8c01a836920e1437e1dc90dd843e152286dc4250bce17742f285df209e01a41df836306ce0da401782c305a20e6c03590cd0c8a087c10150cd80ba186e196861aa09f347c813c067132e3402801c49107d540066ce840f193535062ee8d1918fe348c693840f0c0e2f52694cc4f2026363a61ccd4b1a92311c21290268c8b348c6228d21084a404c68f46038c8a022a14dc2690ba6177c28e8425084e2b5c0f98c390c060a6a663cc95084a3222005c00b03d9331628e81f0997b17748004c9d8bba350c6a58fb3084a351264cd095084a348a641c36906c531e6196810300ad30d608180f6962f041407b4aa7881e32224fec12d13fa32e2551c51d06b119e631f87290d4a0b0c017832b21960c4a328c3671a3d0b3611f8d38859718b435f429b837a06ec7ba42998c0e0a6a135c0a50146152433c8651162e427c81f81690bba174c3db826b162e427c3db86790ca240fc0b485e90bc6177c61a82cb01160a6431f8c9d197e0af43948269154e2a8c352851d05990b2e1d582ca8533061433c8b17213e30d4328903f02d2022c32087150d220a6430390db1932348a14cc651162e427c81f81690116190438a8691053130d63288b17213e40fc0b48cd5218606146ce90030c03022c32087150d220a52166c2cb014a025c2ee86070a7e0b340c28cc91f660d9c66382c305a20c4c1958cc4859b029404b85dd1afa3ecc1b38d6d05860b4465e42cb8bba43341d883af030a355a135d0dd1986329c61a8d4f1a32352c0c08ffd1906022c05e863d0e76196c3568c790a3a10941ac82cb1816045c166860104d63dd263cc1691ffa17746a28fb31a861a3e207908a8cf32c5c05280a30a921edc2f185e903260af463c8679162e427c32890c3197205a46a08245052a326c3478105017a2b0e394904e8cf3194458b909f207e05a4694808b0c821c54348863b0e7219ac0c985dd05320a5429b8679162609a40868d17033609145614c798ca22c5c84f903f02d2329c6a78d2918f2022a694c5390a7a) (ReplayFast.packedGroup 6 0x9ac84f85dd048a11bc6a042678182427c61980bf1a42346408b8d27154e017404586410e2a1b9431e873b0d5a01d42ee85d30bbe0edc1d982cd1a3e117c303840d08162b341338c0a822f02fc553805d0182022c31e873b0cea196c1118117199235241dc854d09da353208bc223213e34841dc854d09da3492060c0bf154e0174045863d0e76196c33a80c119ea01d405f8111954e017400540c199ea030405f8aa700ba181404586410e2a1b9403a826b1a2a33f467489ab1a0a0ed468681110c0e045c22e40c18c0a0c240608c4b0af2160428480750bba177c5648acd158e14fc68a40c199ea01d405f86051a0a15e42c083090a122a9c02e808b0c821c5437285dd1a2a33a43488c3901823432348c0a70d21181605f8605154f05d40b58ad319b11816302807500ba022c31e873b0cb619d467a800b84d2002a302c60521be33a233cc36907cd181605f8d04822f11c404985dd18160ed42c0857907d614d419c8501180d02fe05f83a1074a0e7c64c8299197902fe2a780bf0c0a427c02e867902ea022c31e873b0cea196c08581168c0b02fc6aa41179a4e430c08b40bf8c0a02fc5538c43047e346a553caa7214502fe302807500ba17742e985df1862427c62183c5077e0f0c66c8c371aba35b46a180bf1a3930c6302826b0bba2a9c6958cf500ba022c31e873b0cea196c6188cc984d2045a618c605154e152410f8ce8954f0f0c67e4605986218142a7871a8c0b181413585dd1a5630c4664909f154d33266aa8c318c0a428c3028c4304d61774695805d1862022c31e873b0cb619d408b8c4b84d233d2618c60500ba022c67490e1043e314c61846058c0a35a46a7909f0c0a2a9e02e808b0c7a1cec32d867519ca045c1348678822f01d402e800b8016045a302cd4f078a181466c824f208118161df83c51a9e029c664823f049e0cb402e808b0c7e1ca4352864f0c0a34e46258aa69ad305d433c4d4f9a9e35562a78d149a9f0f146a781771a19312e02e808b0c7e1ca43528c4a9a9f017405383bf011618fc39486a50a8a13646638d0099930efc053805d1992022a694d0731989137626e8d2d1a9e35546bc8d691a5135e66a483b51a8535a62ee85df04d2181c5664d559a5a363c1da8d729a9f34841da8d1c9a5b0ee41e18d62852f0f141dc8d8484cf099c14b40bf84d202fa695c46f19b134a62ee85df1ada348c6ce8fb304d2438c6be42cd80ea01746ce8d23059a34246be4d1b878634aa684c2c915451816188800d059203ec644451f8092039a05fcac9159a022c28f86050c7a1cec32d80bf022d33660ba81771a95332630d8c318c7e1ca4352863d0e76196c6638c9d18623512662c5dd073a09ac2358d6308fe35a2060c60708be301c1858d0916ae0d0c68840bf818202fc7ba4cc38d46330639d86ac86c701a41b14c998bba0e8c1cf8d5688bf181c22f4c4b8c36331a618c17500ea017400682c9022e09a482741bb8116411c07b407580ea177413581bb08dd2b4e2ee8d491f06330a567c5dd12e701a41b341bb837601d41e283b712e635243db8d0492e701d41e281bb0cf3153c3224635806a0db403886350e761af44b944dd876e0f046b141f380d217741de836705a209ac235836304d207a42f485e50bbe3414809847f07b608544e4832b1aa906ee2ee807504d640ac0dd41f1865e0f4a0ddc07504d617740dd839d08dd06f611190d6837719e40ba807500ba09ac2ee808b0c7a1cec33a81bb03e206f456941f1837601d413585dd08de0f041e28d72837701d413585dd037611ba0f6c32d1af211fc6bb41bb8cf201740ba808b0c7a1cec33a81f1037a06ec028863f0e521a941348075014e0edc0f68d76837b09a402e8cc4837707c433c805d02ea022c31e873b0cea3404299857906121604284826900ba174c2ef84270a3a07cc56781bd037613746188f7483e301d462581f11afe320e1e28c43844615220f8c67900ba05d4045863d0e7619d431d87390d7609a403a8c4312e60d4c0f84c4b80ea09ac2ee846f078a3452621c26b0bba11bc4cbc3b7078a363a4b9c5dd065a42f41e945e780d217741de836705a209ac235836306a20a4408585e90bce178c84a8d1b07420cac69090131f060f6c6228163197e0af409b89728cf319e403a8997213e30e41db9062987309ac82b499780ea265c6744ad39fda35724d5c26b0bba3fb467e499784d6177434880a708dd1a4603385df0406070466c467980ea0a64328cd2700ce265c68a4469876e11fc235429b874e0e8468f90df1aed0a662ee826b021f0f142374075821e01d414c829b059b01740ba8d9d0bba3ecc6b683af00d2022c31d87390c66153c6c290130766269c625429980ea35f414c829b9a960b346864299821e01d46ce83ab00ba05d4045863d0e7619d414c909f0536348a14cc0751a190a5e28d8f7480eb01d408786510cf20a5c3228069219e05dc02e85dd011618ec39c86330f6e153c6a489ab18710a5e0bb805d04d2433c04586410e2a1a4414c90cf0116190438a86910c7e1ca4352863b0e721aec31985dd1f6635cc5698469052d2b4e03485dd1a52363c4d5c3b3134f320c67c4679821e19e467a86218c4233c233cc10f0af217743288fb30b02142403a85df04d234543038ad288d30cb403485dd08b2114c18883d305860da41b24075821e))) (q (q (ReplayFast.packedGroup 6 0xb02045c0750016093c84f808b2086320c2a0400b80ea09ac2ee85df001601a4166900b026200b41b380a7077a420405f400b80ea09ac2ee85df059a0194098802b202a0b34135900b00ea044438d800b025b40cc81685708017022c005812d212e147484c411180ea09ac80585dd044a420408780bf8bba177c032826b026202cc80f81332016022c05f8c9f02f6334205fcc7702e23252045c075011602fc060c1ed0f6d02fe045806904d617742ef82cd026200b41b380a7073a02fa045c075018209ac2ef8221047e0aac02885e90bba178c0de8065203e04c485080b3058206a4054839d03de022c02f8061022107be03a823f0c7e1ca432781ef1fca03d20f7c075047e002c64041bd80ea030411f800b194903060608075001604b40de85390e3506f6060839d214601d2060c00b025a01d416680bf043a089438d8ce90a3a340205fc5dd0bbe01941358131016600ac80f8133201601d4840820318a2137402f808b0c7618fc39c87290cd6193c0cd80f518ed01d6005826b0bba177c03a8ca7216201948058131005a02cc06280bf1a8a3ecc1b38d43014e0e741df83b3077a03043228d4b00be05ec0f7808a817f002c03a90b1194e17742ef806504d604c40628c65020602cc096806119ea427c68c851d0c8a02fc824817b1906352a05fc39d074e06f46a14075801609ac2ee80750536014484f81ed017e17747d9806906a2002c13585df03e632f46558131005a0d9c1d9854f1ac507ce2ee806904d6177c13381f3026200b405980c506ce0e741d983bd052e07bc045805f00b631fc6918c45206630fa0f7c63f0e52193c2a78c8f03de361214bcd27193631cc6c7805f006e040c80441f3801609ac2ee8c75207e32e41d7808b0c7e1ca435281f3159e0b0c1688ca906560c44207846f1969099e135900b03e62b3c01680fe83e7002c65c83b3208907b61df8c42817f40ac05f4075801604b403a829b213e1504805829900ea0a6c84f85410bba177c032826b02620314059900b03da32246348d1f0206017c81c808b073a433c2378d7c83db01d414d909f0a8217742ef806504d604c406280b3005a402c0f6806103e6022c1ce83a9075640320f9c00b025a427c14b863f0e52193c0f9851d212507ce31d87390c5201446398d73006e040c02b83271b4213cc19041ed80ea002c096829b213e150480582990a8217742ef806504d604c4062900b061241a40f982671a3e3224634805f006e040c045863b0e7218a402b832d03da117c23542678bba09ac2378061011618ec39c866b0c52002c096900b052e17742ef806504d604c4062901f02660edc22f85d30c6a1474828819b04cd07ce2a085dd0bbe01941358131018a02cc805830920d2002c096857900c2022c31f87290c9e0a5c0f9851d200230d463941f398be07cc6914297852e326a2bccd1f191231a46be805f0206103620781ba85370a6c166407580ea310c03a840d059a019413585dd0bbe04c400f802d19fa0c942758d10881b01d46218075081a179c2bc8d008bcf002c13585dd08de02fa2bcc3a700c217742ef806504d604c406280b32016022c31f87290c9e31f462e90891869103603a8c43059b002c6504075801609ac2ee85df01360e741e283c3017e15e480581310166031403a8d5d190e319c030840c80eb177c053809b0bba09ac2bc813100560314805800b078a02fc1dc80a100ea079c26c84ed059a36222e9cc5f18fe348401b8c7880eb0ee46828d01073a002c1e280bf014e01d22bcc00b078a02fc1dc83c3073a029c6568cb100ea32aa2a0c00b13f9137663f8c9f197d117e053809b001604b413585dd0bbe0edc4cb83bd196235dc098851d0056080c690440d82064122166c32d073a029c04d800f02223224634805f006e040c666429ba01642aa14cc1791936322414bc51d18fd099e66a9033189d07ce2078c3483df103c61a8c6a822f1a8431440c1801609ac2ee85df194e346403280c08223002c13585dd0bbe32b468f80c1a0a604c205fc17902fa32548058cb480eb186c007c0610c46331a005c00b001e01d438d87b7211d01d6007800b073a428a007c00b00ea17a42ee85e30bbe003c08890cf018202fc1348ac9159a15040f78d9c817f002c08890cf017e177485386451a963ecc1d78cc48223002c088822321350446005839d04d617740888ffd08de352a088c111001e01d42f485dd0bc6177c134811703df3e0c15e8a9e822f3434846800a8223003c00580bf04d617746a481111ac63ecc6bb83a920ed0446005839d188602fc1d383ad1aee07cc6c2400f801602fc135800f219e19441d783ab1a5217746ab40c18016433c05f85dd1b1e36141d783ab198a3ecc6bb400f8016003c68c80c1212a0ea414c8d2281830eb414d85e71a45003e1ce90dc8017002c00787b70c41003e0058225017e328c02e8d05049e310c6478d2d052e02f40b9868e801702fc03a805d0bba2a9c045863d0e76196c33a86ad022e030400581110c8a350c7d98d450a3a2a8c00781ee8017030408b80bf154e0174045863d0e761ab431d87390c6601d42ee800b1a9219146848d4500d2404c1d989a7188d002e06080bf154e0174045863d0e7619d432d80750015030605f80c1213e01d46908d1704ce137468e8d2500a20ce4279832284cf099c060811700ea) (ReplayFast.packedGroup 6 0x172420286c90ea103be30985fe81d303bc00b80e890cb14dc30548638ca23452412c8650baa018402f88631a2a19444128d4b8b2618326a4c0ad07d1351616b831e9a8719a40a04d41897a1a5438643078b2a183217ec2fd00360c1a69cc0ad011134b6022837f1a570b4417f4d298cb61862693c64506ed349622984769a47175439f4d218d8e1bdc25e8567080510c622c84309a3f0fc436384028a4b1cf431f85249a3b183432885269a37161c26884cf00960b4c17f4d198d0e3f0c8564d178e6a101268ac5370a4934460d682ba9a1b0a4413e4d01888e3402684c6c708aa341637684749a03048c21d4cfd896600c267cc45308591cd632d87350b6133d602e806119560fcc36d8ce98d921012672c72f080a15742d84cd9896612c40184cd5850e17fa669c1ab034a02a2668c0df02813336328860c999317842ac85b084df08a41374cc580c2016c65a4cbf80c2017c6564cbd8bae16443064cb9878a151a65bc72f0e1932d61e783749963064c15d4cad894e149a655c3f3085d32a603180ab0151329e00b81d6994b111421f4ca1859e0ccc7d34c9d808a021a64dc36312e60b440db4c99808e077203ac185015e01d207dc40f0dca3e9407d4c958076323c098864b0c65323e09d806e991316640ee4c8786de00f40394c8186de00f41004c7f8896059a63ec03906560c4c08bc11700ad31e61dc854698ef061c065812898eb14bc1cc4c738866110224fc0950126152224cc49f0bde1262635c0c502fe050c0944c69807a0dc40394c6782524074069843898cb01040754c5f830606d262ec42308cd31661db846c98a3060c0d742db85b60b642c6464780be191a627c49107c5312e16a82fe988f0ed418f4c45866a0c7a621c137033530fe1d186909873132c28c4721808e1c843564c37806a0cbc1b88c3580ae32dc0384c338c96408a618c2ab162f0a2458b4c0789223e5258bc22b1f5d27f60c889fc95a70b141884ac981fe00b47d34ac3833a01c483f866c954f0b541814aa387820a6a4fec2251f2526ae1e08322934f192431b4997805603aa3dbc37100e11d3601781dc8e930ed47d3472989961ca2105c20d041617fa3a3c2cf1f4d1d162e3841c8e871a448114741844a152a39dc47f07d51ce609980ec84270b14189420f842617ec1074731844a0aaa394c2cf066a0c0a393c4cb06051c96333856c8e4300ac07645cf8c96173a38ecac30c6d1c56056838701110b5616a82d30b190e3e021820d071e0222387c1770d211c2631386088e0f1864382c67508e91c0605783e48df7030c07f46f98bfe132410681d88de704142e7425b808242da129c2530afe096a378c06120491bbe00d8f8c8403016c10046e98baa41f2007c3a7001d1b9e0308d088dcb0ea482c40e1816e038236fc5d520f51b5602d8cd28da7011c7d846cd8bbe3ed2098c16d02611ae60b68b168d6b0e8464e46b180b633e2356c04703ad1aae2ea8ffa8ba3165c2e845298bae14a2292c5d70a49149e2eb85268a47175c29145218bae1482218c5d9086110b62ec842c88531764214407380b601ca08ac05d022901be02d806e86af01841ab435580c20d52038c05b00e11a961e78372846f165411b42398b2a08e2204c5930811101e2c98406880b164c20242358b2a08d21acc06106b118262ea8608885f1764217442b8bb210aa137c5db04dd09b62ed826c8b6f163c2db44038b26100a305c5d50c15183e2ea860e8983164426044bd8b2212f225fc591097d1a7e39887248d371cc438246978e621b4a34ac7310df11a4e3a086b48cc71d0433146498e521922348c73921a5004639c80108d1f1ce4355468b8d2e1a2a340c6970d0119a634b86688caf1a5c32b46758de61bc2338c6f30dbd199e37986d48cb71bcc36646598de6199a328c71d0e1d193e38e87068c8b1c7435c46418e3a1bea2f3c74d0bcd18fe3a687088c7b1d34380463b8d2a1ba231ac6950d3d188638a86708c371cec34d45e18e92178230cc7470bc118363a285e08c0b1d0c2f0456d8e4e15b22f3c7210ad9004630c80108ba709a40ba82948b9f02f481a411382d6044a2e6c5952151172e2ec8c588b931754306457980ce1bba2b8c5971f1d15360578f8886bf01a41af408980c60222268c59909a10d86034836086cb01a41b241e780a2079a101c067040507ee03381fa83fb019c0fe41ff80ce07fa13ec5df04f915062cb85c88877177421d443d8bba10f221fc5dd087d10e62ee8438863f014c18f408780c6021a042c063010903fe02780fe899f166426744d78b32135a269c59909a513562cc84d48a73165c2e544dd8b2e173a22fc5970b990a0e2ef828284ff177c13f427b8bbe09ea220c0651eb904ae032812a82530194094412f80ca04ba213c5dd08810c8602983208647014c191436785ae3e5a192c52b0bfd044e02e80b7026a044a0afc38707cd05760af85fd02b90c262978390859b12440d942bf82a2010407742b7830a12040d8429b80a60c9214cc481052f0614236426b9f5211b2133c0af07cd07ce373869283df0afc2f882b683db1a5435841bd8e721962098c0b5020203d2096c02d060904460df81dc8183087c2a640bf884e3dd2045c0670bd217942ef902f03fd01d61db80a88017022c00580c100e9022e03a800b04d6177c110823f055617a42f1808b025a)) (q (ReplayFast.packedGroup 6 0x284047832d1be2388c70f873b1c4d37c61938df921f20cac1968e1320e637c26fcc32d00a237f46fc847f00a237ea6fec0511bf944be050808f07cd1c7609b871ca25b16b4284512b8d4e417c7d19065000e03da894c4af09a1449e00f8013089a03b2892c5190a2e12bc26a512389963262283cfe30471140e283857b0a05448604e808f0369447e1958ef28e4f008c0098726a1fb007c009814d01d941ce26590fc8e3b00d438e8070934f04ec4d34e818b3a182273fc52f01060e6a719c2c906a937ae3968fe30469378683985b69bbf027404781b52239269e03889a701c51dee6ef8e7f1bc2171c3bd805300a20cb4760477b9bd639fc6f085bb0b8e01440278259044e38cc288850f0ec21de487d877a9c671dac6f5ce7f1bc2171c740809d011e007c00981b501d644726f0cde1223e040c082809d1d02023c0da801f002603ac6f54de1813a3a04047911f036a013c719804f003e004c08380eb1bc1447e7408768a21f0a248874e8184be3a040288ec8a23b013c716511b865a0cbc777509b8b56097c84d511983ba445629685fe9cff3f6c73f511181ba102273fc769013a023c0da8e7e98fb0b1463e4e9980a6014474c50fb9aba3d4683482349bbf377c0288edd21f63d447714e7f80a2013c71f81051cfd3d46050808f1ea143ee02880130042077474d4f518a220faa740c0a1013a11b26efc0a1013a11b46ef4e2d9c5a04140838dda9c5b37940818e2c9bd3007c00980ea9bbf02740478ddf1bd238c612f81b49bd33d44028804f1bd239026efcddf21f537a60828e809bbf0274050846d2222445404e80a108da3d44047804f003e004c6f4825f036a38c408380eb1bbd37a604e80a108da3d4404e808f003e004c081810504be06d40758de8a223171c1a18f109ea3028404f809d2222446426c911b0686152c23687830a763d4288dd111013a028423685c721f5446688885c701420274047877b0a1e0fac2368f109ac7358c37551178a92141a888d111222b027c04e8051009e094c2d58259213608ac15551138a761822382c7050ea9444612f87689ae70a3c6b9510f888e048c0b05101a2020c0a740c0511d011e4e14282bc8edf1e4c3b747658fce1efc06e8764a21b111c2ff510b81ba43dc884d0532159441e029804f1c8a041474251058ef61dac1858774a207014474b510180a6014487fc4af0a0943f6009802103b943ee78890f98142023c1f550f781ba3f82002c62f0d4e0cb4188800500ad43d60b78294a1e708ac878c28704f943be0c380fe8d5f1a7435750ed87860c7a875c4f3204543a605280950369439e168835e9efb0a247be50e585be1632871c4351f0943860248304a1bf0efc16f8360a1bb334c86550db8c1a19442904d778ca21b724c9c2851aed220686d90dd110203744c950dd81b2037c48450db915e257406d8a628edf1d5c3b780df0ec11e4e86b878701ba1e4a86bc0db01b21f22869c5df050a17fa867c59f0b613eae30a8faaa19b15742af9058a197112c24e4f8f83063e3a861c4532186159c2ae871b8a42404430442258e3608942a250c388a635f485a50bd8bf617e40b1816100820222729c4af1ca534ae26884cf009634aa6a0c537094e350429050b588a610a2858c53509521482855c28f0a5e020c10a50a985e20be4018412d802e04b233dc5950cf5429e75f832b1d81428675d8ec30a3a3b3284fc5a92137184c29c50998e7e158c20246d18d8a1b44209509781b63f82729c50d099d37261e685509b8b394c6e4836b1b89394e1b6836f1ca542567c98476a1270f6c250508f9ebe182a2b6c56d211b196c201508980c6009400a8065210303ac0b2507d8cb615b283dc44d072d41de6f28de3026e36ba839c72d1fc642b2838c23720df1a0439b85b08f9b035c3e6506b80c6019c10a820f0a5a4102834c6410cf93396146806300ca33926a1cd430bc119ee33d85cca0cf163c2d95063894e12fa672c44b035a058a3e6c58f0c32181432d8ce48f2f0d4c290478b86a610a23b9c3f308091d6e3ad878b0ec6037c3b9478b81b603643e6475b8eb61e2c06e8796a0bb0d4c2935059880a415e11b90538d021b3a828c063004a005403280eb02b9413e1fa8f68a0971834823c6250aa1411630686410979410e3288522a083005401381dca07f333429150398bb61cfa81ac3eb072d40ce1148f98a05f114c2154ce999d21812816cd29080540ae2fe82c0a04f163c2d8872d0dee1cfc2b084bea04b086c0e381e69fe7175429f8ff2839b07340e7858ca04706fc0f3501f9a720a3c043501d88da02441f44cc399860d62622c2cf1889406e03083a90d2140562d1860aa0270614054500d89221062805c3c3064540261da83e6a0030fcc2154ffd894e12f27fdc04b154d3fd61b6836b1b653fb631287329fcb045c1884fb5a16a10aa7d8c0af015636e27d2c03506da01c27cbc42506a93e4e33a86189f1f019c10e80a89f1302d405e8da49f0703447f74f75899607727aec04b0061368625a8d8f8b5a16326a2c3bb1a8936260b6904b01f136162918d7f852207a413d4d7d8ce21d5436e86510a6e14846bcc55b0c1135de14e822b04f535ce226808302cd35b61b584749ad31b146b1cf5f0c1132c61488cb09abb129425f4d578c7a1bd26a6c3f11a99355622a85c908ee353e33a87549a9b) (ReplayFast.packedGroup 6 0x3b5a76dc4051db315ac11b4ed7894e34726a1c59301be350a76ac5d519653b462d085b29d9f17542eb8a9a8c8f05d43234e9980b6419273fc3b7203903ee0bd80fa9cfb44ec79f4e598a6e430a647c03b191d10c61fa84308dcf0e9c37340e1820e038236ac0350da91ef622387bc8e3b0e7c38e441f8316107a727c18b1909197601d865c9c8b113473f4e41819643ba662c0ad203d174630885d098e7062c63946b78d6e0224413c019003620760fe80a706c120562b3842e8f7b048c21e479d82461df621d858b1f5d1cd602e805f04dd1ade049809503fa00bc1b043758782328209fc5250e6a1ef402e80610efa20742ca85f90bda016c662837510a20f2435b84a110d6064c0d685d50f3a1784334813e8efb1ef440247358c8a1ef42ca860d0baa21aa35bc7bd103a209c35b8815082a21a43be873510711ade030805b079a0b8c1ba86b70d923eec41c47358b421cd487b4e3f8f6a14b442c4ccd835a432a3dec06100be333465f8d150f7a14b44304ccd8bae1654666481d8b2a018402f8e3f0a5620642eb8ccd1a2a207271fce3f0b2a21642eb8ccd00c2017c68a88609c7f39042978e3f103139063da8e3f997e129c71ec70d0d2a12fa3edc22b04a91f1e0c982c08a4b14943e3852f0f5114962928e3f0fb2018402d83750d6618fc71e45259c7e1f642a7859100c2017c3ed85d70a4938fe29687a89c7b32fc3ed4e3b8056005c0ee4e2b8b121412714c58b04b103061df80c08a3b3c3478f851d1dcd38561748ffc9bf7169c2d085a5185537c65b08b630a6a2d9a5b0c53b0a6e2d826ebc5ad095e13fa6e1d1391e7d30ce2c682d5158712dc01847278b3a3d84304471d858e0dac1aa457989d643b22a2c1c70af1150e0b9810518661bca20fc3bd086a11aa138c543014e15120afc04f02be014420f8e3e82bf057c027841f04e20c9c028832d21f238f233cd0bb0b6d057e20f82710e3a19e423f849100a2013c0af872702e23902393c04f00a238aa0afc491009e0144715832b064e014402787271c76013c028815f1b851c9e083803708e22b0c1b4912e8cf309c420f804f00a20cb471e441f84e20cac1968679083e0144768441f8e3a040c1388727064e107c138832b0cf21c9c028847f1daa1c740818dfb04e1374e0a28086883f37c420f46798e4e19e46eb8dd29bf30fcc2014dd38e3a040c6e94df19bf61dea6e9c7270cf209c419380230026374c2df91012209374e193841d0e4d354e7c9847a990b10d409547b387d61da624487688f5f075c26a4769891e17fa393c271065a1c9c0288edc8e4f09c419580511da609c4393871d020637ec3d683270656354c005913109061da4146876e8f5b01447704727864e028404783eb1bf1057e050808f02bd19e6138832b00a23afc156907322050ab60288eca81ef05ec20780f684e30ab4138867920e63a6233cc05300a23b6a138c27100a60c9c3938f3f0f5e19e2393c05304e21c9c6eb847c8e4f014c19380a1011e1ebc39383e70a5614bc3d987ad05ce3c92393cdf1090a12341938053001632143d7913d0e4d32161938c071ac91c9e02980511db2124489046799e4e0cbc79e447d9e4a0cbc79d427184e2014c0288e7c84e309c402980511dae0c9c0298051065e3a6476787271db50ab602980511d8109c604f809d00a6013c33c816d02d605bc7228e291c9e11f41568271055511f633c816d009e014c0b88e59190a1c74083800b01ae0c9c6f8848308fa44cc70a81670ead19e619380a1011e0fac38e810701ae023c00991350cf2449c6e9901f0eae004c0108d7303ae3a626e9c05300160c9c0288cfb1db212247f646798e3a00dc336907f064e0284047913f1ba619e40384dd380a601446e9513f80a6014409d8dd2a26b11c438e8107033a44ce38e912782661dba32ec13b00e11926324865ca20f02d48244ac382762b0a4d3c03b134d3fb624785ff1c2b0284047838b07cd37de2db8fed0aa11c7602980510e3a37a46fb47af892243e239dc4af099d1c7602a873b0e3a0cac3d78dfb881e1dd23d7c051009e38ea38ec01f002603ac0288dff0f5e1c742e383270a32132c6f6c0511bd9375e2e3832708391c7619391330f5e1cec050808f00a6013c01180131bf6385489882ff06d20e1c8938e031c8a375c0bd871d07d543f634082388e3b014c0278e450016124424791071d0a17fc87e871d1cd5449e6f48e15064e1ebc39d80a1011e013c6ed840f07d6124488e87749c2f10946f14e159c2a37a47034e15865a014c70a4dfb80a637ec70acde91c0537ee193802300260bfc2268383003e0cb40768e068f5f1ebc1938023003e004c6fd844908960bfc0768e149bf737e43d783270142023c1f283831bf638560298e17065638526fdc7af064e37e4050808f224e0f9238ec0bd0e391ebe3d78df99bf201441968edc8f5f1cec6fc83271be20cac22780a1011e01440278dfb1c7e3b4c7719135081e0f9c010913122460e1c10c87aea26b17c489a849aa27b18542ff82b5093544ee1958f30906b103c41a5139865a3d2a89bd069098144be193912e9aa744cc6a951318142023c8985135803e004c0a980e4a267008c0098599060544c61c283e6a0df048c713c22b04f91cee6f4873a9bfb41bc8564df980a6014476c473b8e76014c0288df69be30c9c87c473b864e)))) (q (q (q (ReplayFast.packedGroup 6 0x30cc7cf805100a6027c2a4850883f314ac91c81f905ea0bec1798289045646944c987d70236047c2a291ff0b5a48ac28b81cea45748ac90f52398c2e42d23ebc065004e47823d7c08f0fad07e629587af03f145d607f825283f342d430b844d0a564634031807f03f2264a3ebc0a122ea0fac1c841f9a27e027c0fc921e8f5f00bc00d84b10f5d1f563eb87d5243d48de1e783d114752a0654d8453150148d625485350a4548ce2ec85d7150148c62288a76a45f0ef4236522da45a2a142288a78a45b11542298a6ca3ef0d4c8fb522b813e07f2914c289242a09f4913c18302c148962c78678a44709f413f806724354886032806704fd41460468097036a414290fc289243600c490ec11f23c1486e11882330061486625981d0a42f06d40b14f998b2a3e6290ac16102ca02ac0da4cc98bb2175c60447378e6e33228c6d18d0731484e1cc9211815a0faa80bc0e3202e0672907c73d0dae3da2906c2d106c1482e1a98526a41316642ef82310966163272cc3531cb1481e22a85a5240b14dc3044ed99db210aa901c4a90a7e361480a51c583d2471226ec50b09b94806085827ca3ff0a7411591dea3fb14dc1a98f7323ea14840f482910ace09fc0858f68a36f133c8db84d6a3f73d7c8e751f98a0a14041e1c3c31f4d469e05181911f8d45b6295916ca16b16642958f7c8abb0a448f645278bae1cf436b860d0ca2114c67c90b50216159c2ae85270dd207a48d351f787ea11646be8428a3230fd48c851ed8b5608ac14491eca3eb14dc290855b0c1547ce32084bea3e317542ec8c0aa04f035c0c981609bd737ac8134e278bb2473240ec2911c4d1e76223879d103a14ac7c751ed84fa09ec08d811f0a8a477a5e0cbab23da2f02619c5df006208c46194feb88aa3faa8f7c199212947b62299112a3d7066409e51e98b2a19943348fc30bc2159411b51e787ea10a28c4c453231147962d684b70b19478e22c845317b947867d7827d043a07f28d3c29104fd37ae2af8dea9fcf08ac153827a9a1b3f9c0858d0ca02314fc8d3901120293c962cb85df045616ac2c649f193ea277c4f88f2513d944fe89f81fca3bf03fc12e51dd9eb62e828edc3f5174147668d39011239d42367fe908d0df9475e2fe844b02563eba8eac3f117a5474e2c9873e9f373e6c7fe513f896644fa8e3c681238d4746174902c9efb177c7be51cf8a7e168c30451cd87e640b28e5c2e91a41472622c8bd6a38f157c11a51c5821609fa8e1c0ab0109470606d88b6a37f07a465651bd81be43347fe51bb83d2264a8dcc22b13260a742d5825f0a8a09528d0c4550c1133f626b84d105f633f28a5c3c91aa541a68348238a10319d4333865b0b4a0fc422a914a9f1f0a2422291a106b6048c3ce843b0b0e162c366827d09aa08741bf82fb03fa058c84080211f1d46de2c486cca36b08ac8d9c5ad04b146c620c8540a35f028c0d7502d8b2640b28d6c593235a186243bc0dd10ed420603c9080a35b196c87b5057a0ae43da8d5cd7f0c1546a62ce85d523391e7622382890f39439616e90e4a1fb43f42f051a7895214fc290481d903a209c35b8289024642028d2c28504560a7413e481d805600b440e51a381be3b6a866c6fd0dfe1a0432d91a3046d3b6e8668edaa34715ac20351a187fe049c21d519f87660d828cec5950b6536862ef822b1b41466e22a9094a3330aa413d5197894e3e6c25f50db8bae129c86d519581be33d266ac5df19a9464e1d983ea8a0f141c2d8519188b210a28c7c5a508b21ba28c6c97307660e6a80fd01f12f5462e0168972a31311545e75187851603ba8c2c58f0b222a423fdc15f0ff5449689284d6a30700ac0168203014e25ca8b7c0a3014a45ba8c0c189055545fe016801b01d545f617a8e4487bb0f740545175804645d28bdc5970c2217fa8bcc5a117cd45de08d8162a2eb02844b951738bb640ce2ca9032902b196c37e4557902a15542ab85271aee10ba40ac73d1a3a1b5c40a517185be0b4426741cf839e0704268516f840600bc4b9515b94be456c533516d85ea394a8b5c187019604aa76dc5b10e5a3f8c3638edaa2d302bc1f54deb9bd616da8a6cc2d181217548a6515ba2b629aa8b3c72d0b6d455e28584af22ad2f6e22c8bdaa2cb1294822516381be08e239dc50b0e7545367bb914c8d3f042c148869f044e43c28b0c70b22bf1c642a8515d87a21542889c5a32225456e72c8a60a2b30aa412b51578b5213fa8aac53b1645454e707854f1c0d454629d8bc0a29f3f0c11c488981be037444445078a0e1cb28a6c3f32169452e2018411065211d28a4c3f319563f34201514781be037443a46eb8dae1baa8a2c01b03b9450e010809f040503be2cb80eea283028c0da41cb84de072c2e64bc58a6a2f12294c4a90a7e14a289fc1c109a944f61738fbaa2771424280850f1f4d44e604f8030a26b0f6c20a8496a2670bd426a51318a6e1aaa897c5a11a2d449e025839aa2430bdc1cd51058ca21d4c305510185f6075426a50f98b1e164c53450ef8a764052876c17f0151430e17d839a90ff037406f887e9a3b175c68e47c582be1f1285dc5d520e7167483350538e5a16c280fc19911b9407606f8fd09fdb32dc68a4fd188123e4e8298238901b057c4064f6186863d820e3c1c70436080a7b0c3370a053cee0e081dc9e4b14fc7e84ed78bae) (ReplayFast.packedGroup 6 0x2f3439e863f17b62fc4507921e97e3133c79282e124a92f6e6828ba8979b0a2411587d708a618643bd8671243e10ac1f78f249783172c5be913f1745278e0fe83ed03f227c44f14b77880a409c84a49f183f216a425782890b32177c1158f2513e2207408f8bc116ee17b429c91ed080208fc16d8504978312bc79285a91a3617b48d84b27847e09ea4f8c28904561f5c257852b248a133c1798c3293c71cdc2ca828913c6207439f861902161d3c3388bc113e22e545f88c0a93e340bc58949e3851208ac29591f102161cdc39f86190e9e19c45e08b13205e284a366d22f087d07f60fc86cd03fa175c285851107da165439f8719164e175c2ca873f0e3214dc2a883cf07a22b6a366c1fd03f2278c7c782890246490485a85c10a56142c138851104563c9436683ef09aa26ac17085d7205a27c25aac5a31691283e3bd84551061278e0fc81fd0a1614441f6828917f2175c2ca89cf0e7e186438c867113c627a45aa8a0e93c740bc92189e2964f2b945938b558a6a45720fecbcd16aa0a24091924103f214441158f2503fa47841ff84c7003203ac6c24b5583f2144428583ed0b2a1cdc39f874f17822d54085828924822f6c0fc4bcd83f20a242958aff179a048c5fd85d516552fee920822b1e4a1b341f784d505c240b25e6c3ed03f2142c57f851105122f345fcc10b24822f6e144822b23c23c94015802f08012f362ca8b558e6e1cfc30c87190ce2284c8178c0316aa14ec8ae4b8b85f2134a504c0dd20ad27fe2c5855b87fe478400c8ca487db07e48dc8b1d07da16540fc82890baa282439f873d0e9e18fc4f5879d089e14dc304860f0ab60a447bd49eb8512207611585ab23c200bc91c47cd8baa07e4144850b0e7e186439e874f0ce218fc3e6879d089e473c58d47cd93d647f44ff477d8a6a306235bc44d0a560a248db82f505f640d492543ed83f246e4091924f021616541f686190ce21adc3be87cd103a2f348d6891e96ef1cec1788400903b0fcc7b4842b08b22dda3e6cb8b227e2fea3becba516d63da41fa8b988d6f165492786190ce22ed45fc8c1d07e62f6a1f6c9ef163a048c504924f0b2a186433886050d921cfc38c810b0a6e0fb41f98cab06a21134295855107920e44170840701ba236a1f6c12313fd07e60fc8d6d07da43e43be8a59151a2a641e785d70d6d1df63e682891ada048c1f690f9088e1e742278ecf103a1df476790949d030254236481d9d9e299c7408a6a8f9b0fb454585d721f249a21f6cd6d024646941f6477d83261f340b043ed8b2a0fb484c881c8d6f1cfc3768123088e0a246a984750326113c0b1877d0d6e10f284cc1f91ada42643ce52318baa175c616509993e60a24091844f088e08ac13e91e10522006492b80d724620f3c23a86ed0d8e4262918cb93172e175c29b873f0e9e183a40ec3ed0b2a306c2eb873f0e9e35b460d812305121e7460f844f0a6e20743074edb877a0d820fecfaf04fa08740fe482785c63eea1f6c2891ada048c22381f90f3a113c4138edb05220fb436f89f49db70a2409191a704fe019c7ee8fc6904f2c7409184470512175436f829104fe09f42c58227087e209c7cc80d724ad0fb676d80d702c2064c1f685b68f3b048c223879d0879482e2eb873e9ef709fc0f485229adb35b487c8f7b150648cc7688a6c9ef735b49058a6903f2296454690f907e62a649188f7aa41735b487c926d24de08ac9054e818a6e1cf47af8e80a4170a240fc8d6d21f2482c91986190cb619c492f4f7782163ddc92d520b949a482c535526f9daa2a6a936d23324d33b4453752539516294c91991dd8c321cf43388f5f0c7e47f28a6c0dd0ee535b60fc9269140647742ca8cc90c32196c1f9840501ae389c170873d0c7e3d7c33882891ada4534929810b045636128a6cb8923fa307a6b6ce271992186433a8c1b185a2e4c8a684531ad9477666485950c3219c45db8bc716e20d4c8ee526b9a0a2c42934c59524cf1cdc33c525d80221a641764ff3895e134a5f8c22b07e617642ca86191c4e196c33882e1080a035c6c2810b205e172c7b48bf09b0b0a2492e4d059fe614fc2548d8497b72f6c2154a8187e60b8c1e592651bf20d4c3638a811a09499617183cb08060dcc931c6450d9549867bb9000a4bf0a241f9925b1c4e101408582e101ae497692086cd23c2135400c85f924ad496e8178cab14b60d4c54d5259949a297c8adca6706a6456a92bc16102ca02ac044525587de40b2929d02f19562e5c1a98c2ca27f0fcc7b441fda27e07f4928c019005e0bfa927c5d90bae2fe28f8d2410d9a13426c7c599095e363a39bc5d723e116ce39b8681046a15942af85b2a05f0fcc817524d8aca08d290fc4b30962487a925c289248214ac26784d105e63edc90f524994c2457451e4bab8bb2175c5d55247899e135c25981d6a1871134295807f21854916226852b003601fc17d918ca48714dc8ae4bc197822f22920c58909664782652c0eb245107e614481f902463e3c8d3844d0a5611b404d80a106b60f041e2923f194a0bcc17a82fb0afa161c2c583ff00623ebc2a281cf0a12145a8d3c097234d48fe1db835b07213e3e2958f8f0f7940d60318069011a026c81a523d87e240b291dc15f0ed50076032801d244530ce91c921f003e1004619523980561004904522ba43609ea619c5992412)) (q (ReplayFast.packedGroup 6 0x1ef6144812304fa0a9c15487bc8faf46e45fe8c0b0b560a242c88b9f0846165c529810b0fad10ae7e6842a8faf02fc22587d723da0a4482189f88faf0fcc2ec86110b221cf471386d705ce10ac3eb8b66973f17645cf851b1791302e5fe85ab18460fcc66484230b2e02fc1448a530216046c6058d0d0a6e304456f4d0d87e633244f44c0b8c22112c1ed9135181611bc0a283bd1ede4232664c2e7211932ce30884150a1e1502611c2891846166c4fa853713da172622c8c110c12042c3a785c91f5d308e21185970512294c08589f50a6e27b4608c5a508b20fd47da860897fb46e45fe4c0b8c22105484942a18512048c13e829f05421ef25fed1ed054e0aa43de89d28faf113c89a47bd85121f5c05f812323c23efc01080a906b611843de4bd385ce2cd25e6cbc723a22e4a5c2cbd3179a2e125ebc289017e112c2ef853122f528366648bad17a646b449149f187e6476a2aec3df07ae02a228dc459141907e66bb8f68817f146c0fc80bf181e175c2ae8bd7182102fe0fc855d0a3602fc6118c250b3a2eec1448be307e211541158c0b13e22ff2605c22b017e146c0fc8bbb17c60fc4612855d18460a24091844704fa0a446aa9027225d02fe05f85d70a3607e4605919d235245e2605c58f19662a4a5ffc58f1da1146e115851a96ef175c9074ac3896a2b0a506c3f50c32463c3388291240210aa28dc51b16ee02fc8d48a0c96ef146c4de4a13a15e104a4f8c5b10e5a1cac36c8f5f1a1a10aa2e4c1e90e163d3228dc0bf0b223b5428d4527889e425228dc0bf0b1e27d428d873713e2302c54d86050d92453449d451ba10202fc2c79267142602fc581828902463ebc0f484470b1e175c3028ed70d920d4421f87bd07de113c5bb40bf8456349c2ae81f92462309c6088bbd0b26308c144873f0e9e17245ff85271af2146c05f8be48b930a24091827d052217245f24d278aba349c505508182464692693c55d0b2248c41448d27142a284450184a70a4e02fc4fd4d278aba164491882890246349c13e8291142a1cfc3a785c913f5349e2c58d2697af163c7688bd6a0fb1b0c1e94f6f85c20e4a503c68f0c6527c64f885b68cf3164433c49f19ede418a2aec55d03f227c45035079a11e1c5a82bd07d080d27c68dc89f0a08716941fa84591f6a3f52583c6c71fc127c62ae89f123da0a44583502f8202104a58ec28900564872583c591163a2c348c78b0693e346e44f84fc78d2a35723bec5370ef915768dc855c9f37042c0b04f8f8a6e18247c0d07920c502fe39e86d70e7e1d3c2d285c90b9602fc148810b044e09f27bdc3cf1aa535e622985930e7e3dec3a78d789ef7114c39f873d0e9e1b5c31f860f205e148c14891c49ac7037487e455d9ef6042c4f8855d13b927462d285371ac611da2aec9d113a6172c33887550aba17227bdc9f10512165c11585ab14a53dde2c8873e9ea7114c22a89129ea314dc8828f4d894e148a6fcc4a71b0b14dc2914d6d8a6a2a5a4f8c9f11a4f111c09182891a0210fc8d3922e9a13175c8164d058bae3e6a652cf5120c530ce30684a72085265e06e88d687bb00644cb43d587aa0f7260eccab17f735dc290437386a60dca5f8c35305d237e48a486cb021619448df8fae979b0ba491e4bc188a211da529c5df23c23ebc0158a5295030b6c14d4a53805e10040e647c9902a13023d7c01900562f023cec3cd06e51b4669386dc8d6f0584632816287db133c02581d683fb0fc436841f994a61ebc09181fd03f21f24533879d07da29ac22786b70a6e142c288924914ca47ec38b4a538f5e048c0fe828903f2294c2958ecf17f5294e3d783ed87da1e740fc84470bbe0a2407786130246469c236809b014e02541de8fc7217a10fc158857d0a72117c288841893d70f1423349bb815e06d405283e88fab040423b47af8f5e07f44dd47af8f5e07f44f58a53248a35b429582f50a22133c25984b10fa9294e4f581fd05122984547859324a527ae3d781fd13d60bd4922852b1ada0a2428891b7099e019490f922d0ef527ae6b681fd24b2164c39b8f7713d51ebe3d78d6c93831b5c085913e8f9b1c2c7af92028f5f46e43d7850b03fa1f3485a85c1145e27145168453138209c429b89b51ea63e041e88f4c8f9b1ebc0fe828914a62a2c5308a8f0b261f32529c9bb1502289a3d7c1fd136e294c295844d206a1ebc17081fd1c4e26ea529cbcd03fa2fc45294bf98dae10aa5f8cbcd03fa29345e681fd14a2164c39b81fd0e7a186436b865b0456497a5e6c1fd05122f325edcd091f752f3639b8bcd151e2a2c5308a7b0b2647725e6c73717b62a068ad8a81179a291a5edca8514be29042c98619210229b25e6c3530b260fcc293926514952f060759256941f1b6c3648df893ff115488941fd83f246e40fe49f18246111c14489fe93c7495c2adc04502c907f60fe83ed82460a240fc8447248208ac2ad8f2483fb07f44f883ec903b0b8c81643ed93c60fb42ca81f9141e2072502d0a9099d207639b873d0c7e1864338873f0e9e0a24115881d02162f049358a0497832f042938453205e0d4c8e78b6e941f491429589e303fa0fb40fc8a0f05ea491a507c28904561f5c3d782e1248a14ac39b8a0f179a2ebc423921f17e12f3671389f48f5f4914226852b0f5e487c2674a0f851214ac11591f102161f5c92287370b2a) (ReplayFast.packedGroup 6 0x1a1e1d382c90621193e05b816b0229141e0658e4e855f0acc15785fe84db1e6413685af083509b66f4864f0eea193c3e788570c9e20ec3bd88310f9e20f4050809d08da141c3bd826d04be1ff2136c09d011e0144027801f223a377c129825903621fac8ff82910b16111c3f7843b02163464136464f8c9e1a1c42787dc8d0f37a43d68507106a028404e846d0c9e1dec41884551012193c3bd8455013a023c12f911d0362111c3f186870d92398a3f1c051009e094c12c82910b1608ac21d87f70216166a3d6c7e30c9d1e66050809d08da193c6f487990f591f8e3bf884b0ef51eb60278e0910963c523ccc0a1013a11b432780510fc61e6422a8ee08f33211c3f188990e5a1b1c2ce8de901420274236808f009e1f3c3d68831103e1dd46ee80dd036237f4202813307de1e62423c7e31bd2028404e846d009e211c41d87751bba02740478e30908f193c02784550ef6397c71081030efd1f8e6f487e3107a0274047804f0f0637740da825f20aa21b23f5c09d00a2007c11491ff0fdd1e663cc8d010fd50fde05a83f7082520b6144827c8a0f028404e846d0a0e211a3d1c58f207116d608685ca8b3708a4136450790a6193c426859b0b6a20f428387ef0452212c42b90708a0f16d4418844f10a621342cd857d1a021e64327884b01b2141a2dac64f08aa21342c785b50fee176c76845b5909a193c2da872d0d8e1154418844f10a615f468087a323e23f8441651f181be20b282ac5b50e5a1b1c731d0f71059215e06e881e90a721342d7864f0f9e1f8c22a805101420274236841b1dc1213e3bd84550fc5066e0cd905500ad20d63278835014202742368829003e004c3bf80eb08360374710484d8c9e16ac41a80a1013a11b4423c0511dc216ac20d48318c9e211c22a84531061212e3c184550ee920d643684551075204e2c4857b04b120062ed82290bcd000e20780028c9f028404f85491002193c429877b10ae057c409884f109a14ec029804f23e2212c2888e63106a3d128f8c85702be204c427884d23da43bc1488051009e097c12951ed8e9e478637b8d5c909f014c028850f0a05193e8f0884d10ae167c2d887330c9e213c29d859f095213828f0c05300a2215c896859d02be204c02880530a06143442584a31ee1303627d8c0ca26b112489a400587420012605c0831815333630a8ccca20314bc8804bd3888e2f4a8dcc52d23712b362ea8acca2bb17548ae51858b2a46128eec59121290e560b7860087270e542fc83929fcb0cbc35cc03900ad000e0828005065a3e8c35c800d00063f928edc0491f72039a8eacfb91a19473e06f90ac9fd3012417f4fc583ea09fa724cfe91f8a42b2704ce0902063922799c06500c63cca618c06300d20e625fcc06500c6023404b8bf8813301e41cb401d851201940338097013230c400e5139813244e2818d0310c5513e627c858c98ff0a340d68c7ea38b0fcc20351bf8b5a14128dcc4b303a613428dbc0c902c9073e0e78202a353024c8a051a782fe3fba8cec16702c6463e06289609bf700c408f9222979b37ec5e6515f88aa1c1a8aec5db0bae2b5a566c5d90bb62b328adc1831ede06d289bc06500ce3eba797c5f102cd3c867978f209e67023404b92169c5f01a47174f2f9e5e181c7994bd382422f4a898c46d087944be02584ce8f6f00f43db43ed8b12070c1f6510583123fba653c02b194d38be16880309bcf0d9425882d109a937767178de7020a3772717c103020e38ba10ec21d040543268648258a1f3165487c50bd8442079a85ac3c1063d42661ae83909e33111c84c4ee99dd23c543038f18a1330ffc09090991db610fa84cc44717fa10ec1b081211f3d424e4f891d51759423e08e843aa04f15f48fc4fdf8b5a3d442c64fcb806e015a7dfc2591f6b033c2c64f6f812602441554f51845a3d4238ac0450e293d4e7e585b69ea308bc01840fb816a03ea606c22303cd11ee606921487970f2c23d4f4d831a0aaa423c857108e114441e4ed787ea11647ef4ed5810641ea6bcc58b04a935de45584591151247e7a9891f08b224526aac9251a4f114448e4d0d809203aa659c5ab19653416225917a9993031c064858c996708bc12a4c2383060aaa606c18502c1302e2268c7497fb111c21c4bf9836a05723f7c7ef08aa1faa5f8c5c71de52f5e03b816297a70ffc21d4bcd8b3e2fb25cfc2e71a092e1689b823496573c3c58ec54f1e310a8615087d7817e19e630a81ad05120a7415e42a184561f5c15087370cf11f5e14482a1024609f414887d6942716b428047d78b221f5c76a8b2a8faf44c44ee47af8baa175c5e4451b85d22f4a150c22b054110ae37b915e85430a845eb9231051210ac2e48b8513e248c42c8851b17e22f3228dcb970a362dea2e4c2890246478405f844b0f5d10ae918859105122e845e5842b0a362eb2215cbc717962e842d28289024609f47d7829103d23d42150c7d70b920a849188591051210ac5f78c2d0a363022215c5c9054202fc30a81ad24622c742c8844b051210ac50989f1173e2e846648b4d07b6333422786b702162fe439e4b9fa4621644144851a94270a8450147bd8b4a284c304442b817e18545f98bcb181a0fc46648b6907b63334227893d234a2a74085842b21ed17265948a1505121ef458a853713f616942e44a5399821af24fcc5a91965))) (q (q (ReplayFast.packedGroup 6 0x36bc6df8da9048a4a140df8da3073a174c3d6805709e236cc025868c8f5b0e740288025006600e46d9868d9c5e1eb46db83a71b69174e31485d30d1a406e13190f489e30c9c19584f11b6a36f427989aa8ba7009400486290c5e1a3431085d3212249f46d24d89820a49ba41fc4eb0a8d1d1616792648dcf05c480d46019b1236aa012c02d0e8a36d43008da5004a0e741d683a71b7a36dc21a8972804b36ac41f8dbd004a086c6d682231b82017c93a8da3044236c40bc860303da1b9c053800908dd1b9e3008da50e8a36d421184350dce36da012c02524e618046d280d301a200ac61e8c3b21e13e461e2829888cf0ef47c84025907e36f43008da524ea368c059801f004a00246dc8075076e369c0b681051b7611fc23384351b6e0184824483f9b5620fc93a8da302f61d146da840f0c023694059908b00be36b413b81c6907f36c43a28db5016649d46d1903d207636ac0bd840f211649e46d6821b25123704303883ea51318046d2802d0056017c0308dad1b6e0efc101812712e518066d5928b0c02086c1108dad251a36c2300c60125114a2e3a28db5075e36246e04601a4da36c46df84ed1b821d146da83af251a36b494592751b4601740b98600a51b49d46d1805d02e6190c0f985d2a517098c0e34f8981a2034c27b4745805a36ec3a2928b06411d167c48dbb063636bc3a28dbe9f1300b47c48fa6a5170cec6df44fd92e60d84222843a89ef13dc27e858ca51300ac0f350f183ce13e627a84f8a0e343c42a282829f1336fc19d8dba9b13088c6df84ed00191dd6275829a8af30ca456944f1875a36d41d883a91b8236dc16b8578849b0d0c6dd4009801236aa07ec1cd040503e619b9070801349bc05180091b12041402a8dc11b4e36a40bf8185037e408c7c48dbd181a13646da903d081e0eb432a86a9062900260518009001b408c6d440099b7e136427684f309e237046da83af0012368c63e8db3013a025c61e8c3b03c6093407e8f5d1b5100266df84ed1b8213cc6da83af001236f40c287751b4d00266da840f09b205a407c86550d520c5c004800d209136266dd92891b12369a944c1051b4649d693a8daea2570cdc1b350d1881e0c526c4cdbf014a02442a78db90686400a3bacdbf014a30f461d8daf21a237046c48db509e61dd26c4c169075e36242078dbd031636947c4805d209136268958d8900be00246d6831709b24092943c39f058e0d5a942c6910cd6190c0f9824521ea174c6d182631b4a04148249091016649f2127c16d049d3ed60668fb4849f368c0b7824f1b614a0e3538fa301f14a061968db908fe36ea93fc26324fb04cc094527b82de1a4293cc05f20c949de1dc847f08d949d61228daa9ebb0b547ae526fa4de36ba939c54f1b8149c62a78db8a4df09146d1526d847e36ba935c4351f65499e68c859aa4cb0cd42bc5077851e01dc0b34f2b86560cb4795493f8c1641da445c889122121c6438888b1286037449f488b81b2036c4db4871912621c406f888aa11f111c8474bfb87ea2fea7fac44d0721384e7fa8e129c37499470d836f1b7149961b8836b1b6d1abe1b586aea4bf037452a525b8b32044292cc04b0609480e02080eca38301142cc82d12405265600683109107220c4ca80dd12bd222644491c112c90fb61f681d888d711ac89880a8a4ab03440944b558b4a2d52695cd2b05f9077e181802f03bd494e00c802f060542de02490b6a49f037c7cc4bfb86a62fec21451318136025c0348065226149362f785f11e65492e7f085931a51436e2c890da9eff14bc7bf52498afe162427f4c318a5640d417a8c30a26f08ac89b524780ce019411582809c5715fc7155243888610fa920c137033948f604d809708d948e60338065050e09fa67ec52b19f948ce29584ce9a830e6c1cb82e106a23502917c287245e07dc915522f8062049c911521f84f2163290ecd87065a35ba7c8c4351f211d36025874d060508d62b48234a42f16642cb85189f3b130437f8681249a3e726f4c37d015a37a2907c1ad0935480e1bf830493330e1c64e4963933203744b14d55923e355449652018b5a09727c0cf8110c945c68b88360a3fb095412c818d1f7e03fa5f8cbf11e5547ee0fb8280a3eb176430251f38a5a13428f8c473033d45862fc85fb02c532660df8c98a02f02d40b69016a23b110c225812a8d5f0b1c1ab86af05d939960218d389b970f148514d798b261654453460b8c1639946e5460b8276372a2aac57d1af1087e10f82028aa7175c2a986510a4247d42aa86268aa71d4c30685530c1541c61da83229b9b125c057849a9b97373409a8dca9ccb04e4732505583ce091c0e45031806a01ba770c1c5193102f605e81149da30a340b141fb839a07ea731c3bd086a439a718c423077a439a6fec423025537a61d983e69bbf0cc418e4d4985920e9c1894d01806a015a619c091014a0f9a4bbc6350c71235e29684ce90af18442504853895e142c268484fa42a06040b0429b87760b5c14d484d91ae06644bb484b85a23b6a423c3b1074a11d20efc04b03bd20d62d5853885bf161c21d843f05be3b6a418c865103f0a4415c47fd894e47ca3fbd1610a411fbe0258e2e8fd70df46a447e38c2210542a047cf8b2230ca352c6a524c63eea3d6c4f318891e6601b80b7026a1dee08a903100ad1dd611e82471501) (ReplayFast.packedGroup 6 0x7748818ee59dca2022255c4ab235d3b9613682610ff6028404f805113f21054401854b0a763b925ebc1a917ad156e024855aa2cb16448b2529798ee032c0c391fe83f7163413c81faa52b0bd4919529381a6495a948c4b3037e1342916c36d0d61000e78d8f05075a3c147448f1300063932876c5f102c129ee03290ec94df48b45378a7aa5070c0c17f852b22513cfe7988f3f06523d2a868c17b081e4a0c868504d80ba41322a9c5370aa51936143827a8c37193430d82ec8d870e7c1b683d30d8601ca830c2c51cb70ebc8304dc78bba16341ffc3ff1b8d39462258daa9b8f0ff40184dc59b8a39446e383711cb54a3e2a78f1ea51b032486a528b8942061424b5289a1aa147c26a52878086077256cc5d50bb62b62942c59501be43f292ac3bf06c11c3e02e870e84eb062413a9254a393024405283ea94df2a3c22c8a6e98274724609523588a611445a74cb7a19e32dc91a507982ba059c22391048223012c0885069a0f241a2940c57f0b121402939c0830a5e46327eac5a51fa93b6676a85089c5314348944da3895e1b924cdc1e504b9222e031820e91132224445899b01b229aa110cc9f044238a250dca2312e2037c55e472980961ca244fcda3120e037c4554665943649cc44f4661827a19943308fc30dae3b6293fcdcd035e126a93ec0ab035d258e93e896301b60364534527d921e221c06f88b4a4ef164c2ca8a28a4eb16248094ca584523292819c0df206528162c4822f140910261738408a4e749cc4b480dd10e549ce06f80d9117d49c6101820e8b0b16242bf85850b1607340e3821f0a0149be1e883cd16fd49060b59240a07b168c81e479982d61e62936c19124ed43461d690d0a34316948d0509d80be427278cc02b1e31409e2c39026854312ec1504e33874e38ca932c36b250d3fd62b98ff4a1e318548784579874215e20edc20503b51fae0c090848c9f0ecc3f54029826a193a00ec02900392f362d78bcca26b184489a500f830e403a4ccc0ad133115b62c9856c8aaf17642ab4dfb851237ea7dfc22f1f7d498614582188b6716542d9513b8b5244ea78cc0171e31409e1fe9026a3af110c8eb401d802a007284cc44521312f362ce8bcca47f111491f51e5845a47925a8cb4316ae11545a8431d86ce0c741cb525d8b1e16545414dd38156374a7ecc0471fb13cae0bc86429c5315f4714447d9e5611f2907d11b1dfd3fd62bd85890b0236d254dc3c906a23fd2545c53b13fe366c3134a75817e28d62978f7c916729d454d85a5146a2a2c22a88b2a35f1294256925ca2b312ec28951158a76412a81dc53b20753a4e03b80b09b63143c84f4a679d26171c743426b830a09aa459cecf14ce22cc1f88a351b622a2a641c4af21fe320c27f510983c607427cdc25f058130f612f8c3c9b4b47b48894a9981ae3e6a51aca9b146a42ec54c4a478b26369251aca35082a291c02a88b2a1eb14bc0059186946b28d487a8fdb153143d654d8ecf20e5345e06d8d16a1e3112c90750d38a5e3352848c5992229422e285909aa0f314dc29d8c28a0d330ac29a8c2ca08f1114295835d05e60e6281ec4a90a7e1382215c53708563ff281dd0790aa10ad60a982b503651c062488700a06f0124181502f9a1a134a80dd069097d404e12b825904421a327d8ce7b020a38e20fcc35303f21482674c59319d13e5e2ca860d0bc219043408235097d358e2ca8d629f2b17548d64f5d82da06723ccc1070f3125d606c80dd12e92e161148b84825f04a4097818b087139466e28e509e5f01248bf83029dab0b6c7d34dc1812646ba6dfca3b05d228f2441c8831b7e036c06f88b09b7f242c06c8a649b7b18548694dbb87523e5a6dcc047008605926dbc0c5025536d616d83209b670f3c2a84db18b26181467490950d2e40ba6d7c22b22b136b617484bc971712bc2868b8a9b570a3c0b04da9879a411a6d3c5592449369606d8ce89b47368c4c780d914bd368e06d80dd12b5362603483bd202535f61ed81b69a23391c0818e06993f15f42c58256987b18541468d10987716ac603ce4104ad1eb629783e68de70d4c6be842c8813037c88484088dcb14b426a465385c20d44605460187e20ba420144f1832211b2233c5d90b2649821cac52f1da9093e2c4857b04a909361d1817d0d21091e0748e2c804b0a3415e400d8bde3cba003c0071b5636a40068093004a36d48758dbe804b0ebc3008dc0800f36ac9368db1000e36aa004c48108cd001e123805d1b4a017c6d6800724ea368c0bc800d004a00241268fb11b4e041407a8c9f0ca604cc0f984f0849b36fc3d69024848f49d46d18179001a024c34890650cd6417c81d824d048e36cc6df8da921d6408c6da84d90425093693a8da302f2003401280091f62369c37983951b4a49fc8484247801a023c0468025187a30ec6d7823d048e36a40df8f5c843711fc7c3400d9b5600341118dc124e2086c1268dbe843736fc006821b1b5a08846d8824f1b4e36bc6038dba801b0144004800d1b7240dc6db80611b1236d41d382c91b7e36a46d79023047e091426c8db11b4605e4832905f06261b941938dbd1b764a047ca4d89801a36e40288009076a02a40148dbf09e60ce4623400d9b7e00343d6c4ed24e51a360e481e68ba716b427f44f1a03604a2109c3a10652084a127c05f1b12093c02880250012)) (q (ReplayFast.packedGroup 6 0x42ac72283950382019c02582d10fde1fcc5e99182a2fb0f6c8be51f180ce018c10a51cb8ace101a8dbc2e3055941c61139070a35b16bc28b51a785360d1a8c4c19913a9459e2658e44a29722046f251479c9a040c7064975a28e25d446a51439c8a1f9c1ca48778bae48923b7c76f10ee254a80fcdc10f191d5e05187569633407c58c48018b2a20023b0c44d0ec12f5e1458bd68b0b15dc2c247a79f7a1e9a027c4b7009d3c660168f189f7b12c47de511982aa03a281fc5d7207d30ee12f8c3a8f9f175c3e74c3f82e230fa881c17123e120a691c88289007488440149fd8afa27f24b6c96d244943fe10f8502a1bb0b5487050d785ce0b9447a4d959b2a4892730c07f0099345e0818e60935f158c2eb87af135e345c49d4ab9a2ba4892418c74f106125b62ed85590ac6175c4b68ab91a2e232a854c1ad089631fc0628ed09db33b6465150758bf217942c68cc9252541c60f48280a08b17b42f88210a05f333419e90f083a307dc0e84c13a312304a3c5c3f30f15405e1748af286ef498c1bb4fdf808a31fa7ecc28f21213ef617992329f6b40941084f79994e3fdc0eb840103893dc606782569ecb010c02381669ec712bc87f82cf23f1189e31391a09ea7112c30a8fbc9ea30ffc21c4e818a5a3eaa24ec961205d0cc67f98331067a1272641c0c91a19127689485f90bda3fcc2508e8109390cc689485f90bda3fcc250849b0662320a723c57b0b1216042c385992026030c07f80a3031a391a794c57b04b932760498c9c9db3024c05383e89d030dd46414e7183ca1522723c4b303ce093a717c5890af638ba60cc451183138be12c8257252242f2704c0df19d12fee2538bfa9bf7110c2ff4deda04a408c1084de1993e1a32609cc1317e9371e0488e809b5b417c93c4d1f9a3e1d3a6c4c2a7055202a267ec46d031610fa66cc1051c8d1f6e11587db180e41c2669c211250e08520c8c191015132a622184a10936118c3bf4c759c820972612c1e3237d1d2e2ea874a97fb17542eb8c2496cf030c12c4b5f854a02a259dc54f1e9d2b0e29b8db28203040480b4a7b96a2114c22c8b44948f0a3c521c083089a058a012c615035a0092509c5912089281604a80a5035d027604e8164842f0a3c10b484f9c82213a4fec5870b163b62473c189244d21de3b7887690db0fc45234013802629ea433c0131b8d0ffe00983fe90bf004c7ec485b8026281241ec0131b1120ee0098ac28fdf004c3f74829802648ba407c0131fbd20360098cd888d7004c2354803802648aa3f9c0131bf51f9e0098e2e8abb004c2ae47dd80263d421eac01307a91f16009921a8f7f004c91147a7802633f23cfc01321511e360098ca88f0f004c6694075802601d23c1c01313f902a600980a88eff004c7b24031802600c23bccf9321ed1dbe06f80db11451dae17488e68ecb0d4c86d4761a1a60a823aec3cf0e0d1d5e00980a518664372395cb3b055a2d1c47591ad14851b7e0c9914a8ba314bc8c345a1855a3e5a10bc52f0106085a2cdd1cb22cd146e14582c086b33cd479484251ce10ab62ea85d716cd09de1e2846c84db2d0428d8b5e82bf36b440a8600814307b41ac409f83ee1134041809f05a60b7463a409f80260a246fd803104ee46da04ed1a702cd023e2ec8f7880a705fc0a181ae80a300ac0fb91a6809f078c50940239f6a03fa009c013055a097c01180131fb60ab2011c15f002617443e2876a80430b14175401f8c2a0a3483a40059f460012009c26d0ec2013c011875d0ec2013c0118013003e1f7406e8828803f004c3b780d7055a185414681ad004a05843d38291053a042c3b28f530b35004e010801303ae007c0758dec809f0ab404e801f223a112c8d2879f0f0e1e343b78de080470ab439586150016014c028804f0eae008c7d585770ade15cc2cc825d05220ac473b8e9d0a26023c3bf8f630f05023e028804f020a31ea011c0230a5e02841b0852d055a18543ab828b013e02740298051003e3a7428985ad011e06b40128291053a1524284858709461adc7f78bfd089e168442d886d1076219c2d28f808b431b7c41e885f0b423dc2047c52d00a23a7428985ad0a5e0ab404e808f003e004c043820f23fe450a3abc2ad0516002c009802119124462395c2ad0c2a002c028801300421de43df828b0eae17fc296872a8eaf1efc3b0844b0eae203488147bf80a2004c01081d71d2d1de6028804f0aee15bc12c476190061efc3f387f30ef21dfc6f587608fe71efc009801f0266039486b8dec8fcf004c09982ad0516002c04785990a5a3eac224808704311efe00982ad003e200c005809d004232240ee852d1f5644748d2880f0fe61f9c8d187be901f176c33d92250fb919ee2ed867a901b00840098c89055a002c027801f01ca07747168e090a5a122c7d548038266007c009802103ae03943b78dec8ff710547ed47c5901a057c40782ad011e014c027801f002603ac3e2826d0ff6382406e81ad056e200a837c28920dd46be2d587e2a19f0584662815c9dcb0a3c041852f04312026147852d1a09201e0b8819c9007376c701840f1c151fee0278e2d2475174620a826c855b1fec77280510026008415688070ba21444395c1dd1d2d17462e8826c855b0ab44018ee500a2013c867872b1ebe094c14890ef10110ab68d78ee5055946be00980210a1a) (q (ReplayFast.packedGroup 6 0x175450946538856194c3fb4e479fc23f5c7f54a13a05a159c5094e2f80f602c2658c4550b4a17548cd8cb10dd137868648fff2046095c05180fe9027464c1f144e789ce204a6d3c5ab0b2e3784129421f843e369a711c6fb109d379e0118fc101fd30ee115829d187646926e4c5ed0bf60b026d3ccb322e9368672086cc9b2b161c2c591fc9a3f0b9c5264c758b4a11643844c2f8baa457a5fecd1f23412f362ea9114972b169c29d8ab896db0d9c18e83989573115438449e3972e0ba45e549af985e30b23edc5371165087614e87da838f08740e3825492db0aac64f407f889a01fc89348fd889a01fc89048eb823e3eba44fd18b1fdd216e8bf8d0d2319212e06186b68f5f00bc8a2477f841646723abc18b0ead0c0e04083028ef3037c5cd440785d2101a3b5c5d50c091cde47e890905c623aa332d0d70ed5135e06e877883f712dc26b409fa14a07ea033c067013d17260b9904c8b3704cc332448d845a216a210c2e923790f1e1e38deb217602245fe917920cd100e8e78b6c878f42ec0448a9314b6166c53542ff8a76295a16fc53b1b91090e03280690879080e146910c82cf0a3c911408982ce080c28680890b5e098475542038112080c2db872d0d8e4a8c20142118fce3d420b3c2ff0112084414785af02ce185c91182428423059c4b682fe83a308ac63a827c82cf2ae417f844b011216642d78289003a10842968cd503a21b941308fb51c8e059c2498ec683a30bfc1158089003a0b7c21082110a5a379c2cc844b19aa0a2413881d100564a9415482a70efe12342498487078e0cd475b448d85fe022400e82df08420a240e8802b254a047c15485af089636ac37d852d04c23ed424683411d8d0746296822b05f21e7c4068fb503a1108611585c904850b7e04485af083a1082108c28f0896048c16f82810dca07dc108855b07fd059e1448dab02ce047c03e880c8ab3447c25044218a2e098478b4331913e21f2101d2250ab216c43969067172a46dc3d741e1814e3f4a044c20305fe0a3421084af1b0214345c58e290b5a47cc2fc8331017e02240f084d721120bc42cc87dd20ea1e7a044c5f90bca0bc42d684af051a1664844880f0fba320c83a89e301121e7c93981e304b90cc62d6850d035a0cc2210c7371572108417f828d040644dc4c991a5023607dc812811f254a1b942bd91fe8843108417f802512d91cde14e8ab88b03161c2c09274886740948d342ff9b4e0bfa210c29d179a457483342ffa44a42ec4d742438e6e489211dccc92511087e0c082528423490c425843a8407166412184af04060a3411d852d04220864372807d0b5a494417f82d3059e36840e3821f0a1108ee10185af04861084892896d0bf21794146801f035a009411d829d054a363c7b386b71fde10cc20e90f08843090c10185ad0b3210844b6c0bf157110867dc828d0896007c0d680250d6e08ec14e8d0d20323cc40228c4a8407090c2578599084214b4145821104321b94022925105fe080c1698da08843090c210896c89af08b488444218b5a08ac14e8993234a151494b92008487090c2d784210a2e365224cc04d0061123671784d0848716bc121801f004a08fc28b841d1dc5090e2d7824301d214b424c4243848646b426b42438b323ee4246828d0896007c0d680250d6e08ec1218d0d20323f7c625448d9f7249442cc85af1c4614b41458211091a080a711c5af23b6126628b841d10e2388a246c615050a0a746de82bd091a126219fc341067d12668d2911d031605fc20e8498a54b0be417887f2953344fc54c8772a547158c912487790ee22ca6c0c50d1fe52e562c7873f2176175c5ca4d67855a359c1968d808807100c64ed0bb16050f1e24c83c70f0d080e9308c9d04052c9e8128b26a54318546fd529f888610ea939c0231c82431405283610879495e1ea839a9117019c445523b92460d4c4804db99b72495a7e7c44d24e53f1e7e79096971f3f1c302426d971e09b28d3d23b04f943fe25284e09eaf469c1c84da99b521b2a708c1c721fd371670881031b892cee59d8f56a53b24e429b893c8ed723a43b588ea867f0cfc250528ba51606bc2505193a3260e62044c09d011202447f74d57894a137c6ab84bea2a343a414c4bc5978a14dc8a8510d8bba443294dc093012a152a5e4c01b005e01a44338362978b2f145e447098baa1c227acc53717952e3e7ac8b8f17792f6e1e88bda971f0b8c1738b8e9eb30b941738b70966b3d6459a52999856305c22a8beaa527184422f4dfb8bba37ea93ec5d90bb62b2a931c5d90bb62b12617cc1b08aa2fba600cc2f180140ee2d1903a8d9b1b3421d50799d1204147264e1b88a22df207ec0fd041d384e02a88f89a2f345c7114e119c36384c7084e8d805a0c0a72ace8d020a3952798c00d20f20af2723c4af1c8d2d6e798832f1e952cd659a83cf16b548ee72082528143028430152399ffe0ae2917c5d10a312d76760832d1d89077e26581de89df13bc76a4b5185b63e7c76a4a7b94f62d4491a8b5ca41f00dc01a8006a23f0edc24d511ba41e446c88f4f559eaa153c7a5522b8a16427a13bcc5504ed2e7e2c88b9ea27b02bc1f4503788aa36923e4c2e70f9244f27c6c0491f1a40da7d4cfa922d1489e2c9860d0c820b9c25e85672059488e2ee844721214886945927ca437048401847ef9dca) (ReplayFast.packedGroup 6 0x203c348816d1c7201cc1b78ec30a0e04cc818480f8122024c04683af07563b0476190e3086a15747d646539d8e377c76083af015a374402d833d0ca6401c83f86e51d2d1dbe37d8df48dcb00d476586cd80e60da451f4653815e39ec31ec16b02da399c2bece411c710c966388c6f0bfd09e625380831a820f2432941218a16048210bc5990649073e41e8075072906a61388f1e824314ac2d585970bba1cec8b684af05f63d9c2c688672522409a064c5a90a8102763b788e91306036451e408b9636237a028c59900a2019e0058f7e80a342ac03385e300a235cc1478a43018a019404185991dca3cdc17990471816439413c916f1f05019e2f180511ae60a3c52180c500ca16642be857b2202019c3d386e50b720bd4179880f0a2d019e85580511ae60a3c52180c500ca020c79b82f3208e302c033916f1fdd019e0288d73051e290c06280651e6e3ef42dc8083208e42ac04d811b0c7a185a028c083089a0a3c296859901920144017802d0036411c8a184950bbe0272028c0c9051e14b42cc805100161252028c0830a5a41ec06490c3089a300409083bb077e0d6c053917d1c8a1664147809b00a23b9426584c52156022c8c183251012019c2498261101e370c6f88f1e80a3020c296907b0192430c2268c0102420d6c1478f371f3e216c10b805102c90486147852d0b32326c886848717a63cdc10c40c9813643a4090844d01060a3c2cc80c90c2e29d47bf8167159e4914016809d81d60272064c09b21d204840d48fbd019104861ca80af164903262268c310242026c87480c912e506a6288916922ce3b92090cf371dc9032604d90e9052e2f4a04dc083089a0a3c04d81211dca07540e984cb181639141d981cf0352068c05490ab03ea227c0b280c9005a03aa064c28f089a020c04d8ee503aa074c09084cb181639141d981cf034642ac0d480a903ea227c0b281ad00623f3c06486cc913f227c823921a839f3b941478d73231e290a090c09b010614b40909260813701a4046809b19ca2c92090cfbd051e41340908d73018a290a090d0ab034606a40418fbd209a42a40ea91b9089a14b40e780a7164a25cc1ff812122112c961ca8c0b05ea0faa0e7c5990116073c15787f28ac7158c2b2905895a30d4c2a945cb8b962c9254ac3d5072925b60cc896c935308dc866867f097a196c8e549358b2a18122e5ca950b962b441148bc3126a28245f545cb9852175c5f589350b9626a44368bc2964f16542eb903f0ad23e622e5c29d004a24d45f58c1718564a6454a85951852175c8d2810b240e47bc3a789a90db242042e58c0495bf0dec17e477f80161dfc0ec4aada2da45c251fc4cb05f91c1622a87052341281e48183cf12592786163836f1b76281c0384191876e064206ac5870b1203524c2c5911e611aae2118464886710cc4e146618332114c33044dd8b52137231ec1f503ee49142ae91428a7f17848e39066844b16a4857421d947e278431e821d0d562d245a7853b15be14fc5a389851012089461e498595be18f4309853f168e08740b38b430d562d245a7853b0b322d1453d8465130a2cc472c8b4a930b184c7bf82711b3918f65a790bb1699087659b8985169e278485d8b4d15be0ab412f821d20662ab20e8c22b164e074229fc6ab169e2d545a484a5169614fc25f86f50c7a1382408c59520711c9e2d685990bbe08ac62546ab96962b7c51f859510222d3c29b8f6d168e422c5a688990d561c9c396873302fa18942a883a30c8607cc81c82949edb418c3e786ff03d21a044c985cd15592ac652585cd15613cde0ea81d300613cd62d582609e4717544448c609cfb483c02b42838f8a0a0a732c1051fc9088e1119055047a13e2623c061074e4192609c3290c6e1a7482f82c504260bb426c9158963725f40cc8b1a83ff02fc0ff4c0180c601a41cb4be79802304c5f34b5b9e6a3c8c3038f36903b2d6c6238e7c8c37129c7b486db0d2a12f2208c3f1103904c61f885a308aa46845fe87bd0e9e1d443aa86c70d2e19d47f0841108ee00fc098830d0c351f5622a83f123421ef43a787550d8e19d43ea8fe0998b14ac8994a538b323db2241c59521f908360f88a530e39010e0218cc51cca0834241500b89d6402a1cfc2711d1507c61cf836b03e14486347871c932b192c350840f075a265407b511f841636e2600cc1318014476874929b2282152a746c0171d19445687491689edb14ac7b64b678b564a4a072c6ef01ca1f745b35109888e1b326cac57d1b2940ae2f7902aa1e33b041d68ec8a1af222429d8882a15f142c29c41fb83ee07ea852c78d0431426692884b2a09b46e401881d50f4d4066288909a896714b425981d309a93f5e2ea8bfe9a4b177422285d092db3f5c6924221844225b27ebcfd70ee53dc67b8858c9a9f3fac6a789fe978316ac3088538953726ac14d832105b210e2383d0af22250f2e0c983ca811f0fcc2ec8e270e0e023c1708a9a86bb0d745e04fdf88a63d427e9c4551ea13f062c985951479133e7fa8ff9099d3d4623a8d4f2225301e1158c0704f90c962268324843f184c10f82ba934b26947a88a929ecf0bcc17d87dc9ea3037c5df4f318b2616545314eb78fce0e5a5e0c3fd2132111462c8438929726b406f8bc68dd7172c3758bc0886727cc06f894a843b0a2c115821d13260a742d684328fef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b0c3778e6702662782020c62315a500ee0c981071bea096c7d8400f811a003c2bf80731cf600ec6e8806f026601ec0838df50082039203dc03b1ba2031476480731cf60eac762809f1d7601ec1028e96813f05c423983a3213a18840d0407b818a3b240398e7b02e20eac76284730746003c2c4857f0b16024c676809f1cce0174810406f8076066c6e8403b818a3b240398e7b07563b1423983a30ca602ac1e986c10c42440c01d8df500e639ec0378091026604dc03d40ab87563b141b886391d7d00ee1d58ec5018a3b240398e7b08e60e8c329803b02760ebc75f863920fa01c2039c0ab0c6e024404980950f1a374401a806f07563b14634922d00e63afc761836921cd02ae0558df50122024c04a878d1ba2003c329862d1a02040c0668e388157024404980950f1a374401a800f0afe162c32983ab1d8a02346768cf1018e080474b81c310be0b0c76581dd0976132c75f837118d225dc176406f884601bc05e8e670156374409c8df501a208060238e9681a3003c211806f017a399c0558dd1027237d406387388157003c21180bd1cce01bc09980ab1cf604d46fa80c7240502f60378133001e0244068822b025101be1d58ec5018a3b241d1800f0336374402d82011cf600d412580cd1c72115c05e8e6704ea01bc75e824d0c65115e02d861e84eb003c329827502861b540818df4819b033485f424b818a3b24007817b02fa13ba100c19b1ba20eac76280c51d920e8c0078653032611cc0b882011d7a092c71c83af1d7e115c22d863b0ce63ec40ce4457818a3b2404a840f0d9a3b021d7c37120fa1eda100c0c51d920eac7629103018a3b240b883ab1d8a11cc1d1866b0dc61174303849f1d99066e1d58ec5018a3b241d180ab1cf6066c881883f0cd5066e1d58ec5018a3b240558e7b08e6194c04a8e391f623d74337866b0c5a265435c8ecb1d82153c75f8c4509d63b32062c00f0ca611a473d854704023afc1d78039033603146e884691cf6115c73381351bea003c06386bd2405115e1008ebf0ca60eac1d786b90c521a3c35e800f1d8a0244068812b1c9e115a062c2011d7e194c1d58469075e1ae4314868f0d7a39ec0078ec5012204dc0628e671d86034409584230e391af609982011d7e003c2348e7b0a8e194c1d786b58072066a2a3c16f02da13be75e824b1c71031609d80c4840311a473d8201008a003c74b8ecb03863dd21d7c3af08d30eac7628ec70a9e3e44766445788461c7476140c5818a37d2007c00f1d8d01ee6db8e66801f01ec007809504020a6473d42018756064c05841df9cce398c761407b8402003c055831508ae3afc0228e971d960d0451f807b03bd115e1d58ec51d820e8404a809318fa13642a785471d990c562348e7a8403003c6788ced012a3b2c19d84ef1355003e04a8ced19e2003c76382011d823b2c19d900b064627f47d0420187563b1476483cf0122024c04a83ab1d8a11cc73d878d1ba200d476383a30ca61ac431b905f1d963a5c10084570af20c5475f84d909960d0428a400f9d92003c6e886b50d863b0a35ac3ab1d8a0e8c32986b507a61af483f86b08d6b0eac762809506d20dc43ba40c1a17238e2007c6e51d823b241d58ec50182003c274c54f1d99003e7648ec3015639ec0b883ab1d8a02540498c53001d03060558e7b02e20eac76283a30ca60254676870f07a6153c1b48ecb1d9a030475d9279101e417c35a40c1a1be495406084e91791203e04a82c50eeb483475f46b587563b142a78ecd0d6a136494d470f81561c3a372c3ab1d8a3b243728dd101561c3c2a787751d9a3b2c761874503e23afa387ce7b07563b141d186530d760004387883d1f61000635f86bb0c5a30fc00080568eeb0eac762854f1d9a1dd476546e587563b1476483a30ca6025402d880f1c7205ec34886e4901f0eac7628ec90746203c41fc70f107b3904733480f8ca60eac76286bb07a6153c76583711d9a1d1475f46c3806a0eac76286530d851b9635d83d306e23afc366cca11d8d194e7658653064e402c76683ab0a9e3b12329c3ab16b918f631e90068c730eac762809506d20db49068ec28a0f132c3a643ab815a02bc6e88e7b00b600d41d58ecd0a0e18e402b8e97064e194c76586cd1d82429c37284cb20fe2b7c76183a7200d1b361d58ecd015a374428386391d9600d402b8327201518e61d58ecd015a374404a80930c5641fc31c86cd107e3b2a366c327006a429c76586cd1d2d194e3298ec68c7318e476340c5826604dc73380c5190918e61d58ecd015e39ec0568dd10ca6203c6fa8639066e402c765480f8c5641fc647465382e205bc764926d1d7918e6760862f0c42141c1d58ecd015e39ec0568dd1012218e41d390f11d8611fc20f8c431ccd18e6314805b24f63af49368ec9132a1bec71c4507815e0ebe73d80910edd0eae0568dd1006a02bc73d8653101e3b241d590a7075e015c234cfb1020e431c6fa43af87563b041d7880f1d9202b46e8805b015e39ec31485070d2205ac73343ab9d8e203c76486531d7e02b46e8809501220cdc7d3846906ce0b0c2118ec307560dbc1aa81ed0c72321a407c0af1cf605c40568dd107623b1c3298ebf1d3218b476583430122203c853836719023b0a407ce7b1a021dbe7d881070edd141e315907f0c52194c75f80ad1ba200d402d80af1cf6) (ReplayFast.packedGroup 6 0x840078ebf186e3b1476383b3018312441f440ab876600146fa800f015618bc31080c1026604ec6e880cd810e006c1b040c18766003c1f4802108e211fc0ce81711d9102ae0028df5006e0ecc010800f00ae0c9c1f340978cba374203dc40f0af9010e0218ec5059e01ec1e184e880873b1c75f84711d8a008401a8ec3007b027c1b340359fca0b2c0f8400581d200142388021026600d46e88151029639ec733816b007a3afc0218ec5033a0236337862d1fc9010e01e8ebf006a37440a88e7b0296399c0b5815b000a04cc2388021001e33b46788039033a19bc3168057064e429c76383b507ce0e2c3b4403d806a37440a88e7b0296399c0b58133000a00f46ef8471004206743108e970e2a0e1c6768cf1040a010c75d90f1213900f601a8dd102a239ec0a58e6702d60174099800508e20084762803d1d820e843a1403d806a3744002815b0896003c6788e97071e45ec7658335187100d6002844b026611c4035803d1d7e023473d80351d8a025c19380ab16ba17b4167831d1fd1025e0108d01012e18bc7648621100d00d601a8e67029a00f475f800519da33c4763833d0ed20e1417e84c7099a3aaa01ac08d1cf600d401e8ebf000a04cc2388021248219bc336862d20fe3404038832706d24752055c44b0942432c1ba8b5c811b04cc00281431cce0304046806f1d8a008431986291f4a3404761832706ce2d72037c0210b9d00f60028ec700de38e401e82e1026611c4010800f186e3b142488e7b1eba19bc336862d20fe340403890a71d960da41da90b280df3b1c002813308e2008406190c51d9230dc76284911cf605c40ce866f0c5a01bc6804005800a03440204005800a3b1a04bc021006a3404315862f20fe18840388fa524820da40ef400180420002002cec5000a03a401080ab1d7e39ec0208327026630dc6e8814b1cce05ac04b40ab8082026e1a08eca800b3b1402083270042003c04d8ebf00920ccc76080ab056e039c7c58ec9016638e4207800501ed02ae7628ec1004204cc0a881431ba2399c01a8d010c5218ac0de907f00e23e941b48ec31a1a42dc0598e3902e6265408a8e311d91026e07480210266054461b8dd0812f008435a404188323b1a01dc02108ca355476440219d8e025c6e8805b00423b1401d8e7b001e124404d81b1056e05a40c08ec91c7202ac1938337067a3b048788ebf081e0102055c03b1cf6003c0108ec50922026c8e481b0813700ec73d80211d8a124404b8dd1006a003c6788133015644541f583e3014e0e741da83b307720da42268ec11d8601c416486330d1e0d5c76590a103fe026c91740c59bbe3b02055c021017a3b1204bc0211d8a03941be8ec3015600ec73d8097028a399c0a88df5016e056409981031c7203340628ec90752109437840e58156008476283e300423b14068cec7017b0d0c76540ab807639ec010808d1d89025e0108ec5007639ec0078097036202362488ec680430084046803b1cf6003c05581b109163b1a04bc03b1cf6060404b8e388043003c046803b1cf602ac01081ae815700ec0558e7a804302f40468021007639ec0d380d1200a470c6fa8017020603fc71c40d199e233b401080bd0c2a082c74b40bd807639ec007808d036202ae0c08e390042025e0818096811b023476083a100420f2401d8e7b001e33b4678813302a205140ac81571bea399c05b8b5d020638e47638181015606d405e80c51d92034410f841a81a30564062818102ae0f2415980ff17a629ec1a486f91d2d03160c080c4819b00ec73d818102ee3b24062d0c5019e368423240bd99da33c405e82af1d7a191c75d8ecb1d2e132c0ed40bd801e02f2055c021007639ec763815702b2003c6768cf1092617fc0558ebf017b0e3c74b40ab804200ec73d81451cce3b1c2408ec9092611c40558ec3084a0832055ccf1007639ec010815919da055c2ff8151028a0e0488f8e96811b008401d8e7b011a025e15f8df4811b023475f803b1cf6040c71c8ec70302025c04fc33b1d95025e7208e6719da33c46ca832f06ce2b2410e8ec307823b24213842516ae1154106408d804200ec73d8ced19e20afc6fa81031c723b1c06683331b2a3fe47d08eca80f70ccc76340219d8e3a5c03d80211d7e023476182d11d96012c1a084cb03b20c0479d90aa811b01ec0998dd100423afc7d286370a9e3b2c82f8ecd0682132c3a285151d821364663407b80423afc1e4854f1d9a3b2c3a28b5d1d8e0d0403d8e39020637d47c684cb1d2d01ee1a090b7013a37d2010c32f1ba201ec34e8dd1004201ee1b886370d6100861b8803d20be3b2c74b807b00423b04763833b0a9e402c7664021858a0e8418980210af20bb42d38b070e06153c87f407b807639ec6768cf102063b1c71c807b1d820cec06690bf005a033c7d0832080f70b1417684bb1c7642fa039d0bf1c7100ee01d81931d8e0c540838df51f6201cc03d80e9031a04cc0528e671d92030c0c98d0d1d7e00e42aa8255211e16ac8bf8c65083610746e891611afa27841af8ec280f7064c3b74073832639047d8403b83260c5476481071bea3ec4061858b0afe00ec6e880351a1a3afc03990f1107a3b240b88137006a016c8364073818633b467880ff1c82025c733813713c23b0c16b885f1d2d01be0618d0d1d7e00d419390a7065e0d9c76287491c82)) (q (ReplayFast.packedGroup 6 0x47618ec1074e002473d8021001e0da40088ec500523afc85380e71d920edc0a640299c7200447628369001239ec763833d189d00461b480011d86002473d836d06d6374475f80451ba6399c1e480051bea00845ae803700ae01bc314400980120044762847300023b0c0b88061004230fc33581a0802300240b880011d8600146fa8021011a3afc01f8ec700220c9c19b80851d8100460468ebf0012000476180051bea00446e8836f0cba1b9c3194011811a004476090a7010d004600880291d8d021e0028df5011a3afc01f800902e200047618021010b311c3168056805300040078ced19e21d2416c801b005a0ed4014900907121ecc2f8814f025e3354042402987161eb469c401180220004761808d1d7e0b1c00480051bea399c21280290cbe07b46dd82e30f3100460028df5011a3afc01f800900023b0c01080111cce02dc09a8425012e038a008c09b002238e4763848908e200146fa808d1d7e00fc0008ec300120ea40b8844f00c200843a19065026618b48b580570872429c1fe874880233b1c04d8489091e11c40028df5011a3afc01f80011d8600241d4817100c200840078ced016a040400881bb026637442078ec10e9200b400d82d9025e021c869808481370004761808d1d7e0b1c0028df5007e00241d4817100c2003c1f183eb06d20ed4832869d214e0baa04bc64900510236004808d1c72025c0028df5016a000476183a902e2018401081ba812f103c062408d812e0c9c04680011d8600241d4817100c20084676809b1cce3b2c7638ddf01563b0421182c922d6403c3a18c4708e2114482f831709b2145c2e08a7507c502ae6ef8ec100023b0c04b8327011a00241d4817100c200843a1900708e23304719836907c5026e0028df500023b0c00483a902e20184212861f0051025e0008ec3001200146fa8021006e015c3738628811b00146fa8133027626646e8401186de269a004cec71d9200240088b5d1d920234007821a80233b2404680051bea0084007809b006e015c315907f00220edc23f83e506d20e1c04b4011804200146fa803700ae18a432580111c7202d40b680f480233b2404d80ab1ba20114031808d043a002476080011d860e9c1648021000a37d401b80570c521a8418985a700c2003c6768ceb19de33c405e816b0a8e05bc7338ebd01961e0c1288ecd05aa136c01881b9002202e405d872507ed02f60008ec3074e018434840ab800a37d409d814a8137000476180091d820e9c164808d1d7e02ac04d80610c79026e66080011d86003c03d8ec5076e0f941b486ab06a901ee660807a811b026c046809b01573afc0008ec3004211c423f80351d89023605e8ebf00023b0c0108ec51fca18a4347807b8d561c72004c09f001100f667e84648013003c09b83c108fe416a000c0051bea3b1c0048e7b0002374409d814b225600046e880091cf600146fa813b0296039475f803f1d8e00840558369214e30d2000c03d06fa3b140048e7b00f63b2423983a306d2030400083d280f701ec76080091cf600146fa836724d60c9c733879908463eca03dc0091cf600f41be8ec506d200146fa80e51d7e33ac677807b1cce01740b5832907420b1401f869120ca1a6482f82ed171e084a03dc0cd00f6062c21a846e80f700f41be8ec501ca3afc19483a1001239ec1b480051bea0084764808d02e211cc0ce83d3026a1afc733905f00f615e2066c03d06fa3b140728ebf06520e840048e7b06d200146fa8021077a0d6c764808d02e211cc0ce83d3026604d435d8e67132a45ac71c403d801239ec0728ebf000a37d4010800f007a3b1406680a5073a0eec1de83bf1d823b240468ecd02e211cc0ce8133026a021c73380171fca31f4095862908461b8c29d845c819b033401e8ec5001239ec0028df5018203847608f8521c6108c3cc8e6681c300f476283a101ca3afc16280c1019a113c0048e7b000a37d401f8351004233ac6778fe518fa18a435081bd0af2169c07b8471083e399c02e80b702d604d40708115022600448f383f5045212b47e440f7804200f476283a1019a002473d80051bea03dc733843506c503de02e816b026a1d0a066c0091cf600f47628021001e3b240b88473011a067409980cc811b039475f8021011903060728ebf064e0ca41b38ec0807b002473d80ab1d8d0026763800f0012374401e83b306fa0302068c42312e500f67638ec5007a00840728ebf1fca18b476380d11c7205a4733805d01ee05dc76483bd053103de1d0906481a30e8476380730042039475f8fe50c52192c31680f71d92120420f8e6700ba05cc8324073800a37d405980b500e500260728009064e0d9c8534009800a03946fa80091cce04e475f803f004230d41b480d08013016c76380051bea00840b48e39016a0024764817b02b6066c76090f10819066e8958ec682b73b1c0b48e3900123b240028df5016a039475f80211d8a056c01ec03d1d81056e19483a101cf03dc20786550d522b4a072cec7000a37d4010815b1ba2039c76080e5029604ec09c8e7b1cce2d7473e862902d238e44ca80091d9105a606590be81cb3b1c1d9833d01c9056e763809b1a59053624283e882973b2c0a58e9700421b543948b5c82973b1475f8021186d04de021841881cf0ccc1b340e586f602ac3808e7a81a300146fa8e670272) (ReplayFast.packedGroup 6 0x69c0d081b108aa17540dc819923ba06d45c641b991fe06d6287909a836317545758f770dda3fac46941a78baa069c51d8f970e55069e22a85d507a211d43768fe31eee100c52a419d835e04cc0d3819d15b60f440608aee833b06742d4850b08e2184c8d841a7835e17540d881a723a61bb47f5876c8363406457341af9fae206c5b881a78baa474c3768feb00f50686193853b206e27fc3aa867502623fac47a419d833a068459989ff0e9e3f8c51d91cf165d06860ce845507a205a423a86ed1fc6295c8e78b6e833b262c0b4898082d71df460a40cd819a0514502403f808600fc4638037119d00fe0ce80f5007e22f41e780430b2a233c61788c0807f068401f819b0a1622fc43984af02d648ca01fc8c9033a03d446781a7119e14ec2d1819d01ea1d9c889874f0ea21d4c36386970d3618946d981af117e23047f08fbb07ee00fc25584e0835f0f447a841a788aa23020cec19b033a1fec45c419d833618442cb819d034e06bc29581b1040622e20d8c8bf119e1754439859b249623020d7c8cb117e05d45cf88c6834f069c43980431186233c2ea88bf07e638220d3c19d119605d445f8b9f118e0686028888c833b05d445e8d79119e17544658537079a412a0cdc8cb119e23340cd858f2415066e2ce905282f705ec22485970c22434c87a88b9194a23820bdc17502f61304173889282f71a5444e81778baa24d20bac8ef112205d446886130516010c0bb825f1876422c45d88f311da168c408883082ef010c0ba872b20c61bfc34085cd187622ea0bac8f1013f0ab404f416f88963f620b5c2e1203a010a0b4c3d11fa5056e1e2803c829f17b410c40cd82fe03320a6c0db12d904de2bd8136829712dc61241418bf641d209dc05b204104e62ea8626826f15cc2c0413584860842095c0d923d5049e2858ff2824b163c29f411789521e5a089c8b302262a1c3fe8113197a2a1a089ca2f0226422c546858f0bae49a2089c9bd0bae28bc1458a890a6a044c546861304be2a3c13885a31a7e1cfc4184113951228bc2cf8cb72376044a08ac2f11ca5044e07a85b10f461cb2036c353021a392493390ad02de19f433b867f0ca21b5c34186591ed210b413781410ace0fe41fd81eb00da14841d8861c8203165430c40f798e6487a07aca1f006a231426b8abe81cf406c2b08f9681cb381c2e38e1c81c735bc1958d5881c3226c4e180dd13e503360a2901e818b25d44a840c18a6e1c12021c043018222d407187fb1141010e45188a7008622bc3e488a88087033406280e10086229445183cd1af22f3445b40cd818a22dc28891af0199010e45b88a90b4a010c45a85b11af21cbc3b54043916e033407288a3008622bc45385d5244d010e45b80cd01ca228c22488a9008622c429d830b01ce03dc54d80f50b8e09c47a040f7915222dc4558d770e0e3b5a07ac8a311522a6c458830b116e14ec1388f0681cf22a407288a3008622c418588b70a7614ac26782711e89039622489f907b644d420a88b1089e0394457852b05ea3d5a072cda5116d038e06688b681c3010c45840cd915235e44568d230e9e481c4594043914622a402188a51af2229c41386c91d9e1812021c4af0a16228c4549233114e0b8402188ad17b622da021c8a90ec6048445588b708b227e445188a90b4a229c02188a5104e1b144598f5f2409010e257850b0ec648cc17081210085032628580c88197112486940c5916a030645985d717fe22a205ec4af225202ac7bc4015804e005483581d68177037c43d40b99fc24444171821c816f48ec49c40aba25e134204fcbff0439026e2c98708812f12c426a408d8a6e11342978278810f17542d283f120ad021622a89d0810307f487b407b8b4a11541f885d50b26466c9258c2f0c321c24374816f0cce0e94883841280e710dc220406f8b323a0202bc28503ea0a7c13f401b8b3211142958dbd234a264c14e8127024a07d400d882905e60d7200dc52b00360bec0409101209a495c25785168087389c455404181be268a01dc44922f500d65308af9005300d45d885950052422c80c8bb316722ee401d8b6b079a2f3201dc9ef00522ee401a8bb121162ecc29d8c3b156e34940288ba5132204346088b98806f17547cb40359f2e17545dc4029976a175c5db9073177100867cb856521f5004619a8ff8801f106c6c940099c6a041473c400582ea49e2000cec70002027c002400180023b1401480091cf6003c8018ec68003000476180111d7e00841978fe5006a18a431584710d1e01ec38e92351d9100a60088ebf000a00047618021076a0f047628ec9065e3f9401a821d0c52114489040118082004402180048023377c002cec70052002473d801100023b0c0028df50042003c85f8169019e0adc7338ec9084e10941984029801239ec008818100023b0c0028df5004204cc01b8ec7217e01cc0b480cf1cce00a424084911d922d740bb84250ef500a6884803a80233b040008ec3000a37d40108037002200a408b8686805300440028df51c7202d40008ec31d820e9c0308021064e2d740148ec902f606ea014c0090a9a39ea008c0111c723b040048e7b081e3b247638029064e15345ae4029801239ec2408185000a37d401b80011d863b0416483a70042015c31486a10d1e352471983570a6a108c4f58ecc802300146fa8e39016a))) (q (q (ReplayFast.packedGroup 6 0xa748d2899309aa368c812916b1e5102de487806100be240444389390842010a043c93d08861774021893911c618542ca876b0d2a226c145909120c624ba030c8e30c2a018404381671135021e030805f1202016c49c88e3124602dc48780870172172c6d1889a817306b4225828d21621c3438886c90ce22a62043c923121e017c05b88e3035a112c146890112720b84043902f089e283c3c5408785c205d47dc879d0d6e2704359406180c2035c49788e3035a112c02f89011272243c17480b900d63b440858087124647147e6913e810f238c0d6844b017201ac768892f00be240448782e900c2035c49c84a700861654091893d007e08a4043891a8173018402f917f21c224bc480890f05d2035c02d80b91e3231946e740b99202248c05b83772389018649c892f094e017c4808061121e0ba401f893d121e010c11489390bae246c1f885a50ad90186471828d089606b40b0810b18fe01ac02f89011272443c49180b7121e0ba4368913e80bf016c02f8ee51135017e224805b11c618544b1805f0336226c86980e918ad017e4b191730085016e471821f00c2035c02d8963010631fa02dc04301721bfc340805b00c2258c05c86f50dae240403080d7043e238c49c844b035a36ac887810b00bd02e605c892f1272240470a890e843f076405cc0b91f86017205cc89b00c2166447180430a5a17340cd85df1ea6258a030c043229e017202fc923209e246a02ec0430b2a1dac49e405b8b9a00fa02cc65b0c01006e05c85b704861cb400d870b197e02e46f588b280371cb402f801b0e5a017c459401b8e5a092c2cc86d910d609341428e3f0f6a006c42892a1043d006e36c8693017216bc02c805d00c2016c65a8cf91032006c421424d8d0a1cd43f8405f8db21a14331805d00c2016c02f87e50e6a1fe414e882f19a232ac3d2906f1091092e42c805f10c1090e05c88050bae2ffc3ff405f8172018402f8fed1131087e02e8061108610c441c40b9843e02e4405421f8baa02e4030805f100a345432883070f85086e05481f51fcd084606e803482031764080413f8ce2164430c40b98436084405c828d0016087a05cc21b0422090c00580b90a4a010c3c487a9230e036c2218cf50fa502e60058fdb082a185409f828b04a202e4126413f80ba016c3c2875f04961ec205cc597027e37ec05c8759232a1dda05cc05d00b6037467a80b90f361b3c3348cd084a311242e8424d80ba016c3c8876d102e092e7e38cd0848708443e587710f2a03641268254843f04fc6824211843e08443d0421f90d21f7c10f824310ba32fc389868b0e6a0a743fa42438f72086c30a805d00c2017c0b385571089087e012821b8436087c1218781043e086c12188450fbe20ac06e8cf48487092c12887cb04861b84345873504ab30ec3f44251827e0174030805f1956452436e82e10ca209444598cbf0fca1f64294873b10490946030805d19561b8434586dd0c8a1b6c3648cf50c26165c02d914d01be1cd43b3875914ea32d43b6424b849620ca126cd190e69092e3bb87d31046442c61d87ec848701740308cab1eb6208210fc21b10aa210441b83f500ba018421781130dc21a2c39a8c3b01e9086e10d8c3b0c26165c10f87f90baa1fa43e0805d00b6350c09f82030f1d087e30985970486087c089424380ba017c0e5421f8fca14943e88203007a1e2210dc06100be21bc3ef886904361fd439a88630d11086e10890810f4108463ef886f0baa20ac02e805b1a8508361518b5e840b010c856803e8403430410c41ff80621f148fd41fd8226010c0cc895083e33e6411489ca83db03a43ad8e0c83d7421c16041df837e4a1a0edc67b007d06f6074896100ce329a0ddc2e9135106e671d896083630e141f141af903e1d2a098c4550a7605a47a883cf206e04c20d3c48b00dd068672b81051d1d06762ed8f7a832b050c07440a1911e46244a0409b85d23e7201ec4550baa00f43ae803d06d20f3c382853d08e2169422a809b033a119473f8423034206640ca80a108da062c0c78caf0b92322a050c3bd078235d46af8061059202820d0c471033a00f41b48e7f079e04cc1358cca833b00f41b483cf0e0a14f429d84710b4a115404d8d8307c60c9c0ce8ccf08f244f437683b507661b646b58d7b0b6a0b246618d48833b11c41f18327033206540ce83b5076635ac6bd82c900c2396a0cec3e3064e0fa40568c491a0218b474c409b8a6e1c2404d8e7f04ee362a04dcd9b1db2360a01ec5d5007a164422a85a50e1214dc7cb88b2807b00f42ea809b17760fc470488b2813711542d28537130a1c2201ec19d097614ac0d0832705ea45b40d3851104e24a542c3809b035e14ec4ff87550cea3fac098890d0a76111422a847123b200f45ca41af888a144494a84a30b0e45b413882f50a5611542d285d508e206bc8d0874f0eaa19d47f589330e361cfc01ec3511b3648fc01e41afa2da06c204dc1a1034e06748b684550b4a06bc04d810d182206c629b901922a9026e6018ba90a6e026a0d7c47108ca06740d0916d04e211542ea8a8a834f06740d0916d064e12ec7eb85cb0a7604c48b68fd70b9627fc3aa86751fd6243a0d0c45503420f4406084750dda3f8c2e688b283433f5c22a85a503421d3c304920715c62d948458df0834320440ba8199010a22ca0cec19d035e) (ReplayFast.packedGroup 6 0x2ac193809d0bea17dc2f585f300c60d2c03a8325001e325c1228d0e817b334c0ec40758b323264687400f9ade040c7e58629132a366423f800e80c702ac193809d0b3215cc2b785f70bd6165c1a190411c76144c26c80bd01e209844b080e300ea07ac15e850905460a940318ca9021d01d62b785770562266c03a40e39aca31b408190d11b2102f604e80ab068632441228d068157016490b80e30b320ed43d78fa6813f012c2cc85f70be607643d78c89060a0e1c100409d8b32165c69d8519068634ca007c597001d023e06d8e4680b3027c04780590b2e043405580bd024205d410e82b9013a42b433f865b026a2cf484b8986826b043404f908b0e56168405e4121813e043461d8121013a05d410e80bd12ce2aac7c990968243023c04f810d00b2165c055410d82ea0874090810d017a135c0478059013e260c0808aaa824302f40ba85cd0cfe196c10e90f715b9043605e810d047203640ba410d9f860b2c0bb80bc8203112c13c40bd947a289404f808f043a05d402c8597055a21b44a980ab80163d4a047c2ad01561cac0478f970225023e055808f056e292a047c0ab0e5604847e08059013e0adc51e8a4108a6289461d909b14320b0c233810d011e254a055c121057202ac5228b3d16a605d48a6865b020102ae04f80ab08321372055c175013e142c02c873b211604842d58597083203242f18f6314f6119405e82451cbe02ac0828226824304d404f812104be273209ac09f0242097c512809f0242177409a815b0b2e0164147910d0b860adc055c09f00b2165c39d84af00a202ac86c8d1b22ae088c8df415b855a0274241809f0242097c5124135813e048412f82b915c1048604f820300b20b1439d88530a1612bc112804b0bde44c4090925121b23ee468d8d2b22ae056c09a42c585722d8c5ac8a45167a0b1406e801b04390b1615c8a45055a0952101c2030e560ab47cb8a248407080c395809f055a30ec7cb8a4b02260b1c50c42038e56016404f85970b42254c512861304050b0e17e816107c60b0c5f842b99f820ae416585a305ae0b14145809f0c26482c12f8830858b0ae416b828b013e184c16585a309b222cc2ca8df105890b5e57182cb144a1654905870320790b2e04f82ad149616542f0868115ca30ec55842c7807a0872162c25f035d0ae64da89cd02ea277c04f821d221630ec4e442798bbe09e202cc2b900b2289215cc5a10e5601642fd85ed0bca17e484889cc82bf19041834059857214b4395809f0a5e30ec10e8175058a129c0af9063194a1bf455580591551057e51d815f14790b164598aaf22162cfa15cc9e9013e097c2fd85ed057208945b082711a7e06bc2d189e4857327a404f825f0bf617b4395821d05720a442d28f8113cd0b0e91b8112813f027c5248b41043a2da47ca805a857f1c343a891ab1bf10ade2d0872a855f037c073429f877a0a5a133c3b904cd0a66021895501b62932014c029221603d2142c125161109de3e38f7a824b04945398bed0baa24645ce80dd1f3104965398125045230ec56041258b96049413b8be0824b172c53989f705160a145ec85990a5a4a845e885d902490a1653985cb173a0a145f089f70b6e468c399899f0c4a01445bc8be915862fb2142c5cb04ef16dc39686f720c62fa2137c25b193a2c0212dc25b15fa09bc514827722da2bec142897501cd0a164e7825b15fa09bc13b916d15f62c0c0468afe84ef2b9c12d8afd04de27e401a83cf24ee2bd46178b0284df2b7402a88d484b709dc1378afb193a2c0493b8b030b460a64142825b15e90a1646a85ab0fc60a1214cc8d50a220a1602a8adc84f30a248bd40658746019211dc23b052909de29a8afe84df09bc58142758aa2478438c426f8b4614ec87f91e10e05096e55c803484ab3e642b58ce883f312a40fc41fb83a607ea128c5b310ed0936224824b801601ba121c22b248e20a40178866847707cc032407b8b3208ea00dc01b00f508de00d906082e7006c7954141803649ea05cc01b209102ce00d86028113006c34840658036190a031c3c509e10016286916d095e16642d68d3d00c6090c0a58005017236047148b8b23e60bc43dd879f0fba33240a084331c1900162868243046e00141dc84af043d0016257850d048646fc782814b046e0d34002834880c708dc1218533095e0224286814b237e3c1478b800506920f246fb40058a1a0cf42668f13000a3c341df8aac800b0e84286832709b2352435186a720be41fc7d18063045612342c2824900ca3b9c77680051cdd018e2868d3d095e16642d68d8f01661e7c031922d1bb102ce69e80b3019e034c6648e4d1cde38340b990828487143411b84fb1d9508de257850d22da0c9c25d85ad1e3e14046eb831b063208dc78983a51e2e0ccc46b8ef90a8a0d8401c851d0d5e3c3211bc3371e2d089e0d98e94843f16b48df8e7109fd06ee89c81e683370ba40dd85690ad612f440a840682cf2c8480b8b0282c336fc1728d1e8273175420840b9844a17b442940b797aa2ebc54284d7124902266628088810f2bdc80c8a5f174e2eac7cb406d8bb63e5a02fc9ad0a6e26c202ec3cf0181016e49e929d00b624ac02185950272246a02dc89b0036021c491805f12020184443805b1272238c021890f12c602dc497852d00da066c02e8fc30d9208dc8e2822705c2)) (q (ReplayFast.packedGroup 6 0xd240968679220a1ada106c1ad1d260094672820c84db0edc1f0820c83d7056c0128ce5199a0f841ec820c82b7007c12f844b051a09b40d6861503d6002c0ad85191d3909b630a81ad051a07ac00f844b051a09b47ed8615035a0b1c2e38e9c84db019c146844b035a185416383c705fa33940b187572152018428c826d01fe3952100cbe500b62a4426b8bbc83ef443c01441d38b2a1cf203fc201043201fc71d914282bf14b4143822b03a607dc7da921881df057c0778c2682bf175c5e5859300a226c454e80df0c32196c7f08bf281df2a742eb815f01dd05de297844902ed01ae20a805900d60b8c5be890322160c4a035c41500b20c04481891d079a209c365864506f201ac7e880d7111231fc4724313956630ec5794301882a015602a805885f73bdc77884251cd10bd63d78e9685d7377444742e788fa0d1c02c42df851e467216dc2fd00963a34224852f1d6d05ee021841502f6220216bd22109410b560bd8896859709bc5158b0b0bae265c24142438bae0952007c00f048506f600781bc81ef003c07b42c7801e1dfa162c00f1ee10b0e0078d94857f003c7fd42bd801e379a15dc00f0d190ae600792a0856f003c86e42b1801e4392156c00f1b6903f600780fc854b003c5a84023801e008a151c00f0ec10a860078a7484f3003c8694277801e404a130c00f1469096e0078ed4846f003c7c44227801e13da111c00f09f108760078ee0842f003c7bf4215801e2a9a109c00f1f7d082e0078c4a8407003c66441cd801e2a020e4c00f23c907160078f7c8347003c66a4177801e3eaa0bac00f039105ce00781cc82d3003c16d415b801e082a09cc00f05a904d600781c4824b003c24a4121801e17fa087c00f0b1903ce2cd896901ba253a077d0631859017e3a786ed23423fac02f40b7847a38aa04ecb6d076a4842043c4450051019e007861500cd020688d80588053027408780290102002c1468613010e085c12f801f01de01640798b7f016e05a45ba40f381e61654077802900b20f345e680b681e7027408780290102002c1468613010e085c077825f00b229441e680b720760b7c148871f187a0aec33a83cb022503be04e810f0102002c84d825f0c2630ec1468087042e142c5c18a7f158e16542ed8277003e2fda043c09d021e02040058c3b010e29f4931859501de064c0d68bf51ef62e04500844d0ba103be04e810f0102097c071c613051a0b02043c09d021e020412f8613051a021c05582c1021e020461d8acd0b2200a402c809d035a038c07780f305ca2e12079c0291c260162077c10f0102097c309809d051a044c13b8a5081c7043c0408c3b0052016402a803e8157113487a408783b2021c040810f04be027400f810f0102097c014805907c649bc75240878052043c040825f19b602dc04e828d00b211340778dc9035a11947548055123d0206014805900aa2362014c10f0052406408780b7160a096c0408b0d010e1f5446c4087816e14dc5894081821e02ac014c10f005210547ed8b050272043c20a8fdb145a27e458884a5016e169404e853b1b4a12fc6ab89d30dea1a54205828f10020482014c139016e175401480e3008500a6014813514dd00a605b810f00522c1412f8db11b4a0492014c0b7021e00a45868a2d04b616943ea90f70102037488586c701e635343768847052a07cc0b94029816e043c61d825f1b62021c0ad87d50052044a0adc15b221614ec53f415b8a762b1a09cc10f161e2f3c4908ba714fa442c61d8ac4826b00dc05b4121961e2c4c54f853704560afa087c10f217602da087ca0d1505043614481a322ed032e1e68058817b0b9c02c409d816e42ec04e40ab8a2246ba04ec0bd013a25e404e8a2d016e175405540bd813a2c52055c09d250a096a04fc00f0195027604f925d013a16dc397876b016d027e05580e9017a30ec84d825f1fb610642888acd08ca038c04f8e0b1f2e2f9a071cf97124102f60558c3b12b628740898a6d007a02da055c0b70ff6016461d8055008600fc483891310fa102409c892111f2093444a409f81b203744c7409d95060274565822924fa26849278bac813b02dc501829d18122a0c4d0822b0c9a07a429b8b2701be2eb2031c08d054100ce01a887f0225003e019809d00c6003c66b85f30bee16640ec8cd3003208543d78e3b09b2165c6818d0f0002339c28c809f0372098462d81070206341c65d8c7b06820cec15890c519ee33ec6798d0b0742084c0be8dac813f0c9c68784d9013e33dc7f286290d42084c67d84eb0a9e344a04fc5990e52470492c8cfb19fe020c66380ed0d52316c3188fca8067027c0e08c89009600cc2cc9029013a018c00785971a06310467b8d0f18d20dc428c8c1319f6153c275833b1b2d027e0318cd6813b018c2cc85970a26343a031c5990b2e018c289902519c216642fb85f3037e02f2031c063001e13cc27d8d870a9e367a031c00f00c635846b784ed0a9e35c2031c00f013a13b490e80590692018c670409d89b2003c2cc85730ade165c27f8519064e027404f854f1ab6084c351907f18d231340ef8ce2813f36346a882371a5e08fc1228d4702f2323204ec06319ba153c67140638096496a007c00f013a0d0c031400f801e16642cb851919c102760078cde80eb3d645e3406399c2003e04f80ab001e0ce419b8d92801f) (ReplayFast.packedGroup 6 0x1a410083ef23a2065a0afc10d23490456077823b001e0c4c1a9806f0bb2074c36b8f5b060d0436091810b01de01a4100800f0626065c1d3832681df03bc0074057889a020c08682a10a5e0a24523816500ae2f5c15981cf0fde09f41ea881304663432060c44d010604340918a4700ae2f5c0e780a906b60b92034c069001e014408a853701820c5208ac06f049a0d4c2ca85d723ea1cf47e1863f046a1482034c0c1003a0a242ef8123052601a48488617058a0bcc243816300ee086a060c0c102464692060c01f0d56007c0288115018207440af829c83a3014400f80c10a5a394c1c283a9001e0e048d2810b03f2016c1a3835f06261f541ab40c18af6030446b85ad0a2d03061d280c1001d045602881152132014400f811507c607441d4852d0bbe46941158d8f023e346c10c81d509960a9420b82e684330a24028852d1b461c9c03e8218822b07441d4801f00a2003c2968e53022a1434170836507b60d4c7a4837706e50a76144829d226e4a920e8c4d905120a740e8437786ee0f3c11d43db868e0d7c18983570a6e2ff2060c2e106e60d1c18980c106ad0dce1c0835306e61acc36b842906ee08ec0cb86a5060d0b761ed8f0880d30a4c091828905ca0b8c01480690b0e0b7429681ff1e6e156c26a42e582460a4c1e0429980523b6c1ba424d86260d7c1268356834f3bec02c8f0682ef045c39b416180b2380a070c0e102c21fec1c7416181c2002c1fb887101c20e3c7ed888902ee069c440888502c210ac0658299170a30ec0794161817a058408b82e501b22622079c0f3007d0fde070838f0c2a097c28d887081c30f9400f80e087cb0a340d686151f350f8629b831287b73c442128e6c87b30a240918fae87a70cb4789432b86ee08ec2288306864f0fcc30d42ed864e0bb2188c327062101661958058865b0cb402c432f865e01621e8c3d100b10c2e1858058879b108c23743cb884610021b1c42306c50d962118364878f108c7f74029887600a21e0c43d00510dd621f802886bb109c014435b86b600a208ec11d00510ce621b802885e7118401442c588c600a2091c12300510ae61fe80288527111c01441fb888600a20afc1fb02bd0946144825083a30744603426981d23c8a126c59318e903de2ef80f6849708bc162411789761992037c13300de080400785d5230a465a037c13306ea09341ae806f022e003c17983c103f60cd4125802907fe07545c5836f00b236a4413424ba3ee0dba08bc3a900de0a1c126835d0a5a04cc29d800f067e092c08982b9005243e408b833484970ea409982930e321c5c11587cc822f12a42d185d5022e0d4c1f9870d183a1a7c808406f84961774134844300de0cfa134c24d06ba04cc87c8113079e30bc1b7424b866a43e4126835d00520ce409985d51a96186432886710266003c1798ad1049609a47b9424d8776093419f43c1895e16b416343bb866a04cc089800f0baa474c3a7920706dd0ee66c28d7f10c90ede1899207001d0ec65198b1f1542329459142e585ca01621d7ce850b8e3a421a2c3451e7e0162198c1130cf603d2128c23311d5003e0078330804b0944012420184a20802077c25101dd016e128805a83e309440f840e184a203821d5c25108650ea612885ca874f09444f143a584a22cd21cec25115b10e3e1288962870b0944834438184a227c21bcc25124610dde12891e286eb09443f0437184a22f721b7c25114ed0db61288aa486bf09445b8435d84a229621abc25116f50d561288af0868f09445c4433f84a228da19cc25114410cd61288a6886630944594432984a227ca192c25114150c7612889da8637094450a431584a22cb2189c251172d0c1e1288bf28477094460f419784a22f2a09ec251157504ce1288a9c825709444bf406184a225ba02fc25113f5003e4598251185a003c56a85950ed63f0c2e6400f84a222cc0078029185a469414e810b00b6017c4d680611836185409581930f2504ae12888b3234a042c02d805f135a03648f4813c80c30364330405f84a2016c8d2810b04c60c5400f8c1b04a2003c0148c2d17de01843758c11032e14f411d400f91660944189831b2102094418a828b0a5a0ae418d85dd00be12bc4598993234a0a742d6800f01ee01ec4a581d5171626bc20b8e2080bf094418a828b0a5a0ae460d805f17260f3c91890690aa2189418388b280bf094418a88b300a226b42968251062a0a2c15c8c1b06364694085805b04a204cc616812b0cc6017c5f7431b84a22f1c56a805b11660c5e06e9172862b09445084313a4623e5c10043039f8a02a2179c2510fb62a7204bc52b05e6025a180d29f00510b8e5e98028858f177c115810e85871de44ce42939b662b0c6b6426d903a0162125c53706a63da42b38520841b14bc1cb8303072107ae1498a168343160c161415b887200a203ac1832149019e1718058803f007c225824a80c330b48218bee804b2aec8b98a68803f00940f5815b00ce339403083c704da007a030c1ad0c2a112c14682c6803f07ac10684610052056c3fd844b035a009400f83010c2a0cfc6e5844f00ce090414880610402424c0d089e306262f1c5b88ba100ea2fea189c2e917262dec2d28f8e8343068403a8d21211a1d3c6168fd517dd0c0601281eb02b63394136815b03d606b4012806708960a3410684610782)))) (q (q (q (ReplayFast.packedGroup 6 0x76402c8dc92056027202bc057076a35148158dc903e1015e00785ab001e40ac0d791c907c602ac30985390a2a14ac1cc83510766146c02b80d1036a13542c3813718ee316401441b5801e07bc14880ab0c26146c3908ca7024a04a430589490aa625320d7d1c907c602ac1c4838b0c9e02b40f88f87076a319c0d6c0610781016675180591d4102ae0078c3b015500760fa853b0039038e2d185a5050902ae007828d011e165430981ad015606bc10480e319622ad20d7c03f01c719ec04740ab835a038c0c9808f0b2a06bc01f85db1ef6240c055889c835f023c0d78abd01ba090c56b41af835a038c0c985db011e16540da8317011d06b607181ad011e00d407a8229035e24b45048bde835f003c2ed80e3035a023c10681af0a7624a49158f97124d06be00780e3035a0a3404785950c2606bc2d28914841b023c01a859501ba42b47e1876a841317546b1808e836b3dec4fa80ab16e506ae61d800e829b06ac091400983b20022071c0e3001d023e106800f011e06d4526814d0402010c3fd811314b61f546d882fe836b003c0da88b3029a08043fd811300ba406454941b5801e22cc0a682010ff6044c0da805d14d506d6459814d05d20fc4684414d801e29740478a4f04020534174901914e1053600782010ff6044c0478a4f079e3f6c84d800f06820d0c5f8408f801e3f6c047814d07ca10620a6c00f029a023c02187fb022602ac45989b7036a26fc29a87d5138906d60da800e829b023c4dc80ab8156003a047c00f029a080480c800f00861fec0898a7114c625740478a92829b003c100804301d21fec0898209041a084406d8c6318c221b44dc85d1010e053453c4211801e36c43fd811312b2257c81b8964841b097c0074209801e08044ab825f001e297402187fb022636c45328d4f14d5080602a804283ff0cb4701404980924a0a0fcc00f14ce33642e381051cb907d61088112822b0454494875d11fd07c690983e2821b0d9c7d380ef005a04320e9c0591e7903be1ac832f01dd0746197832d1e4d018603082fa838b015402d416187a63c120a1c14322e603d20a1c2890456164c2ea860d0e7a3e643288f5f0ad2157c1dc8c0e827b303c06f824281430a1c14480a08267080c6864115925224dc22a828480b7016c693892c80b7116402d406f828606ca030c05902c1017e0078101038a0f8a02dc4531229009677a80591e01007e0518fdc803b16946b48fe0801f003c1b781330baa0cd408a801d01c2492a00ec3bb001f009400e800f00c2007a00ec11500de0de42ca8d2900390096007838f22e50076007832907563f8402f400f8cf60094007801d027a037402d4025801e007400fc025073a0952007c01f03a2003c1ce831b0b2a0454070873f0e9e0c94903805e83a30e740f841cf8baa164c1f885a50bcd06de05e8a12822b09bc0db836d022a0c720dbc33f062e016a0d5c0d30795068e01783ca832f06ac83b41039c6a040c6f7418599a606fc822416385fa0d9c6ef82cf041905867818e6b084a3bf20afc5d91aa60cc204ec09d07c504fe1428459183104ae197832d1ddd04960b08e0080df30ec00e806f071e0de4241411b8e321c5c3858f5f07710456037801d0256003c1bc826f0b2a1cfc3a7873d0c7e08ac143924f0ad2157c1dc8314821b05fc6fe40ef9cea3d3c2128f46818300ac1188fb7038246646fe4097830a3172046cef300b23bfa030c06101be04f203bc3651db601a6149802880c7126c2ac83cc80af3fdc04b401f803a0c743eb801d80d2007414880630246042c02b801f20860c52034c057003e0b2a00ec22b0c9a07a40fa80690402015c00f8063024601dc007811b021600742c88b77094e164468e87cf06a20f842ae839480ef0fcc137406380ae112c2ef806904020a24031852f0106291c0928165036e41ec1708d0d06a209440f4800f195a1c3434a8ffc80c7015c00f806304de015c034801f04020ba41aa406380ae007c02d806900c60804115828103d2003c25380770e1a1b2404691c504dd023603780dd04dd01de291905d07c1018e02b844b00d2080403182e500520d442c58281001e07a42538e3d1959018e02b801f003a0a24225807702c602340d58062811b112c144827f04fa07d42c5878705e600a203bc057003e0074225828900fa01dc04682f301820b1418140c180ae112c00f801d00fa023417980771b1102361718029057207fa031c2f31b11015e144805700c614bc150861723e20302031c0570246469402b829302460a2430b81a300c609fc13e82090b16058c1ba829f0051018e02b8293024603bc14485df0522018c104827302c6060c04682e521d211b2046c00f06a240441d485ad056243a41b0406382462c5a02bc0630512023429782a10c2e47c402b408d81de018c0348201001e14dc0468765068d023600780690402129c2c88e5906ae39642ea83f50b4a0edc3a7870b0e4641c46c2406381de01a41008063011a003a031c0ef0216018c1a3832b0de6003a031c0690402018c07785d5027d018e031810b01de04340074063821603bc034820105120454031800e822b08ac229835f20021b7433886510eaa003c1f08df91afe183a086c35319f246441b840ef822a0a4c0af861706f2177c1448121021a03bc189819706ea00a41de84f1052e09fc1048162832f) (ReplayFast.packedGroup 6 0xdd600089d482f705ec00742eb80020baa0f5c00103d50b5e00082d680d701ac0074373906a003a080c101001d022e000808a82cf00040b341e1800207821b8c00118a10b3600082cc86df00048d440c98192003a0fec00103f9033600080cc824f049c007403b8076003a1b6c0011e690da6000915a86cb00044dd435f800244521adc00122390886000822086b3137400743579782003a112c225001d0d560008e2286a7369c007435180021eaa1a3c00117f10cfe000884e866b0004945432b800225d2194c00116310c9e0008a0480a7000402943258002308a18ec809001d0c6e000927e862b00046e0431380021faa185c00124990c1e429800e8607000442642ff90ae003a17dc7e3001d0bce0008f3285e300047b742e980024602172c00121d10b76659800e85b3000423d42cf9a0a003a165c00124510b1600090508587000490a42c19e4a003a15bd13b001d0ace39d800e856345ec00742ab80024552152c00121090a7e0008730853b15c40074291882a003a146c541001d0a2e2e1800e85031844007427f8b72003a13ec5a9001d09ce0008af284df00044be426b80022ba212fc00115d909460008aea849b00044bd423b8002250211ac001055506ce00081b28467000446942318002237210ec00110e9086e00088da84330004470421180022392106c001146508260008a30840b000451c42038002237a0f7c001163d0736285800e8387143c00741bb8a22003a0dac5c7001d06c622f800e835f00044d941ab8002275a0cfc00113b106660008b20832b171400741718002285a084c001138d01ee0008aa0808f05d40dd4015801e00540468eb50b8e3aca00ac0e5001e02340058171002a3b7c2de85c32246144410e81c302124a3200ac00f037e32647f8852d098a0bc402385a900f6080c14780150f3d011e00781bf008e06ec2d5820282e3003c046800b02e20d3c76f83490b7e32647f880e90a5a08f41478e531bda029c0e64171801e02342e3851119323b72072c00f01ca387a09dc00f0c22002c0b7412f80024542086c0010595042626582b70aea0762037c00100dd039e0008c5e81c316ac00740cf801e0004117802b0b56079c12c8f4d196502ee14782930d6d0236000808d11ca0b2c000808d017609bc00d88da811b34c407080cf1a223c3c0738367011a34347978161001e16ec261820281cf039c74380cf1a223c3c88c81090902065416e83c08213038420c8f0e819f039c74381811c8203fc0678f0f001e16ac698822f021e039c74380e108322f04240848b00520b741b3808d09863a32070c0e11d0e039e0838cd91c0e030c4b08ea481c3003c00080e7030203fc787841523523c4c007802b01c1039e000800f1a223c3c20a91a907ba3c4c070c50f03ce3b12069cb67001d02ee00780d901a6381c05d8b6681b3000444740d3801e03a4225917f0c2234c40b7821721c23bcc0bb841513f2125c55182e68177003c20a80011a62223c76280d9014e3c4c75280d3017503666988ec51e263a940698a3f010213cc19140d3801e00040218611042e25d205dd0eb147e0232055c00113b9023e7bd890280af00045134041847a05a201ec74706ce3e9c16c810d02b5001e1378001801e097c0078fdb0002038420c90190275000600780010156001c047803d07e2010402a87fb080a442c36286cf1ebe195c02b8109187603d40cc897113fe25aa02bc00f015603a402b8e03008201543fd800101e2103c705826b048d015e0078fdb0082015419d909a8083003c000803d07e2101436786811876081201ec00f000202ac07480071fb60104485803d0ff6015c1858e0300e3004407c8e01065e381a01ec00f008224440558879000200d461d803d007d0106007909b001e02ac07480550ff6144403880410516034a038c08f01ce2efa020c00f006a000405580e90c261154705826b058100060078007011e00040388285174602ec1458c3b156a42b433b8f5f008102ee00089ec80e30004055808f120a03644c640018156023c00080dd017500060078071015603a400085111c19000605580e9025e0a2c6f7800f000e184c91c8000825f02ac07480d383b237ba038c00f015609a40478fdb0832038412a4041801e184c40f90ee800f003c9158db1015606ac003812f00e22694069804107a23a94007922b011e165430981d9051632c2020c0e1011e010401a4071825e06ac055808f006e286c2ed8070827702ac0478881006e2222097c00f1b6206ac003922b015604bc09d8e3b0e9a43541978e00827702ac0748dee825f003c84f922b01563a9436980e481a70b0c0474071801e48ac055808f1f2e2692003c007001e3f6c24880ab1f51015e05580e101d23832003c00f01563f6c02b847101c211fc24480e91bca382c0b880d31c0604941d68999000e01c463b8247027501c600780ab01d203847ed8999241e001c6f2847f1c1605c42388de3127e150c0cf8ddb0cda41fc03883691f7230cc07f40d39c160d9c3a48e05005a0b640978e1702b5015e00783e300ae06c41c19035070e47241e480ab0b56426c00585d1035e130c7b3810f036a034c09441af81563a3409481ae836b003c055808f0b2a06bc261807b127e25345e6922b128d06be17080ab1d1a147c49f894512861fdc4a64057801e015c91586130a36)) (q (ReplayFast.packedGroup 6 0xb0c0a68220801b06cc134824722ca080a001c07900220d04199833d001a0dbc00f8002801b004403c834106e617c42f785ed00160cf400e84bb01c2024c042908900720b4400688fd00c500361b9800b01c20c14022800d05760052042c2e1003a06cc1348247013216440424099802201e4070834103da002c17b82ef00c71f7413b40398126018c008807906820dcc2f885ef21120b0c01c82e51c5a026454a80d88133004403c833d011a0b8400e8591140e17540424039802201e41a083730bde17c484485ed00160cf4070801d097611b4054815b013204b41e3803904560b040ba81390971024e00580e11a1a031c13b406380f200441a08062810b459408a40638146002c07082bb1d95018672080ff00c20294068403981c24324115809105e245d200ec011083200e4086801d01c6018c00387d50a6e0aaa031c09308aa006c5e28708803b007403189370376021449d4063803a06ec0868063152e22cc042c5350351018e26b8006807304340898039125a135c01a4039803a004420c81bb00c606a200ec01d122e2e6c53880dd04862f8a00ec03903de113c0cc801d13fe1d3c3638209010a04c44844085a1ee001a01cc039033211540898035124e07d409e8143134500e60cc81ef0072007601a801d124d00e60f7807901a63c0c187830d00223c6c1a18341011a3bdc01c80851e1627fc29d83cf0eaa3c741768675077e1d0434c8eeb028211da034ce4b1c821ef41f783f500d1021601c830d06d60bb434c86350d1e18c471992651fca0fd429a8085020a1ef2069c011130a0cec14d80f906660dcc785808d1dee17b42f7836b07222e445ca8b8681930cb479c8f43084a39ca060c0ef078102c628a84c3025502b6194914a813b028c052854a812709c42c98bc51a7d022e0ed8042810f022c6f2407f851e14bc041807e80f3106400840738f5e141c0928e010e920cbc04640638a7605aa02fc54f1e39011e297839a804b24c400cc02100850046069801104fa0d6414e81b1038617b42f78019163a023404e80251d8e0444753401980220a742768ec6802334d40088f1500322cac6e3801f247a31640c8818f06a5009e54b8f97184100460138ec71d4e3c5c81180110126029c1f5808c804f09c42278ec71d4e3c5c7ff81bb01c23ba40d885ed004e03840d840278be240940c280aa8033007c65c401180320cb40088f0080330cbc77a401584b2094c1158324800304a40a985150252011c04a802f02a60c7c06480910056009c00c880d00020b9c056801500be13542fc838707c601cc8b08063024501ce0008019004e00ac406805f09aa17e40a9804702520254017831f05ce00541c383e31b9a17ec25980c901da01cc017801910061efc07080f680bf054c023812900020254017831f05ce00542598019004e00ac40680c90992017c076807900e600bc00c8027008e1f140e0802b0122475c6e6828318e60b02039c07301a501e60a98095000200bc18f82e702521324023801500be0f8c04381f101c201e2043c5fd0182021a03cc095005e03440158019008e054c0948001063e0b9c00a84c900be03b425981c10192009c90481b106720a0c039c24105d500562598019004e00ac4068095012217b42f785f1050209fc26a81f11f6e482405f8072800300540a981290996000481280ea802b04a42658e9a800304a42639251008e177c04a802f02a60c7c064802b016238bc03c9203071a0bfc09a828b024200044388014800300040934135811a07fc1e880328253054c017826d24a200ac09480270f4e06fc771412982a600bc929826c808f054c023802f04da0bc4048802b01fe494c0178027003203843ee828d04ba17b494840478032009c01581530a2a2034023802f0fba038404a831f01920244005810f079611b409a82e724a201e4043812907820dfc058413582a605cc812813501d702b410780c9012200ac00c80eb01fe0baa0b9c019005e009c3ee80e100560bc404891de826b006401780270fba038401582f1012206fc8ef4047803200bc01387dd01c2054c015800b0346011c0b98135243214520d1c02b0346006401580eb02a6032404881fb037a494428a80ff09660baa0dec3df05fd01e603c80b082a7078c00c802f004e1f74048802b02a603fc900415383c600bc04a80270056006441d82b7012a428a093c32d06f1032601780951f4e02bc00582e724a60064013802b101a0b8401780e10fba043c1f78d67205a001a00ac015024e1064064413b83a63cb2099c23d044d0326072813307060322099c01501ca04ec099838505cd04ce072808d002a0db41c1813b051a002c099413b824e005420c4127811a0054072800b05020e040da80e922fe049c19081d31e5a475485b8f2f14a601440a981f901b1049e0468015070206d40728281024e01268bf91d5037a0122093c0e507ba03a41c5812702761ab21c5c08d070206d407281b91d690e0600a80e507020234005836d07160b9c14080e922fe112c85a849687170a0414681339e5e130c09943818502032606481b907010e262c5825a870f14ac28a4385a2fe0c82128c007017a019c1284383811a0a2c0ca8f4a8703023475a81b51d650b563b980068143070c606822319060d22000c0010141031600080c4801f0b540074379875e003a1bbc0010761) (ReplayFast.packedGroup 6 0x28c04880290056009417483251ca238b444080f3005b010c0bd81171709009600f8005003a035c00180110522094c012874d03be0204806848907ce38b416f817a804b000c1ab80110522001428a825309da007c7568e35004e3a7c77280248057035c06c8e2d034a21c2014c0e11b5d008e00f801100060a441ab80050a2a007406b8281004646d400a8027013e06ac1518870804f004414882fd00b1008e00f801100060a441ab80050a2a002c00e80d701c20884087802303ca13b41248027002b004414883570a2a0794820874d03be0204806855d1c5a05dc00a40279d5a3a7c71a802711160d42013c01d01ae000c054802508961e1c0cb8e2d01b1009600e80b502f2222429e80b9000e036c0624023a25a0a7c129401f8022000c1488357000a145400584f309ca13ac00682f5056d003607081a1058e02940f08026800b002c00b800300220a4414080e1044a007c0028323055a02941158023001900160018281044a002c00e8357000a132c012816f21ae09c4756402580060d5c00284cb0502089400e82711d5a2f1406c80dd0fb602aa002c00305020894005801d01ae00441488081201a00147168025063a0362012c0110006007406b8291010240340028e2d0656010a002c00300220a440408489201a11fc00b801d01ae390407f81ad014637a463c815d0009007e140822506ae004414885871fea04dc25884c31c8243140308300802f007406b800306ae00441488281002e00b4005801f044a0c8401481370162130c0128e41011a435c23f900d091205740d6837d219d00a601580e1042642f41254025805a004400182910502007c112832106ae130c13881a6803f38ec74b801105223a3471d83570a2a13cc02c401d8006007400f81b90006004400e829106ae145401284f31d2d00960088003003a007c1488f2f00b1007e008829106ae01cc6f7401d803a000c1ab801105220a04112800b02de03a40388125099637ba00ec00300220a4400cc05501b100260bb80bd00ce497a002d0d7034d000e0048003036601e400281c301d2006470681071d110066021800904d23e5c00c400980f20074004800301c2004400281c306e6013c2f8830b180e007c7208253193e095c0f2924906320ccc3ee802506e617c42f78f6500160384014907901b100a603e80fc804b042c1b985f10bda0334037804d07da334c0f491470086072c01f401f8006070c1b985f10bde002400f802503020d52012c0110012000c0e18373003e04bc0c9801d01c217c460385ef0bda00144c28253193e095c01485d90b0a061419890951e3e3bb430380aa803f17c42f780e10d6e00cc1178256803b0074004800b0006328c62a81e500490076001808d003a17c4147837303860f441ba401d8012007c16e8253003a000c00890bf0832070c0198372803f0074001800b0012038427681e309f613d41b981610692092c2f780050ab6343435b90bf03ba1f9c16c8c9f06ba040c017401d8006002c004801d02fe062c0c3811d1ed6046412981c909da13ec1b9816106920014686801f1c5a0774017c05b1d510076001800b0012038400e84e309da009e0118252803b00240058003004a078c00e402581c2094c1278022803b0dcc2f780030016002400e80e103ca13ec27a81610692092c07f8d0d078e327c00f87e702b6371c1e2846a803f012c022814f0206036200ec0e1180d0026005800300f2070c1b985ef0be200740048355003e08ac8da81e3004a088c27d80a106920b2c169814c804b000c03c81c3003a4a3c046401f846a0a7c0f2928123650026001807903860dcc2f885ef000a03840c1818d0312239c15486b707ba08bc71d81c7208a002200ec00300f2001400e81e105e20da41f4801f031a06245238008803f004411a829f03ca3d8200ec01100f2000c0e18373061617c42f782a705520f54152835518b200742c384b5233e056c00f805b1e35007e00181c320f100760018011066e070c65185d28013002406c401981d206cc05640159c8638046ea8c951d05003605381e106a5000e070801d0976003400a80031c7637844b0822b1c5a010c036803e8007005473c800d1c6a004403c80031d560d0c046833b02da3a8c75083a11cca0224314401581c20dbc0068015036604dc0f39025005600bc116800b04ae043c1b483cb07b10036006802500321aac00f90c5218e07dc06740199c8200340128019004e04fc17180bb033d009e00880791c820034012803306e60d0c0468019050a03c400e84bb1a6e153c0348026806717bc2f8884b0069009600c800d002204bc1ad8313217e0234171813f00bd0066070801d097600cc00c818100160af200cc271003a009474581070031009629d8024806b17bc8764033806600d429980391bca0f7437d80c3014625840f38e768073004418990b922a500d601a835b2172383a01acde51d16027437d4033803a1644012853b0066044c021810d0faa001a012c4bb004a043400384d7040900ce2ea80e30066095401a40338a762f342398708801b03a40d98269001a3794003825503f90036074800d0366222486b839f0066001c0988302800701e4008801d05c20d041b985ef0be2000c85b833f04d24594006c1b31106021a001c01100f20d041b985f10bde0b8400e800319060b4c64f800d11ce))) (q (q (ReplayFast.packedGroup 6 0x2c000800503860802000c013000a070c0e6800100aa003a000c003000a06d40e1800d002611241458009066a000416b831500220734023874d24e1004e00681b28023000c00281c3051606cc04f8018801b000c002828b042e00440024009800a07340e1800905fa0944133854d0006070c0da800300aa0844769823f1e4100260028009001a004600e80d8801b000c002828b003d0026001800503860d7c22480af0a9a073414581b506360dc40bf801d0086001c00790f3007e4574114924f043900160018011000a2614009800909220654166800d0542457436f40118006004c0048491032a0b3400682a106610036009800909220d92004c0090366003414985d9000a11340c98985004a0cc4003909508a60fcc0b3902c801b000c004836f00360b940d98005032600542fd82b50512051c0ab8347004e005c01482450056174c2c384b501aa20ec00682e1005a00441cb898509fa149c198401180ee0a6400881c5004500b601388fd000e473414c402b80120dbc1728548805309f488b40178036001401480030056002400981b3002a0ad41a3801b02ae0a2400281d905ca064c0f18ca1002e1262015c003002a17a413e8041005500560018013032a00540058120802b000c13e85e5002a00ac11e8169027200361a4800c805712d4009800904fa141418c8418802b005400d80050053076474e40258036002405f81b2802b006c00481b3017e078c00481b305e6006c0028193002a00c400bc985004e0cc484a844f05c6114c05540158006006c00b85e5002600240d980050326261400380150266009420c40158662009c6a981d907de40b41708e61002a358c045402586920bdc2984017800608f411f80130012006c0d98005032601bc41680171a1a106400180d70bca0d2409983ef004a009e2ea80aa804b33a4003401781ae26148ae8331212a113c00b82e28037000c0098195001206cc00d85df051e08ac012815500de04848798faf047e081c74e40258006004c00481b3003608ac013828f058a065413082e506de001401485f90526052400890f3047e09046c4807506c6127c3d79259004a37fa014c003002600240d9801b0456009c14782c5032a09842ef82e506de09f409082cb0a92047c091804f00220d8c014816900620f2c0998e9d1bfe012c103864d0482009659d805b03ea37140124029800608ac26c8503047e091413d82071be638dc7588eb901f63aba013c151019a0564165402588a6386a00dc003002600240d981950036007e00582168037001c0048005130a064c00d80250baa009c014801f01e900a64c28f7a804f17547bd8112804b26140138025022606745114027807e24b42ed808e804b03740cd8198803709cc2ea805704aa037447d801b11ed0026002801304fa0bec240848b004a0d9c0138163061203040bf8e41019a00246358007005600a4001827d05f60d9c0ad8587057247e41e1823f05f609445ad402b80d6010c6e28a5a8053002c1e38e3b046e3a72004c003002609f417d8481091600941b38005004e058c0608309001608ac0b4825b012a0c9c029811f02460f2c09985d91bfe001c1f980092059009e001801304fa0bec0028195004e01240ec8007005637ca013c01304fa0bec012836709161204002800b018205fc0668393004e319c0a38531059d009e17d822b04b60c9c2988100804b000c13e801305f600140ca800d005200940248027000e00ae0d780dd01b100a6001827d05f6004c0ca800d0092001400580b7057e009c10a804505fa052c245887104f23844107402781ca0cb470c4025a4a60bf410b808305b6324a011c0c91e9d007e18b821a800b004c01182e5095e00940028333043d001601184af004a00141b282e5003e394c26988d70bf217ec7fb8ca7017e45740458361093a42fc6dc81451b8a001c6b18056804b004c20c8023803e004c001819504fa112c17d801900163f6200fc4af002609f40d982cd064e0bec240848b007a087a009c01304fa0a3414085f10bde17b48f881b306de008c0128ee500a2020c00f81b902ca05fc1ea402584fa0a3414082e506de0d942a48f548047000c13e828d05020b940d980130bc617b41af801f00460c1c15981d50e8e02dc105402384fa0a34140835f002606cc00f82fd068a0b942f18389000609f4146828106be004c0d9801f05fa0d142f181331dc5007e028807e80270064001827d051a0a040d9830b05ca0dbc2f785e30bda064c14b8023016e052c1a6834b003e0f241b280af06f604e44c282f701ce004c3f9815f0781008e13e828d05020b940d9836f004a008c2a4804e804b09f4146828105ca06cc1b78193069e02bc073801304fa0a342f68e53130a0a041a783c9004a162c416833122ba354a012c00303b209f414685e30049008e001827d051a178c2f6801f03b2008c012c1331d39008e06c827d051a17c42f7828119060cfc68b401f85f2075c183401d8386015200bc98523ea1b2416a4015879e015a008c2e5012d003600182e7036a074409d400583764a52001c017003a035c001835700220a4400580050a2a007c01284e70046029400684ed002a3ab401383d70a9e0232012c0110522390485f80ff031a006406b8011052243cc72880f300aa004444082910059008e002801d01ae000c00882910046) (ReplayFast.packedGroup 4 0x160018013000a014400b800b063a3f64004829300aa08447ef821a800b003c002801f003613640cc853b01d2001c00a824d01be004200fc01f002a001c06f800f000a005c26c80e9002214ec02a8210803f005c02a821c8027007c00980d8803f006c0d540038006003a00dc0210029006628a800e802f06ec0074015803208241028015041a1754003800f038606da00ac209001e136425d8515040a005429d817123da40540f580171165006600781bb0401005e29d85a323da43bc6d284a5000e09d41d180b30d52478438184df1aba1f3c86d86f504ca0b240e78310802b0814106853b0b4606bc13182870456010c0098209094a36948f690ef02fa0a5445981f3023601942a84013801e06ec02a401184e23892007c015001e004404582870bbe14b410880430432004c10d810d0a6e175400383f117fa1c14704805d05c20f2410e8e450465004e158803b021a004c0fd4015801e0362009d1f7046500460078043042200dc118400f8022003c06e80068023001c0098113021a0044102401381c20bec02a400f80aa003c0708205000e0bec089810d00231f6c3ea400f800e00362b1825480130f44065826a80070a2c0014005836a000a000c003001a00140da81c30012073400082fd05ce13cc769400d800a070c0e682510003)) (q (ReplayFast.packedGroup 2 0x40e1807b0546458c1374001802a002400584c10dfe1a0400c8001001a08e406b8d73065500360018009002a130437f8681170a002c003823901be0424151823a80170024003800b017a3e7400a400b801e001c00280150386026c12f4009846200140f7801d001d001600380050036005411880dd0019) (q (ReplayFast.packedGroup 1 0x2c0038005000202f40e1800d05460dda006c00f0012001c00080bd0386001400a82af04dd000600180150012003c0058007000a2e1426086ff0d02) (ReplayFast.packedGroup 0 0x400b8001001e0734002805504050006001800f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29109 : (runProg 6 (evenMask 217) (s29109,get4 s29109 0) p29109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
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
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h24 h28 h30 h44 h46 h54 h56 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u24 (R u7 (R u4 Z340 4) 7) 24)
  have u19 := (R u24 (R u20 (R u4 Z976 4) 20) 24)
  have u18 := (R u24 (R u20 (R u4 Z982 4) 20) 24)
  have u52 := (R u24 (R u20 (R u4 Z989 4) 20) 24)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s29109 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4442 u32 32),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u117 117),(R Z5286 u22 22),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5827 u127 127),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3228,(R Z7129 u28 28),Z3228,Z3228⟩⟩,⟨⟨Z292,(R Z4745 u76 76),Z292,Z292⟩,⟨Z1498,(R (R Z5393 u90 90) u117 117),Z1498,Z1498⟩,⟨Z2487,(R Z6196 u28 28),Z2487,Z2487⟩,⟨Z3570,(R Z7420 u19 19),Z3570,Z3570⟩⟩,⟨⟨Z547,(R Z4857 u76 76),Z547,Z547⟩,⟨Z1761,(R (R Z5615 u32 32) u106 106),Z1761,Z1761⟩,⟨Z2661,(R Z6428 u19 19),Z2661,Z2661⟩,⟨Z3784,(R (R Z7750 u28 28) u44 44),Z3784,Z3784⟩⟩,⟨⟨(R u71 Z736 71),Z4991,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1960,Z5726,Z1960,Z1960⟩,⟨(R u121 Z2958 121),(R Z6675 u44 44),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4555 u106 106) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1172 71),(R Z5338 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5856 u127 127),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3322,(R Z7167 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4786 u32 32) u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1582,(R Z5516 u32 32),Z1582,Z1582⟩,⟨Z2506,(R Z6244 u19 19),Z2506,Z2506⟩,⟨Z3642,(R (R Z7523 u18 18) u28 28),Z3642,Z3642⟩⟩,⟨⟨Z632,(R Z4877 u76 76),Z632,Z632⟩,⟨(R Z1815 u107 107),(R (R Z5642 u32 32) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2740 u54 54),Z6476,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3833,(R Z7772 u44 44),Z3833,Z3833⟩⟩,⟨⟨(R (R Z783 u8 8) u32 32),Z5034,(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨(R u7 Z1984 7),(R (R Z5759 u106 106) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),(R Z6712 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4623,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1373 91),(R Z5355 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2347,(R Z6050 u19 19),Z2347,Z2347⟩,⟨Z3386,(R Z7224 u19 19),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4817 u76 76) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1658 u88 88),(R Z5554 u107 107),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R (R (R Z2586 u18 18) u52 52) u54 54),(R Z6312 u28 28),(R (R (R Z2586 u18 18) u52 52) u54 54),(R (R (R Z2586 u18 18) u52 52) u54 54)⟩,⟨Z3692,(R (R Z7590 u19 19) u28 28),Z3692,Z3692⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4924 u22 22) u32 32),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1858,(R Z5670 u106 106),Z1858,Z1858⟩,⟨Z2839,(R Z6568 u28 28),Z2839,Z2839⟩,⟨Z3875,(R Z7829 u44 44),Z3875,Z3875⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5204 u22 22) u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2021 71),(R (R Z5779 u106 106) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3114,Z6900,Z3114,Z3114⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4691 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5375 u90 90) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2429,(R Z6131 u28 28),Z2429,Z2429⟩,⟨Z3451,(R (R Z7288 u44 44) u52 52),Z3451,Z3451⟩⟩,⟨⟨Z461,(R (R (R Z4834 u32 32) u76 76) u117 117),Z461,Z461⟩,⟨Z1712,(R Z5593 u32 32),Z1712,Z1712⟩,⟨(R (R Z2635 u19 19) u52 52),(R (R Z6394 u18 18) u52 52),(R (R Z2635 u19 19) u52 52),(R (R Z2635 u19 19) u52 52)⟩,⟨Z3741,(R (R Z7627 u19 19) u44 44),Z3741,Z3741⟩⟩,⟨⟨Z701,(R (R Z4948 u90 90) u117 117),Z701,Z701⟩,⟨(R Z1920 u117 117),(R Z5698 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2942 57),Z6634,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5249 u22 22) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2074,(R Z5802 u107 107),Z2074,Z2074⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z7051 u52 52),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4466 u32 32) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1112,(R (R Z5294 u22 22) u117 117),Z1112,Z1112⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5833 u117 117),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R Z3232 u64 64),(R (R Z7133 u28 28) u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z296,(R (R Z4750 u76 76) u127 127),Z296,Z296⟩,⟨(R u126 Z1536 126),(R Z5398 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2491,Z6212,Z2491,Z2491⟩,⟨Z3594,(R (R Z7451 u28 28) u52 52),Z3594,Z3594⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4862 u76 76) u106 106),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1765,(R (R Z5620 u32 32) u107 107),Z1765,Z1765⟩,⟨Z2665,(R (R Z6436 u19 19) u44 44),Z2665,Z2665⟩,⟨Z3801,(R Z7754 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u71 Z745 71),(R Z5002 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1965,Z5736,Z1965,Z1965⟩,⟨(R u121 Z2962 121),(R Z6684 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4582 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5342 u32 32) u90 90) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2316 u46 46),(R Z5864 u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3351,Z7181,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1591 91),Z5521,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2518 57),Z6264,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R (R Z7528 u18 18) u28 28),Z3651,Z3651⟩⟩,⟨⟨Z646,(R Z4884 u76 76),Z646,Z646⟩,⟨Z1819,(R (R Z5648 u32 32) u117 117),Z1819,Z1819⟩,⟨Z2745,(R Z6536 u28 28),Z2745,Z2745⟩,⟨Z3854,(R Z7806 u52 52),Z3854,Z3854⟩⟩,⟨⟨Z798,Z5049,Z798,Z798⟩,⟨(R u7 Z1992 7),(R Z5763 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R Z6887 u18 18),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4191 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4647 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1378 91),(R Z5361 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2388 126),Z6089,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3415,(R (R Z7253 u28 28) u44 44),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z422 65),(R Z4821 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1672 1),(R Z5562 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2599,Z6328,Z2599,Z2599⟩,⟨Z3710,(R (R Z7594 u19 19) u28 28),Z3710,Z3710⟩⟩,⟨⟨Z682,(R (R Z4933 u22 22) u117 117),Z682,Z682⟩,⟨(R Z1867 u68 68),(R Z5675 u107 107),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6584,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3879,(R Z7840 u52 52),Z3879,Z3879⟩⟩,⟨⟨(R u65 Z851 65),(R Z5223 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2030,(R (R (R Z5785 u106 106) u117 117) u127 127),Z2030,Z2030⟩,⟨Z3118,Z6912,Z3118,Z3118⟩,(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1461,(R (R Z5380 u90 90) u106 106),Z1461,Z1461⟩,⟨(R (R Z2450 u107 107) u127 127),Z6148,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3458,(R Z7354 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4839 u76 76) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1729,(R Z5601 u32 32),Z1729,Z1729⟩,⟨Z2644,(R Z6404 u19 19),Z2644,Z2644⟩,⟨Z3757,(R (R Z7737 u28 28) u44 44),Z3757,Z3757⟩⟩,⟨⟨Z705,(R Z4969 u106 106),Z705,Z705⟩,⟨Z1924,(R Z5707 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2946 57),(R Z6640 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z3998 u32 32) u76 76)⟩,⟨⟨Z1023,(R (R Z5257 u22 22) u127 127),Z1023,Z1023⟩,⟨(R Z2080 u120 120),(R (R Z5807 u107 107) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3199 126),Z7079,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4383 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4479 u107 107),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1124 u88 88),(R (R Z5308 u22 22) u117 117),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R Z2210 u44 44),Z5841,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3302 126),Z7146,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4772 u22 22) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1553,(R Z5406 u90 90),Z1553,Z1553⟩,⟨Z2498,(R Z6218 u44 44),Z2498,Z2498⟩,⟨Z3610,(R Z7470 u44 44),Z3610,Z3610⟩⟩,⟨⟨Z618,(R (R (R Z4867 u76 76) u106 106) u127 127),Z618,Z618⟩,⟨(R Z1787 u3 3),(R Z5627 u32 32),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2706,(R (R Z6444 u19 19) u52 52),Z2706,Z2706⟩,⟨Z3808,(R Z7760 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R u71 Z751 71),(R Z5014 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1971,(R Z5742 u127 127),Z1971,Z1971⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6690 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4590 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1279 121),(R (R Z5346 u32 32) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2321,(R Z5902 u19 19),Z2321,Z2321⟩,⟨Z3359,Z7199,Z3359,Z3359⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R Z4794 u76 76) u90 90),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨Z1638,(R Z5531 u127 127),Z1638,Z1638⟩,⟨(R u121 Z2541 121),Z6276,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,(R (R Z7555 u18 18) u52 52),Z3670,Z3670⟩⟩,⟨⟨Z651,(R (R Z4893 u76 76) u127 127),Z651,Z651⟩,⟨Z1845,(R Z5654 u107 107),Z1845,Z1845⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6552 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3861,(R (R Z7813 u44 44) u52 52),Z3861,Z3861⟩⟩,⟨⟨(R Z806 u76 76),(R Z5056 u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1997 7),(R Z5768 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6892,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R (R Z4219 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z1386 91),(R Z5365 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2402,Z6104,Z2402,Z2402⟩,⟨Z3427,Z7266,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4826 u32 32) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),Z5579,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,Z6340,Z2608,Z2608⟩,⟨Z3716,(R Z7607 u19 19),Z3716,Z3716⟩⟩,⟨⟨Z689,(R (R Z4939 u32 32) u90 90),Z689,Z689⟩,⟨Z1871,Z5680,Z1871,Z1871⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6610,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨Z3883,Z7847,Z3883,Z3883⟩⟩,⟨⟨Z859,(R (R (R Z5238 u22 22) u32 32) u107 107),Z859,Z859⟩,⟨(R u56 Z2047 56),(R Z5791 u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3123,(R (R Z6961 u19 19) u28 28),Z3123,Z3123⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4734 u22 22) u76 76),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1476,(R (R Z5384 u90 90) u107 107),Z1476,Z1476⟩,⟨Z2454,(R Z6164 u52 52),Z2454,Z2454⟩,⟨Z3472,(R Z7375 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z493,(R Z4847 u76 76),Z493,Z493⟩,⟨Z1741,(R Z5606 u32 32),Z1741,Z1741⟩,⟨Z2648,(R (R Z6412 u19 19) u28 28),Z2648,Z2648⟩,⟨Z3762,(R Z7742 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z714 7),(R Z4978 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1937,(R Z5715 u106 106),Z1937,Z1937⟩,⟨(R u121 Z2950 121),Z6650,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨(R (R Z1047 u22 22) u23 23),(R (R Z5272 u22 22) u106 106),(R (R Z1047 u22 22) u23 23),(R (R Z1047 u22 22) u23 23)⟩,⟨(R u57 Z2086 57),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3203 126),(R Z7090 u18 18),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4539 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1128 u88 88),(R Z5328 u90 90),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5846 u127 127),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3317,(R Z7156 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4780 u22 22) u76 76) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1578 u23 23) u27 27) u32 32),(R (R Z5413 u90 90) u117 117),(R (R (R Z1578 u23 23) u27 27) u32 32),(R (R (R Z1578 u23 23) u27 27) u32 32)⟩,⟨Z2502,(R Z6228 u52 52),Z2502,Z2502⟩,⟨Z3632,(R (R Z7494 u18 18) u19 19),Z3632,Z3632⟩⟩,⟨⟨Z626,(R (R Z4871 u76 76) u107 107),Z626,Z626⟩,⟨Z1794,(R Z5632 u32 32),Z1794,Z1794⟩,⟨(R (R Z2718 u84 84) u120 120),Z6460,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3827,(R (R Z7765 u28 28) u44 44),Z3827,Z3827⟩⟩,⟨⟨Z771,(R Z5019 u106 106),Z771,Z771⟩,⟨Z1975,(R (R Z5754 u106 106) u107 107),Z1975,Z1975⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6702 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4607 u107 107) u117 117),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z5351 u32 32) u90 90) u127 127),(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,⟨Z2342,Z5942,Z2342,Z2342⟩,⟨Z3380,(R (R Z7217 u19 19) u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4813 u32 32) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1654 u88 88),(R (R Z5547 u106 106) u117 117),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2556 u117 117),Z6292,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3675,(R (R Z7564 u18 18) u52 52),Z3675,Z3675⟩⟩,⟨⟨Z657,(R (R Z4899 u76 76) u117 117),Z657,Z657⟩,⟨Z1850,(R Z5665 u106 106),Z1850,Z1850⟩,⟨(R u56 Z2828 56),(R Z6560 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3866,(R Z7821 u52 52),Z3866,Z3866⟩⟩,⟨⟨Z811,(R (R (R Z5199 u22 22) u90 90) u107 107),Z811,Z811⟩,⟨(R u71 Z2013 71),(R (R Z5773 u106 106) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3102,Z6896,Z3102,Z3102⟩,(R Z4247 u22 22)⟩⟩,⟨⟨⟨Z194,(R Z4679 u117 117),Z194,Z194⟩,⟨(R u91 Z1391 91),(R Z5371 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2413,(R Z6116 u18 18),Z2413,Z2413⟩,⟨Z3441,Z7275,Z3441,Z3441⟩⟩,⟨⟨Z452,(R (R Z4830 u32 32) u76 76),Z452,Z452⟩,⟨(R u65 Z1700 65),(R Z5586 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R (R Z6352 u18 18) u19 19),Z2613,Z2613⟩,⟨Z3735,(R (R Z7614 u19 19) u44 44),Z3735,Z3735⟩⟩,⟨⟨Z693,(R (R Z4943 u90 90) u107 107),Z693,Z693⟩,⟨Z1897,Z5688,Z1897,Z1897⟩,⟨(R u57 Z2938 57),(R Z6622 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z3975 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5242 u22 22) u32 32),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2061,(R Z5797 u107 107),Z2061,Z2061⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6999 u28 28) u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z288,(R (R Z4741 u76 76) u106 106),Z288,Z288⟩,⟨Z1490,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1490,Z1490⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6180 u18 18),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3564,(R (R Z7401 u18 18) u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R Z4851 u76 76),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨Z1754,(R (R Z5610 u32 32) u106 106),Z1754,Z1754⟩,⟨Z2657,(R Z6420 u19 19),Z2657,Z2657⟩,⟨Z3778,(R (R Z7746 u28 28) u52 52),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z722 7),(R Z4983 u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5720 u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),(R Z6660 u44 44),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4026 u76 76)⟩,⟨⟨Z1060,(R (R (R Z5281 u22 22) u107 107) u117 117),Z1060,Z1060⟩,⟨(R u57 Z2100 57),(R Z5819 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3207 126),(R Z7102 u19 19),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4419 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4450 u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1075 u117 117),(R Z5290 u22 22),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5828 u117 117),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3229,(R Z7130 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z293,(R Z4746 u76 76),Z293,Z293⟩,⟨Z1499,(R Z5395 u90 90),Z1499,Z1499⟩,⟨Z2488,Z6200,Z2488,Z2488⟩,⟨Z3589,(R Z7445 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4858 u76 76) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1762 u106 106),(R (R (R Z5616 u32 32) u106 106) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2662,(R Z6430 u19 19),Z2662,Z2662⟩,⟨Z3786,(R Z7751 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u71 Z739 71),(R Z4992 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1961,Z5727,Z1961,Z1961⟩,⟨(R u121 Z2959 121),Z6677,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4559 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1174 71),(R (R Z5339 u90 90) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,(R Z5858 u117 117),Z2295,Z2295⟩,⟨Z3328,(R (R Z7168 u44 44) u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4787 u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1584 91),(R (R Z5517 u32 32) u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2507,Z6248,Z2507,Z2507⟩,⟨Z3644,(R (R Z7524 u18 18) u28 28),Z3644,Z3644⟩⟩,⟨⟨Z635,(R Z4881 u76 76),Z635,Z635⟩,⟨(R Z1816 u107 107),(R (R Z5643 u32 32) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2741 u54 54),Z6484,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3835,(R Z7774 u52 52),Z3835,Z3835⟩⟩,⟨⟨Z787,Z5036,Z787,Z787⟩,⟨(R u7 Z1986 7),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),Z6884,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4635 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1374 91),(R Z5357 u90 90),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u126 Z2377 126),(R Z6052 u19 19),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R Z7249 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z415 65),(R Z4818 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1659,(R (R Z5555 u107 107) u117 117),Z1659,Z1659⟩,⟨Z2589,Z6316,Z2589,Z2589⟩,⟨Z3696,(R (R Z7591 u19 19) u28 28),Z3696,Z3696⟩⟩,⟨⟨Z679,(R (R Z4927 u22 22) u106 106),Z679,Z679⟩,⟨Z1861,(R Z5672 u107 107),Z1861,Z1861⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6576,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3876,(R Z7830 u52 52),Z3876,Z3876⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5206 u22 22) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2022 71),(R Z5781 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3115,(R Z6904 u19 19),Z3115,Z3115⟩,(R (R Z4263 u32 32) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1447,(R (R Z5376 u90 90) u106 106),Z1447,Z1447⟩,⟨Z2431,(R Z6132 u28 28),Z2431,Z2431⟩,⟨Z3452,(R Z7292 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z462,(R (R Z4836 u32 32) u76 76),Z462,Z462⟩,⟨Z1723,(R (R Z5594 u32 32) u117 117),Z1723,Z1723⟩,⟨Z2640,(R Z6398 u18 18),Z2640,Z2640⟩,⟨Z3750,(R (R (R Z7628 u19 19) u44 44) u52 52),Z3750,Z3750⟩⟩,⟨⟨Z702,(R Z4950 u90 90),Z702,Z702⟩,⟨(R Z1921 u117 117),(R Z5701 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2943 57),Z6636,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u91 Z958 91),(R Z5250 u22 22),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2077 u120 120),(R (R Z5803 u107 107) u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3195 126),(R Z7058 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4310 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4467 u32 32) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1119,(R Z5296 u22 22),Z1119,Z1119⟩,⟨Z2200,(R (R Z5834 u117 117) u127 127),Z2200,Z2200⟩,⟨(R Z3233 u64 64),(R Z7134 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23),(R (R (R Z4768 u22 22) u76 76) u90 90),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23)⟩,⟨(R u126 Z1541 126),(R (R Z5399 u90 90) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2493,Z6213,Z2493,Z2493⟩,⟨Z3596,(R Z7452 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z599,(R (R Z4863 u76 76) u106 106),Z599,Z599⟩,⟨Z1773,(R (R (R Z5621 u32 32) u107 107) u117 117),Z1773,Z1773⟩,⟨Z2694,(R Z6438 u19 19),Z2694,Z2694⟩,⟨Z3803,(R Z7756 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u71 Z746 71),Z5007,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1966,(R Z5737 u127 127),Z1966,Z1966⟩,⟨(R u121 Z2963 121),Z6685,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4583 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5343 u32 32) u90 90) u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2318 u46 46),(R Z5868 u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3352,(R Z7189 u19 19),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4791 u76 76) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1603 u127 127),(R Z5522 u106 106),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2521 57),Z6268,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3661,(R (R (R Z7529 u18 18) u28 28) u52 52),Z3661,Z3661⟩⟩,⟨⟨Z647,(R Z4887 u76 76),Z647,Z647⟩,⟨(R u4 Z1822 4),(R (R (R Z5649 u32 32) u117 117) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u126 Z2815 126),(R Z6544 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3858,(R Z7808 u44 44),Z3858,Z3858⟩⟩,⟨⟨Z799,(R Z5050 u127 127),Z799,Z799⟩,⟨(R u7 Z1993 7),(R (R Z5764 u106 106) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6888 u19 19),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R (R Z4204 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4650,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1379 91),(R (R Z5362 u90 90) u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u126 Z2390 126),Z6092,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3422,(R Z7254 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4822 u76 76) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1677 1),Z5564,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2602,Z6329,Z2602,Z2602⟩,⟨Z3712,(R (R (R Z7595 u19 19) u28 28) u52 52),Z3712,Z3712⟩⟩,⟨⟨Z683,(R Z4935 u22 22),Z683,Z683⟩,⟨(R Z1868 u68 68),(R (R Z5676 u107 107) u117 117),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6592,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3880,(R (R Z7844 u44 44) u52 52),Z3880,Z3880⟩⟩,⟨⟨(R u65 Z853 65),(R Z5233 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2041,(R (R Z5788 u106 106) u127 127),Z2041,Z2041⟩,⟨Z3119,(R Z6922 u28 28),Z3119,Z3119⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z4719 u117 117) u127 127),Z247,Z247⟩,⟨Z1464,(R (R (R Z5381 u90 90) u106 106) u127 127),Z1464,Z1464⟩,⟨(R Z2451 u127 127),Z6152,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3469,(R Z7355 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4843 u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1734,(R Z5602 u32 32),Z1734,Z1734⟩,⟨Z2645,(R (R Z6409 u19 19) u28 28),Z2645,Z2645⟩,⟨Z3758,(R Z7738 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z707 7),Z4974,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1925,(R Z5710 u106 106),Z1925,Z1925⟩,⟨(R u57 Z2947 57),Z6641,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4002 u76 76)⟩,⟨⟨Z1041,(R Z5261 u22 22),Z1041,Z1041⟩,⟨(R Z2081 u120 120),(R Z5809 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3200 126),(R Z7080 u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4386 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4486,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1125 u88 88),(R (R (R Z5309 u22 22) u117 117) u127 127),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2212 u44 44),(R Z5842 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3303 126),Z7147,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4774 u22 22) u76 76) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1569,(R (R Z5407 u90 90) u127 127),Z1569,Z1569⟩,⟨Z2499,(R Z6220 u44 44),Z2499,Z2499⟩,⟨Z3611,(R Z7481 u52 52),Z3611,Z3611⟩⟩,⟨⟨Z620,(R (R Z4868 u76 76) u107 107),Z620,Z620⟩,⟨(R Z1788 u3 3),(R (R Z5628 u32 32) u117 117),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6446 u19 19),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3809,(R (R Z7761 u28 28) u52 52),Z3809,Z3809⟩⟩,⟨⟨Z758,(R Z5015 u106 106),Z758,Z758⟩,⟨Z1972,(R Z5748 u117 117),Z1972,Z1972⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6694 u44 44) u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4591 u107 107),Z35,Z35⟩,⟨(R u121 Z1280 121),(R (R Z5347 u32 32) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,Z5906,Z2334,Z2334⟩,⟨Z3372,(R Z7200 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z387,(R (R (R Z4795 u76 76) u90 90) u117 117),Z387,Z387⟩,⟨Z1642,(R Z5541 u127 127),Z1642,Z1642⟩,⟨(R u121 Z2542 121),(R Z6280 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3671,(R (R Z7557 u18 18) u44 44),Z3671,Z3671⟩⟩,⟨⟨Z652,(R (R Z4894 u76 76) u117 117),Z652,Z652⟩,⟨Z1846,Z5658,Z1846,Z1846⟩,⟨Z2825,(R (R Z6554 u28 28) u44 44),Z2825,Z2825⟩,⟨Z3862,(R Z7814 u44 44),Z3862,Z3862⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5195 u22 22) u32 32) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z2007 71),(R Z5769 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6893,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4230 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4666,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z1388 91),(R Z5366 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2404,Z6108,Z2404,Z2404⟩,⟨Z3428,Z7267,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4827 u32 32) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),(R Z5580 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,(R Z6344 u52 52),Z2610,Z2610⟩,⟨Z3719,(R (R Z7608 u19 19) u44 44),Z3719,Z3719⟩⟩,⟨⟨Z690,(R Z4940 u90 90),Z690,Z690⟩,⟨Z1879,Z5682,Z1879,Z1879⟩,⟨(R u57 Z2933 57),(R Z6614 u44 44),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3884,(R Z7850 u44 44),Z3884,Z3884⟩⟩,⟨⟨Z897,(R (R Z5239 u22 22) u32 32),Z897,Z897⟩,⟨(R Z2052 u8 8),(R Z5794 u107 107),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3124,(R Z6964 u19 19),Z3124,Z3124⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),(R Z4737 u76 76),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1484,(R (R Z5385 u90 90) u107 107),Z1484,Z1484⟩,⟨Z2463,Z6168,Z2463,Z2463⟩,⟨Z3475,(R Z7381 u52 52),Z3475,Z3475⟩⟩,⟨⟨Z500,(R (R Z4848 u76 76) u127 127),Z500,Z500⟩,⟨Z1744,(R (R Z5607 u32 32) u127 127),Z1744,Z1744⟩,⟨Z2649,(R Z6414 u19 19),Z2649,Z2649⟩,⟨Z3763,(R Z7743 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z716 7),(R Z4979 u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5716 u106 106) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6652,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨(R Z1049 u23 23),(R (R Z5275 u22 22) u106 106),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u57 Z2089 57),(R (R Z5816 u107 107) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),(R (R Z7093 u18 18) u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1167 71),(R (R Z5330 u90 90) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5848 u117 117),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3318,Z7158,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4782 u22 22) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1579 u23 23) u27 27),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨Z2503,Z6232,Z2503,Z2503⟩,⟨Z3633,(R (R (R Z7497 u18 18) u19 19) u44 44),Z3633,Z3633⟩⟩,⟨⟨Z628,(R (R Z4874 u76 76) u107 107),Z628,Z628⟩,⟨Z1797,(R Z5633 u32 32),Z1797,Z1797⟩,⟨Z2731,Z6464,Z2731,Z2731⟩,⟨Z3829,(R (R Z7766 u28 28) u52 52),Z3829,Z3829⟩⟩,⟨⟨(R (R Z779 u8 8) u32 32),(R (R Z5020 u106 106) u127 127),(R (R Z779 u8 8) u32 32),(R (R Z779 u8 8) u32 32)⟩,⟨Z1976,(R (R Z5755 u106 106) u107 107),Z1976,Z1976⟩,⟨Z3018,Z6705,Z3018,Z3018⟩,Z4091⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4614 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1368 91),(R Z5352 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2344,Z6030,Z2344,Z2344⟩,⟨Z3382,(R Z7219 u19 19),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z396 1),(R Z4814 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1655,(R Z5549 u106 106),Z1655,Z1655⟩,⟨Z2560,(R Z6298 u19 19),Z2560,Z2560⟩,⟨Z3689,(R (R Z7568 u19 19) u28 28),Z3689,Z3689⟩⟩,⟨⟨Z663,(R (R (R Z4900 u76 76) u117 117) u127 127),Z663,Z663⟩,⟨Z1852,(R Z5666 u106 106),Z1852,Z1852⟩,⟨(R u56 Z2830 56),(R (R Z6562 u28 28) u52 52),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3868,(R Z7823 u44 44),Z3868,Z3868⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5200 u22 22) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u71 Z2016 71),(R (R Z5775 u106 106) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3105,(R Z6897 u44 44),Z3105,Z3105⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4686,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1392 91),(R (R Z5372 u90 90) u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2423,(R Z6118 u19 19),Z2423,Z2423⟩,⟨Z3443,Z7278,Z3443,Z3443⟩⟩,⟨⟨Z453,(R (R Z4831 u32 32) u76 76),Z453,Z453⟩,⟨(R u65 Z1701 65),(R Z5587 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2625,(R (R Z6364 u18 18) u28 28),Z2625,Z2625⟩,⟨Z3737,(R (R Z7616 u19 19) u52 52),Z3737,Z3737⟩⟩,⟨⟨Z695,(R Z4944 u90 90),Z695,Z695⟩,⟨Z1899,Z5691,Z1899,Z1899⟩,⟨(R u57 Z2939 57),Z6626,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z913 u84 84),(R (R Z5245 u22 22) u32 32),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2067,(R (R Z5798 u107 107) u117 117),Z2067,Z2067⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7043 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨Z289,(R (R Z4742 u76 76) u107 107),Z289,Z289⟩,⟨Z1495,(R Z5390 u90 90),Z1495,Z1495⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6182 u19 19),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3566,(R (R Z7413 u19 19) u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z4852 u76 76),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1757,(R (R Z5611 u32 32) u106 106),Z1757,Z1757⟩,⟨Z2658,(R Z6422 u19 19),Z2658,Z2658⟩,⟨Z3780,(R Z7747 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z723 7),(R Z4985 u32 32),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1951,(R Z5723 u107 107),Z1951,Z1951⟩,⟨(R u121 Z2955 121),Z6661,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4030 u76 76)⟩,⟨⟨Z1070,(R (R Z5283 u22 22) u107 107),Z1070,Z1070⟩,⟨(R u57 Z2102 57),(R Z5822 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3208 126),(R (R Z7103 u19 19) u44 44),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4422 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4455 u32 32) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,(R (R Z5291 u22 22) u127 127),Z1108,Z1108⟩,⟨(R (R Z2159 u44 44) u46 46),Z5830,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3230,(R Z7131 u28 28),Z3230,Z3230⟩⟩,⟨⟨Z294,(R (R Z4747 u76 76) u117 117),Z294,Z294⟩,⟨(R u126 Z1530 126),(R (R Z5396 u90 90) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2489,Z6206,Z2489,Z2489⟩,⟨Z3591,(R Z7446 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1763 u106 106),(R (R Z5617 u32 32) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2663,(R Z6432 u19 19),Z2663,Z2663⟩,⟨Z3787,(R (R Z7752 u28 28) u52 52),Z3787,Z3787⟩⟩,⟨⟨(R u71 Z740 71),(R Z4993 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1962,Z5730,Z1962,Z1962⟩,⟨(R u121 Z2960 121),Z6680,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4055 u22 22)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4571 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1175 71),(R (R Z5340 u32 32) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,(R (R Z5859 u117 117) u127 127),Z2310,Z2310⟩,⟨Z3335,(R Z7169 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4788 u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1585 91),(R Z5519 u32 32),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2509 57),(R Z6256 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,(R (R Z7526 u18 18) u28 28),Z3645,Z3645⟩⟩,⟨⟨Z641,(R (R Z4882 u76 76) u127 127),Z641,Z641⟩,⟨(R Z1817 u107 107),(R Z5645 u32 32),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2743 u54 54),(R Z6488 u52 52),(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3837,(R Z7799 u44 44),Z3837,Z3837⟩⟩,⟨⟨Z788,(R Z5046 u127 127),Z788,Z788⟩,⟨(R u7 Z1987 7),(R Z5761 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),Z6885,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4643,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1375 91),(R Z5358 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2382 126),Z6056,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,(R Z7250 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z418 65),(R Z4819 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),Z5560,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z6320,Z2596,Z2596⟩,⟨Z3707,(R (R Z7592 u19 19) u28 28),Z3707,Z3707⟩⟩,⟨⟨Z680,(R Z4931 u22 22),Z680,Z680⟩,⟨Z1865,(R Z5673 u107 107),Z1865,Z1865⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6580,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3877,(R Z7832 u52 52),Z3877,Z3877⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5207 u22 22) u90 90) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2023 71),(R (R Z5782 u106 106) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3116,Z6909,Z3116,Z3116⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4707 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1458,(R (R Z5377 u90 90) u106 106),Z1458,Z1458⟩,⟨(R (R Z2448 u107 107) u127 127),Z6136,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3454,(R Z7297 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4837 u32 32) u76 76) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1724,(R (R Z5597 u32 32) u127 127),Z1724,Z1724⟩,⟨Z2642,(R Z6400 u18 18),Z2642,Z2642⟩,⟨Z3754,(R (R Z7629 u19 19) u44 44),Z3754,Z3754⟩⟩,⟨⟨Z703,(R (R Z4951 u90 90) u127 127),Z703,Z703⟩,⟨(R Z1922 u117 117),(R Z5703 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2944 57),(R Z6638 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z3994 u76 76)⟩,⟨⟨(R u91 Z961 91),(R Z5253 u22 22),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2078,(R Z5805 u107 107),Z2078,Z2078⟩,⟨(R u126 Z3197 126),(R Z7072 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4474 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1121,(R (R Z5297 u22 22) u127 127),Z1121,Z1121⟩,⟨Z2206,(R Z5837 u127 127),Z2206,Z2206⟩,⟨(R Z3234 u64 64),(R (R Z7135 u28 28) u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4770 u22 22) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 Z1542 126),(R Z5401 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2495,Z6214,Z2495,Z2495⟩,⟨Z3606,(R Z7466 u52 52),Z3606,Z3606⟩⟩,⟨⟨Z609,(R (R (R Z4864 u76 76) u106 106) u117 117),Z609,Z609⟩,⟨Z1779,(R Z5625 u32 32),Z1779,Z1779⟩,⟨Z2695,(R Z6440 u19 19),Z2695,Z2695⟩,⟨Z3805,(R (R Z7757 u28 28) u52 52),Z3805,Z3805⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5012 u106 106) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1968,Z5738,Z1968,Z1968⟩,⟨(R u121 Z2964 121),Z6686,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4066⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4586 u106 106) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5344 u32 32) u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2319 u46 46),(R (R Z5871 u117 117) u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3353,(R Z7192 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4792 u76 76) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1633,(R Z5523 u107 107),Z1633,Z1633⟩,⟨(R u57 Z2522 57),Z6272,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3663,(R (R Z7530 u18 18) u28 28),Z3663,Z3663⟩⟩,⟨⟨Z649,(R (R Z4888 u76 76) u127 127),Z649,Z649⟩,⟨(R u4 Z1825 4),(R (R Z5652 u32 32) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u126 Z2816 126),(R Z6548 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,(R Z7810 u52 52),Z3859,Z3859⟩⟩,⟨⟨Z800,(R Z5052 u117 117),Z800,Z800⟩,⟨(R u7 Z1995 7),(R Z5766 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6889,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R (R Z4214 u22 22) u106 106)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4654,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u91 Z1381 91),(R (R Z5363 u90 90) u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u126 Z2394 126),Z6098,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3424,(R (R Z7255 u28 28) u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z427 65),(R Z4824 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1678 1),(R Z5565 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2605,(R Z6336 u44 44),Z2605,Z2605⟩,⟨Z3713,(R (R Z7596 u19 19) u28 28),Z3713,Z3713⟩⟩,⟨⟨Z684,(R (R Z4936 u22 22) u127 127),Z684,Z684⟩,⟨(R Z1869 u68 68),(R Z5678 u107 107),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6596 u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3881,(R Z7845 u44 44),Z3881,Z3881⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5235 u22 22) u32 32),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u56 Z2042 56),(R Z5789 u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3120,(R Z6936 u28 28),Z3120,Z3120⟩,(R (R Z4276 u90 90) u106 106)⟩⟩,⟨⟨⟨Z265,(R Z4730 u127 127),Z265,Z265⟩,⟨(R Z1470 u30 30),(R (R Z5382 u90 90) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6154 u44 44),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3470,(R Z7357 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4844 u76 76),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1735,(R Z5603 u32 32),Z1735,Z1735⟩,⟨Z2646,(R (R Z6410 u19 19) u28 28),Z2646,Z2646⟩,⟨Z3759,(R (R Z7739 u28 28) u52 52),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z710 7),(R Z4975 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1928,(R Z5711 u106 106),Z1928,Z1928⟩,⟨(R u57 Z2948 57),Z6644,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4007 u76 76)⟩,⟨⟨(R (R Z1044 u22 22) u23 23),(R (R (R Z5268 u22 22) u106 106) u107 107),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨(R Z2082 u120 120),(R (R Z5810 u107 107) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3201 126),(R (R Z7082 u18 18) u19 19),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4499 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1126 u88 88),(R (R Z5312 u22 22) u127 127),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2285,(R Z5843 u117 117),Z2285,Z2285⟩,⟨(R u126 Z3306 126),(R Z7148 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4776 u22 22) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1574 u23 23) u27 27) u32 32),(R Z5410 u90 90),(R (R (R Z1574 u23 23) u27 27) u32 32),(R (R (R Z1574 u23 23) u27 27) u32 32)⟩,⟨Z2500,Z6224,Z2500,Z2500⟩,⟨Z3613,(R Z7483 u44 44),Z3613,Z3613⟩⟩,⟨⟨Z621,(R (R Z4869 u76 76) u107 107),Z621,Z621⟩,⟨(R Z1790 u3 3),(R Z5630 u32 32),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6448 u19 19),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3823,(R (R Z7763 u28 28) u44 44),Z3823,Z3823⟩⟩,⟨⟨Z762,(R Z5016 u106 106),Z762,Z762⟩,⟨Z1973,(R (R Z5749 u117 117) u127 127),Z1973,Z1973⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6695 u44 44) u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4594 u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z5348 u32 32) u90 90) u117 117),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨Z2336,Z5918,Z2336,Z2336⟩,⟨Z3373,(R (R Z7205 u18 18) u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4797 u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1644,(R (R Z5542 u106 106) u107 107),Z1644,Z1644⟩,⟨(R u121 Z2547 121),Z6284,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,(R (R Z7559 u18 18) u52 52),Z3672,Z3672⟩⟩,⟨⟨Z653,(R Z4896 u76 76),Z653,Z653⟩,⟨Z1847,Z5661,Z1847,Z1847⟩,⟨(R u56 Z2826 56),(R (R Z6556 u28 28) u44 44),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3863,(R Z7815 u52 52),Z3863,Z3863⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5196 u22 22) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u71 Z2010 71),(R (R Z5770 u106 106) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6894,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4239 u22 22) u117 117)⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z4667,(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨(R u91 Z1389 91),(R Z5367 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2407,Z6112,Z2407,Z2407⟩,⟨Z3430,(R Z7270 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z436,(R (R (R Z4828 u32 32) u76 76) u106 106),Z436,Z436⟩,⟨(R u65 Z1695 65),(R Z5582 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,Z6348,Z2611,Z2611⟩,⟨Z3722,(R Z7609 u19 19),Z3722,Z3722⟩⟩,⟨⟨Z691,(R Z4941 u90 90),Z691,Z691⟩,⟨Z1893,(R Z5683 u117 117),Z1893,Z1893⟩,⟨(R u57 Z2935 57),(R Z6616 u44 44),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3885,(R (R Z7851 u44 44) u52 52),Z3885,Z3885⟩⟩,⟨⟨Z909,(R (R Z5240 u22 22) u32 32),Z909,Z909⟩,⟨Z2057,(R (R Z5795 u107 107) u127 127),Z2057,Z2057⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6993 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u22 22),(R (R Z4738 u32 32) u76 76),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨Z1485,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1485,Z1485⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6172,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3519,(R Z7390 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R Z4849 u76 76) u106 106),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z1750,(R (R (R Z5608 u32 32) u106 106) u107 107),Z1750,Z1750⟩,⟨Z2652,(R Z6416 u19 19),Z2652,Z2652⟩,⟨Z3775,(R (R Z7744 u28 28) u44 44),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4981 u32 32) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5717 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6653,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z1051,(R (R (R Z5276 u22 22) u106 106) u127 127),Z1051,Z1051⟩,⟨(R u57 Z2095 57),Z5817,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),(R (R Z7097 u19 19) u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4551 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1169 71),(R Z5332 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z5849 u117 117) u127 127),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3319,(R Z7163 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4783 u22 22) u76 76) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1580 91),(R (R Z5417 u90 90) u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2504,Z6236,Z2504,Z2504⟩,⟨Z3635,(R (R (R Z7499 u18 18) u19 19) u52 52),Z3635,Z3635⟩⟩,⟨⟨Z629,(R (R (R Z4875 u76 76) u107 107) u127 127),Z629,Z629⟩,⟨(R Z1813 u107 107),(R (R Z5637 u32 32) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2735,Z6468,Z2735,Z2735⟩,⟨Z3830,(R Z7767 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R Z780 u8 8),(R Z5023 u107 107),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1977,(R (R Z5756 u106 106) u107 107),Z1977,Z1977⟩,⟨(R u57 Z3019 57),Z6708,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4618 u107 107) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1369 91),(R (R Z5353 u90 90) u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2345,Z6032,Z2345,Z2345⟩,⟨Z3384,(R Z7222 u19 19),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z398 1),(R Z4815 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1656 u88 88),(R (R Z5550 u106 106) u127 127),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6300 u19 19),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3690,(R (R Z7588 u19 19) u28 28),Z3690,Z3690⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4903 u76 76) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1855,(R Z5667 u106 106),Z1855,Z1855⟩,⟨(R u56 Z2833 56),(R (R Z6564 u28 28) u52 52),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3873,(R Z7825 u52 52),Z3873,Z3873⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5201 u22 22) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u71 Z2018 71),(R Z5777 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3106,Z6898,Z3106,Z3106⟩,(R (R Z4251 u22 22) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4687,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1393 91),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2425,(R Z6120 u19 19),Z2425,Z2425⟩,⟨Z3445,(R Z7285 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z456,(R (R Z4832 u32 32) u76 76),Z456,Z456⟩,⟨(R u65 Z1703 65),(R (R Z5588 u32 32) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2630,(R Z6382 u18 18),Z2630,Z2630⟩,⟨Z3738,(R (R Z7623 u19 19) u44 44),Z3738,Z3738⟩⟩,⟨⟨Z699,(R Z4946 u90 90),Z699,Z699⟩,⟨Z1902,(R Z5692 u127 127),Z1902,Z1902⟩,⟨(R u57 Z2940 57),Z6632,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z3982 u22 22) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5246 u22 22) u32 32) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2069,(R Z5800 u107 107),Z2069,Z2069⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7049 u44 44),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨Z290,(R Z4743 u76 76),Z290,Z290⟩,⟨Z1496,(R Z5391 u90 90),Z1496,Z1496⟩,⟨Z2482,(R Z6184 u19 19),Z2482,Z2482⟩,⟨Z3568,(R Z7416 u19 19),Z3568,Z3568⟩⟩,⟨⟨(R u91 Z531 91),(R Z4853 u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1759 u106 106),(R (R Z5612 u32 32) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2659,(R Z6424 u19 19),Z2659,Z2659⟩,⟨Z3782,(R Z7748 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z725 7),(R Z4986 u32 32),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1954,(R (R Z5724 u107 107) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z6664,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R Z1072 u117 117),(R (R (R Z5284 u22 22) u107 107) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2126 121),(R Z5824 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),(R Z7104 u19 19),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4434 u32 32) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4462 u32 32),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1109,(R Z5292 u22 22),Z1109,Z1109⟩,⟨(R Z2161 u46 46),(R Z5831 u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3231,(R Z7132 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z295,(R Z4749 u76 76),Z295,Z295⟩,⟨(R u126 Z1535 126),(R Z5397 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2490,Z6208,Z2490,Z2490⟩,⟨Z3593,(R Z7448 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4860 u76 76) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1764 u106 106),(R (R Z5618 u32 32) u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2664,(R (R Z6434 u19 19) u44 44),Z2664,Z2664⟩,⟨Z3789,(R Z7753 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z742 71),Z4997,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1963,Z5732,Z1963,Z1963⟩,⟨(R u121 Z2961 121),(R Z6682 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4575 u106 106) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,(R (R Z5341 u32 32) u90 90),Z1235,Z1235⟩,⟨Z2313,(R Z5862 u127 127),Z2313,Z2313⟩,⟨Z3341,(R Z7170 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1590 91),(R (R Z5520 u32 32) u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2512 57),Z6260,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,(R (R (R Z7527 u18 18) u28 28) u44 44),Z3647,Z3647⟩⟩,⟨⟨Z644,(R Z4883 u76 76),Z644,Z644⟩,⟨Z1818,(R (R Z5646 u32 32) u127 127),Z1818,Z1818⟩,⟨(R Z2744 u54 54),Z6492,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3840,(R Z7801 u52 52),Z3840,Z3840⟩⟩,⟨⟨Z794,(R Z5047 u117 117),Z794,Z794⟩,⟨(R u7 Z1990 7),(R Z5762 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z6886,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4190 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4646 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1376 91),(R (R Z5359 u90 90) u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2384 126),Z6068,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,(R Z7252 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z421 65),(R Z4820 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),Z5561,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2598,Z6324,Z2598,Z2598⟩,⟨Z3708,(R (R (R Z7593 u19 19) u28 28) u44 44),Z3708,Z3708⟩⟩,⟨⟨Z681,(R Z4932 u22 22),Z681,Z681⟩,⟨(R Z1866 u68 68),(R Z5674 u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6582,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3878,(R Z7835 u52 52),Z3878,Z3878⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5222 u22 22) u32 32),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2024,(R (R Z5784 u106 106) u117 117),Z2024,Z2024⟩,⟨Z3117,Z6911,Z3117,Z3117⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4714 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1459,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1459,Z1459⟩,⟨(R Z2449 u107 107),Z6144,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3456,(R (R Z7322 u19 19) u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4838 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1726,(R (R Z5598 u32 32) u106 106),Z1726,Z1726⟩,⟨Z2643,(R Z6402 u19 19),Z2643,Z2643⟩,⟨Z3756,(R (R Z7650 u28 28) u52 52),Z3756,Z3756⟩⟩,⟨⟨Z704,Z4967,Z704,Z704⟩,⟨(R Z1923 u117 117),(R (R Z5704 u117 117) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6639 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z3995 u76 76)⟩,⟨⟨(R Z966 u84 84),(R (R Z5254 u22 22) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2079 u120 120),(R (R Z5806 u107 107) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3198 126),(R Z7078 u44 44),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4382 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4478 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1123 u88 88),(R (R Z5306 u22 22) u127 127),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2207,(R Z5839 u117 117),Z2207,Z2207⟩,⟨(R Z3235 u64 64),(R Z7136 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u126 Z1546 126),(R (R Z5402 u90 90) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2497,Z6216,Z2497,Z2497⟩,⟨Z3609,Z7467,Z3609,Z3609⟩⟩,⟨⟨Z615,(R (R Z4866 u76 76) u106 106),Z615,Z615⟩,⟨Z1782,(R Z5626 u32 32),Z1782,Z1782⟩,⟨Z2700,(R (R Z6442 u19 19) u52 52),Z2700,Z2700⟩,⟨Z3806,(R (R Z7759 u28 28) u44 44),Z3806,Z3806⟩⟩,⟨⟨(R u71 Z749 71),(R Z5013 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1969,Z5741,Z1969,Z1969⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6688,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4587 u106 106) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5345 u32 32) u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2320 u46 46),Z5890,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3355,(R Z7198 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4793 u76 76) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1635,(R Z5528 u117 117),Z1635,Z1635⟩,⟨(R u121 Z2535 121),Z6273,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,(R (R Z7550 u18 18) u52 52),Z3665,Z3665⟩⟩,⟨⟨Z650,(R Z4892 u76 76),Z650,Z650⟩,⟨(R u4 Z1831 4),(R Z5653 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u126 Z2818 126),(R Z6550 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3860,(R Z7812 u44 44),Z3860,Z3860⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5053 u117 117) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1996 7),(R (R Z5767 u106 106) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z6891 u28 28),Z3071,Z3071⟩,(R (R Z4218 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4658 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z1384 91),(R (R Z5364 u90 90) u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,Z6100,Z2401,Z2401⟩,⟨Z3425,Z7258,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4825 u76 76) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1689 65),(R Z5577 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,Z6337,Z2607,Z2607⟩,⟨Z3715,(R Z7605 u19 19),Z3715,Z3715⟩⟩,⟨⟨Z686,(R Z4938 u90 90),Z686,Z686⟩,⟨(R Z1870 u68 68),(R (R Z5679 u107 107) u127 127),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6600,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,⟨Z3882,(R Z7846 u52 52),Z3882,Z3882⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5237 u22 22) u32 32) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u56 Z2044 56),(R Z5790 u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3121,(R Z6951 u18 18),Z3121,Z3121⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R Z4731 u127 127),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R Z1472 u30 30),(R (R Z5383 u90 90) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6162 u52 52),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3471,(R (R Z7360 u28 28) u52 52),Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4845 u76 76) u117 117),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1739,(R (R Z5604 u32 32) u117 117),Z1739,Z1739⟩,⟨Z2647,(R (R Z6411 u19 19) u28 28),Z2647,Z2647⟩,⟨Z3760,(R Z7741 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z713 7),Z4977,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1931,(R Z5712 u106 106),Z1931,Z1931⟩,⟨(R u121 Z2949 121),(R Z6646 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R (R Z1046 u22 22) u23 23),(R (R Z5270 u22 22) u106 106),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨Z2083,(R (R Z5812 u107 107) u117 117),Z2083,Z2083⟩,⟨(R u126 Z3202 126),(R (R Z7085 u18 18) u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4519 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1127,(R (R Z5327 u32 32) u90 90),Z1127,Z1127⟩,⟨(R (R Z2289 u106 106) u107 107),Z5845,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7154 u44 44),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4778 u22 22) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1577 u23 23) u32 32),(R (R Z5411 u90 90) u127 127),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨Z2501,(R Z6226 u52 52),Z2501,Z2501⟩,⟨Z3620,(R (R (R Z7491 u18 18) u19 19) u28 28),Z3620,Z3620⟩⟩,⟨⟨Z625,(R (R Z4870 u76 76) u107 107),Z625,Z625⟩,⟨(R Z1791 u3 3),(R (R Z5631 u32 32) u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6456 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3826,(R (R (R Z7764 u28 28) u44 44) u52 52),Z3826,Z3826⟩⟩,⟨⟨Z765,(R (R Z5017 u106 106) u117 117),Z765,Z765⟩,⟨Z1974,(R Z5752 u127 127),Z1974,Z1974⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6698 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4595 u107 107),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5350 u32 32) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2339,Z5926,Z2339,Z2339⟩,⟨Z3375,(R (R Z7213 u18 18) u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1653 u88 88),(R Z5544 u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u121 Z2548 121),(R Z6288 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3674,(R (R (R Z7562 u18 18) u44 44) u52 52),Z3674,Z3674⟩⟩,⟨⟨Z654,(R (R Z4897 u76 76) u127 127),Z654,Z654⟩,⟨Z1849,(R (R Z5663 u106 106) u107 107),Z1849,Z1849⟩,⟨(R u56 Z2827 56),(R Z6559 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3864,(R Z7817 u52 52),Z3864,Z3864⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5198 u22 22) u90 90) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u71 Z2012 71),(R Z5772 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6895,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R (R Z4240 u22 22) u117 117)⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u8 8),(R Z4670 u127 127),(R (R u4 (R Z163 u3 3) 4) u8 8),(R (R u4 (R Z163 u3 3) 4) u8 8)⟩,⟨(R u91 Z1390 91),(R Z5368 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2408,(R Z6114 u18 18),Z2408,Z2408⟩,⟨Z3439,Z7271,Z3439,Z3439⟩⟩,⟨⟨Z440,(R (R (R Z4829 u32 32) u76 76) u107 107),Z440,Z440⟩,⟨(R u65 Z1698 65),(R (R Z5583 u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2612,(R (R Z6350 u18 18) u19 19),Z2612,Z2612⟩,⟨Z3733,(R Z7613 u19 19),Z3733,Z3733⟩⟩,⟨⟨Z692,(R (R Z4942 u90 90) u106 106),Z692,Z692⟩,⟨Z1894,(R Z5686 u127 127),Z1894,Z1894⟩,⟨(R u57 Z2936 57),Z6620,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z3974 u76 76),(R Z7852 u52 52),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5241 u22 22) u32 32),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2058,(R Z5796 u107 107),Z2058,Z2058⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6994 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨Z287,(R Z4739 u76 76),Z287,Z287⟩,⟨Z1487,(R (R Z5388 u90 90) u107 107),Z1487,Z1487⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6176,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3563,(R (R Z7398 u18 18) u19 19),Z3563,Z3563⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4850 u76 76) u107 107),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1751,(R (R Z5609 u32 32) u106 106),Z1751,Z1751⟩,⟨Z2655,(R Z6418 u19 19),Z2655,Z2655⟩,⟨Z3776,(R Z7745 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4982 u32 32) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5718 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z6656,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4019 u76 76)⟩,⟨⟨Z1054,(R (R Z5280 u22 22) u107 107),Z1054,Z1054⟩,⟨(R u57 Z2099 57),Z5818,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3206 126),(R Z7100 u19 19),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4554 u106 106) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1171 71),(R Z5333 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5852 u127 127),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3320,(R Z7165 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4785 u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1581,(R Z5513 u32 32),Z1581,Z1581⟩,⟨Z2505,(R Z6240 u18 18),Z2505,Z2505⟩,⟨Z3641,(R (R Z7522 u18 18) u28 28),Z3641,Z3641⟩⟩,⟨⟨Z631,(R Z4876 u76 76),Z631,Z631⟩,⟨Z1814,(R Z5638 u32 32),Z1814,Z1814⟩,⟨Z2738,Z6472,Z2738,Z2738⟩,⟨Z3831,(R (R Z7768 u28 28) u52 52),Z3831,Z3831⟩⟩,⟨⟨(R (R Z782 u8 8) u32 32),(R Z5024 u107 107),(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨(R u7 Z1981 7),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),(R Z6710 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4619 u107 107) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1372 91),(R (R Z5354 u90 90) u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2346,Z6044,Z2346,Z2346⟩,⟨Z3385,(R (R Z7223 u19 19) u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4816 u76 76) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1657 u88 88),(R Z5552 u107 107),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R (R Z2582 u18 18) u52 52) u54 54),Z6304,(R (R (R Z2582 u18 18) u52 52) u54 54),(R (R (R Z2582 u18 18) u52 52) u54 54)⟩,⟨Z3691,(R (R Z7589 u19 19) u28 28),Z3691,Z3691⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4921 u22 22) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1856,(R (R Z5668 u106 106) u117 117),Z1856,Z1856⟩,⟨Z2836,(R Z6565 u28 28),Z2836,Z2836⟩,⟨Z3874,(R (R Z7828 u44 44) u52 52),Z3874,Z3874⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5203 u22 22) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2019 71),(R (R Z5778 u106 106) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3107,(R Z6899 u52 52),Z3107,Z3107⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4690 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1427 91),(R (R Z5374 u90 90) u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,Z6124,Z2427,Z2427⟩,⟨Z3449,(R Z7287 u44 44),Z3449,Z3449⟩⟩,⟨⟨Z459,(R (R Z4833 u32 32) u76 76),Z459,Z459⟩,⟨(R u65 Z1704 65),(R (R Z5589 u32 32) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2634 u52 52),(R (R Z6386 u18 18) u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3739,(R (R Z7625 u19 19) u52 52),Z3739,Z3739⟩⟩,⟨⟨Z700,(R Z4947 u90 90),Z700,Z700⟩,⟨Z1919,Z5696,Z1919,Z1919⟩,⟨(R u57 Z2941 57),Z6633,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨(R Z915 u90 90),(R (R Z5248 u22 22) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2071,(R (R Z5801 u107 107) u127 127),Z2071,Z2071⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7050,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨Z291,(R Z4744 u76 76),Z291,Z291⟩,⟨Z1497,(R Z5392 u90 90),Z1497,Z1497⟩,⟨Z2485,Z6188,Z2485,Z2485⟩,⟨Z3569,(R (R Z7419 u19 19) u44 44),Z3569,Z3569⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4854 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1760 u106 106),(R (R (R Z5613 u32 32) u106 106) u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2660,(R Z6426 u19 19),Z2660,Z2660⟩,⟨Z3783,(R Z7749 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u71 Z733 71),(R Z4989 u32 32),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1957,Z5725,Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z6672,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4042 u76 76)⟩,⟨⟨(R Z1073 u117 117),(R Z5285 u22 22),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2128 121),Z5826,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3210 126),(R (R Z7105 u19 19) u52 52),(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R (R Z4435 u32 32) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29109 ok29109)
