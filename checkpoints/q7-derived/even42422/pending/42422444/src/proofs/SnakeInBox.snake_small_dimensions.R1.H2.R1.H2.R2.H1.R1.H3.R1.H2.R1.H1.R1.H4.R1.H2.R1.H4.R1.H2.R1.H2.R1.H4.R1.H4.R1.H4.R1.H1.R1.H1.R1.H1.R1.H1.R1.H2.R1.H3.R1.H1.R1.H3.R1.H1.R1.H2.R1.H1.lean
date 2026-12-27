import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s29173 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9060728884) (lf 548869) (lf 548869)) (node (lf 88859811120685952419553286) (lf 126457528238156) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989319) (lf 87970996813846) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 1044953873557159998) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 918820090991149084) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 119855223881780) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 107763951239216) (lf 8120901705) (lf 8120901705)) (lf 3326223)) (node (node (lf 2214780949) (lf 981870489130188828) (lf 2214780949) (lf 2214780949)) (node (lf 106115691405487) (lf 1026926274868215872) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345441441) (lf 7969759128750899150860) (lf 141302345441441) (lf 141302345441441)) (lf 3490125)) (node (node (lf 10805829787) (lf 125351037157416) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311429) (lf 8486529214475047567450) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835916005) (lf 828759099197227040) (lf 136904835916005) (lf 136904835916005)) (lf 9060024331))) (node (node (node (lf 1597579) (lf 981886979388424203) (lf 1597579) (lf 1597579)) (node (lf 1342097980609806346) (lf 15033417824) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6510223437) (lf 91269800181786) (lf 6510223437) (lf 6510223437)) (lf 136905775325369)) (node (node (lf 5435957261) (lf 125354795368476) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 1026920777310076982) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 107764890763326) (lf 120410684874907) (lf 120410684874907)) (lf 3227943)) (node (node (lf 102814874558611) (lf 15301640232) (lf 102814874558611) (lf 102814874558611)) (node (lf 1441187619047604256) (lf 119852807929928) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 7010438369321756573716) (lf 15504007331) (lf 15504007331)) (lf 3375457)) (node (node (lf 4362346513) (lf 14630469684) (lf 4362346513) (lf 4362346513)) (node (lf 44535120453701) (lf 14496522328) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857051963562) (lf 1044931881579446308) (lf 130857051963562) (lf 130857051963562)) (lf 85767678558219))) (node (node (node (lf 882795696851353733) (lf 1008918473160097803) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 16040468655) (lf 102260353220660) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 104464342564896) (lf 1794259) (lf 1794259)) (lf 1711434936395595868)) (node (node (lf 3422740499) (lf 8264961085922410414108) (lf 3422740499) (lf 3422740499)) (node (lf 16644571321) (lf 8412697182392592056374) (lf 16644571321) (lf 16644571321)) (node (lf 69825364451415) (lf 130855172161606) (lf 69825364451415) (lf 69825364451415)) (lf 3522869)) (node (node (lf 18143888187405) (lf 100060390408232) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197695649) (lf 126452293746760) (lf 141300197695649) (lf 141300197695649)) (node (lf 1062977070778040484) (lf 7969732112650693017622) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3441009)) (node (node (lf 1335331) (lf 12214845494) (lf 1335331) (lf 1335331)) (node (lf 14698504387) (lf 82472767504396) (lf 14698504387) (lf 14698504387)) (node (lf 7449976881) (lf 999900283755282474) (lf 7449976881) (lf 7449976881)) (lf 12482723847))) (node (node (node (lf 1663115) (lf 8456421387) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 8456306740) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 118758262374436) (lf 48934106488855) (lf 48934106488855)) (lf 3449251)) (node (node (lf 3556941829) (lf 1035913683047874588) (lf 3556941829) (lf 3556941829)) (node (lf 855786745484361882) (lf 8265060181606887161914) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690018337) (lf 7969669056758351577100) (lf 53332690018337) (lf 53332690018337)) (lf 3440961)) (node (node (lf 720662262378037388) (lf 981890277923356712) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 9150611993433217990732) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 7674755344256643710998) (lf 131407277777063) (lf 131407277777063)) (lf 3187075)) (node (node (lf 1351717) (lf 125357211287616) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 84672327663636) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 936853188446388286) (lf 2023635) (lf 2023635)) (lf 15033524320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918834384642424843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 15033172054) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966989007) (lf 96767089967126) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 1044949476047454278) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302667) (lf 1035913683047612444) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 125352782102580) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 122057602613296) (lf 1794139) (lf 1794139)) (lf 3490073)) (node (node (lf 1261056276323024916) (lf 1008892086894460956) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 105015911309487) (lf 8412634137495366893632) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564909216) (lf 936849886958714892) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3424599)) (node (node (lf 10671579287) (lf 119855223881768) (lf 10671579287) (lf 10671579287)) (node (lf 47833655337027) (lf 9150612004428334268512) (lf 47833655337027) (lf 47833655337027)) (node (lf 136355080093924) (lf 127555698163744) (lf 136355080093924) (lf 136355080093924)) (lf 136348502523915))) (node (node (node (lf 7158066364012550996100) (lf 105562444988480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 136354877866086) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 101553310987325458780586000) (lf 107762474844186) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 136904835801273)) (node (node (lf 10805715085) (lf 864776894657495068) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 918834385313693750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410617757850) (lf 15570812990) (lf 120410617757850) (lf 120410617757850)) (lf 3457321)) (node (node (lf 120409073901723) (lf 100059182432296) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691421857) (lf 8456421448) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134604257418382426180) (lf 828747003763834900) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3514795)) (node (node (lf 123705863954589) (lf 16643981364) (lf 123705863954589) (lf 123705863954589)) (node (lf 12101460473106039095364) (lf 765696607303057434) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7315693645) (lf 8191291207615796346916) (lf 7315693645) (lf 7315693645)) (lf 1008892084880637963))) (node (node (node (lf 581639) (lf 1117004866834595916) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 102263037575220) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 114359947362336) (lf 14698569875) (lf 14698569875)) (lf 17181802684)) (node (node (lf 12013707411) (lf 9150422815860589019164) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 8486511180285328752694) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195727) (lf 118761215164496) (lf 123710025195727) (lf 123710025195727)) (lf 3522871)) (node (node (lf 10478164982626875818004) (lf 1026920777309929512) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9445602264933595545760) (lf 1026932871938097228) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 8191120063133374562326) (lf 1892455) (lf 1892455)) (lf 3539313)) (node (node (lf 3422871587) (lf 12482953274) (lf 3422871587) (lf 3422871587)) (node (lf 51132727140427) (lf 91268860657676) (lf 51132727140427) (lf 51132727140427)) (node (lf 202317522141232) (lf 909828291610361904) (lf 202317522141232) (lf 202317522141232)) (lf 1105992))) (node (node (node (lf 9887797105876965343236) (lf 119856096591962) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959873587) (lf 1026932871938015284) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 107763280150566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3383707)) (node (node (lf 1237015) (lf 8265060165114212745244) (lf 1237015) (lf 1237015)) (node (lf 105565801365660) (lf 1116994970223034426) (lf 105565801365660) (lf 105565801365660)) (node (lf 12986944728738600517712) (lf 7305604284502109274124) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3547567)) (node (node (lf 846764701413179532) (lf 112155286896680) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161633475) (lf 1117012562409111638) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 7674566195271317061658) (lf 131407143526567) (lf 131407143526567)) (lf 3416479)) (node (node (lf 10773132748219717271556) (lf 13690830920) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 114912724033677) (lf 93468420816916) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 909834889216999492) (lf 1728691) (lf 1728691)) (lf 16644137080)))) (node (node (node (node (lf 1335429) (lf 1008906378532012043) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1032278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 108861718052886) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 1071984267951456326) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 100066027552796) (lf 1433735) (lf 1433735)) (node (lf 101717107957927) (lf 7527109351664846848054) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961290) (lf 13154844740) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3440925)) (node (node (lf 1269787) (lf 12214255656) (lf 1269787) (lf 1269787)) (node (lf 864796144299327646) (lf 8486511185782886891584) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6913040483) (lf 1044943974596919308) (lf 6913040483) (lf 6913040483)) (lf 3359067)) (node (node (lf 14966579351) (lf 125352782102568) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 9150621013826612281444) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040960171) (lf 8191327234213792120864) (lf 16040960171) (lf 16040960171)) (lf 10469212171))) (node (node (node (lf 4630618117) (lf 123154362794056) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 918834384642424884) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 118757591285786) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1121531562716496056)) (node (node (lf 14027071633) (lf 981870486713958428) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651826838) (lf 9150503894947532996662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 118760409858116) (lf 6510321741) (lf 6510321741)) (lf 3309867)) (node (node (lf 8043618172539944263818) (lf 5771788328) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691323553) (lf 1117012562409111624) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474425541) (lf 7305649324896429572116) (lf 128108474425541) (lf 128108474425541)) (lf 3457381)) (node (node (lf 123708011454621) (lf 12214403126) (lf 123708011454621) (lf 123708011454621)) (node (lf 99739700883462732043010058) (lf 127554355683364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 972878685722574886) (lf 1957999) (lf 1957999)) (lf 327691))) (node (node (node (lf 1138699) (lf 119852807929867) (lf 1138699) (lf 1138699)) (node (lf 4362477609) (lf 1035933474257109044) (lf 4362477609) (lf 4362477609)) (node (lf 14564237461) (lf 130852622024736) (lf 14564237461) (lf 14564237461)) (lf 14093884496544902398014)) (node (node (lf 14161207443) (lf 8412580074508629049372) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 864793387868880954) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269373598) (lf 122060286967896) (lf 123160269373598) (lf 123160269373598)) (lf 3473723)) (node (node (lf 103914654638235) (lf 102259413696552) (lf 103914654638235) (lf 103914654638235)) (node (lf 4765294659) (lf 8412697194487219961932) (lf 4765294659) (lf 4765294659)) (node (lf 65427854647335) (lf 8191147084731138834454) (lf 65427854647335) (lf 65427854647335)) (lf 3252619)) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 104463000387596) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 7305766433879904206896) (lf 974899) (lf 974899)) (lf 13690830859))) (node (node (node (lf 112710479093893) (lf 1117018059967332363) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824099) (lf 125351037157428) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 122056931524646) (lf 66526963769431) (lf 66526963769431)) (lf 3260685)) (node (node (lf 5838725143) (lf 981870486714236956) (lf 5838725143) (lf 5838725143)) (node (lf 69823350956087) (lf 981886981804605498) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025179345) (lf 828750301761896460) (lf 123710025179345) (lf 123710025179345)) (lf 3424585)) (node (node (lf 4228128799) (lf 112155958018088) (lf 4228128799) (lf 4228128799)) (node (lf 55530505150531) (lf 123153758814294) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 855785094605422618) (lf 131407143297191) (lf 131407143297191)) (lf 3539325)) (node (node (lf 125355399856260) (lf 15301640264) (lf 125355399856260) (lf 125355399856260)) (node (lf 936861435992506508) (lf 107762072190996) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958517) (lf 127556637884486) (lf 958517) (lf 958517)) (lf 102263909990452)))) (node (node (node (node (lf 1335431) (lf 102259413696523) (lf 1335431) (lf 1335431)) (node (lf 162730942472230) (lf 14630764634) (lf 162730942472230) (lf 162730942472230)) (node (lf 1712209) (lf 122055857782806) (lf 1712209) (lf 1712209)) (node (lf 206716307144792) (lf 1071984269159415896) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1695919) (lf 112160655638556) (lf 1695919) (lf 1695919)) (node (lf 135802505339063) (lf 864791192469504054) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825607806998102042) (lf 14497022040) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211553)) (node (node (lf 85232590957989897410068490) (lf 13690830888) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 981896874993221704) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 5682272796012252938260) (lf 15369789635) (lf 15369789635)) (lf 3539291)) (node (node (lf 2214846493) (lf 12885426228) (lf 2214846493) (lf 2214846493)) (node (lf 1035941177349128326) (lf 1507451) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857723248842) (lf 7231916400593078714404) (lf 130857723248842) (lf 130857723248842)) (lf 819740903416971292))) (node (node (node (lf 13221601413) (lf 112155958018059) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 1035927976698888244) (lf 7449600047) (lf 7449600047)) (node (lf 123159329734800) (lf 90170691190816) (lf 123159329734800) (lf 123159329734800)) (lf 1007675)) (node (node (lf 1543675923) (lf 819740898920677404) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 1026920777310191670) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034775) (lf 114362497499206) (lf 53332690034775) (lf 53332690034775)) (lf 3391797)) (node (node (lf 18143888236565) (lf 136347495333928) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115557171361) (lf 1117015860944044104) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307766132901) (lf 7969885233938512265236) (lf 130307766132901) (lf 130307766132901)) (lf 3457383)) (node (node (lf 1008911880453079196) (lf 123157516910646) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13758980291) (lf 972891876573773904) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 1044957170481479718) (lf 16040911055) (lf 16040911055)) (lf 425995))) (node (node (node (lf 614411) (lf 123154631229526) (lf 614411) (lf 614411)) (node (lf 11879694480) (lf 123151745351732) (lf 11879694480) (lf 11879694480)) (node (lf 14094467220) (lf 12349374500) (lf 14094467220) (lf 14094467220)) (lf 141303889002688)) (node (node (lf 1220629) (lf 85767678918684) (lf 1220629) (lf 1220629)) (node (lf 855787295844221098) (lf 1035930175722291258) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1843297) (lf 15973810286) (lf 1843297) (lf 1843297)) (lf 3309887)) (node (node (lf 88521223348365) (lf 1026922976333217832) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644392003) (lf 8486511192379956658252) (lf 6644392003) (lf 6644392003)) (node (lf 128108608643271) (lf 999900282413105174) (lf 128108608643271) (lf 128108608643271)) (lf 3449251)) (node (node (lf 15235080355) (lf 112163071557696) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939109294114947084) (lf 114358605185036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811059) (lf 8781623053369664536624) (lf 811059) (lf 811059)) (lf 14630469643))) (node (node (node (lf 918820095555379338) (lf 819740897712603164) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1387172460461703204) (lf 1008926169741606964) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8120901719) (lf 108863060230186) (lf 8120901719) (lf 8120901719)) (lf 3211535)) (node (node (lf 86871553228934) (lf 8265123215508996046876) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823216672815) (lf 1116994970625966138) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025113761) (lf 828752500785184780) (lf 123710025113761) (lf 123710025113761)) (lf 3260747)) (node (node (lf 6375596059) (lf 1035940071326973992) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 136347898544214) (lf 125907840311491) (lf 125907840311491)) (node (lf 8781695141208057757862) (lf 828752502127362080) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3441023)) (node (node (lf 1368103) (lf 13690912844) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 118757188632596) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 999913478834339920) (lf 8121147479) (lf 8121147479)) (lf 9328836660))))) (node (node (node (node (node (lf 286739) (lf 837769590141796363) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 136353133035596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 90170020102166) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 1044943978355015748) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 981870486713860124) (lf 1302673) (lf 1302673)) (node (lf 30239992635415) (lf 1117015860944044084) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987498056) (lf 108863462883376) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3227927)) (node (node (lf 5972877333) (lf 8412724189696705167388) (lf 5972877333) (lf 5972877333)) (node (lf 106115691405471) (lf 1035933474257174592) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345375905) (lf 1044928581433901068) (lf 141302345375905) (lf 141302345375905)) (lf 3342673)) (node (node (lf 10805829783) (lf 136347495612456) (lf 10805829783) (lf 10805829783)) (node (lf 15369543813) (lf 9150612001129799385178) (lf 15369543813) (lf 15369543813)) (node (lf 136355080093924) (lf 7969786161343779700768) (lf 136355080093924) (lf 136355080093924)) (lf 1105931))) (node (node (node (lf 1335443) (lf 981886982677020730) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 126459138850916) (lf 11745452195) (lf 11745452195)) (node (lf 6510223433) (lf 93468823470106) (lf 6510223433) (lf 6510223433)) (lf 141303956185305)) (node (node (lf 3288604689) (lf 126454307012636) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 1035927976699035702) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244874) (lf 108864402407486) (lf 122060489244874) (lf 122060489244874)) (lf 3309863)) (node (node (lf 120407060603027) (lf 15435874344) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926222913568) (lf 123151745466440) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859779) (lf 7969669061156398088212) (lf 1859779) (lf 1859779)) (lf 3408225)) (node (node (lf 6510092321) (lf 15033172020) (lf 6510092321) (lf 6510092321)) (node (lf 48933166964805) (lf 1900661) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 936849888569327652) (lf 1941613) (lf 1941613)) (lf 85771235803164))) (node (node (node (lf 1105927) (lf 1008918476045942860) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 981886979388424244) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 107762877497376) (lf 1728707) (lf 1728707)) (lf 2105581)) (node (node (lf 5570224147) (lf 837755297430192156) (lf 5570224147) (lf 5570224147)) (node (lf 1531963) (lf 8486484158687564480566) (lf 1531963) (lf 1531963)) (node (lf 69825364451359) (lf 114362765934666) (lf 69825364451359) (lf 69825364451359)) (lf 3359031)) (node (node (lf 51129505521685) (lf 918834384642424872) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197630113) (lf 136347898544200) (lf 141300197630113) (lf 141300197630113)) (node (lf 1044961022799544484) (lf 7969741119849947774998) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3457393)) (node (node (lf 2617548835) (lf 105565599039546) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 84671790792716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449747505) (lf 127555698245674) (lf 7449747505) (lf 7449747505)) (lf 12482723851))) (node (node (node (lf 1155085) (lf 1008926172627337306) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 112155958018100) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 122056797306916) (lf 47834326425623) (lf 47834326425623)) (lf 3482023)) (node (node (lf 10537312403) (lf 1116978477548503068) (lf 10537312403) (lf 10537312403)) (node (lf 12953559227) (lf 8412634134196832010298) (lf 12953559227) (lf 12953559227)) (node (lf 53332689952801) (lf 6125012663782550487052) (lf 53332689952801) (lf 53332689952801)) (lf 3473729)) (node (node (lf 846764701413228692) (lf 1008911876090232872) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13624729795) (lf 1117004866230616140) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 7969930271034297679894) (lf 135805324288199) (lf 135805324288199)) (lf 3219847)) (node (node (lf 29139809902627) (lf 126456722931776) (lf 29139809902627) (lf 29139809902627)) (node (lf 130305886871749) (lf 87970862596116) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023603) (lf 972881985465417790) (lf 2023603) (lf 2023603)) (lf 15301640203)))) (node (node (node (node (lf 1106053) (lf 981884780365135883) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 15301640278) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 12349259798) (lf 16040730831) (lf 16040730831)) (node (lf 16712130743) (lf 8191327255104513048646) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433739) (lf 1116978477548240924) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 1117019159478976564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189211) (lf 15570698288) (lf 52233044189211) (lf 52233044189211)) (lf 3195163)) (node (node (lf 153937533648916) (lf 1026906485403975708) (lf 153937533648916) (lf 153937533648916)) (node (lf 105015911309471) (lf 8486484164185122619456) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564843680) (lf 972878683977744396) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3490135)) (node (node (lf 12819095707) (lf 1026943867054456872) (lf 12819095707) (lf 12819095707)) (node (lf 56629748359235) (lf 1026943868799320160) (lf 56629748359235) (lf 56629748359235)) (node (lf 16644907238) (lf 1044943975939096608) (lf 16644907238) (lf 16644907238)) (lf 9060728843))) (node (node (node (lf 1089541) (lf 105562176667712) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 15436071014) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 108861986488346) (lf 123709085573325) (lf 123709085573325)) (lf 1153058410315186392)) (node (node (lf 11879456909) (lf 85766739230748) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 8043699250522946633782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 108864805060676) (lf 6510321755) (lf 6510321755)) (lf 3162411)) (node (node (lf 120409073868947) (lf 102258474123304) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389105) (lf 1008926169741606984) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134604257418382426148) (lf 7453178241490100633620) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375461)) (node (node (lf 123708011454623) (lf 1032244) (lf 123708011454623) (lf 123708011454623)) (node (lf 1477229061658452038) (lf 909811795379175450) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1941733) (lf 1044949473765752868) (lf 1941733) (lf 1941733)) (lf 1008892087766876188))) (node (node (node (lf 1237127) (lf 1117004867103031372) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 105557948629044) (lf 16040452263) (lf 16040452263)) (node (lf 14564352197) (lf 118757993938976) (lf 14564352197) (lf 14564352197)) (lf 69826438225983)) (node (node (lf 14161191059) (lf 864776895194464284) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957843482) (lf 1008906380545622070) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025195679) (lf 122059750096976) (lf 123710025195679) (lf 123710025195679)) (lf 3359035)) (node (node (lf 10478164982626875817996) (lf 1035927976698888232) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445602264933595480224) (lf 1117004865827684428) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808365607) (lf 828759098526138390) (lf 61029808365607) (lf 61029808365607)) (lf 3359091)) (node (node (lf 6644097059) (lf 119859250413626) (lf 6644097059) (lf 6644097059)) (node (lf 44535388921869) (lf 93467883945996) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317387923504) (lf 972878686393663536) (lf 202317387923504) (lf 202317387923504)) (lf 589835))) (node (node (node (lf 9887797112474236461066) (lf 1117015861950873696) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12550856883) (lf 112158642372660) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 108862791794726) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178765)) (node (node (lf 3691175955) (lf 8412634117704157593628) (lf 3691175955) (lf 3691175955)) (node (lf 1564735) (lf 102263037804602) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517664) (lf 7453178237092054122508) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3342661)) (node (node (lf 1302559) (lf 125351037042728) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 119855223881814) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 7453223280784909303834) (lf 127008828350631) (lf 127008828350631)) (lf 3441021)) (node (node (lf 10773348921001831055364) (lf 704584) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306155323533) (lf 96766955749396) (lf 130306155323533) (lf 130306155323533)) (node (lf 135255098540210) (lf 936856486981271620) (lf 135255098540210) (lf 135255098540210)) (lf 1032203)))) (node (node (node (node (lf 1597573) (lf 1008906381418037302) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 123159932829786) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972615) (lf 111060741341206) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583256) (lf 8191327260602071187536) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695879) (lf 102265050841116) (lf 1695879) (lf 1695879)) (node (lf 101717107957911) (lf 8264979114614571089974) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 13289062470) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490077)) (node (node (lf 50031738724379) (lf 12482723880) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299262110) (lf 1008911878103760960) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6778806339) (lf 1044946173620207628) (lf 6778806339) (lf 6778806339)) (lf 3391835)) (node (node (lf 14966841503) (lf 136347898544168) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 1117018060370149476) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906463915) (lf 1044953871543894048) (lf 15906463915) (lf 15906463915)) (lf 10470121500))) (node (node (node (lf 2483200005) (lf 123154631229512) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 100061329932340) (lf 4228243499) (lf 4228243499)) (node (lf 114912791199888) (lf 122056126218266) (lf 114912791199888) (lf 114912791199888)) (lf 1153058409375531192)) (node (node (lf 14027202705) (lf 1008892084880834588) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 918834387998048310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 122058944790596) (lf 6510321693) (lf 6510321693)) (lf 3178801)) (node (node (lf 8043618171440365453450) (lf 119852807651368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197744817) (lf 119855223881800) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108474425509) (lf 7969732111551181389844) (lf 128108474425509) (lf 128108474425509)) (lf 3539301)) (node (node (lf 123708011454609) (lf 112162400469046) (lf 123708011454609) (lf 123708011454609)) (node (lf 12175256455500754599946) (lf 909820591472197674) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523735143) (lf 999900283486847014) (lf 8523735143) (lf 8523735143)) (lf 9060401192))) (node (node (node (lf 106507) (lf 119856096297046) (lf 106507) (lf 106507)) (node (lf 4362477585) (lf 112155286896692) (lf 4362477585) (lf 4362477585)) (node (lf 14497235140) (lf 91270471270436) (lf 14497235140) (lf 14497235140)) (lf 17249018081)) (node (node (lf 12013756563) (lf 8486367050803601473564) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 8265006138411358617658) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708908190) (lf 15571026008) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506491)) (node (node (lf 86322065875085) (lf 918836583665713192) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 8486484170782192386124) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 891813891356016662) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375481)) (node (node (lf 15235063971) (lf 136351925076026) (lf 15235063971) (lf 15235063971)) (node (lf 51132727140365) (lf 107761535320076) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007715) (lf 7969885249331675054128) (lf 1007715) (lf 1007715)) (lf 1106006))) (node (node (node (lf 702640716170477700) (lf 136348771008632) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550824083) (lf 126450683002932) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 15570616358) (lf 6510288983) (lf 6510288983)) (lf 3293453)) (node (node (lf 5838921751) (lf 1008892084881113116) (lf 5838921751) (lf 5838921751)) (node (lf 69823350956063) (lf 8412724206189379584058) (lf 69823350956063) (lf 69823350956063)) (node (lf 141302345490649) (lf 7969714092754625363980) (lf 141302345490649) (lf 141302345490649)) (lf 3457353)) (node (node (lf 6375612447) (lf 981896874993221672) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 1117018059967332438) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 909828290133966874) (lf 135805189808295) (lf 135805189808295)) (lf 3359103)) (node (node (lf 125355399856260) (lf 15435874376) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062963875027697804) (lf 108861583835156) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023543) (lf 936859785516154954) (lf 2023543) (lf 2023543)) (lf 4832264203)))) (node (node (node (node (lf 1597575) (lf 918836587625283642) (lf 1597575) (lf 1597575)) (node (lf 162730942472228) (lf 125359358771296) (lf 162730942472228) (lf 162730942472228)) (node (lf 5436465225) (lf 15570485270) (lf 5436465225) (lf 5436465225)) (lf 141303956299961)) (node (node (lf 7600842271574581133446) (lf 10469687324) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107859607) (lf 918834384642572342) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 14899675230) (lf 122610245066955) (lf 122610245066955)) (lf 3277089)) (node (node (lf 87421711769747) (lf 704552) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356162593) (lf 1008918473160097864) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 5903633724897170210836) (lf 15369789603) (lf 15369789603)) (lf 3162463)) (node (node (lf 4362346525) (lf 589876) (lf 4362346525) (lf 4362346525)) (node (lf 126457193447558) (lf 13288513606) (lf 126457193447558) (lf 126457193447558)) (node (lf 130857723248810) (lf 7305703376888051138596) (lf 130857723248810) (lf 130857723248810)) (lf 837755296490422283))) (node (node (node (lf 11074183301) (lf 981896874993221643) (lf 11074183301) (lf 11074183301)) (node (lf 11879702699) (lf 1116992771199516724) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 91270202834976) (lf 1728595) (lf 1728595)) (lf 1007725)) (node (node (lf 1812111379) (lf 7527091322972686172188) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 1116992771199778870) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 118760544075846) (lf 69825498701915) (lf 69825498701915)) (lf 3424565)) (node (node (lf 18143888236557) (lf 8456142888) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557105825) (lf 123153758814280) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474179749) (lf 6272586621870053474326) (lf 128108474179749) (lf 128108474179749)) (lf 3285391)) (node (node (lf 8265006124671624773776) (lf 125356540198966) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14698520779) (lf 972891876976427088) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 1071984265803972646) (lf 16040911023) (lf 16040911023)) (lf 1138740))) (node (node (node (lf 1155211) (lf 125351037157387) (lf 1155211) (lf 1155211)) (node (lf 105564995960976) (lf 125351037042740) (lf 105564995960976) (lf 105564995960976)) (node (lf 14497120404) (lf 107763145932836) (lf 14497120404) (lf 14497120404)) (lf 3195139)) (node (node (lf 3556941843) (lf 981870486714122268) (lf 3556941843) (lf 3556941843)) (node (lf 855787295844221082) (lf 1116994970222919738) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690051153) (lf 5534689831825006821388) (lf 53332690051153) (lf 53332690051153)) (lf 3350935)) (node (node (lf 103914654638229) (lf 1035930175722176552) (lf 103914654638229) (lf 103914654638229)) (node (lf 13356277955) (lf 9150593979034708475980) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643239) (lf 1071957876451164182) (lf 128108608643239) (lf 128108608643239)) (lf 3473785)) (node (node (lf 12013887651) (lf 12885606464) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939107644646129676) (lf 118756651761676) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 679987) (lf 1044957171152568368) (lf 679987) (lf 679987)) (lf 14630871130))) (node (node (node (lf 918820095354028164) (lf 837755296490520604) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1387172460461703188) (lf 1026940568519524404) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769417) (lf 118758665027626) (lf 66526963769417) (lf 66526963769417)) (lf 3244303)) (node (node (lf 100065692762246) (lf 8412697168098940895260) (lf 100065692762246) (lf 100065692762246)) (node (lf 96111964126363120197550110) (lf 918839882200711232) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490593) (lf 1044926382410612748) (lf 141302345490593) (lf 141302345490593)) (lf 3391821)) (node (node (lf 4228112407) (lf 112158642372648) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 8412724223781565628506) (lf 15369543875) (lf 15369543875)) (node (lf 9076843046387410583718) (lf 8191093047033168429088) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473791)) (node (node (lf 56628540153895) (lf 119860458373196) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 122055723565076) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 127557308973136) (lf 8121147447) (lf 8121147447)) (lf 119852807651339))))) (node (node (node (node (node (lf 548883) (lf 837769595577647158) (lf 548883) (lf 548883)) (node (lf 100617059360931) (lf 13691240524) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027448523) (lf 91269531746326) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 1044949475913236548) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 1008892084880736284) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 123153758814260) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 114361021104176) (lf 16711950553) (lf 16711950553)) (lf 3408153)) (node (node (lf 5972959255) (lf 8486511165991677591580) (lf 5972959255) (lf 5972959255)) (node (lf 106115691372719) (lf 1116998268757803072) (lf 106115691372719) (lf 106115691372719)) (node (lf 1153045214564909264) (lf 882806691430170636) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3359063)) (node (node (lf 12819112095) (lf 8456421416) (lf 12819112095) (lf 12819112095)) (node (lf 1026932878448541828) (lf 1026940570264436826) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355080093924) (lf 909828290536620064) (lf 136355080093924) (lf 136355080093924)) (lf 105562176487435))) (node (node (node (lf 1597587) (lf 1116994971229945914) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 136354743648356) (lf 12550791339) (lf 12550791339)) (node (lf 53331750363153) (lf 12349292570) (lf 53331750363153) (lf 53331750363153)) (lf 141303956185273)) (node (node (lf 5436088337) (lf 136349911810076) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 1116992771199664182) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244826) (lf 114361960628286) (lf 122060489244826) (lf 122060489244826)) (lf 3408169)) (node (node (lf 120409073885339) (lf 16643981352) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691421881) (lf 125351037157448) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859747) (lf 8191029990041315360788) (lf 1859747) (lf 1859747)) (lf 3440993)) (node (node (lf 87046201075363972919820304) (lf 15301640244) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933703852103) (lf 1900667) (lf 48933703852103) (lf 48933703852103)) (node (lf 893029) (lf 972878685588357156) (lf 893029) (lf 893029)) (lf 981870486713761803))) (node (node (node (lf 188423) (lf 1026932871938015243) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 1008908577555300404) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 108862389141536) (lf 1728659) (lf 1728659)) (lf 2105533)) (node (node (lf 10134659219) (lf 7527109337371195686940) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 9150566945342316298294) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 118760812511306) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408183)) (node (node (lf 51129237020685) (lf 981884780365135912) (lf 51129237020685) (lf 51129237020685)) (node (lf 7121298999747529801888) (lf 981896874993303628) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1062975421309026468) (lf 7674611229068567592982) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3482023)) (node (node (lf 2885984291) (lf 12482838586) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 87970325725196) (lf 1679437) (lf 1679437)) (node (lf 202317522370640) (lf 855785096081817648) (lf 202317522370640) (lf 202317522370640)) (lf 12483387450))) (node (node (node (lf 9887580933094851559428) (lf 1026940568519524363) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3959857203) (lf 981896874993221684) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 15570599972) (lf 52232641372183) (lf 52232641372183)) (lf 3514795)) (node (node (lf 10537312389) (lf 85770363273244) (lf 10537312389) (lf 10537312389)) (node (lf 12685107357) (lf 981886979388653626) (lf 12685107357) (lf 12685107357)) (node (lf 53332555735073) (lf 6272586616372495335436) (lf 53332555735073) (lf 53332555735073)) (lf 3506497)) (node (node (lf 846764701413228684) (lf 1026926274868150312) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161600707) (lf 1008926169741606998) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288167) (lf 8191291199919214952470) (lf 135805324288167) (lf 135805324288167)) (lf 3375485)) (node (node (lf 29139809902597) (lf 136352327729216) (lf 29139809902597) (lf 29139809902597)) (node (lf 112713566560397) (lf 90169885884436) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 999903583229689918) (lf 1859795) (lf 1859795)) (lf 15435874315)))) (node (node (node (node (lf 1138821) (lf 981884783653765174) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 15435874390) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 104463671476246) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 1044953874094030918) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 85770363011100) (lf 1695883) (lf 1695883)) (node (lf 11437512780695877238806) (lf 136347898544180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 130853695766576) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 153937533730838) (lf 1116978477951549468) (lf 153937533730838) (lf 153937533730838)) (node (lf 7084410014100092207262) (lf 9150566950839874437184) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1153045214162190496) (lf 999900281742016524) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3539287)) (node (node (lf 14966579355) (lf 1117015860944044072) (lf 14966579355) (lf 14966579355)) (node (lf 47834058006599) (lf 1035951068054077536) (lf 47834058006599) (lf 47834058006599)) (node (lf 16644907236) (lf 7674755349754201849888) (lf 16644907236) (lf 16644907236)) (lf 85764591550471))) (node (node (node (lf 1409392645) (lf 112155286896651) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 16644030584) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 111061009776666) (lf 123709085556881) (lf 123709085556881)) (lf 1153058410315186360)) (node (node (lf 14026940557) (lf 918820090991247388) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 8265060179407863906358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869901) (lf 111063828348996) (lf 6241869901) (lf 6241869901)) (lf 3195179)) (node (node (lf 6862900449933387776138) (lf 105557411659816) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389089) (lf 1026940568519524424) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134604253569890156580) (lf 6493974571253223391252) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391845)) (node (node (lf 106113677893777) (lf 102266795671606) (lf 106113677893777) (lf 106113677893777)) (node (lf 1477229061658452036) (lf 936836691275677728) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1941709) (lf 1044953871812329508) (lf 1941709) (lf 1941709)) (lf 1116978478555529244))) (node (node (node (lf 1368199) (lf 112159246762060) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 981890277923356724) (lf 16040583343) (lf 16040583343)) (node (lf 14564352149) (lf 122056528871456) (lf 14564352149) (lf 14564352149)) (lf 14093884496544902529118)) (node (node (lf 10403111059) (lf 864776896133988380) (lf 10403111059) (lf 10403111059)) (node (lf 11585104749883086422042) (lf 1026920779055136822) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123160269373646) (lf 15570960464) (lf 123160269373646) (lf 123160269373646)) (lf 3391803)) (node (node (lf 88521223397525) (lf 100064014286888) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933327044768) (lf 112158642454604) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 56631493189671) (lf 7305703369191469744150) (lf 56631493189671) (lf 56631493189671)) (lf 3391859)) (node (node (lf 11208532131) (lf 123157785346106) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 96766418878476) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 999900284157935664) (lf 1007735) (lf 1007735)) (lf 1138760))) (node (node (node (lf 86321394720901) (lf 123154631475296) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282388643) (lf 119852807929908) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 114360350015526) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 5838659603) (lf 8486421093999130017820) (lf 5838659603) (lf 5838659603)) (node (lf 35738356244535) (lf 8265123232001670463546) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600452128) (lf 8781343810401557757964) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227975)) (node (node (lf 2214846491) (lf 136347495497768) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 1026943867054456918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 7453250302382673575962) (lf 135805726941383) (lf 135805726941383)) (lf 3473789)) (node (node (lf 11074289796) (lf 14630469704) (lf 11074289796) (lf 11074289796)) (node (lf 130305886822541) (lf 12349243412) (lf 130305886822541) (lf 130305886822541)) (node (lf 991349) (lf 972886383511928902) (lf 991349) (lf 991349)) (lf 100064886702132)))) (node (node (node (node (lf 1138823) (lf 1026920777309929483) (lf 1138823) (lf 1138823)) (node (lf 1333091880732508196) (lf 125358956118106) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714439) (lf 114359276273686) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161204) (lf 1044953874765119568) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1433759) (lf 105563585773596) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 864791188845625398) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357895706) (lf 13557497930) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522845)) (node (node (lf 85231410240267290920763402) (lf 12885426216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144030826654) (lf 1035933475868033088) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504023779) (lf 1044953870201716748) (lf 15504023779) (lf 15504023779)) (lf 3440987)) (node (node (lf 8191210140627843104918) (lf 12214255668) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768159698950) (lf 9933070356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040681643) (lf 1044957170078826528) (lf 16040681643) (lf 16040681643)) (lf 85771235524636))) (node (node (node (lf 10000375941) (lf 125351037042699) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 981884780365135924) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 15570518042) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1040507)) (node (node (lf 936845490254913676) (lf 1116978477548339228) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 136902151184567) (lf 981884780365398070) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241755165) (lf 15570862148) (lf 6241755165) (lf 6241755165)) (lf 3211569)) (node (node (lf 8043618172539877081226) (lf 125351036878888) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197744801) (lf 1026943867054456904) (lf 141300197744801) (lf 141300197744801)) (node (lf 125909316706469) (lf 7453250299084138692628) (lf 125909316706469) (lf 125909316706469)) (lf 3359079)) (node (node (lf 864779649745649808) (lf 12214517814) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13893214411) (lf 114361558327376) (lf 13893214411) (lf 13893214411)) (node (lf 8523735119) (lf 7674737338654227218470) (lf 8523735119) (lf 8523735119)) (lf 136348502523944))) (node (node (node (lf 221195) (lf 123154362794070) (lf 221195) (lf 221195)) (node (lf 11215908654132681310224) (lf 5771952180) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14497235092) (lf 93469494558756) (lf 14497235092) (lf 14497235092)) (lf 17249018049)) (node (node (lf 14161240211) (lf 864776898818342940) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 1008908577555415098) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269275294) (lf 130856380121176) (lf 123160269275294) (lf 123160269275294)) (lf 3522875)) (node (node (lf 103914386186389) (lf 102260353220648) (lf 103914386186389) (lf 103914386186389)) (node (lf 5570617411) (lf 9150566957436944203852) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219110) (lf 936849887629803542) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408249)) (node (node (lf 11476983971) (lf 12483280954) (lf 11476983971) (lf 11476983971)) (node (lf 51132458639373) (lf 108861046964236) (lf 51132458639373) (lf 51132458639373)) (node (lf 1007667) (lf 8191246178216592326704) (lf 1007667) (lf 1007667)) (lf 704523))) (node (node (node (lf 7526974222789667537028) (lf 10469310492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 837769598262853778) (lf 136347495612468) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882121) (lf 12349423658) (lf 66526426882121) (lf 66526426882121)) (lf 3326221)) (node (node (lf 84023517546408279781031942) (lf 1116978477548617756) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216705591) (lf 9150593969139103825978) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 6272631652368769122316) (lf 123710025179297) (lf 123710025179297)) (lf 3490121)) (node (node (lf 2080595991) (lf 1008918473160097832) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512599404548) (lf 125352782102614) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870068535266394310) (lf 972878684917268506) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3383707)) (node (node (lf 125355399856260) (lf 16643981384) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062962225558880396) (lf 111060607123476) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523817079) (lf 972888582535184458) (lf 8523817079) (lf 8523817079)) (lf 112159246352436)))) (node (node (node (node (lf 1204363) (lf 102260353220619) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 126458870415456) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 130851950936086) (lf 53331750395977) (lf 53331750395977)) (lf 136905775456473)) (node (node (lf 2214731789) (lf 119857237147676) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 981884780365283382) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 1900728) (lf 122610245066907) (lf 122610245066907)) (lf 3195173)) (node (node (lf 102815008792731) (lf 14630469672) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028272) (lf 1035940071326974024) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892579) (lf 6051207677487115059220) (lf 1892579) (lf 1892579)) (lf 3277151)) (node (node (lf 6509830173) (lf 13690830900) (lf 6509830173) (lf 6509830173)) (node (lf 126457663250566) (lf 13288562758) (lf 126457663250566) (lf 126457663250566)) (node (lf 130857723052202) (lf 7453277329477995986980) (lf 130857723052202) (lf 130857723052202)) (lf 837755301926486044))) (node (node (node (lf 13221666949) (lf 981896878281670732) (lf 13221666949) (lf 13221666949)) (node (lf 11879702695) (lf 100064014286900) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 96767761055776) (lf 6107619411) (lf 6107619411)) (lf 1007709)) (node (node (lf 5570207763) (lf 819740899860201500) (lf 5570207763) (lf 5570207763)) (node (lf 16644513974) (lf 100064014549046) (lf 16644513974) (lf 16644513974)) (node (lf 69825498701911) (lf 122059079008326) (lf 69825498701911) (lf 69825498701911)) (lf 3473717)) (node (node (lf 15944730714125) (lf 837769590141796392) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288670369) (lf 1117018059967332424) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497435301) (lf 828747003898052630) (lf 130307497435301) (lf 130307497435301)) (lf 3375473)) (node (node (lf 1008911880453079184) (lf 126456051843126) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893198019) (lf 999913474338046032) (lf 13893198019) (lf 13893198019)) (node (lf 131407076245678) (lf 909828291207708714) (lf 131407076245678) (lf 131407076245678)) (lf 12214255627))) (node (node (node (lf 1269899) (lf 136348502523990) (lf 1269899) (lf 1269899)) (node (lf 105564995960976) (lf 126450682888244) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775721031) (lf 108862657576996) (lf 52232775721031) (lf 52232775721031)) (lf 3293443)) (node (node (lf 29139004465171) (lf 1008892084880998428) (lf 29139004465171) (lf 29139004465171)) (node (lf 855787295844155546) (lf 102263037689914) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690051105) (lf 828743704692031500) (lf 53332690051105) (lf 53332690051105)) (lf 3375425)) (node (node (lf 103914654638221) (lf 1116994970222805032) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624713411) (lf 1008918475173527628) (lf 13624713411) (lf 13624713411)) (node (lf 135805726957799) (lf 7969849206241004863510) (lf 135805726957799) (lf 135805726957799)) (lf 3506553)) (node (node (lf 15235113123) (lf 119859653066816) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 15570403340) (lf 114912724082885) (lf 114912724082885)) (node (lf 111830139851395718072385586) (lf 1071984266475061296) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 15033491552))) (node (node (node (lf 81605370723245044590002182) (lf 864776894657396764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11363716796102272647188) (lf 1035947767908483124) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510288969) (lf 15570649130) (lf 6510288969) (lf 6510288969)) (lf 3260687)) (node (node (lf 100066162565254) (lf 8486484144393913319452) (lf 100066162565254) (lf 100066162565254)) (node (lf 96114251522628260181950494) (lf 981890277923422272) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 141302345441489) (lf 828755799320117260) (lf 141302345441489) (lf 141302345441489)) (lf 3440973)) (node (node (lf 6375596055) (lf 119852807929896) (lf 6375596055) (lf 6375596055)) (node (lf 15369609413) (lf 8486511200076538052698) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266164902) (lf 1044925284241145888) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506559)) (node (node (lf 88858040197222780681601030) (lf 123158993305676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 15570468884) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 999917876880851032) (lf 8523800679) (lf 8523800679)) (lf 119856096297012))))) (node (node (node (node (node (lf 548899) (lf 918834388602028086) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 14630469718) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448519) (lf 93468555034646) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 1044953873959813188) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 1026906483658653724) (lf 1695889) (lf 1695889)) (node (lf 65424633159703) (lf 1117018059967332404) (lf 65424633159703) (lf 65424633159703)) (node (lf 16644833497) (lf 118759067680816) (lf 16644833497) (lf 16644833497)) (lf 3424537)) (node (node (lf 5972959253) (lf 9150593952646429409308) (lf 5972959253) (lf 5972959253)) (node (lf 106115691372703) (lf 105561572573248) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976446263456) (lf 909828289194442764) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408215)) (node (node (lf 14966595743) (lf 1008926169741606952) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 1117012562812010586) (lf 1630279) (lf 1630279)) (node (lf 15638249700) (lf 972878685319921696) (lf 15638249700) (lf 15638249700)) (lf 9060401163))) (node (node (node (lf 1597603) (lf 102263037575179) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 15301853284) (lf 12550758563) (lf 12550758563)) (node (lf 6510223377) (lf 104463939911706) (lf 6510223377) (lf 6510223377)) (lf 141303956054201)) (node (node (lf 5436219409) (lf 10470015004) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322663) (lf 100064014434358) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489179290) (lf 118760007204926) (lf 122060489179290) (lf 122060489179290)) (lf 3424553)) (node (node (lf 120407194820755) (lf 1032232) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691421873) (lf 136347495612488) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 6125012668180596998164) (lf 1876069) (lf 1876069)) (lf 3490145)) (node (node (lf 106113677910173) (lf 15435874356) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933703852101) (lf 909804098797781004) (lf 48933703852101) (lf 48933703852101)) (node (lf 893005) (lf 127555698196516) (lf 893005) (lf 893005)) (lf 981870490002604060))) (node (node (node (lf 319495) (lf 1035940073810214988) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 1035930175722176564) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 111061412429856) (lf 14698569923) (lf 14698569923)) (lf 1941693)) (node (node (lf 10403094675) (lf 8043618171436002656284) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 8412724203990356328502) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 105785658228184424395685918) (lf 15570911306) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3424567)) (node (node (lf 10477894764999764770828) (lf 1008906378532012072) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9445602264933595545776) (lf 1008918473160179788) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1062977070777794724) (lf 7969759134248457289750) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3506545)) (node (node (lf 2886000675) (lf 112162668904506) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 90169349013516) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317522370608) (lf 891813893100847152) (lf 202317522370608) (lf 202317522370608)) (lf 12885426187))) (node (node (node (lf 81000833945388945089052676) (lf 119855223881739) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187603) (lf 1008918473160097844) (lf 3557187603) (lf 3557187603)) (node (lf 65426780905495) (lf 12349390886) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 85771907383428) (lf 8043699236229295472668) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559197) (lf 1008908577555529786) (lf 12953559197) (lf 12953559197)) (node (lf 53332287299617) (lf 828747003226963980) (lf 53332287299617) (lf 53332287299617)) (lf 3522881)) (node (node (lf 846763051944411276) (lf 105561572507688) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 1026940568519524438) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 828750302701420570) (lf 128108608413863) (lf 128108608413863)) (lf 3391869)) (node (node (lf 55528894308389) (lf 12885934144) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323589) (lf 91269397528596) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 1071961177267748926) (lf 1859763) (lf 1859763)) (lf 16643981323)))) (node (node (node (node (lf 1204357) (lf 1008906381149601846) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 16643981398) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 107762206408726) (lf 14966972619) (lf 14966972619)) (node (lf 136356019617974) (lf 1044957172628963398) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1302663) (lf 10469408796) (lf 1302663) (lf 1302663)) (node (lf 105015777091763) (lf 837769591081353270) (lf 105015777091763) (lf 105015777091763)) (node (lf 50033349713947) (lf 12752191550) (lf 50033349713947) (lf 50033349713947)) (lf 3293467)) (node (node (lf 153937533730836) (lf 426024) (lf 153937533730836) (lf 153937533730836)) (node (lf 864796144299327662) (lf 8412724209487914467392) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1859683) (lf 127555697999884) (lf 1859683) (lf 1859683)) (lf 3178841)) (node (node (lf 12819095703) (lf 123153758814248) (lf 12819095703) (lf 12819095703)) (node (lf 56630151028807) (lf 1117015861346893920) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040960203) (lf 8191291205416773091360) (lf 16040960203) (lf 16040960203)) (lf 85764591550475))) (node (node (node (lf 2483134469) (lf 9060401224) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 100060390408244) (lf 4228259887) (lf 4228259887)) (node (lf 123159329751244) (lf 114359544709146) (lf 123159329751244) (lf 123159329751244)) (lf 1153058410315055288)) (node (node (lf 11879587985) (lf 85767678754844) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 8486421108292781178934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869853) (lf 114362363281476) (lf 6241869853) (lf 6241869853)) (lf 3260715)) (node (node (lf 8043492070650799079562) (lf 112155286732840) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197744825) (lf 1035947767908483144) (lf 141300197744825) (lf 141300197744825)) (node (lf 13134604257418382180388) (lf 828750302298767380) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3424613)) (node (node (lf 123705863938193) (lf 105565330604086) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 972867687720615972) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 1044957170347261988) (lf 15906676941) (lf 15906676941)) (lf 85770967695388))) (node (node (node (lf 1630343) (lf 119855827861590) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 1026926274868150324) (lf 1450033) (lf 1450033)) (node (lf 14161584277) (lf 15570567200) (lf 14161584277) (lf 14161584277)) (lf 14093884496544902529086)) (node (node (lf 12013723795) (lf 8043645193033766928412) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 1116992771602710582) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008928926708908190) (lf 130855843250256) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3440955)) (node (node (lf 88521223397517) (lf 864793387331960872) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602263833815416992) (lf 8265123241897275113548) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029808136231) (lf 7969786155846221561878) (lf 61029808136231) (lf 61029808136231)) (lf 3506547)) (node (node (lf 11476967587) (lf 125356808634426) (lf 11476967587) (lf 11476967587)) (node (lf 51132727140421) (lf 12349177868) (lf 51132727140421) (lf 51132727140421)) (node (lf 974947) (lf 127555698294832) (lf 974947) (lf 974947)) (lf 13691314252))) (node (node (node (lf 112710479126669) (lf 1117018060974129252) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388627) (lf 123151745466420) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 118758396592166) (lf 53332287348809) (lf 53332287348809)) (lf 3244301)) (node (node (lf 3691241495) (lf 9150503880653881835548) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956091) (lf 8486484160886587736122) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944727638820388896) (lf 6272613637970259607564) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3342663)) (node (node (lf 2214846487) (lf 8456306728) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 1117015860944044118) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 828759098794573850) (lf 135805726941351) (lf 135805726941351)) (lf 3506557)) (node (node (lf 15302172834) (lf 15033172040) (lf 15302172834) (lf 15302172834)) (node (lf 1062963875027697860) (lf 104463537258516) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958565) (lf 999907981276201030) (lf 958565) (lf 958565)) (lf 102263641554996)))) (node (node (node (node (lf 1204359) (lf 1116992772206690358) (lf 1204359) (lf 1204359)) (node (lf 162730472685604) (lf 136354072559706) (lf 162730472685604) (lf 162730472685604)) (node (lf 16040845519) (lf 118757322850326) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583256) (lf 1044957173836922968) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695903) (lf 10469572636) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 8265006136212335362102) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584816600607743361050) (lf 13960151120) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178785)) (node (node (lf 85232590831888008332066826) (lf 589864) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 860289795624386718) (lf 112155958018120) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876195) (lf 1071984264059142156) (lf 1876195) (lf 1876195)) (lf 3490139)) (node (node (lf 1318945) (lf 12482723892) (lf 1318945) (lf 1318945)) (node (lf 113263053914246) (lf 9933119508) (lf 113263053914246) (lf 113263053914246)) (node (lf 15235375275) (lf 7453250307880231714852) (lf 15235375275) (lf 15235375275)) (lf 819740897712504843))) (node (node (node (lf 11074117765) (lf 112159246434380) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 1008906378532012084) (lf 7449468967) (lf 7449468967)) (node (lf 123159329751184) (lf 130852219371546) (lf 123159329751184) (lf 123159329751184)) (lf 1007707)) (node (node (lf 1204243) (lf 85770363109404) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 1008906378532274230) (lf 12886417590) (lf 12886417590)) (node (lf 1826911) (lf 111063962566726) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 1286173) (lf 126450682724392) (lf 1286173) (lf 1286173)) (node (lf 106115557171377) (lf 1035951066443415624) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132933) (lf 972878684514615316) (lf 130307766132933) (lf 130307766132933)) (lf 3424615)) (node (node (lf 1008894837821505680) (lf 119858981978166) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 120410282221763) (lf 118759604838488) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523735087) (lf 7969885243834116915238) (lf 8523735087) (lf 8523735087)) (lf 9060728872))) (node (node (node (lf 352267) (lf 123151745466379) (lf 352267) (lf 352267)) (node (lf 12886352046) (lf 119852807815220) (lf 12886352046) (lf 12886352046)) (node (lf 118761350267028) (lf 96768029491236) (lf 118761350267028) (lf 118761350267028)) (lf 17248821441)) (node (node (lf 7748434236364146507923) (lf 918820090991411228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 1026922976333332538) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610177917086) (lf 15571075166) (lf 122610177917086) (lf 122610177917086)) (lf 3277119)) (node (node (lf 103914386186381) (lf 1008908577555300392) (lf 103914386186381) (lf 103914386186381)) (node (lf 6644359235) (lf 8412724216084984234060) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777123) (lf 972878684648833046) (lf 131407277777123) (lf 131407277777123)) (lf 3424633)) (node (node (lf 12013854883) (lf 12885491776) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114947140) (lf 111060070252556) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811091) (lf 8191327243009885143088) (lf 811091) (lf 811091)) (lf 1138774))) (node (node (node (lf 918813498284261508) (lf 85765396955164) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 29140480991253) (lf 8456421428) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401673) (lf 107763548586026) (lf 5973401673) (lf 5973401673)) (lf 3162383)) (node (node (lf 819742003734659206) (lf 85770363387932) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216705583) (lf 1008908579568877626) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345490641) (lf 6493992581253686394892) (lf 141302345490641) (lf 141302345490641)) (lf 3195211)) (node (node (lf 4228112411) (lf 1026932871938015272) (lf 4228112411) (lf 4228112411)) (node (lf 13758931139) (lf 126452293746774) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394278) (lf 999900282681540634) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408255)) (node (node (lf 15302172804) (lf 1032264) (lf 15302172804) (lf 15302172804)) (node (lf 1062963875027648652) (lf 114359142055956) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147495) (lf 972891881070067792) (lf 8121147495) (lf 8121147495)) (lf 5771788299)))) (node (node (node (node (lf 1335435) (lf 102263910219834) (lf 1335435) (lf 1335435)) (node (lf 10994520702000933650442) (lf 136354475212896) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436448841) (lf 87971265249306) (lf 5436448841) (lf 5436448841)) (lf 136905775456441)) (node (node (lf 3288473613) (lf 123155772080156) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 1008906378532159542) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 15973417070) (lf 122610245001371) (lf 122610245001371)) (lf 3211559)) (node (node (lf 120407194837147) (lf 15033172008) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028256) (lf 1117004865827602504) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 6272568606372032331796) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 53330676293661) (lf 704564) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 14496473176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129757540335786) (lf 7969786163542802956324) (lf 129757540335786) (lf 129757540335786)) (lf 85771235688476))) (node (node (node (lf 13221798021) (lf 1008918475777507404) (lf 13221798021) (lf 13221798021)) (node (lf 12819243183) (lf 102259413696564) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 12349341728) (lf 6107586627) (lf 6107586627)) (lf 893021)) (node (node (lf 1812127763) (lf 8043600157037493141532) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 8265123229802647207990) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701903) (lf 15570878534) (lf 69825498701903) (lf 69825498701903)) (lf 3506485)) (node (node (lf 51129237069845) (lf 864791188308672552) (lf 51129237069845) (lf 51129237069845)) (node (lf 141300197695665) (lf 125352782102600) (lf 141300197695665) (lf 141300197695665)) (node (lf 1062977070778040516) (lf 7969714098252183502870) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3408241)) (node (node (lf 1008911880453062800) (lf 136351656640566) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14698537163) (lf 81373255860236) (lf 14698537163) (lf 14698537163)) (node (lf 7449976913) (lf 936849888971980842) (lf 7449976913) (lf 7449976913)) (lf 12214951990))) (node (node (node (lf 1400971) (lf 9060728918) (lf 1400971) (lf 1400971)) (node (lf 12886352016) (lf 136347495497780) (lf 12886352016) (lf 12886352016)) (node (lf 52232775720983) (lf 114360215797796) (lf 52232775720983) (lf 52232775720983)) (lf 3318163)) (node (node (lf 3557007381) (lf 1026906483658915868) (lf 3557007381) (lf 3557007381)) (node (lf 846779546229620890) (lf 8043699252721969889338) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690018385) (lf 6272568601973985820684) (lf 53332690018385) (lf 53332690018385)) (lf 3408193)) (node (node (lf 103914386137229) (lf 102263037575208) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 8486529206778466173004) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 7969885235038023893014) (lf 131407277777095) (lf 131407277777095)) (lf 3539321)) (node (node (lf 8338730055520019054755) (lf 123158187999296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306155323595) (lf 82473304375316) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023651) (lf 909831590682116158) (lf 2023651) (lf 2023651)) (lf 15033171979))) (node (node (node (lf 1187979) (lf 85766739132444) (lf 1187979) (lf 1187979)) (node (lf 1387172460461588500) (lf 1117012562409111604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120967257) (lf 12349472816) (lf 8120967257) (lf 8120967257)) (lf 3293455)) (node (node (lf 819742003734659206) (lf 9150566931048665137180) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405495) (lf 1008911876090298432) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709622460577) (lf 7453250294686092181516) (lf 123709622460577) (lf 123709622460577)) (lf 3457357)) (node (node (lf 6375858207) (lf 123151745466408) (lf 6375858207) (lf 6375858207)) (node (lf 13758931077) (lf 9150593986731289870426) (lf 13758931077) (lf 13758931077)) (node (lf 9076870067985174806694) (lf 828755800662294560) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539327)) (node (node (lf 88859811084653856798556166) (lf 125358016593996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 84672461881366) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 127557845844056) (lf 8523800663) (lf 8523800663)) (lf 136348502523956))))))
set_option maxRecDepth 524288 in
private def p29173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4be02e812e825b0174096413380ba04ca1cdc04f07350e76027839c9caf0d8c72b4e1f809a387a12ac25504413d962d7864881ef012c07b4f638a4600a27b0c3410c9216bc0f84f5f830603f27aec18709ea06da1cfc04f073d3d6e0c384d69eb318a42434f5789ea3d560c384d48d5f399c26a468d8d5e1a321a6c0b108650d161a6864506893b1e25e8a068ce708b404f86731d8d3d4e20583f29e23014c04f802f00c91a8e0048f110d453d460f38e349e9f020c04384d68cfb104c2bf407d8cfa01f27a6c0b30812026a335c66b00d13d2e48a891305de249a7a4c7490dd21b9c191467980fa1bdc33c4201840201f27a3c2311d8d1bde3b186f69e7f017c11d809a82ef05dc02a8f3e9e8b021c04c82589e87102426b4f41882e135a79fc0bf050a3b6a79ec08704b93cee33580648d031a0403e4f398c960bf279bc083012a096233bc67700f93cd60fb81fe8e9b1da43a685dc8ce7019433986a2927b0bbc49e4f3389fe10da76cc03b01cd080676c82008daf1cec36b4ecf801201f4767865a9e630cac1604f2f818a3caa07dc04b01f53cb604c84369e57012c0c880f885f705dc02a82fa8ddf012c06286ee9d970314765471f80961bbe0c180f88db31b6c377468f8656097217dc2fb022a1b6438f868e8cd719ac03e4f29806e3c9e0e781ec9e4b19e403e4ed1858a01f476881149e473c4c1914ef180763bc210fc2c5043d3c86255843d0972124a78fc4b917153c767828f1b842a1aa43ad4f058bda3c1278cc2ef06391b363b486cc8d5f1cec3574f178c520b021cbc04f080e0d6c1cb46738e3e19ca78ac5f509761b22789c7570dc11ac635880091e231c7c32e4f0f847a0822786c6151e1719043aa87690ecd3c261be85448d531d143544ec59d8a0692783c04b018a03ea21cc43909d53c162fa86149e071ddc389c7690e253c062c085409cd3094418e47578eb21d5a33fc67f00f91b762f8810104f51aae2f8826504f509563558e6904a91b2e36e86ca9dff06c41a546518bfe12f43284efd84ca09e277dc18b062d3be613482f505913b5e0548ed68ee71dd43b98eaa9def17b413282c90d961dd43a986149deb102c04d4ef1839a07b2761c08301123b0a3a8c5f10ea13b2e025818f1d951d461328ef08d5b088403e8ecf0d591a863a886a09de7063c14b80fd809603f276dc04500fa3b6c07a4ef184f23a5c1644eef8eea1b2a776c097062d3bae2f882791d521852336c7630cd93ba633486509dcf38ac3954ee58d3e1d8c3564ed99db21a82771c1b1069d3b8603e80670cd719dc3b0866a8cf719ec03e46ed8ea21bb235ac06504aa19b43b186b49dbf018476ec40501351a0e3a886829db71a0c76cc7510cf53b5e02d81591d853b5639d868c9da7079c5b6468b8ec61a2a768c68b1d9f1d8c33c46f98d1a1cec37c4ec580fa3b1434b413180ba04c2766c317047e0d3a07bc0c501ed197e32f86a29d970a5c07b4ec9815609620fbc6a300fa197c33f41ef83de00440fb4ec7838e07f2359c25500fa1acc762c7610ced3b0e01a80729d83020c75fc085062d3af60268249039a082a3a1c5c70cc7198c3a14ebb8bf2284275cc5f50c9e38b671686129d6f013c1ad839a9c5f004c01381ec8cd31dcc33487658eca190209ac05d02690c462fa8e2e861f0c4404a830e9d6b025c18946c988f6108c73d46678cce1b2274bce970d9507660eb81d90bd53a2e1738e8a9d6712cc0ce84ea9d6301bc1fb4eaf8bee184a756c11302913aae2fa8e9a9d531d5435cc7690d7119863ab86610dc20c72753c44108a93a960c98e9d06253a8e3058655056a18ba750ce5900511b7633486dc9d3f180432846c38eea1b0a74ec09909a93a6e31a86508d771aec18f86610dc13a663b98e978eea1ada74ac27b1cb7190472d86ba8d1303cc14546658cca1a22749c477182d1c463ba87109d2306c42864e8f8cc21b1c14547058eea1c12348c6911d1b1d6435d4e8b835a01bc0b24e898c0e11cc743c0f308d53a1612282289d0716bc1be83ee9d031214329862a9cff16b41dd83ee9cfb18d432685c50ee61dd439e4e7b8c2639e627484398eae1d64392442f885e021c21c4e778c020bc41444e7583a2073c16f4e73839e08a2738c2e3138d39161b18e449cdf03140734e6d8ca618ca735c0e7004607ca734c7610d65399e0438097036d39961d28cbe9cc7013c1cb45638ab2158c2f54e61811a024c0144e5f8bde14bc72ec6410e5e396e3ac876a9cb307440e985ea9caf013c20683969cab105c04d4e53830e133a318c6090c611c6e25d84ec837f1d8438d41b9837e020c0dc4e5189f2393e20484369c9b16342c386090bd5392e057825a9c9302bc723c33d04b93916030840d0785140e281864889ef13dc3244e418cae1922268c06106ba39021ccc04f06b60e62266c4d1012e1332721c18709f210242694e4187ba10141e14e3f880e0e5a71ec641063a1d9c3b486de8c2f17ec23f86169c770b9c3244e398922190438887750ec938de0ea82289c6b17b430a852b1c671d54396c7690e5938c606580d502c538be30a864f1c5b1d4c715c7750ee538a62f685f908f2185a713c0d5025d38962f6847b0c31388e2f685fb0c2d388622184450051387e0ea8243042138762558637097210f424843d78b4e12c41eb46138bda184a70dc3910751) (ReplayFast.packedGroup 6 0x7c0f650858112007407f50838aae17aa840c74f0cc617123a1c7430e9d41fe3a787310a5141f631c86faa0f317ec83c4e8f9d1e1de283bd077051541ee3609070a0f30a2c30990778cce1d7a83ac43707e541ce045807f04b141c63af8614a0df090c0ea820aa0db00e403b41db83b607742f5506b8e261c8c2755069839a082a21ac4d5010610d2833c23502fe19ea273c09f01462f12270c4e109ce332a832c03504bd418e0c582d5025941862fe864ea0bf0f8c324505d894a134282dc33d04ad41660579057830e026a82ac4150739414e11d82589e4b101c2194dd1867a0cb46e84393817e05d40228f250cf63b6c32d86a10726080a828c5a520651dce3b987529c6714bc7198614a09f171c826c6630eb5412e7818492a09316842d683c28ed71c9c3b5504780be091404d50458b5a166a821c2490411410601f853b03e540fe01f8028a07b147c81dc60d0bd540e60c480cd01fd407e206901e84bf02ac03b425784be021412b46e19d1a1b8281bc2ff04d60b6281ac23f062d3d361a78f4d0a1940ce288852aa0631c0c395502f8e4e1df2816c6550c9140ae063812ca053179429f5027848a0c52812c44108a5408e2428ea6a04302b421a501f86c60e7a80ec3dd085d406e3a786630b9540660568076a02f098c3608278a02b12ec25584eaa0271764294501189821262807c44108b10b2e17782caa01b169c3a5500b86fa1162804c6570a09401e13182f105151b3e3678e8d0d5540162fa85ed0c6a3c32801c7570c29400628b85989fff06c41a44ffd85d60b6a7fdc3bb09453fe639184e89fef04942524ff5897612527f9c5f50c253fc621085a707b13fbe07284589fdb146c28c80289fd711042514fe9824a3f9e22084a49e273c4c18f4fe5835e06a404d4fe38c8217343094fe185c61922166c26505993f7602c80531fb93f7e78586129fbb10841ec4fdb9e421c543ab86129df7091416a8efa9fb3016c054809a9faf003c0f64fd59d160b9c04d805b02c93f4e01c80749fa300ec0f94fcf8a3a16627e6c49d1c4d3f2e043851d1ed53f2611f82589f8f031c0c0814d02593e1e2d58f869f8b04b409880d509453f0e12c809908653f0628086489f7f020c12c4fbd831e03e27b1c5251ec53eee24484ce9f73102426a4fb78912135a7dac44109510d9e1b383650bd53b4602b82331da13ece28181b886870d0c19d86489f63101c1cf4faf8d4207f27d6c0b304b93eae39d8fa98046039a7d3c3370c913e962d6859e9f4716b471d4fa18a2e14fa7ccc313062a0b947cc4f9f848209627cec09503693e6e059843286630cc411f8e4a9f3309ac16f4f978606026a7a6c23f03263d3272ac1931ca93e562de8f938a3a167a7c8c0f9004a398a7c7c4171ed53e362448e429f17104c1cf4e55849a39527c4c41307393e1e28b859e9f0b14742bd4f8386b63e062098e629eff09941634f7d85020c327bdc385004e07ca7bcc2790d721b7c18e4f778c5216327bac4a909ad3dce042808306250cbe19786489ee30d6c7314f6f804e0e127b6ce7503d93dae12685bc9ed31a5c0d24f6781060c5a79ace5903e93be61f580769def06140da4ee98b4a1bea385c5ad0c91177638585dc9d7314ec0f74e9f815a0fa403b425580ae071412a47758dce0c7a1b0c36106be17aa3b8c24d06291dbe3b5872709d11db611682130d6b027c01786b48ed302c421847018e021daa158c0c501f10aa615485e30561095611582548d6b014c35a467380a619ca335c0530cd51d9e0238f348403011c10047638c6a3ba23b0c5fb1ded087e02b821e82ef08d40bb43118c6a0c423acc03b1cd51d4631c87508e8b18e477c473b807607b239cc6351d711cde31a8e9e893318dc24c44958c6e1252248c637092114b62f7852c822b015408a41fd808e07f2034c05300d1088602b8220822f015408b411980aa0462032c05300c90e5602483948407011c10141ff808e07fa07ac04501e90ec602c83b080cf014c033406b80a601aa1ebc42107ad09f62f8827c84f717c413d427f8be209fa13cc5f104f10ece02c83b28c2b17b430a464d8c6a1932163c639058d125e31b8496892718dc24942cd8c720b32165c63905950b2631c82c88c3317b430c464f8c6a193a297c5ef0a5d14a62f785288a5717bc295472f8eb21cda384c7590e111bc63ac86f08d8f1d6436346a78eb21a9a343c7590d0d1ca63ac872e8df71da43b346e98ed21bea33bc7610ced1b9e37486e68dab1ba436a46c18dd21b0234ac6e90d291c9e39487268e2f1ca438b470b8e521c2a380c7290e011bd639486f48d271ca434947358e8a1ce237fc7450dfd1bce3a286f28e631d14398465d8eea1972381c7750e691b6e36d87028dd71b6c375471d8e761c7234dc73b0d35196e3b1865a8d3b1d8c34e46418ee219023b5c76f0c811d9e3b386408e9f1db4320474b8ed619022eec74f0bb919763a585dc80131974004465b8cb600227a3c0471e8d3c3e0268f0e9dfb17c477e4f218c6e3c82328c6350ca13a1602f8e849ce7017c7394e3f809e38fa728c0b11ca10f0e03083c280f7016c03d407780b601da104c04d041108460268210841b0134106420b809a082a107c04d041d08a602f82289c6f017c71b40ff809603fa03ac05b00e901ce02d807280f3016c03c40f9809603e2713c05d1c4d)) (q (ReplayFast.packedGroup 6 0x13c45fb90e917fa0fec1d080a50c5200141c8846308ce0724143828300a6016402a8bbf17ea2f8424f90a0850f01345f38091010208d41168bef0d1e2faa141c16f0cfe197c14141c997f22fb43148b97009a2f9c5ca81c3039607245f2872b0ea614ec296861310dd0a0e07982028393072c0e4865c800b2e5c0268be700962f7c5ca80430f0e217411b8283046a0a1433d8edb0dda001406080c3072a15442a6913285072e5489642378a9e08dc33d86ed072a00141ab83551db60a1c14191338c2619743a9513189ea13e4897cbf9074a2fda896c31110bd441e26c9106a253192417380e6a20f43548839128842f1af43548216a257447c3245129a1aa108c0498081086e121c66451278a2a150285ed0bd18e544961d686f58dea1d72891c58d0b1614542a251218122020412c40eb845a010c33f865f01d607f288fc0e7223b0b9c160511ba1aa121a88cc5110a51445e29d8fd08afb1ae413f45798afa177c2bc5115811e02040de415f82be01ca889c53b03e544462ed85d108d1443e29b8648a21b0b4c13a510b8bea1932884c3bb0b31441e23d846f10b9441619681bc8cf319e41d8510385ca0c4a880c091011e0c9418a50ff85ce0aea87ec75521f71ae413c50f983ce3bf287bd0f7178a04f460f50f7828204e45e1480f8846203a87ac04b183543ce0278391197d42ee17290baa1d3013c5f983a117e1435687490d50c52024c04784d5193543c60258c0aa1df03cc60540eb81de03ac76750ed8c160ad43e250eb809e32fa86ad0d519ad43a641790d519a13de61318f78a1cf1ae436f90e584a20c8a871c04f009a0e9463550e18426321a86fd05121bb201413c50db85d60aca86ccc0902062faa417d0d910aa11f441750d988e611dc41850d7809e012c6688c1908c232f286ac093011e1352869cc99020a302a868cc3f17da012c867c1011815433660a810117ed432e0478081219306f417381b6a18f012c60c8c4d02022fea862c5b30c99430e178873721830c7485fc6e70efd42f61098c8aa17704940b150b1a1623a2285cce8d0e4942de048808104b942d6171834aa16714542bd41f3801600640f950b18e0a1c82857c093010210da856c5950b2e15d23b3c22d0ecd42ae0c480f8a153070c11b81fea14f004c00d8021004e388422b50a5812e021c0de50a38b7214742ba50a187ca427e1ae83c2a13b02ec09e8116a137127409a509983b2082279cc2e50c9104662468118847305fc11c8f38a12f05d405f80f4a12b01140be867ea1270cb419c82d8a12302a40a7807286d70dac2f5508f810201fc1ae803d0051422e1188202a10b034407f5037870600ec2a24f9f82aa40aa7c9c1b3085a142a786c0f9056534c617190369a3b34c469984611a393bfe3aa872d0a5134f62d48d3c9cb7182c2c3862a9a93176413e4d3d86e614a2697c44109f213fc2528fc71d4d349e32386431dfd348639f85ca9a3f191c68dc16502c600d403b4d1987760fd266ec0e302d1336e25584bb092121b6258870107ad21a601c807a90c7018402f8f928f5717c43d548598e521d02429c6090f8b195431647bf81b209f230bc7c50f2a1efc32b86170fae0234045806100be177c30487ba8faf121431746178c2e1fa23dfc7bf0fad20f620f85c48f7f1efc411c4b71046018402e84a68f7f20f43df48439f3e0d3a41ec795210a02340458089062e135402f805d1aee379416280f31a91208e4118863097a21a2411c4b9098221b240fc08d00fe10da3f0c76b09d51f6e715864e8f7716f42d047939a5e34a409d8cdc8c2f1efc3ca9085211a1f6c02e86170f26044c69e80f30fad185e2f6805b00ba0b9c3cc81670fc2036430b87bb0eaa1ae4355481384f62036360875f0c25201639886bc8ffb098c06f827a8ff3098c13d47f180b601740b3479985ce016c02e87988fdb17b417a83108f57396c77e47a79f2a16723d1c08d0112018402e84d5094d1e7e3aa86b91df91e563ca82bc8f3b17b47864799836205923cac6550f2a0b9c84481b10f321eec17390890362195402d805d211a19240b380d90b46098c2f8827b0d823a343ce86370c8212b425585ad10851e762d185f11046218c31c874b096216b441e4799900a1fb440985f104ca1e6413d86c10c724234324880d0b46422a3ccc05b00ba03640b34795a10a1e543cc879d01be1fb23ced08d01be1fc43fe81130f3a03cc3fc479d80ba2ffa3ccc7990f4e1e8c0798e930f3d1e5600e800d01ce421402f805d103e1e643ce879504d209ec35b86c30f4609a468c47a7a11a1e9c0468089090a1e8c26787ab01e612e460c481f9a36007400680e7210a214c40f80f317bd214e68d801d001a039c03f90850112016c02f805d19b603cc42981b717c6067442c48539a36007400680e72046214a68dc01d001a039c842805b00be017440287ed19b6099413d86bf0cca1a4c68d84af0966203481188129a37346c087819d102612145fc4d1b88da041475381490226203266dcd1f19b60cb46904d198c0e03cc68f828a99b7346466d813b1a35214e842808b003e0824134805f00ba424413d86b7211e347c079828510a6044c6934d1f9a3e0b1468c509180ba1ff43fc811301e63462847c2690d863bbc164811310a61a263038688a11b018402e8fb4a11712ac320508980b601740b25087801a) (ReplayFast.packedGroup 6 0x10cc20f8bf689bf0d5422884de904b012c0b9817d1801206e30c885c901b42dc19fc33f1f4d137e1be84df17fa3ddc1aa4801867205440da47ff838607f22a9c5b30aa51fbe2d982f120c10a1e1aa8451050d1ede0478017026a1bd6172812e87531bd41d447898d8209fa3c2c4a7091a213a26fc35508a22fb21fccc93074632421c7c5f90c250d5600184b7009a012c00c83550f0a1ffc1fc84df08020d5c3db8c871992305c63780a7045a0e842328cb10f0e445c84a8c610cbe070c10981fd05020a14653838f0f1214121c7c08f010244141c747b789be0d5c25b845d0f6e20ba26fc04f096e012c65c8cbb182232fc26f845f10aa1ede2828625090221723c5c6151d5209ea3c4c091011e195c18a4785809e012c3c287891926302c64c83a31922030485787ef002e002c40085028f1342bc3c28355000612dc0498081009e012c3c4878b190e32ec60b840102fa11943db84330b5a1e1c5cf804d18de2e840258c17009e32ec021864907fe140c312882b1896217442f8253063608dc39c47b799a61e2e001804f00961e2c608845f0fa51e2e22e87d28f13191440385088f0b000c027804b17e62f7c270c4650fa50ffe32b8649067214221fcc04f225e2fca1aac00306aa0fe43ff8337216d0fe63228647096e024c0488081086e14241a18fac86ab024c040804f00960d543ff8c93181632641d18c91086e030428187ee86af334c1d28ccc86ab000c1aa833f216d0d5625b83550a1242bc1ab882f071f012c6258cc9182e138c232885486af42bc25b804f0096311465d84e11822117c42a43558122020472341f7900a14ba061c093010219242d684328183024c04080c0800b005c00580e68007000c1ab8005009e012c00c80c307fe1ffc1c78cbb06aa32e46088cbf074e32ac88b8c5d03860fe432b865309f642dc6228c83014a084c3c2841b03ed1e1602790b719062e6c3db87b50b860c421fcc04f0032445c62e804b182232e404880430036002c28688070c9214dc724838519060f1482f83ed014e08b465b8bd507f200bc3c4866a871f1ffc0618091009a012c021801b001600644068c1718de332466983a107f632c488b8c6103861e1428688070c9214dc7248385190e0f141f680a7045a084c5ed802f071e1e2607887d28f0b013463781c30096305c048808f0086195c32984fb216e312c643816f014a08b410981f7194e0c5414081fd0d4219ec3c4878b0b861ce20fbc22d02de010c142831b03fa1e140fb480d8186012c1d283a3182a3334657880d09f6041462448178ee63c12406c01b0016143440386490a6e16b41c24807802e002c400c15b01cd1ffe02787f5992632641d28c968fdf041461f43ff812602041ff84328dbb32fc1d18cb487ff000c06183ff0db91d4611681c3071d057e040800b02bd0e3e3358069071e19bc35081fe8ddb084c3b346dd8126023c27bc4530882135a1ffc00506ae000c06183e709ee005c00586dd000a0d5c00180c307ba0f9c1ff46dd85ca039a2a5d07b0ff10ffe27b808f1f3e024c2278f748187435c3e940c187ce10ca001c357000a000c27884fd1936335c0498081002e002c78b84330b5a44a2001c0050006030466583a108a232ca060c00506ae000c27980c107420ffc061845119210ffe026845118d1030e06183ff08a2005c0058cb50c9218a488f43ff8102002c2288cb50c5216342d7853900ee316c0178bd28187030c2288cb50c520bf62d5858c81870bf432486290186024400b800b0032039c22882e5045231da17ec4511969030e17e912101850bf61fd80a7038e08c402b804b002e002c07384510c92303c0aa90ff18520a041c940c388a23202060c35709e6001400b800b192e3334314912b192e33343148467000a0d5c64b8ccd08a232bc31484f50182191c0258c15002e002c07380c305fa127c0a98cc3079a2f6217ec0811a3d030e4248837109a1fd40798f05100e1d543a986b91c561aac755881b05d6049413582da8007013c65c8003009e32f4060c093011e135a001c04f192632fc3148357197a13d462280a5009630440b7804d18d62e745cd80430fde0bf442e885f0bea3c143aa87531c563a6c3268235050a0ffc76d867b0006030406186a10e9a152c10142fd809e012c608800519260d5c65e84f5188a029465f8629091213cc88380ed01e60bf440b82c1009e012c608816f009a31ac00b800b06321ed43ff80e7026e0b9c0d286490d3244843458c831a4e045c10982eb05fe1d4441242fd809e11b46498357197a13d46228cbf0c5217e430987550ea61ae471587052222013c0268c6b19260bf411a822d19463cc464142fd809e012c60882fd1d361b7440042fd809e012c60880f301da32f43f780a502de001488380430dda106c03e86d705fa1aac40046ed809e32f43f780a50c9a0ffc37647ef809e016402a8cb7093e30aa376c04f009630440b780430cee01f434b8ed50912013c0258c1102de005c00580e7026e045c0d28c2b05de049413d87ee8d1f203435545518866119e2d7858c86af446c049808f06ae135466844638ba209ea1abd10721aa21ac23a885486ab013c0268db721c636d2002c005050f013c5f942839d4e135a0e4c53b17c900165fd800521aa20bc2438bf8800b01345f3804b17be2fb4049804322622f8c0b7810517f2))) (q (q (ReplayFast.packedGroup 6 0x1d463248627098a1c762c68c4e89c301f43c344c58682445211bc01b00160f8c07ac5ab070901f600180310dae0a0c050802d00a60fec23680b901260134021801b09b212142708c4f18e62e8c5d284f519ae05f4232885d046e336407a83c3091216542628c7d0e3a08c403e44e18506000c01886d7090a112c050802d0172013402184e12226140427a8683078a0f8c07a866f08ca322463880ef18c51a0e00d8093011e02040058385078614dc25288010c911386141800300621b5c242801b0126002c3418385078614dc29d8c390ea213cc2708c4c8ea300c40268c3b03860284001802d00c6014c1fd84190dae0364285866f096e127c61e90f702c2307c11687ad0f5e1db41c982f1102d1a0e0268c3b090a02840168043078a0f8c1be866f187a07ce0f980ef187119be19f82c081df070c116821300d21d4433780ef1f5d03d61e2808f0102140427a905f067206d409b815100ce0aec33782810d06425c07a817d18651dae3b584ee8f0f107c211883e8f0b13f4324467380aa014c02b8091003219cc5e18bcb059e08a2339c05500b2002c08c901907c230b2141c00302060a0a281c7270dc90a0e001828301b2116a141c0030202312c0268c6f0dae00c406c808f0102140c6648283037a0cb46538285009a012c22a880f06af17842f482b2850700c400180d90dae040462585030126023c1ab8341050614121abc0310006036436b81011896140c66483fb06ae01346378091011e0204021801b001606d409b86730f0a392429b8c87070a08b405383c507da1f4c5ed80f100a600b47704785806233241fd8357173e0134637800301721b5c324880d0c4a13ec6438cd1045a029c0be84650f0e217442f85c31db60a141884673826e0fec0268c6f017202440478043003205740a882e517b630c41148053005a02840ba8c7b0462071c76883931efa329a281c08f010219cc0608cc5215e13e42818cd107fe11940da81510f0a30c236bc0030dae43c40818c988daf012c605800301b2434401887d308ca326c27a911a8d03020400580768cf70f7421946739d4e134220dc00b1d3d096e0478081222a06d4280823982ba192208cc0810016055c0394031809e000c0258c93182200c408c868082ef05040bb42038102002c0394177813a019a08cc04f023232ec0258c11017208e40bb90af197105de88a804f009630441968ca302f60134635833d190608b41428203014e106c76d817700a630ac0a78bd48473013c08c8cbb0096304424280b9040606c41604203809a013c635804b1822023c0408f5d036a06dc65e833d065a13fc0be8c83194632e411680a7050a0ff43c38eda8233013c0258103182100c6001804f009630440188cbb08be32f406c8093011e0a0a018c04f0ce632e401880030096304405c8c9301e604040788c450a0213d465e84850f9e19241fe804d009e31ac0488081105e046411682351906374412d4119909201340278c6b0122010c00c807d0cf63b5436b86a1040631e411482c30b26164465b8cc1023208e461582d519452126027805700b231e42c98cb6905f0244040804f014e391c6414203838e08c410185490b1643ca403c6490f9f0ce416046d98bc21152339c003009e012c60880310ce61a060808c448ce7013c0258c1109f213fc65e845f1975154629f82878bca1162018c04f1926013c4178cbb090e18a48754003812602040018437050e013c0188355992632441d08c9680630a1c018815e85fb013c6218c49074231120afc04f197e030e65a83a1199900c61aa80031eb100165ec83a117a5000e143835500060244027804b0086215400280c302be32ac6228c1117e613fc0be8cb91dae0ff45ea803101420f447248c83045a19aa0afc15f17e2310c403848505fa32d20afc04b02be13fc2708c00872b12dc2a8415f86a20e8420080930122010c5ca8b97189205f42328ed717b23924642815f0db20e542a4854f0b7a333a0afc053045a027c34040c3800a0a1c1aa804f1926324461f83a109fe325a002c855050e0d54001804f02e600145f68c93192210041d08351192e030c3398bcf02be21ba339c67501260204021801700a602740188681046a08c42198c8f18ea0f1403381370276418c61240c3809e324c0258c0b08ca100404980910db20e542a4854f0b7a327a002c855050e0d540018091009e010c00c886b19562fcc65f862917362f5401880c3109200148908c5d026e0b9487f8c8304520a04109867318f1030e5cd8197096e1f3c27e80c28f9f013c5ea8cab0a1632e432183d107ee1f3a5cdc629032e12dc0af886f0a16190c424912290df13f45d0864890d70d540018b9b096e065c321850b174221ac0b9804b173a306c5ee809d10dd2e86049808107d610ca5cec355090a000c25b81970aa22e6e0018355050e21ac32484fd09c22e5e0258c0f074230525cad0e917ed154632185510a1521be0298355050e000c232848508022154236804317462e9465a83a1199a13f432485a310ba08dc30c904d0b8921360258c0f0742305460d84fd0c522132435c04b09c22f7c60d80050c52447242ac003009e01340258c6b09c23012426c5510c91201e4038fc09093006439d4551812602042a8482b89fe42ba26fc5150a7d0a1e1aa84df08a20a1c001804b17be119441b80930102) (ReplayFast.packedGroup 6 0x18e43b045538bfa154a3d6c04720cd10d6204843489fb169427e41bb815e06ea034c02f00d11e1e21e90108e3712ac7fa42338b4e3f7210fc233043d0c462f68310876312ac38d41d783ae0ec2049c18d01251e0e055801a82ef00b40bb4781848239223b3c0cd21551d4617887368e3b02b477c47018b5640020fec18d03f91bf60c68fcc8df3090c71b46ed895612c441d4681896a21021edc125094d0f6602a80570599052e20b8247013502f621084e880f30f6431b87d90f721bf41ec87510c7218d40a58681078a191c321805900a6015c24f876717662e9c05e80790e3a02a405582d506950f663dc85f10b461c0405ec6fd00b2014c2d1868107b210641ed836f1fba1f7c321805500ae1bb4286845b08a6061c76b8441017a33ac2c98ce4829717c42d1805500a61f1c3c086f90c821a543c8819b02951e0625b86810be2168c02a805900a61e043a787650dfe1c447ee83db092a1f7c1b787d90dda40923c0c6370c7218d43a888670ecf0494413475180aa016402b8bab0b262ea237ec6fd0f711c7637f871c8dfb1a0432185a300b2014c3a886fd07b2106437685048ea31f7c2d186811fba1bf637f86fc8e3b17c42d1874f0c721f0a37ec5f10b461d3c37cc6350fd51bb623686810b46016402984850b561bb43e5841f06e60f6437e87570e52002c2e786130fcd1bb602c8053106a21c442d841f0bf20f6430987570df91b5e0d8850a8d07073410446818b5a1f42339c26b055513f60f3852a89c3065c127834e898b114c2f0862e88cf114c2f0862a883708f410743b1852208320ddc33d03750e560e6820c8727169429442fd8bce15ea15dc5170b561502141d0490b35096e0e3908a8407183428a8574840333347328cd283fb035484d41f3838608d40fe41f1831a40aa0afc4af1d5904662f5836101d7148401440c38bea03aa060c03f03e102f60a68e268127103c24f84d2811f16b429183b90b31012e43a888f03ce2282021c0c5052603fa018c5b30c9e1de4363872f051217642aa401b807201ca005c5a90a5100162fb85111dfe1852001c00b000a00c4001804b009a305c60283a5074630546078c1b22423024857801b183211748898c0304261eca00dc04b182e13e400bc1071801002e002804b001642bc60a84230fb9002e00b84f109fe012c00286d70062000c6008c19104a006c3c2800b0ce6010c5e0400b8802012c005841b2032046460783c507c22ffc1a88c13017604e424683b10df2045a021c04b000a005c01884ff09e2306441284011802000c016809d0282012c0268c0500864484604822d1e7501f633680648037191c060884c802f001402590f500622e5c00b91131805005e0258005182a1b5c01890f50c52000c8908c09014e0fec0268c0508da010c01981c304261ed43c087b3045a0e441c485f90ece07fc309869f0ea61d7432d87050cca02f4086817308d5001603e8283000602e436b803101b204040f980c308b2110410082fd09ea005c1d08cb308ca057c42783a10126020400d800b106e0f0c65683cb091a0014614814f00e9005e27a8093011e006c00b8ccb195e1194427815f106e0f0c661848d079a30bc002814f025d057e0af84670a0219241fb833904b5080606180930036106427f84fd09e231348908465187a213c15d83950c921edc60f848d188e0f0c1f08bc509ce0e4a0f9c487018718a410180c280fb000c08082830dae000c018807d03e61b5c1008283105618a403e836f08da00c41d686f30eb6131427a8ccb08ca206a262c82b2226317c0268c6d011e020400d800b098a432c88a81b70c92448418c81370a6e32143b6838507da2f620f9c0b901b2024c040804d008630ec62480c1083644845e28c3d005a139c1c98431078a0df40f94393809a30ec11680530f0a13c4863817d0802119476d8281050a4404620420180fa0a0c10082bb999a080e4158c4e8403040400140ef8b4a1712075ce2d0c9901f6001810100f902860e186ec80fb00c41fd82830dae01f405080eb1eb2313a075c0810036002c88a90cb098a03ac1c286490a6e01dc5ee40eb865a0cf4026800b003219241f683e30b5e2f245ee8bcd17a22f5c7b086290b06029c116817b050a01645e3854904260802050c07d00620a0c36b80030142140407580ef17ba080c1f681b104b503be314911301de08de29b858c81df18a41fd808f01020134324866f067206d412d815117922f1c5e682bb178600cc0e180a7045a0a043c1839281d70a0c27a8501000612143408bdd222603ac0198bc681d70a0c00d800b08960e1436b803107f6013488985370d061924251866f06721edc12d8bc317ae2f245e38bcd00aa05d41a981c30426029c07540a18102002c5e28077178a0f94627862908321c7203ec03108320a0c00186d7005a028403e8237090a13846278c47079603bc38ece830b1903be0268c3b0086006c00583850a6e14ec61c80ef101a30f2270c4850036002c28084f509c20e1438e8537100d1c766638cd70796119441b44e180c610642d683f2846f006c0058019046e445486584c5067a19242708385078a3d847bb80a1009a010c6398c8b01de3192270c0a1009a010c29b853d18e6331c6458c65079603ba11bcc4f0c521e1c20c8e830e3901f614186d700fa08dc270837d0ea2432c62786290e39)) (q (ReplayFast.packedGroup 6 0x3c145bb517b8846108458c517984a21d0a406c80d22153e5e1808f96a2ef281c23b89eca2eb0bc4188517388f212044f5517187be19228b7c1f704f145b62c68dfea2d7000c3e45169824a12a28b3c44306ee114a8b2c08501060c528b1c36d218d11ae2ff846a9d0f130474351618c1a15da8afc2f106393a1e21e8e86a2bb10642e54c1f896e307a89bc111226e1d9255dc5ff0c022aea825c5ff098210f4825864c8cd30bc43348806a2b710b4215809a8f5f17b43d74fcd9f9a14aa86dc5e5088640f2075c51f01d511ae3828e2b087a13042358e9b01d2436a724c4c11c9145661bb84589c931d543a987131c56392424947738bea1dca7edc4711fb5455e89b86b6a2ab0e1c2ba47db8fb61cf28a9cb4709822d728a8c975095a261a8a7c07102d145360f3891ca29704440b14ccf999e26aa8a4c4210ed5451e12885c69d8f12ec76351458ea23a6674c8c769e933d242e5485b8346216a8a1c6e104f5450635c86849f6b04947da4709887a12e43848f20a27f092c84c4fdb8bf23f6a89ec097086144ee06880faa16342c4274513984a2275a7f7cfef1c392e862558ba1092144de3888492a26b12f4424513384a22472898cfe3225f00e40b3512d887a12e4744512b852a0b62894d0f30951409e16f902705b51c0e381873ca243277c128891ea23f13045a3511d82e63aa288dc6fb0eee1932757d061209a3aba88ac24b0411444e1318e94a22314542a1503b83460c8a7f1c16302ce02a403b4fdf8a2a40ea2e8cfe30d8209e42ea85d11fbd20062d78071100100c63008030a20f098c2fd8288a0eb016c030807f011a41d200ac05d002a4352882d0c705b115e67318578a1fb12ac87e510181f20aa287fc4210846294a87ecf2109722e8287bc0e308b143d62438452a1e7103c26a4a5588fa11cc52a50f1a1d62a0425c8a76a1d712f425d8a6ca1d311fc23c8a6ea1c70b9485b82db21bb06140b147b58bda1ed286bc4b10956299286ac2db05ba017c86350d180ba017c16e508980fe02240de9088a19711e42408b22a18f09c41398028817b12c405e50c58dda01e274ac5f11d2942de0b18167015206f27f1c75f1fc542be25884ab155542ae0568436a1430db4014509b884212c43b7509789722e8470e5095835a0d2a73ec5b31cf92e7621d85db1739422e2f0844b0c55193e860864ea0cf13048855063a09e3c12830c5b30b894126103903d8af615dc815c4151cc5030e25e847101852e765ce8458a02f2afc2568aaca02339640f64bf18bf62fc2800c6fb0dbe0c8a7fec02904e204627fcc0df04fd3ace25e8eb29feb0e442a94715833a1f82384c7150e123a227f7c7090e293f7671a87550bb243ea7e6c5d121b93f0601a8072907720ec30c4149833a05225d4c4bb17512d4625884ab16a13ebe0f3891e8d77037c0cd86ba9f5b183429085ea9f4f079c4924f9f806a02ac0394f7d898212ec5b749079efa2dfc25789069efb12ac25988fe9ef3299c2568a789e2f17942f08f169ec301c47aec37f07ed3d667ac88b3095e29e27acc4ab096622c279dc1e712453cc62fa85f916d53c8e255888296ef17dc2fc8b769e2f081c2bf4f0b8bda3f7a77fc44108a63a9c77cc35d1dc300f41c24ed581b21fe2541ce570af122d654184b311693b4676888ef0962241a768c4b509662d6a756cead0ff13aa605180a091d73aa425884b311d53ab606c8ea69d5712d44424ea996ae12d44814e979d2e299c25a88b29d2f12c425988ac9cf31104732c03f1cbb00ec22c4e499d5604447fe4c478be2311a723c2f11c7938de135860b0bd5198633086149c5b39e47f94e2384d60b826e8c2f11ef124560f3891497a32f443094db58d8236d26dbc4c116d936d62e882789a4f27040798a109a3f02a40394ccf83ce249a662c4bd0c99330e3818752998314442fb8e34996f098c302865c995b201413f4c8984d618341574bd397a6388a63cc5f70c2901ee01b807a98ef098c13c436b86d20daa3c4c7890c8131c6171902c988f405c3204c2985c609ac17f82da9817098c60546bb85e21aea60fc4190a09302e0f08278980316a40024bf18be23f7a5eec26b20791dfe25e87e08eeb1dd43bf4bd984d60c2c16c4bd785b2062c0974bd59cba14aa5e9c26321f92f463aa87131c392f362028436979318242bf48df8226237a5e3c0611c42114c22a835d01c600a25e2cea90c312f0e81784e8976706744684bab88fe120459a4ba9897a2d9a5d3c37f1fdd2e9606380e6950f17b42f78a869747448c2a347af8bf21eba281c50306452e863898ff8973f008c09a4b9d81b209ea5cdc6530c912e5e7918612972b1804178864e90e33a5c7bf486f8d563aa4782486b9092203640687788e7316cc39c4867855a217e0c480cd025d2176058843690b71c9c27746bb8d761fe23e9c6350fa5118e37d874b0eaa3a34231861490ab160428a884089bf160426f484f8c5230fa426c4230b8921262fe90c4908318242ba483f81e63a4a41dc57d0ea920de3708322906b1c44390482f83020d2a415c0950379209e1668e971df91dce3b98612904b398c2bf4091812200a240dc3911a71203e01f83f6901b1d5c78248078b664182400c38107ed1f760f0827e8fa71bec3aa8f048f9f094480d47b7897a1b223dacf0b0c311ece2fa85fb14791ebe2388fde8ec3) (ReplayFast.packedGroup 6 0x2f847f3905d0332236a098c419032e027403191e901ea195c18c836f09b20d4c3b3867908da121427886f70262069434b8bdf17f606fc2008465098e23d42fa91250c251bde1cb8bf286a70e5c5f98319013a03d426c8be102da069434c86f706a60ece278813b1a510d4e7f38bfb09a210045fa8353091a0eca694cbf91a4b04145ef4199891a2fd209dc4f10322115422280f8826305cc0b78d2481eb04c4923819701ea04dc09d81410cae2f8433c8485033234a2926c489025d066619281990f09491e07a8137027604c40cb865708a214242048d87249a0b8c1a79247018e00f4073524d8cae04dc09d80f5032e114428481f1249a0c946124e8583b63a12926c657032e1144284813703e204c409d80f50812361c1a792479d9649126c3c3271f3503d60cb865701ea0d24171924708a2142409b8451007a039c09b81f10276018c0628bff026e065c0828d86a48f03d40a0813b1a5119e628486fd08a903d609b8131032e195c33c850908961144923924d067e0cdc04b8405094603d4097524d8cae065c33c850902621144923813702820d2c1718bfd089612149268f768b130af42c4925185220a74927c55b0bd549361be853124823f1409684050046034c21985eb010a08a490d855d0b15491e09d814117c119e60988141027604dc27886790cae065c098813708120cdc1a582e303e204dc09d813109e200f4923524b870a00940734337866e3e6e32483e71f35492628484091f3519de11a8676a48f039c0629245986204145ff52438b4a27c2920c083012e10ca33cc4550dfa2f82098c1970cae14342288485026205040ccc23717f904c60a081970cae142c7c1813b026e02740298fe10c922f840c681310912127c0cc8d29066e0c945f98bf717ea2fac5f7804907f60d4c1e5822f0cf12416007890481eb009400785ad01e948fe13482c89a53433c3b38d28a47b0634096523b832203f291cc03f00520dec06042a5854a0a6c1a24ce580ae015467252378a6a0302482c02507091bae375867491a724140d188d2a2c7458c16c52358ca61432780c5151e01090e0ea8243041148ce90e820f01a2025407f50b7a16e060c0b150c1900e094486048cd8346067446648d5a4662c4c0ce88d4a467068c0cd8908a43716ac90d5231877612a225fc5b5097e19327eec24b041d361e6858d87028204ec69b81f11ae93f367ee85cf1f993f767ee8614a45f190c26f522d8b5a40b2005c41f06e6171442c800aa457183428e8576a45338842295227860e0d121d4c3a90c25489625786fa8fa717b425a87d2a44700fc8dc502187c24082747c6011d1e1cda910c5ad1e713b760c0805d01623b7290fc153025d48760ec820c83bb08a40ee859886530cd4194864880eb02b420283e100ea004c1e1521b8a2e166a90cc5ff1d1e1942436c5a710d9485e85f91b2a42b0494909c2e505b548461d78598a41f0364906c48708a93c860898f20a4170994164520984d20a22903d04d0c2948160808c4e8cbb18e4132865ca4071ae431c8265173a1972900cc670a9e324a8ffc60d23ce47f62f382b290630a1c2a246a3800620c20f9c1c30d4607ca36bc6570dad3c262d78f0880d3027c0344d198b5a3462119c4b104652bc631a8af0950f17c45434837906e1aaa8fdc4e9205e3a6a8fcc4ad0e951a4634886aa9e273c4c30a51f781be204a82cc24120b1450e8a191b2a3eb12ec39b51f3807200f40b051f18b361be42bf51ef847609628c4c05b00c20fd214cc2990bd5435e02e805b00fe02248c4401585ca017402f808901163e6400a4f79a1ae3de28f6c51906f614fa048c08b012147ae0808c088adf15bc2f551e985ce06c40b451e78c1a15ea8d7d0c7235d479625887aea3c711042228134a35f46bc01451e1810a20aa8efc18102694776014812121a9476e25e876ea3b312dc74d51d7987e433e8678beca38309948e051d586fa0fda8e9c2c11be1425e2559096a3a318e45244af18c6e18e457851cf86f6110c22c51cd830a3dcc0de51cb80ba017c16f51c98c8a05a25cfcb9f0451471e09a8164a37301848dc409389a6024c8e2c19305b5470e17882ef1359470617782c8a303048c8c0423b847609042cd51bf847608a289ec0832279468e28b8541234646f601f853ea377062c09a4fd780463f5a8dcc35d005146de5fc8c171f7b0404625436986d20f0a5bfc2af1f7a0aaa5b4cf7d16d212f45bf51638bd2179c8b151b58492082a08dc11b02c6060c06b50078c02401a8d9c2ef063d46c608f84a4a35f038c09090e2a0ef17d483b8ff2a35b18348ce85eaa327464c49651ab85de2a3a8d4caf5097a2ba24b3c94d12be0bb44b3493d929e24f449f4e199c323162865c47f2195469e15791a581a217aa8d1c5170b3e3c9c2a0519d84da468a74fc0391d3d38668ce8c7e9c033864700864b1c2d468e13780288863102421851a19836119465f494f85e20bd44a7519f8496082a8c6d18d216d46761098c66a337388401480e308a9466625b880ca32f17a41554e1b883e386a8cac6c70ef1463e305918ea3273bf44a751918192032c2f54abb8bea2aea8c7c26f055546360c38162a31709941318a92a31306f40b0479f8f3e3c1274cce991729461e12890c2a30b12ec5d0518385de201a8c0c449094945fe2d3901aa2fb0b048804b778c2a)))) (q (q (q (ReplayFast.packedGroup 6 0x204e53792750be6291413190cb1025291630485e1241d1a3e30485f30bc229145738a6f090e115486580d90d1d291693a8a210c1a18242f985e120ee03cc23c8e290eaa1d4c39687051d0e2bb487a836f15aa2bcc3458ae10b5214bc83b85e10c12183493a80f308f243d456a8af312ae079c5224ad586fa2b842438ad508aa10bc783841f1ac541de93a907714413fde1728ff68d1b0a2c22f8736822f01943a282210d1a045a83bc2f504d203cc23c9076a4ef121c34c52758c1a26e2345c5ad0bc248c47fd811f0d153fde7fb927522d11a2e34584d4a4eb19e487952738b620ebc380527183261352937cd1906ee49b60148525044e49ae1dd8fa4a4d301cc0568e7ea4cf00a47109158a4cb02b4039526380e20dfc1fa52618bce177c15547438c6a16cc3a1521f818e487a92fc2e7069549762de84110b3d496e0559052a4b30ed492bc5ad1f9d49560e6903e8cf7101433d52538b621c02927c1d90415491e28b85449e6702c42058f32848302cc120457381a603542b545658aca493a2b7c51d0bd515ae2b585730bd515a62b4856e9deb09b478b8fac8483090477a513d87ba44f2922c567041548261b28458a34b033c8d251c386ce38fa81fc361207d420e04280870b7935fe367920a996315748414c0799620e846644ad389c635fa3c9c5a91409001e003879293872b4c4d789c305ea279a569d1c313820bb44ea4a97952e0bd45694be997d2040c603520785de0bc4549487d85ea47ea3d1c7a30346067443e47a392c6066c44244d389a61e8c04d51eb84160aca8d5c2f12355140e0d1850309d547161d08cb4a37f16541f94c1385de304a0afc19f02bd45262589148a34f018402f805d05c217a425451898b5e46228cbc05b00ba01aa8c4c37d2311450e3229088a24b0b8c8e550fb8bc6179c2ba461785c6185a867c265228534b60cd80df1a59133e0468089211a121426742fd8bc60bf23ddc08d0116018402f87baa17b023404484d484fb085c13e509d804e009413a4bfb8a2a2fea143c37d050e3c2283dc4a9247a128a82fc63f0ded4176014812b21a9416602f80611f0d3f4e2d285c69fa30ed41f74faf849a166a7cdc4111ed53dde25b8ffa9edf1cb487d85d90a593c4e2fd907b18ed3b4e7d78a1a9c6716947194ec59da625fa749c5d904f1376e0928c289b4716947e64d8783621422694c3e91fa533c62d285a7169131d62fd8f12986718341594c2f8a3a166a613c1e70f3d304e31c8e3c97f7090c2bf4bc581b22f125fac2ab055e063c8d380f8978b1aac2368bc497e712a40f884a297c317ac2bf82a183b20a825efc5b12101265e6d586291b4523660088f6e8543092415082088def079c7e646db8a2a1a6e2d7837d0a7d1a661be84528d2f105c82c43db87760f6a345c417081e3f3a33cc18d238919d60fd92088ce342f46324589808a012460844c7842631ca214c64702c90066013801f00320044172910486e312ec88541eb8bf212e473d4141939e265c0f3891281eb16146ed40b7807a114a032c2f504d20b1a003c141016e03d2000c09f000e000434f866d0d3a019403481eb096a1694289837120fd0ede2d7854686a7031c06584a48283050407a4337876e0db20d2c5e1232d0666203839c82df14140588508822b3e142de40f599e204e467340b7827a359a04ed2070b9501f64dd81e71329000e32b831909b2027407a800308a2113c03e90d3016e0b9c324811503ee066419583b31e221db4338869b034a05bc60d8c050a6e161c14a8249213218242c441998006114403e80b7032e195c17385090a1a434c2048337069504560cb86570a1a00f429e83e71ef502de05b80f5112d02de0cb800308a201f432b850d0a1203d426c8199081200f404e83191f360cdc6c382e301ce07c401180b7248a05b40d286990d1604548df8c75058a323a0ccc3b30cae065c284850d013a0c6426c835307ce06640fb8f110ce21a6c0d2816f1d26226a1a9c03d013a0c647f081f101ce49140b681a50d3219b47888352876730240828c8686a73f5c0fbcc61020a300a0e4c20f04160a740ec41bf83ee09f20ccc03d0a7a3dea0bbc021070905c68c880e6826339647e840b58b76088c2cd407d832e000c32b84511e5e1422035c2e702c900b60ed82288007065c32b806b020e000c2868509027646da001c06b013a03d401684d906320404029813109e23e0c0018767247601f46158c25185e01241fd82970536309c6108171046a3b12001c09d00c6065c32b831909b2305460891d707f606640b8816d181a2ffc192832b00ba02d48f581bf18260f2c0bb86750db610a400185c31caa30720dfd05f081e127c84f4199805a02740d286990d1619b403383c50796304c207909f0912127c84e8bfe826301ac04e80f5005a136418c8101033204c460c419980d6027407a802d09b20c640cc807d82da01f20ccc09d0ece01ac01680f506321364619813182e601f2035c0f5032e04c432b850b09b201ac0cc8bde80d72ff404e83190ece3cac5f0800f004a05b40d286990cda01ac03283c5005e07241c2419981ea065c09886570a1a136418c809d02de069434c866d01d22ff48678f770a6e14ec19f8be51e222faa098c06323d203d432b8131033101f60d2807d0d3106660cb83b30a122fec225839711b22fcc2328bdf0ece) (ReplayFast.packedGroup 6 0x2a2a6f3c16f036a142257ac0df252d232657a84b3119137866f08dc50b86379a94bc19b219d4a562d28976a46f241422c428f851e0c3a234c43d098211a2904c5fb0bea2af28eec4ab0d913c562558f14a12b2aec3038ace970f2da45c3506b8846107c5a74cc58bfe3312810c2e72129361e32b8d86880b104c7ab40b58a4202d20e9c1d3246d00862029020802b008400a4ff1829a41aa7dec5ab1f4133960298ce49a5302b46944093881e024a7d6c2e523b917462f885d0904b18244124f9382063ef200ac00d00293a862588ff09c5309b47d64cb98cae3e4a599c35b24112c865908b33097a2caa1cbce57072e0fca657c03b1d4132ae073803d20492e7e01c835d07ca0e12199c2d5010602145cf4327864e0ccc3244c079956301c1d283a3195d32ae7148cab074e32e293dc4850ca6141292ac5df0bce20d2922c0e501c603aa124c249041d47ee25e91fa82af055c1f9521984a2140a901c2512001452e1758688a24f48fc0888fe68ceb181433a443981e6413a1c7c439071d42fe25d91fa8e8716cc3a150a18c122154859912704961a0a842ce4f0812414604184d48d5f061c357504f85ea09a490c4fcb8b4e49527ccc20703bd3d3615a8e489e23169c93d4ed584d21a22744c5ff05de3c646e8d0bf1d35315e242845490b3121407c80c501a2115207bd08501ee115234fc65705ce3d34724469da09e1852336c0d92295196e28a8f0884cf398c2c6820083d316cc18840f18bea18543af86e722bd03b607880ed1d9d03762c090ec80d305bc2198504805f00141b78c790eaa480c3a940018426070c023802f00a61a7c000866d0d3a196c788806903d2099c25a85a701ba3a523f0c2e5024a3f8a3edc59f0b321f2612385bc8e871f6c2e247318b66216238ac15b067206e2356c0570d591c1605781bc859342741b3423d93d608f44d882c91336098c06c86ab0d6e1b0c34482f513ed0b264e282c9122d0cde0fd80f305190426079810885930cdc16486b70e0a1af4398823d1362266c15d89f103ce13f482885d713e618244fb8e8113de27ac25e8e88866f0b2435e8731133608f44d883370b023f2c92181e709fa14bc2e9871513ae0b8c3a1874e8ec7089c0ef474386de48b44f484b1095a27bc4f6848520491c564cd82511ba227da19bc23d0b0e149c2d58c711f32275a164c99b047a3b544d8423da52a27dc94b874313ae315c751846d056a195431a860b133642842428451089a27ac4f78e37097a2714132823d112e12cc38a423d93d612f42ff863521421f343e482e701ca08f41758305060e19443b18777096212ac36689e913da0b240888e8b1fce12a4207809a847b42843e687c906920d1c0cb86ef0fc20ab415484b1095609b48ce823d13d227b4922833698af4a5494c4743933627dc94b929501b2245c94c8743122e0c6412b8251253627c40f38c56a537160478489f313d2430425682ef13da27142208e368e8718d485086410d8209fc0f38fcb13e609443a152998b4e27a47849242a52f43b44eb92950c16266c48b825704a24a5c4f885410a86190c228862aa52f079c6d04cad995a414294ac99b0a2e27c406c850f122e4a4e0f38cad09f94a462598896855f0ab41578249249d491e29b8586a37712dc7f35103890a39b2850c5f113353f2e2c089f09f3327dc4f889b105e2160486089f29f1f17ec3ce4e55896210848bf49518b56491a421c2f513a51bae0f3874e8cd318d433440678dd6019a3a7c5f10e9e190439886c11d2614aa24fc6f712a112761778650810305a40b082e523c5013612681931f32105c027804d1caa09340c98f9922060b9c0b480c700ba105c17f81fd2376127c93886571f1e18347e585eb051e09b41a780b30a1a32742af80e508a24282026c193082e13547c791030cae0b9c0408843049a064c7cc804d082e135c0c9824d093a0494658828f062d013e26b8125062d01367c7804f009a064c126841709ae049418b860d0229440e12681931f32105c189812509ad2f6e0828bda9f33059403591029cab064c12684171caa411c02e806b1f3145be132916ea51f11041dd8bf308b149a62d792471a3200dc934528d8ac23f72945c12d02660634251528986ce398a7cec0851f393f8632b8fe0960f0bb417a8b06a50f10141e1528582ca00d40b15283807600dc0b352818e96174c294527f818e04ba835c0c7030204ba084c0df021245043fc483586ce0e6a275c4eb106a1242249c4ab097641ac2494a3d947a2a1453b8709150149f65b48b8ea4f7107c7a451b1899646c2884c5ad221149e60138229048e023a402c1e7100a09fa93acc39187a084c61d52679fda150a92ac4210b89352639686b91a9214aa71ec5f11c79483e62784e319ad47de1bf84589c6b174c71a48378336037c41b4805900a14b2806c4b52019472e2d286f68deb1bd416c50d3804a004c0735077943e1084501505780c2103c82b4fff8c86191c1a34ff38bc217a41564e87a33e166a724c65705ce3ffa714cc0719752bce3058aed8ece0ab242cc5a50a22171442c852895c3013492a4ad5a1a630fa409c26323ed1a8e2d8921a8d1f204c2f085e30d1e3fdc93a8a211346098c509847909820b942f191cb0d4617847f987730eaa291417586b9095a0b6c16c827b13fa048411380d9174e499a522c43d1c91)) (q (ReplayFast.packedGroup 6 0x5d439b41798d8a3a3c3668175896e449a09fcadb04d20bd459380f309823a3a08bc17502f2071c1458269058e0bd440b84b723561d54366923f02223f9c35c82690bda4c242d28117200a489409f827b14ad0b1e2fd88e514c2037c3c5428b82f22a9c51788b90463037c43741c7967e2a8452d82f50ec2205c08891bb11bd05e65478a3f0bf6098c950878a82eb04dc0ba8231058e122c4fb811785ea09a42fd91ab0fda205c3aa87530b6e1b3436180650e8a0a2c1448179017e071c08b448b8f322a9a163c2e7167e2a8452d82f51e0a1d8443788170eba044406c84b70e4e058c7f3819703622cb49499015166908c656b8a3f0b4a127a0bac137152a25ac8d587550ea61b343618661136217ec134923f058e0a2c144823102ea02fc0e389f7022f205c91f85a5200a122c08b4661a3561d4c3618e2b152a20645478a3f15ba2b442d283110bf63f348838817100e31d433085b522394cc632b81b124bd4a8e2d290048f3328bc61389408d3f06c43cc869f1b0d237e46f8b2ca357185478285fb154d2c1e2dc85bb01352a568d58a9523562c1c568440d8b72428c2068fcea3574a8c17691ab154d4c5e98b8fcea46f389c097927f246d43e687c896ca65f12cc3ce402f8a2217dc2f6802e82130674239810891b712ac46d532d8336480a995ce2108a94a4e59e847f16690d4e1a98caa9f93143c1c94df3a34a0aa241bc251106d237646e84b509662c6a46ec8dd0962235a6f5d2410a1537a62b0855717e934260438097036930e67538455088a477a0fbc1f71871341e7e483489a0b170c64f43cd8a224a4a1e5c3cd1a0e0f2c1e38d049a0f37a41e88d06879b34246f983cd1bd5477e8ef8166a653121c22d5327826a01aa992ceff1f694c8e2558b1883d712ac0f553219dfe3faa98fc4ab0e9d4c764f784ab13d92c0601c838492d72b5c59e8b0112d62a8285bc767216d427684e9288a56717942f492b2a637478c0b150dd83164372971d05f0dd545ae8b592e2a5b345ac96c4d5ba2d6356a0a5d16b02954b5e8b592d6a5ab45ac96a4cafa2d632ba14cd16b05314b0e8b592c2a48b45ac922469fa2d61a7a933d16b24cd415e8b5905681d745ac0754edfa2d63b7a81fd16b207d488e8b59222848345ac12051ada2d646b282ed16b20b93fb68b58fec89a745ac2695239a2d648e2914d16b245144168b59104a2c745ac8b14edda2d63b7234bd16b0d2d3eb68b58faca35f45ac8d751b9a2d646e27cbd16b1f2d466e8b5919aa2b745ac8ad519da2d64672863d16b218d43568b590d49ffb45ac7fe4bc7a2d62f1a08cd16b02313cfe8b58f3ea08f45ac8234fd9a2d63f627f2d16b1fc93f568b58fd4813745ac04d4029a2d600a2710d16b1c414c660cd8322a62f395c2bf53158d863b524b5c2ed0bf625ac33051f18a3a47c2989c2e7245925ae128896aa62316943ce530f815a10ca986c37706fe49b2985c59705bd40de1c1903708b149be8b5926f06fe3462984c63513ed4c1e20b84d489eb13d475353058a6217aa936d16b070a48c4095926ca57f17ac7b1d16b1ec54af695f92bc8d470874351530385ca27128efd1df02d138e631b8e38a60306040a681b4a2c3081c8b0504d8c26413441e51a5a34a03e297fc51d0b421be45e452fd81b21e2a97dc6b90ff94be62d491f89dc7195c1738ee2990b31b462f821319094bde15e8344a5eb07ec018409d8bf60272979cc050426300a93ad275076604140fb821318094bc62d58b9aa5df3a0424286d89d270bac90a44fd8e5a1ae474984fca3f318dc8fc438f88e20e3a954c26325514bb62888804817b12e405e52eb88ca353a27ac4f521754ba61768c8ea5cf182431750318a220e441c990310aa541f6257907ca5cb44242f28ffaa5c717a496a92e1844e0b7a897c03d225d44fe2208e26a1f7179c2f185e90af644fc87d52df8b1a15ea96ec5990b3e091c01651c5a38a32fa2a8c5af06fa154296dce570e0120f62d3883ca5b346442278cae9da71464717837b0a89383628d81cd0a8129e676989a2921323e447984c1121129be8788a6f14f1381e7038e0d07423852675c05300b233aa24dc49b081e0da2904c90d11fe130447a4dd58bf2482267fc05700a6016467f4d5b9c4211626aac46108be37526a5cd551ab6352a96bc5eb25ab112496a4d5b8b86356a96ac44700514b4e28681870a094b4628b92970fb54b3e71385ea9d5712c475552cd8c6a18e457c4221838e08c41105051810e41428d0d1a119ad1bd637a82e081af04ac22480d68297017c0a54ac9953e2b241c88ab6a597020c04b843694df2a142608a6e9b6f36dc5c54b29897612e459452c985c60b62963cf2b0565311e31a8c46a58b079c4d552c3861e431c8134299a33a0a62960c0b3086d4afe865847316711dd63ba8806a57b432c593847d16dd07c60fe81f108a94aee2f185e70aed4ae61f9801b07dd4ade2888d3ca56b0eec92b52b3a51215fa958c6990bca3c22957c58b0575057e06f815e8d23162c7de415f8d22057a956c19d01be1aac8a0d141255711f408752a98bf61e2a953c4210b954a9646e84af1655118e2f68462a54746ac56e4177801a05da3a6c50f0e994a8606f88c2a53f10441e1529d803a039a94dc5a50dd54a6628481831bcd4a5e2dd8fcea2af044c8ab86aaa067079c8b74a8ba066) (ReplayFast.packedGroup 6 0x420c0ee4c4198820414606539b8a3a411437c8576a6c30b6418a818b85b2062c16f4133888a04ca92ad25526c14e6604c8210a72f2c1c2cc53958b4a289286dc4550bc2436a4b6c96d17f94e4e96981b50a194e461c884771bd94e3e81c923b1fcd4e3628e92971ce6167a80acfb920291eee3dd8458979b2f341fa52799fc6477c03b80830269446e0928447078212a2703d0a51ead2bde291927926fd0bb657b8b1305da2b2a702c6352235380e703938d1c0a0e94701538d874e0e8c704538b87820db29c4c5ad1f4a091c2cc47bb8bca1eec71053878ca618ba9c2c4b3169d2f562f78bd4a70300949c053838ac2166a78fcf1f17094e061e0907a8e8717f43a1537f87723e929bec59305bd49f629185a0a25344a42524b878b4e16944ff4b6996d249f45c384b916f14dee25c8b4ca6f33d8c92e53778b5a49729bac5ad20ea3d8a960cf4525814af695e8a9a98db31b463751c787d24b2c8e35249a49214329b9c40908654dc62468cc68dbb1b74669520597ca084c5f350a999a632d41d38ccc92eb108c20f897499e7120423e898c97b733845ed8cf2855f1454157496f80de10da4b6d205183525a60ef814b0afd21fe4b4896d10fe1f4c4b74dd9a15207fc1168dd8a6df306c1428c72a6db1d9c154536b8b5a0fd29b0ce5726c14da60d98b06a6cf395c82a8700a6cb090c946921aa57b108454f4b6f96de4af29aec45323123882973c48126b9447e32a92e696df432c5b7506ba0d6108c88f43f987f23262634cc6b074631a29b1ce5706a94d8682a85a098db31b41d38c68a4bb49742cd535f9cae157c38051ef815e47ba123c247045143862cd859d00c23d8a821cf0f20860d2a75fcc6f21c231826d9cde51ab20a146d94b2996520d120dbc085036d2ca677692cb1d7e10da0dbc095036d2c861b38e61251105e60bc8b2116522cea9aec47713054d6e20485089f8702cc7e14b6f88fa11dc5b74eed81323bb29acc19324e2026418b5035840e2fd27dfce6710b908fe1a78349206a08fc7df484f989e213c62553578706039480750f7a3120df487b4cc3998618529a9d35326ab12c425684b511f14d4e31f8b1711ce4a4c2578b4e94cb3f9494248ad915a12d453248c7918e12d4256889c918f226425789fa918b231425a84ad118d231656f84af118946ae45b84af150123a625784ad11d1261e44284af130d42be2438ea6a027409406c836f20261e2a45dd1ab117612b445f5017a15e405a9a8c2f5100d469e30a87550eae1cb48d3534f83c23c4a9a6c4b10f394d0e7d69343005120c63238830962f2c5c23d8475168d2c5e58b84711635448e308858a915b22b425688b0996f10f465b42c7858e22aa039c07307e10ede2d79123076d4d2e0f38c76a693078406c828693bf06744ef5347883e0eb2272c4e521c937fe2c28dfea68b03940718feca687048486e92c2a52712cc3da4915922a2662940cf9d1fb149be0d18d92976712c47c748b3833622ca08dc0fb01fa033c08d48e7a526239a468c8d103362ecc587516186ca114a32ec5f10cb9045e3088116a12b17e484a44698bfe11a271ac5cd1c6907ae23881ea9d23195c74851598a42458288cc5a5223133ae02a8cea81db110c8ac4045808a03b2346c5ff0d192bce15a8af2a34f17bc94041f3808e07ca275c4ab09d5458e8689162a14316048504fa18b5e3e8271ac63b1c69204e2fd8812a3474234937505da34e4172005c5a9001532de2f88cb68f5718e43d551058b56468a481d0d12209234646881a3120522ce0d188b294cb12bc53252b38bc24aca9a0c40b08654cfe2d8904ca67b113c2f5533b80e2010299cc891096626e299bc1b123d2031c035533585ea2902999c5b122a9409e0929026a54303ec783844508a940a62d79028a52712ac474524f910e12d44bb523f818e32aa3b8ce7503161dc25d4c5e90bc6426495d4b7b97522dea094c129247e129c2f48678a47f04a425450f78bca43dc7f651e791822f4c74b40d784e6035a755ca0509622882460c8c1096612d45564ae79d5625d4259888088f311e45734073802601ca460c8bb096223024bcc889096a25e26e8cdd11d4d46ee7a7850aa35712d42578aaaa1f314d487c51579a12141a8a4c0d10559449e01b803b02d142ce28a90b306b640f2500c37b224d146e2d38a00865f195c71d42af8bbe179c2f282af018a03e404a818f0a350c96192832ea24f14541c18ad6a23b0df42174e87a0de3a1a28dc51b04164982883c19b11a543e622585eaa0530df48148698971b12e45c65015a0a24ae2777c00f00ed36de7f9924e96f736dc5bd4e8fa50a01dc0354e7b834e0d220eec1dd0b3937462208bf2967b0b9c0b44b35807205a2593c4410bd52a1653584b115092c8e05b802895af38848d64aa586120c2c04d4aa189aa06342544a958bca491422a40b7816e115252dc5f5095612ec73d496b88f211fc5b8486784d60bfc4338c2891bf374418f4819887a12bc8ab47998a3a4642370cefd0dc23c623b0c5a723f11d1626483bf094519863b382b28b6f081c8f344f58a3a46b224fc0e30051122e2d39148858f12cc52c428b912e12d44f44269912e12bc4f641c789ea3fa20bccb2109761304591413f81e609a417a81790d11045e08b8b3d154a2d0c52f8adb027e2cc40ba86b721f105d617a8e2b1dde))) (q (q (ReplayFast.packedGroup 6 0x184411f838320b20dec8ce85ab1fc2162c3068de9276108fe2c58325233a183456b91ad0046081c22592c707fd01a60d8865705ce08fa000c00100d2254414284cb06de17b42a586970c7a1d541d6863910de03643db8869202e1bea434c611215d1ede2fa863f0b4e2ab454d86c9097a2aa2351c4b1203518f65498a8f0c7a38921d6cacb075a2aca34bcf050c321a36565847b154d152e3d9854b0c2918f654883ad1525152e51883ad146d132e4a8905905ca18f4346428580d2000430882851221035e11391ae80d3152c4a8836f0b56035c03480010c22196479c84ca8a97152c2fd80d70c2a25441b780692752454480286968d1b0e0c1bd919b0052114409091308a97000406b895106de01a42a584cb8bf618543aa86cd0d1a132c34bc98f075a25ea346c957075a254a2a5c2e712a24164092911b225e431c8b58ff681af00042d5832f0a96035c0348697121e098c2fd86150ea61b0c71587550d9a1d5c2f693a91312253c265868d12a91a5e00085ab065e1a5a2a5c0d708da01a42fd86150eaa1ae4756890e81af035c2d58001065e17ec30987550d9a1d5c03485ed0d2e4ea42a584cb13111a5e4a8838306f64164172863d268611448cd463d8a2e4f0a06bc5fb0c2616ac000905912a2035c3a980690a9605d4493454b80d2244a265c7ed0d46019206bc32f05ca049488d912f21aa45ac8d892c280d317ec00086110bda0aec4a8936506de162c14286150eae01a49e280d7162e132c23d83ad13d1132e50991f913f9035e28b80d7075a27ec50289e907af108c52d40d78d1e27bc4fe933f0afd01a63088001050a432c2fd86150eb61bcc3a989510c22000414282bb0b160dbc06b83ad00d227a206bc95107060dec3478a2101ae05d44e642858b560cbc15d936504ae0a121d6c75b0cc61d5437483d68653169c4d94285857a386204ec5a7254d01a621183ac800300041948069049e17b404e847b261223741428a9b257a45fa142c47b11ba4c2458b8f8e813b00041948069049e027423684cb0a9502766858285146e21fc04e432980021a5c194842f0c7a21a2194c001065101a600087b700d222ec434854b8a9611ec98488dd1f1e26c22a5c89f137227f425a85fb0a963e3c06c86371d4e284a434c42f118221a42118bbb111a1ed2460c89f137227bc4fe84b517e2107c5dd48bba1d20ca243fc41f21fe2962034c001162e01a415d93651d7e1ede000842f0d2e18f63db846d10d2108c43f863d111b23042fd8f0a90ff11b430888138f6a0af45da47b78002227c4fe84b5200a288234bc001099618fc2d389b313f227a42fd87b71409132e2d389fc8653186418b875b0de621a44d1895106de43fc1d643178b4e2672142c5a714cd01a600093a915ce184415e806919e64c247c7894080d34ea42178ae70f6a21a44ba8bb480030a1423680010cae0c5c8398f451f8601a428692d303661a5c79f921a862f184415e828505764d943088e192752120443f42858c220af400086570a2e25442d5828523de3f0c285850d247611448eb42858c321d6c33187550d9a1d4c00085ab0c220aec2c58fe1102625441bd9365057a386443f8da5050a486c7c385b10b7220f41e1894312f605d44a942858b563f8432b864926ca08744468deb050a0d1477d82451fce132c18b42858b563f8482c81ab03660ca46978b0718ce352c6f082851221223644688bb00ca23126d2d0050f6a18e44af4d0b94ce11ec5294b5d88462d72409c5a7133a226440989b296bb2cec20f8b5c962f169c58b4bb781be2672434d30911ba1ed2000d1230cb6000206bc51720b2431c9e192d680030aec9b282570c220ae470c8611275221fc9738611275221fc15c8001085e2b9c4ba8bb50f6900064a8800108a218449e5838306f60ae42d5851720b24e3c43493c301ad21a617486490a02475a000c61122460aec9b28951070621a412b82b90a9217b46d28bb71b62378c6e58d0b03864f340008dd8a797448c32d93caa79b25441bd82bb0a2e416486393c31c4232c29e5c2bb26ca184415c82571c324ea449393c9918e40129e1c271278526264bd91f913114f1e1dd91090fb6420c20592b8a247448c15d43d787ae49cc7e54de3861e270c6f153c58abe391438053c385764d943b1512ba0de44aa9e0c5a913654efe2fa8635252a1e72759c4731d65223644684af131108a690d87010452026484f53bd8b4e271a9ddd3bb12493d1e2f581df1c413b967a382219dca08829b7d36f195131ae63582131905035e06b8028a62f147498b53bb84a227929dcc3b501354ece9d9891e86f30de41db53b7a5063f8a9dac41b24bd177630385dca75b169c5ab5151a75a454205ec9cd138e02f44e453b39236387448e52958b4e4a52477d3b311fe12b447753b3896a12bc5aa447988fe11e29d8c5ab0e02395c8f853af8bca16622eec5dd22594a4e2d5820d26ca3832785d2931e1612c444c53ad895612c44b953ab8b4e280a9d4c5a712312e5e1288b96a7174ea428252d5a5aa00a26f5c645247603f40c18deaa6e74e2c7a7937327254e2e03480971bcd4db69b682daa5ab4b549c547938f26289a9d4cf4f27252a5e0d18a96a74342349d053a78b9e2f529d2c50f27114e8e20b87daa40f16944e74a978336227a176c2ed240e2a5a9d0cf63164d4e7e95c939d810a) (ReplayFast.packedGroup 6 0x261c2598f228fa71f4c25584af113d1f4e50984b31139118e017933925450eae14583ab0a3a1d8a1d5c28b077616b478287531c561d5439685f5278e179428785230a4a3fec25b8e9b05d64a8c31f852906de4a3c9b5845905c600d482e40659e0a1d4c7158849137900be31a8f050eaa17bc2d286fb05161ae4017851d08c60eac257878b00ca1ff43b18a428f170a2c4db8763888205d21d5c28b112201944494175a2123fec2d8919880cb3c143aa86cd0fda01942d8821d208900be31a8f050eaa17bc2d286fb05161ae423183ab095e00bc3fe8f050ea61d8c53e8175148d1d8e2938acb022d00be78287531c560a2c3b189bd005e26b23b1ca35147221242208f7688c716b47f043ab8a4e2244447804b1e250a2e293828a875312f4478428b851600140f08da2851716941458a310bf600140f08e3306de00140f083a9115a39e4735900e851700140f085a91f9a16a400281e1075212d445b800503c216a478287550e5a14bc1b98fcd11550016000800513fe0004002828b096a2282145c001000a169c802828b1512037c231428ba00a242a11fc2710ec50016002823f0b4a0eac535423f9e0a1d7433285f5000a018c2d2889913b226743c5846d176e066c0874005847e1f4c2d48ae7096a12b4145800504d62274451860d10790a2e1b9828a95cf2b9c2d485cf8b9e0dbc23180d9201e40144a08bb28fa71f4c2d486f7162e22dc96284b507511f4e2d487d30c722ecc25a88749767401475d879c8fa7224c3e989d4962f16a454d423f97662c5c5f885fb0c2a1d5435c823e97e3472c5184bb5891239125d9cbb3096a16a458b86f7111d2ece2d48b17075240149624b17923216a40008b171f9a2ecc25a804a976716a480285cf06e625349848f8e962f2b9c25a887695cf16a42e78373200a29820becf1304c645d4803915f05e21d4473b85b502fa3aa463a45cf8bda469c2e785cd20fd2b2e782875b0cc61cd4288800520c20e842a94ab38a2232da554c26b164d2a4e2d89316948b14447fa478b9e0a1d5439693c920263a9a231c4630b9a17543c54a2388aa02dc92584528ec714943b149fd88824e02473d35511cd27ee1be935c8f2716ac3c943ad8a420eb2474c4ab11d127b6291937e92f7169c84d47f18632441a3c9c09925a11d3e2d290328de717fc8fd435386a63a9a1d5c6f712f502f604280bc869719e426a40bd9ece0d2a031c0010756018c05e87930dd31bdc49343a99c6a4e9c3ce40bd9356018e1d5874f00021bcc1d489fb00c624644fe8c27138e30a46ed811113d9018e00083a900c62c5c48f4063800227ec5c383a91e0a1d7439387550e5a17d482f8c2703ce3d446a4852f0a1e175c06c836f201e116c2368063017a272a031c4590bc20b9c3f8900f1e0a1d5438986e905fe34c4614811d0cc2044411381f920de356c78e824f0082018c0a7806d24be2c1c3218599075e125c7508a1293f70ea45738b87159527b64fd8fdb13f10ea6782875514462e1c1d48919184e079c4e38d4905fe34c406c933124b647a21d4c2e71e0a1d5439685f513da184448b92b706e634f424083a9124527b678287550e5a417c61381e71a9214bc06c836f06e6403c22c89ed13d627142f48a449447288c48c8b871551288e2d48a230fa621d2511c5a915511bce37983aa8753143c306858d083e413499983a88de72674782875b0de6266c2408373268d0eae0008a270e9e00041d58a22907b147459343ab93e227fc3068f050eb6198c37986110902163441e841f0b620eac28e915494470004782875b0cc6288c4ff89f10ee716cc41e474f8ee600043a79295124e18d448f8919176624423a7c0010ee62acc5498793258a38d4755874f13552a4e000877315663c143aa86b9152618d45da92e313392ed6000877315663c143aa86b9152617d431a934d14f23f344d14ab3944e27fc50d84b117691dce5f889270c220af43b98ab297e32fc4000861119e64b1415e8d0b8b1a369a679cbf10002289a3b9c69f1c923b8c236877297e318445f89173057a3924771877385d61dcc25b8fc30dad2fc678287550d7200045f88a9315512fc678287530d86195c30889a5137627fc1318b8717e20b9c0d882bd1416452c1a44bf18fa622825dacb8720092b9e57393be962f12c49df4acba00a1bdc74b4ab39e0a1d5435c8875121e1ff44884aa98dee2a6e802888f096a2672549d3c10b5208fe9a5899c8003448c11f80010c220b04306851520b22544500826d20692a4684684412359299e128891294b7169c5024a598dde3cac284466184d6198416d4a37a4824b4a4c4c5a713b1255e26483bf1fd525569ad850c929f16c490849418c6e2862462d12b056523068d282ac9177026475a488d98d6317243fc207056521a698d84588f6f17949a28458899734c4614906f09951a5e22a80b7174918f677783268a9706c41738e8e8997217c15443ad84da3e62193c1b1266e4c9a11fc23f219625441bd905900020e0c8ce85170b560eb4891860d15ae4cf40118f99040e089c2a584cb064e0cfc155454b85ce49e2265d123047e00044a8851706f641641c1919d15ae0eb47cc822715e246b4225820726a63afc9d48da4875b25441bd905900020e0c8ce84411fbe448a142c1911fcd0816102925c847f254415d80010a2e0e0c82c837b0b56)) (q (ReplayFast.packedGroup 6 0x2e124fec19b11e5264e22085ab0a2e2c9c4fe9037233926361358aed05b507d628e86f9270503060fa80c11cb9260e2f88934911726344c9888b1d66260a433c98d0966222a265c4cb0c1a219a51ccb6f1b591f5e32987d69463079c4cd4305860a3b22510cf3b134d27b68a689a093a32dfc75e9069055a025407c49bd979a10ba4dcc60b1b6e0aa24cec1e713391dfe31a877e935b434c59949878046003c0128ad692df0ac485b494f81be22924a0c26b05fe2bcc614490ba1a603b2473ca1f033a2292460c6430c8e0d3a45bc0b12191228e07192be914303948978458912313345b4842f20ee21be5b784871c2521a62d68087076a10ac95c430785ce0c1c73d484d8c161ace2f285e917e90a163b382850d6520f680780e501c63d8c96a48178bde1694301480f974e46ba3f6d16723360dfc072845a8f1718d48ed417f9a3205fc4b78e7e8c07180c2d9878a8f8300dc93243979cae0e5c1fa47bb8a3a2bdc81e47b39dce44623c5c4bd1c09052e7fd910924d648c4828818d0295173e9aa85ce8e7318d451646b3888244a234ec37f26751a3e2d68ffb07760772345c635128119b613582ff1a6230a408e8121220241bc306851d118118f61dd93888b9f239c4749384897f2c1c82244798e4e3aca231c1ab244d109e0468e6287270bfc339430185ca16b47b0854b05f316b41bb83b907dd035e1728015218e035c9b042d180e2203a141c0210a4e184415f82678b1a327211dd36307dd07a6228816883bb4e8c2cc412985ca173c2f2812882ff16b404c83b503ba04ae2d683b508160fba08fcecd0691008601780210362109c17385270e160d043088487219645b2034c3e7065d008630880210cae00bc2139221057a01a2010c02f05ce109c05a91970c22047c010854b022f110c1bb90f4816b03948a740219baa00bc21382e70c22149c2d68af70c7a1d6c331802102d202d428e812b173e045c92b859f20561be40bf85e125bd05fe28e85ad24ae16c496e868f07262132095c0210c224ca205ac02f05ce109c010816302d218f43aa872d0b5a1844293860f016a0dbc5cf8fc925ba1f6c04b91e2816b00bc17384270042058c088914f0c7a1d4c71587550e261b342d683190f7621a422c845b201e149404a8097087611b4578925d0fb608741d780b50256118c1668371139504ae537886b093229f205ac6cd1baa149c51e83931f9a079c166817e8043109c57b85ad005e465c308852701c603947b1812b0042113c2288117016a0eec34592dc816b3d8c17391c7016a025c13340b58b5a0b9c09a81651d162e7c9cb4021884e2bdc017919701ca038c01485ad025602d47b18f07023e07a422084cd004206540a992cb07ed008617385ad232e478c0b28e8b1faa00847e841e98c2243d2095c42715ee00bc8cb80e501c600a47b180d9023e375430885270256110422684cd06020a0c22781e9012a025c2de823a850711e443790e88477161470041e9884e00bc17380d901c603948cb8f6315ee00a409585ad023e18448f181651d1600841f783b5013608ec97b412b8c22183c31e87530b5a375496e81db0776438418085b1101a12fc537411f805e465c213852705d607a408f812b060614741ed80871d160ccc08889ed050616c418889c112d628f41318d2720f1047e0f482eb1baa00bc8cb842705ce18447768ec126b20b4406c9245023e18f43aa86b90d9a0c0440b8a6f05f23b1c4e6430195e227045109311255212ac54042d182c643748f1920c83d300bc8cb842705ce184430781e90b5a0c04168914f02c63bec090937885a3038c0728f6326ee089c168859d9c424afa0f4c6110c1e0bac017842705ce149c77693590b5a2bdc1928f6b0c7a4b94336859d1df63a140b1844d1bfe07a44b5459d8b5a167414185e50a4a2e9c2438bc68d1b0fc40ac84588cdb1d4c36187550cda28e45398ed5148d19b636686b905f2274231ecf050c3218542fd868c8c77023c822822700510f6e58383da8b9f0eec8b444bf8c6a3b1c23143db8b5a41142cc8225277104a61dd910907b604a4983417f939a1f044d692070f8627540bf89d0823f16b41dd9109023e2c1c3ed411f8776047c25340218b5a00847d293890b32088c2058b070b79109e293828a85f31aac336920a82ff3c143a98e2b0bea12fc43585b31d5e1ce40bf869d084e0be4359454b8b9e3eb2139d03901fe09cc90941c7838e049488d8fb501ca431c9be43ab8a9618f409a428b83de018a0bec3bb1ba104ae220908d05c616b47fd92311c820eac0958e4f015a468a0baccfb0a9e3442032c0ed0882403c8fb926c805f0a2c017806502ea17ec01786150eaa1ae43fe85fb0c2a1d7c37387530d8638ac0be889482eb223c4d585fb0c2a1d4c71585a5200a12bc0ba8751172a12dc2d892e5134105d652683bb08823fac0ba84b70a3a212452840659382224414592a3095e26dc3c583bb0882128c28e84b700c905f645387910fde05f22e7c22712050eae220930d1cfd0e4e31d863f262100be1c983ab005e288445385a50966173a1d5c02f13550e4e1d5828b005e16b47f0828b0f66292431c861526221d548d5872d08820eec947907b06de008c9d2839288c728744dc8a091566284a1d5c02f1382333c789437186e2253c66d402f805e3c143aa86b90756118c9518f592696) (ReplayFast.packedGroup 6 0x9ac8928c2905fe0b8c2f580d5016607bc03185ad0e163f844c68341048204bc04192cb257109062d68e21229e01c422783f48167183417f82e30e0244142b0866080db250443f81bd0a3a1834698822704d6449461480b30c86195c2f5806d04820da60728e208483113c06a812f1d860fd4448406d985209ac28e860d016617ac0de86431f9e195c4a0887f05fe01b4265885f0dfa0d041598561220a07bc5b4891511ce35ea036cc2904d6147430685eb037a190c7e78d31044e4494171811d160e06b40b4806d1c4102ce17182ff185220bc43f851d0c1a09ac96782ff10fe34c41128241266206c412c80b32375090617182ff185220bc0de851d04d644941b485ad24ae0f6c810806f04820fca1b4c94110fe22420decd3105c6164c3248d310b2a164c1d7887f0a3a18346148111044e09ac89289410cae17ac1b5843b01aa00a4336812f012e0da40de84950eaa1c4c3e984971426125c50c889d140e3b1c0ce838e892b3c144b58618837b2da44838a1f142e06f401b865b150e4e5471c41bd892a248406c81bd06fe11b41fb84191741248638c869502922292336cc2904d6147430685eb01aa34c4113912506d600a432b89410cda03941a091c900724ca248aca251f4e26a243fc51d0c1a2aa2417cf37105d0de63088379000119062f68640837b06f422a464b8326411a24cc5b10c961c041d784988f3b090c90d46418c8236d43ce487190e21aaa39bc62f0c12161a37ad33103624922345c60917110a263008289232a1cda341c5150b02182481e86830132092c7318854893b485c24e467585c614a22e9c2f50ce915d62d58e3a8a5309ac895866083bf4b6c42a41bd888a179422d837f0c7506166308c5f074a317206bcdb70882178406b81b91f3a342432984850c5e116c0de834d1c86456c1bf9299030a388415b85e90bc221fa0dec4850ca611049c540d781ae14a422081bd08b6121431490a517e2394c1aa8179193506f62258dd31b6e110c0de8e21070a07bc0ef83dd07ce2fc40d4929722b5077e06b8dd3088617a42f28575214a077c2b081d52089077e41281df0b5a46fa2bac5290bd217942f08653035206bc93d862f056e07bc10389688a53110c2f485e12386398c209927b214906f66e9837f06de11042f4843b032e06f42948b8713c217bc48a852f0e5227648fc89dc8a532e1c294831f06464394345891b123a249c1758f4b1242246426092130bde12b489b4529970e1b7c39685750bde14a429785d313da1bec256899d123115d64908f1113fd06f65c389f10bde28c429787330e521b9c0de8afb0ec22bf20ded0e5122d035e6e98db70886111422085e90bca178474090a50372394c2ba862b08b6190c3228c3902ce047408881bd010a02c437a85b101ae0f0c2cf8227207e4a2465b81791b5e29e45188b51167e2cb48258b2481af178431586431d02110c2f28f610fda40f410380d68deb1784315864308821794420859b1f9e2a0c72245758bc23a048528443088217a42f2844b207a4a242ba86f5214a40f40dc885d07ee0f0c2cf8b5d05ca1be25aec3f70c92189c5ae46f58496178474085e90372111422086430c8e18b40b391df0302164437a829526c1374e6db85811b96112c7de4dcb888617842f28581207a11142f4862b08b6190c5708f009b6f0234030805f088217947ad8db70ca612142828fa5069936de044807f037936c60ad82e895bb298477e8adc9b5b0adc30582c09087210c4df42e1a18e0b826d2cbcd1ba5366e2f58e5901a6488a3ffc24b039215a42b0829121f508b611682130ffd355653c81a31aa324544f04b118caa497a469c04b033a29e23f8c8d30fe206745884d4da48a1162518ca31122d325602d806107e530965d384f495071fb40ea8a829813325464d848d18492dee6048b7b16e92f460828c4e8dbb42a47d886dc88e311c45e847b38f6621226a5c5ad278d1b8612886e09a933e1c3c98e729a7b195c7b24d2fa13a398a3c4c5f10f11349e0c891a49a4b1d543a987131c560dc2102c55f20a905fe83782051d0d04a6934812902fd31ae78480008af3090c2bc4c0996f63c7a5f1cdd7179b35546a8845d1a9911865e68be3042631ac2308c0497c731742308c0290574294841882b0b79005e8db8be31f26005a5f1cd2517c52f365e68461181131066208ca692cf49d475f493d927a259a688c25111292dce94491c316e533ee89d845499e7246c12889da99b7026479e4c0d9f120e740cc915697df329c5f7810318192c5e0b48b1702cd32de100862b1d3e194c5f881688e0b1c1404a8e4a98eb0dac1e14947928e03cc4bf4bf1a14a21725e6cc6b1b352f1e3059386976726b41cd4b5d885e133464b8c9b02f22ecc5ae469d81ca1a725dbc40b0b792e4e2d58ab2972301046ad46b38bc21aca33ec4170cf92e262c0862c924309444904b738826142a301cb8917222e4c5b993950c052ece20f906a970b41bc8da82d8875312ec1d44b7f870225423d7d0d3214d16fe31a87af018611c42df8e2c962f06043824af3a29217aa578cf89203e0e6c1b284a295db407c0cc8eb707dd1f5e30587d695cf16bc28b93c6959716ac1974ab38a2e4972544c3bb20f52a0601b8d1e94d711045354a7386fa0eda535ce792021294628b9108949312f4523c4e9205e212251ec6350c6e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ab4534467588de1e2a206c993096604dc364840d15f6108c2378674881b1b2430485810caa0374429840d0c55264e55785bf109612cc09b82c3097a13643648b1f20ee11bc37984e905ea1c8c55887130c1a3c844c98b54955f16fc259863516c219b446bc7231d6516fe25984bd0b7d1b2646b86c9163a44d4423c4790ef91b2646b84b316320b0c25e85ff0c6a1b242118a4508de1bcc4238a2909d20bd43918aaf0cda182c4c98b5e9633235c26c85cf16722c6246bc8ed148a235a59cc4bd02263c8482587130b661c8c58e842308de13a258ccb53163229162378a44948f11cc85849799672053c68449658bfa108c73e863f148d19b62f78ee882af145c336858102ad252624286530e16408c2208b8702f924f62fd9002813b094404e48819d1a302a3e9c7d308b51bae28b8c6a8d071a0c78046c7a5620002147c5a909621baa0e3d2b10b0d04fe01e90d301ce3b8429891908087246402184ad1239010e2428441027e149c511813f0a4e42343298043038e1214812828f0d8e0adc187893d191d1b1e74881b11d3e01aa147c4852542408c0a68ad5017a0ada021d02301c642342428441016e3d8c8d8860b1d461f5c71b93a100860a3c77f84a9029a3d2c620413f924e408c220863f090a04fc1a98cab249e12dc06485170bd6245c2f986090c1625e473e8849083e1ddc4a1892f25f6220209fd08d0ca604fc0e3cf3905ca071a09fc48520460364329813f0d8e25244ac46c7890a110405b9025211a0dec363919a929324d44c089650d5617fc17790cf0d6e065c71591d90a1104fe2428ea3159625244ac813f13011b1e81184850ca629640718441016e16ac56586491b622b5415b8dad04da4e82230c4410295094e31a86fb0eee1b7c3a586c705e2118418f8253188d291621185ff097a29125e1c5170d352da60d1849c968742e477e4b3983022f0a30cc5ab0c311a3e946868e81a7034c88645b7819e2da2218c0b10861148629085b6960b16e492c45dd8c6e177252cc0c514b1052606f84b302912b6e2c091108d0738bc34148e396722d0c56d88e3160a374e0cf849c8d4710843514db785ce40b268cc4851b0e3a440d882e71fc21c74092811d1e85311e1318b950ea2311c73b840302e60282541c32d049230ec6378107020a2f9c7658c048ef714442d285b30eee1de43bd872d0e5e198c88c855307421712206c6290c1216ac2068a82952707e454941538882403c68c928f02a648c26dac5a5275935ee04c83c29a6325b414b8ca89a2f13fc5f84d07844e0eb20dfc5a503ce06fa662c001090e4ac2645cc7f0c52322a661c1e704a2086c27e86a4996f4d3c6354c398572319a3a2c5b320c502f622084530cae38ec74881b105ce1d141f392490179304e8118485247d05d60ba8d169787053c9404ba79fde44b2524c5b1072508a61238228948b292431f8e7c8e0716942d98a450e0617125d0c2511825055e0ab8d4a8ceb19d41c946618b0219825c4cd190882403c5449230970f05549184b8580c600824e8c5e10bd211144e84b69852603ea5aec03b1f5515068de85408a3314642a24b51841e41bc7114b3f91c611dc47a4303860642d2596caa51c452c9603e89109647333c5134aa9a2ce2c8a550cf072276116208dcf072276046a005c5b300152a2e34d837d23121eda38ec165250a1c72027c193009d1d8e2508e2688e311040918763174e3d8a216c42d1d6107ae2fc81eb08e210641d78e828923130421e906724e61242544c035018e054c0734a8783f6319a541c5150a7e3dc485045358bca14d422c45f78bee330c2aa49ffa402327a4f0c635253526760f08f0092d716940f386eb0baa437a4b4c2f10c9d248615880f901a2115a473c58d11230b0464e488b8c8e190c68388c0886313e4218487fa44210ba42fcaa109991c7e066871e89a31224268482f8bd24a223e9c0e70196114a39cc53b0b0d1ca6244909e8d1f383488a46758b62077a0abc3bb0b5a44240ee87db094e102c0ab870a8cdb19b415d46058c0a0bc42d9864e8cdb0eec6a441238246112491846618c1218aa30cc3b51ea61c02301c423212d13be35593491df9132e2208a88892b12ac85f44618c6a391a1f9c3dd09a219ec21788d9120a423c81140bd817a10ca1edc4611d7d0e4e25e8bc319890bfe14080f305fe18a465d83018736009407d8c1685ff32fc1cd802501f6306a120c19d096613ba0dec0111f5103d624484cc81ab16b495c40b3835a026a036c1dd0945018e031806d12824abc698822700da018c28b85ab0166178412040b385c609ac5c282ff0cea0e4a031c0b303de018c2d6894100da16141718d31044e09ac5c28225224a30a417f870b1fc2035415482b306ae0cfc1a085df0be618543aa871301ea031c4b640f58d1e16b40f7858501ea04bc04b87db075e19c49d940f5974e18ec5db830081ab1d9c61440b385c634c4113826b00da2e1417f8941016619d42f085df01aa19247f0833f068206f46ed84cd16d203d4957838fa24e07b207ac58503de03d46dc8daf042624920dec38f0b0a07bc0de93c7099a2da46ca88d31b5d0e3e9578241a06e07b20deced127562a1c30187390e961bec3948723111624543758a8a81ab01b44a085ab03de161448a8c6481670bfc171826b26d901b6306851d00da06f443f8d31044e) (ReplayFast.packedGroup 6 0x7ec51988bd156e11f40ce84c518961a1419e86b90fba3afa2e9c1bd13d61bcc6398c6f0c3e445c23e813f18a6268c9588ec48b932fe45fe847d0c3e2adc0fd8be7041e48cc27bc1b7002d09f64cf803111363a8c4da8ea3038e28340fd87fd15061af435b86a90d86086412784f70672098c0fd827d25e20dca27bc655216a27242e98a10898b0674955446f8a7a07ba206c40d1d7d013e28e8e570b2a15fa018c0310caa013c31586091419013e989804e879b267c1b9c1e714150cee38e818d09ed013e17386551d460cec0d88d871d2225545cd92490e3a10cc5888085009d0cee0188a0d0b0210bc4f582e71d46046c19d89a316da2d1c1b9841f19923054081846f156d0cee23e8423199108061008eb7215100c62a482e70caa3a8c01885e1227618ac2c38f65079a06c45cd9249067614e44b343cd80620b9c32a85490bc218ac2c38f65079900c622a8ea3038e00c42a480d9136a098c0fd8a8304fa079c50586990caa1bd41e6c9eb13f2107c504842f08fa332219dc24927690cde8688794806300c453b86550c56178c7518a3303f615242d992f505d60bd452092c92426485470f811d1b763d046c38a6f1b7100c60e38ea3146607ec2a483371c3e075c1248a7725924cd401843379d4628cc0fd85490b0e27ac6db85370de6066463641c7866e3a8c4ca8ea30caa447c31785e30d92071c19b833b060229dc49892f5150e0bac17a8e1f25922902180c0f306010cee530891725ea2a1c17582f51c3e4b2451f4301872211dc1808d5f1e0e34e219bc72106761a7c260869f0caa18cc88f8587098a3adc1e682630676071c364862f0be61fe435e86b70cc638ac361880726a20bac2e484190fea0cdc48b45c98b6617142e485a7049e0d1c17382e31ce22b9c4e5469f8caa447c2628eb7079a071c19d85b313d61fd420c869f0d7a1adc3318e2b0b92201c9a8824f05d60d1c17189c88e43071c19d88490eee1ae434fc3cd0d921fe21e6c33b098a0dbc0e38655079a1a7c3d98c1f0e611a7e88f84c51d6e071c75189b10d3e4e4455c469f9d46195431784c5223e0f3434f86330bc214dc29d87090706315c0738023041a2b541a18e1912210f3639085270caa131419d81c70c5e178475183cd13622914563869902250f3632a836f038e18cc75189eb156e11f421189650e6212dc25d8ab9156a14dc71d835286770f3426281c70d92447c7518eb706761cdc3c5939116e11e2e75186c9079a131419d8737084611f46fb8d37259619ec7838ad5116e40b239bc9eb167603cc2398d571e0e34da33dc3e7085d0cee19d869f0caa447c2628eb7079a1b2431785e11d4634dc01e8f0701ce031c56a8d571aea06cc07989eb0fea13e433d84a51bfa37d42468b6a8677131432a862f0bbe178c2f08633067614ec726433b898a195431785df0bc617843198e4d0d3e195431785e1223e18cc75185370e120e0c62b902d01ce008c1068ad50676386448b847713090f367518abd079a26c423b81c71d462af44d88391223e1cda1e6cea3159a071c75186c9079a253239bd3671bd91c8e8419340898b195426246f398d231ba28dc39b073a009c9cc41c78caa18bc2f081c708a511be13181be838f071c88f8a1d0caa18cc88f8587248e447c4f986550de617c431785e1223e28345158635084611bc25e897b0e461e2c34c851a8e4712cc71d869911d91c8632a87370c65071e32a862f0bc2114c3198c570d3e00f407380232082447c751820d12463864390850d038e3f0a390d24706851c2675192a08de7447c4d346d9887a291a364c6550c5e036436c4465982e33442328cba8d5f11cc379464d935a398a2eecdad1d0113be2f78982891f1aac4e644618972240221ac709174e123c2ee440d881a436408192f2881b48145f540eb811a03ac33e4289a272245a10ec1fb1559077e54b89df112904f6131914505e2430c109828882272a7c556842f083e2a7c55b84771991035677e89cc80eb12f431a807501aa11cc4bd40d5833a136406a8075078a10d421081370d5e2eb206ac075078a108426c84bd085e2ef203ac13d081a16b425982c3097a17fc06a81130a3a2c1430480750bde16940ef8e0480eb04f406a81130c121034582851d0b5a01d425982c313e2108c237839303bf16c404790450b32209473181f52159044e46b811300ea12cc31a87130cda3c845c040d5881a04dc26c83bb03be352c2f28ffb20a2393c06a41df8a3a118209ec40d022601d42df84d91452147423088d70b7e12cc31a87130cda3c845c1411380ea12cc40b8a4513e101d620686c905de0bd42d785bf096604dc25e84d90226108c522846f072613a42d887230d721b343898f2109de193428b8a510b361c040ef84cd043a2b0c53e82cd056a1aac09e8df900ea3432326ca290b5e0b0c5288701158a395c30691f089df16c42778a51161913be2d88a5103be2c2a089c40d0d920bbc17a85bf026e0b0c25e85ff09b213bc3bb91350c9a16c408988e303be2c0a089c5b10b5e145c528859b0e02087472b872102263c8438c86d5059a297c42a8a5c8e432a7459880dd165d13be20686b909de1c4c790840d097a17fc75987211c5619342d88a5114ad1b264238650881b1b246e9840c8d9312cc31a86c914a6245c94d89f08d9312cc25e8635084611bc27487230cda)) (q (ReplayFast.packedGroup 6 0x5e432a862b0c120aec173811b11b227c41068671067a07dc62781e7081a29740fd8a2e82f301cc173865503de05e4229853d0c9105e60f780730caa178431585391c75044e03480bd085e01cc751803105ce046c0bc8477107e3324211811280e701cc0c28eb900e6061432a908b16ba11520c2c65508ce01cc0e3861f031a14cc0c291911db106160c680730a6614e432a8069017a3a8c3d78661030a0d4c22b913b002e399c1e187da831b01cc3ac845a80e7063422d818d12a2085c0188ea31e0e00240c2835300e607dc0f380d9017a01a42e78a3d16f6334423981131b6a444a10bc1bd21a63a8c78380bd043d01ce05e80728367242425e8460831b3a8c32a8069031a06cc12a8cfb042d095603481c7031a434c77085ab067d085e004838b038d06ce20d8f0f0cc223620c6c1c7017a01a432a8ea30e1206340d9861f042e198409f88d909ee082210bcea3017a4874107844f09ed06ce32a8ea30c56422c304820d037a11520c6c709017a00240188ea312ce3d7c7338f7107b5061605e8185088213320c2c12f00623a8c91d80bd00d2002432a8453016e115407381850952103c7eb818d14463dc41ed86612525063679b9128830b02f4266412f8dfa1a5a05ec0bd030a304c0c6812f0dfa49fc22a418d817a071c0c28c1300d2002401886551d4640240b7850907fe0cf40d5818d246d061605e81c700623a8c03480090caa06148048fe702de14241ff832d067a0ce40c68a230bc217a4221862b23860b6c94385870866102c97f418da54219840cc84330132083c0d94185838e061419c902d0b5606320d9c3db1fae3b6413e92ee831b3a8c03481c7030a0cf409780bd00624a840048a230bca110c220849b1f0207bc7a083db048616820c2c6550a1a25540348433010a00c475192a1017a19349248009030a198410783db1fae3b64977873908b5061632a850d12aa01a421980bd144611047a7412f80d2195451b40bd80d219540d88e9112aa02f4987806a817b361c0c68e911d46346405e8f4281b73e5c16d4069825e19547518031051a01a44ca883f133501ce01889a308e629bc668406980d2095409780db1d4619540e38031051a002403981b3013210ac4aa833d07b608240de818503ce01f441f89f0830b34740c280df112d06ce0398255025e036c7518655038e00c4146800903660bfc28483ff067a0f9c1ed81f908b60364120821704fd0bfe0d9812f00e601a406d8ea30caa00c4146800905fe409422d81bd09ae025479b820907b50bfe0188ea30caa071c097828d00d2036c00483e707ba31c419f8dd107b6090c26b80950f4d06ce0978655038e0e54286407380d204bc32a8e5705fe402428684131f0206cc7b8807285ff01a4097842b0c9901a632a812f0362361c74882e700d2255419d832e851b3d7c91d850884ab04bc95880db83de3f5c2d7832f038e3b6475180fb01b634f2097d313025e06f412a89fb00764ac212ad313025e06f40188ea31e0e459c0048759043e07dc120c07d107e08f210fc0090062071c751833d036e399c1048e6307b507fe72b8e3f07e1072e0428f2c825f115475181c7227648b406dc339002d0026018832b001200c432a8ea301b633ec097892901be0904330894b122e087c40d412f9d4600c400480db01e6243c06f837281b700c47518f0701b603860798c1681b73a8c488400984aa00c432a8ea310f203cc00480d91e0e06f439d8d41009619844448301122d00260e3825510ee17c4751887904c600c475388830a36038406d8009110a4a8462b845b25de17a4222836f002e0cb419c81ab205a04bc2d1853705b6221c43d804b22dd002607986070f1e1e348968435174e1c341ac86670d120a3411a81cb0012197c0ff85490a9a0bfa28dc87901e60dce9508d2284ab00c412a832b88ee245a12ac6550aea4c4c48c8ea32542146c0e385d30656353c09b8ea3063207bc2e48d4104aa02b467086b50eda08ac6a182431a8d095628d85c9083207bc6a085d305d600c412a8a7909621abc59142558a36071c0f78d4106e634fc1958d4f0146195418c8d8712aa064c82382551a8d174e28d8373162217249898fc28b9307bc6a08e911ac6108453c451b83de3a8c01880f3164a31821b9c1c7262600c47518319065a0cf40d681b11ebe065c09b81ef06e635046ae8d4f045e1ad46708159098b41b422d437383de13bc079894712862c945d7848a848307bc6918d3301e62c92018c0311235070623e84230481040e12190928063267c1b9803103821954304862b0b023a8c0f781e718c22f9467d810318050dce0e086550c1218ac2c08a0a806307041b98031007a039c304879886e700c40e086550c1218ac2c0875921a627ac26281c10caa1824315899f0b020dca262cc6118b60e8c1d38c5d1c7e317a206cc6f020a30121cac3390e150e2e00b833d0819011e023867683af387c0eb824925910b1617a92f484fb14e42c3421f87363adc85341c1941a00c4751827d098a07ec06c89eb038e3a8c54185c91c3e075c1068395041e146c96480230382025409680fb17de16241628cbb182e31ec6308c31071602e402b80330d62087a162c0d902062fa45ff82c5139117266378107020630ec7af8c04898b28cc06f88bc84fb27ac5068031038e3a8c13e85c921a60e6c0de820d0ba6) (ReplayFast.packedGroup 6 0x179422d80ed0b5a051c18c805105ca3ce405a8d5b0c76152c0668770816b00dc16880b501621e144de40cd80f20b942d68147063201c430880510a962a94216865880f316b41da812b0b31006e35c801b06fe2e7403c83bb0d3a015e389805500b2015a03cc6b906fe2e742d6871300aa0164931936b006a403c02bc7d90f2212bc24b401b80a21ae415685ad0036009c0128443011e0ee4291837706da16742b68aec8037014435c82ad0e5a014c03c85d900ae089c06682871ab60dbc00d8bbf04ee14b43f1401b80a2015c1138d5b1c42015402c801b07ca34ac13b8d6a819b014402b82270052098c02a805901c6031c0668ed71f3e30b4063807100aa16542cb8c6b23220a0c306901f0fca0a9c1658285186d0a9e0a38055053a0a9c6b38d71063635ba165c05518410a162a78c2a819b01441138029018e051c18c80710c2201540298ceb19ce16542cb82bf19da2b5c8c887e5053a0a1202bc2630bb201c402882cb00ae0b3c67280c71ec600a463580cd0505015e028805500b2015c6b68fa5018e3d8a167c05107ca254414180cd0052031c1b94283850601c2165c2630bb201c4028828705960b3c1f28d5b019a0a0e1418814859f016402b8d9704ee34d2165c05300ae33d413b8bbe819b01c40288023047e14941d6863b03f21f942d885f680f3051c03886b90632184413d80d9050e239a00dc051044e00a41f28079044a16b416782d50242033400d82cb09ea0e2c2ef88c48717021c2de859880f3051c02a80591ae6424416a81210f0601e2165c147063201c430882be855b17a4130827b01b203b48fb90c6852b015402c884510ca0a362568496828f01c40a382338c2a01c42fa85f910c1052602c805300ae344c2ca8d02828f1f1c0a3807100421f8c3de851718d61d5435c81e118ee1ee20a3c7c70f721d5403186cd07b21f0a038c1490f8e1ee4038805500a6066c06f81470d261b9487287b081271b2c78c40718f221f9c0a482330fbe1f1c14680710fb21ef43f582f100aa016438d8f0323e901e66ef8d8506363722038c2cb0126089c135860b00a201c48d780250b3901c614a80930c160b2c172807102ce0e2c16a8e37131a1474294407185960a54049826b0c160a3417280710072116c871876705aa0ab4313864900f21bb43ef438b85960a54049860b05ca05a40b380d705aa26341b5c60b0a510a561658093044e09ac305805106d203944514093859609ac305828d05ca014c02b82df17b20b640498295052e0dac90f8ff119fe337c67781051a02189c314922118ea3914851817486d70b2c172826b05b20a34028805300ae0dac71781ef0b56145c90d8f8702f21044552806f17950dae16582e504d60b641468093052a0b7c090860b00a20dac7b18f4686d70b2c172826b05b20a34049829705be014c02b8bcb029e01c401c895106d61bb403c86490c4e005a1b5c05714f23152049c26b05ca0b7c305805900a6015c6de8cfd06d6024c0a78dc1071601c494383948717015c02c8dbd00a633f41c58395872a1f7a146c2cb00a20a32165c7c700aa015c3e187eb05961b3436f91b303461f7a1cacad31b7d0e2e1f0901886e7015402b8c2286a70bbc4e6428599c6153c80f8ce884671ee42428285173601e41198b9b0ca616ac91087d1264a12b43ec433b832e4574286428585ca08ce02a80590faa1f0c1ec82850da6036438b90230fb21e1c3f5414982921f9c0abc485001105260ab87df0fce08cc19d84ab00f2016402a81491c3a1c6c430414980aa1c6434a86d502920f6432a8353103a3ce43d043538caa01645d3835310063ce43cb43538caa250471d879a8677002423680590fee180c3f9423384662142142c6cf07b108ce3fd865500aa08cc41083d90da61a4c0a487a505ce48b437680791c7508ce3fd86551282202c08487a51c76488486241578fce055c4a082e30caa08cc40882850c92215c079835306761ea21a9c05500ae04947da85931a7508ce0ab82e30caa0a14324894100f212c42d6835282af055c3e1412788824c4c2d683bb09963fec91881272029055e3ef87b90caa015402b83d9104e1b4437f82330f62079c3e881570fc505d63f2837300a6015c681859502e90dce02c80531a250d662b0919e86a7016402b8809107220b4217842301e635842c98d44867701e42d686808657149c180c61111cd0bfe25e85f523b9054e1b78152851b0b94220911b024a3fdc45090c684ab149c473400d801a4a72120c4e10d45087e24789a2842f00f4770926d07762fca0e3c05f00c2022c04687a6831b0d6c7704185a19a31220bcc59b253e167a089c27913450386014908901cd02f64d188b3033a22a203eccd317a2306a039ce9504ca274a034c94f135100c655d909516f100267518031001201cc034845b05ce046c0bc807d017a409426682410226318a03ec06902f22542034c0730caa061403485371c7501a6751818500fa4a3432a8069048601cc17380bd11b2083410490430ab602647aa9321213e168203ec1c702f201cc751803105ce046c03480090caa0384330807d067a0f6c1ad8ee1071501f603980e10caa19840bc8ea300620b9c08d80bd001201f40fb40e1830a01cc32a92471c7501f603e8a7908e603820c2c069017a19543158609030a10bc10041859d46071c004806900e6))) (q (q (ReplayFast.packedGroup 6 0xa211ec99b0be214ec7948c8d051a4c243e48595082e102c1f8927b13d239544f74219851a145c71b826b07922acc7c38e2305b20254981876283f309ac146860b079247b46ee8517057644142a08e371e4e10441ba817105c212842a88c7481d3266c07489f112d6245a0a1c9d7051a00244f584850caa0f244fb89ef226a1df43938eb31c76225a074c9f7133603a40a182c5122d050e074826307920a344e28c7113ae0bc43f785b30eea1ddc74c81970d72078413d823d0286225c1728b9b21764c72074c0e9051a07e44eb8009043210ac201894904d108661e48db7051907e607489c505de430448b41a1a54a12cc46d40e987920a3463889d7122e16cc2fe863f051a184486082510b8e0bac179873f0e821cf43a486b90d0e1a9c3978e2b0dce212487289b109ba182c135821904f617642a98555080207e415980e90342042c00d845d0e1e120a10cc14304320a3430581f90ce6041c44b82c307920a34981829d0c910f264cd8435079216b44f443c9a612245c94d8a310a4e07bc48b842d0b46095c14484fd0e7e172c1e983c9079e33dc6ce8b9f1b3110b648b842d086b16ac4f8442d8b5a149c0f7899b03ce0a3400489e9085a10bc4f78421132d10b6242828c88570a3424288dc881b43fc4d1428d93ea0a344f885a5122e1bdc4cd4403a52227ba146c9f508060a340f0806722450a364fa8403122e0c0c3ad86a90eaa1ae414680630512086a201c9b113ea145c65b899a84a717c4334825287ff162c54543e58d724d2c48b409f8b56145c30891230b16027a02fc05f00c23e921f0c27125c10ca65e983290ba101c62d3807087b3121c217907716de37da1eac63724490f0e2d58fe08773434c8e743b394f203521d4c40b06990e5618b8efd27790e2e033858a863f169c02341b3836624241d488f681ab03544d14221926e3bf44ad41738bba440a051c22104b502865ca875108060bc413186e70d82199c18e831f18ee39dc051817301410906120848a8703098c2fd8f1303c2000497e8286853b18943138cd2845b16cc28885a505020c0c2fb886b0e8a3304188875b045a1cd433186a10aa641841fd80a705390dd6172854a86e714543ce857686db12e4523435186f614620f5c90f122221d448d8109123d027e2a08f2680cf027c30681eb00c61454635861104d617ac2218b270b5605e479380670a81027e0f585150d36018c308806785821844033809e86670d543c283f883d707ac18187550d72145463581e11dfa18342d5938d1cae47c42ca827f01b2473c535817906fa1a6c22d833303ea11b44e583030eaa1ae40f08efd06061d4c4e4846b13a90cce2f482610f7e11620f5c51518d60c0c3ad86a903d607844cc890f04a2086a0f5c51518d6183418187531c561d5438981eb1356267c248833283d718fc28a8c6b06a207ac32b860d06061d4c715875b0cc616ac0318d491596395c45691ab23e216c42e2910b083212dc16a8a810a150d463068a6a83d71454635860d06061d7439389a321d207ac87f8a6b21e23de427441eb8a2a31ac30689a3133e07ac199ca6b13410c6e2608cf286073c1475d861485ab16bc8ea42d192ea245a167c6110597145c156c58b0d35011e32085cd0baa3baa00dc01b008d094e00d8252808b006c02241f3803607ca153c01b1d9d028600d80a0853b006c3d64277803619fa12ac01b1db5027e3068515013d05164f38251124d027e1358bf480cf018c13b858d04ae095404f806718fd027e2c682770ab631aa033c5270ac2159c103860d04d63f5c8438ef115c207b41fc8bed193e00ac01b846d179e027c5cc8c9119260d442e087b507aa0514033837484ef018c9dd825718fd09564fa825513e2018c48b8277051227dc0318f050eb61d7c35486e7053a0bac73489d6853b1454135860d0ce62bcc0fc8561042a07843e6800112a20e0431d42558c22018c12a429583ce245a146c99b15ba1e7c4e24285a4361632141c5a50bde4cb213bc2570512373a119c37f1c410246048820a83a70ecc61e407189621d2c440807082eb3d942c3414b8d16190c7804149997618a465f41478b4e4792095d13313b9048e6458c8682270b945cd41058846068c81d8f490dca18fc42d40ed80022dfc87b8c6a819b31cc65f854f19b102d64d1918b022501ee173811d0606058c0b2922120c901c621085a712a20dbc4369273210101662d683bb0246110493193750295015e28e926a80ab31440828c1c80a70cb40dc4051890a11341be8fa10076162c7178fab007646240718f27195e157490d401b80e2006c3aa82328037006c119807080371ee436683d90f861c4c35c801b00a601440f0827f04f203642ed900f00aa01643e8828d0fb10146029801b00e21d5c38986b90bda00040028b9d00a20a543e892f90fb101461728051201e049488d80e501c6431c970802880a7006c0a380710eae0c642f6805106de014c000800505ca1f8c3e885a9180247e43f287d90a3a049488d8fe9225e431c5488679204d014e1b780710d7201440f081d3007e09fc13c8c7701b209847b787e30b560dec3de87cb0faa11d4029807700f60b943f091310a960ccc0bc40538a76016402981491a2634546878e57040605d414e90f88037006c02b837d03dd015e35c801b03c209fc06c82790bb6403c02b8459088a) (ReplayFast.packedGroup 6 0x272c03189b701da3c4a085c10b1341066e28b85ab02f239cc6bd8d48822705e411482231ce5042e0178a15142e28643cf80ed83c203b204dc2e504d62a9416c9213044a047404d4075883e0162017c0590216285c240802f0226037c03a83030eba1994087819b13b9044e0858a7f090200bc03a8a4d03363cc403a8a4d172e24ca017c8830226042c47f8f310902184c3aa88b1005e019c09388fa8227042c03a88fd176623c41c8858b23a500be4588113005d042e0d0819d11fa01d40cf810b11e211dc6068391029237b20cec0750342233c0cf819d0216194c33088fb1986220a0d0c19f0216194c03a81a118ae4bbc22d84450366070400b81ab1f3a342406b8fd91a524b4a0e0cf2b253106ce29d81c083570684085858725dd06860cf810b0ca629640d580750342066c0ce81b30eb224744278c611a12079c3268f5b08ca2d9a0d9c1bd0216194c03a81c126e600ec4fd41ab8342067423b81ab156a1aec50c41ab88ee01d40858173033e06840ce80df12fa06ac5068bb303661f4c01d81c116ce079c97683a318b90706085865300ea4ac49b941b381be0dbc22792ed16ce14c441b8e3715c906ae4be86530cc2330c5b341a180ea27720cfc485021506764998a6d08ee01d452688b10336213c7ce8e4b04a2048a09ec6c7178a0a1a082c47d0209042e44e807513ba284c50c819f0966042c19186e50e4e01642118ec709d9042e0958075934201d450b8a19021604f400281e10f3e018c4e54143984e272a09ec075142e042c09e851707161a6a09eca15134201d450b89ed1b4504ce031860d0b5a2bdc434886327361eec73185b10b76203418884b705d632e458382590356118c152819502661ffa093c1e709f9043603392ae80eb055c08584cd056a01d40d98c9a80eb016403a81571426037c0ce81c10e4a1a1c955407582ae042c4a088b11486268c53680751431042e085810d142d044e1c088be821b26dc0178381134100be0178ac114f623ec06f92a882170024242810d02162862086c05914da2ad45b288f10ffa067406f9140821700242368113021622c451a819d1d6603cc39286870219042e089810b01be2272085c00908da049c45f80f302161fe2093c109136d044e004846d134623e455f80df0ffa03cc085c6bf0cca042a074c5250046089c13883e124d62f5a047c51d160a023c2bc904481bb090c61740d1874e016205ac9510b5641641a88383089613d202cc28d00b2055c02c83c9051a037407480b51196044c56840b5847a266c14680590ca6121448b866101a209444f885a5016903a611e89d7122e27dc4cd80d10dc103764eb899b047a245c06f819b01a2439c13f40d187920a340f081e71e0227c205ac4fd0dbe1cfc19d90e480b304f402c80d1149627ac0d180dd093a02d451f40dd80b2298205ac059016a0f2479c80d1058e04f452a891713d6292c25e9218816b27ac09e8059016a0344525828d0c16191453085ff097a068c24e8a3f01ba189c4c682eb11bd037605a8059027a29844f580d11496068c24e8a3f04d6295425e8645122e094406e8d831bae42947aa40dd99b61c141a58d9081a302d402c813d07920a3432a894101d2298202cc0d100b202d414682191606250456c826513d6195409e83c91c76238406f827b168211e435f4059843203744f881f9027a4c242d281270286049c48b8219027a03744f8930925360a3c2598afb00b2232a093c28d122e086406e89f1016a0f249848655128238ec94d88dd024e06820a1d31f15f9037614680b50c160f2406e8f010b02145426f8829007e47b48ce91ad25b2050a10cc219047b03444f94219827a17c405a83c9051a4c2448b82191e02160428a84df007e1b6c8f68251152208f481d86df0df612c4991423d851a160436d85a713d108660fc8917027a4c244f882158b4a094427e929b0dbe1cfc27285ca83f30f2414681e11e0207e209ec28d016a268c41980d1166e182c1e49309027a27c426f8f010a2a0df41c1837b03c22c6c548919d0b4e2cac25687ab0f12273406c8e37028743e46e5413d922e0a3405a89a3027a2bfc2d280d1166e182c1e481e704a213f4352873f042a2a4c8a3413d851a02d44d1883301a22cdc1e493090caa250448b929b0a3a38ec4c381a10996237205ac28d027a0f2405a868313e102d61468143122e08640f38655079227ac11e8e3b04d22cec54f80b5139a1adc17a931484d309a455388b9151e2d0c7594269821203cc472904f118508f61468143079231c210cc143051a0f2453089a3145e27ac21c8c71147d050e0a189d683f30a544f8414393ee26c414681431346098c09e83c913d6086435c81f918ee26744f8421985e21b1434441f99362050c1f289a2828726c40a1813d122e1804178828d0c124c248c382511cd225a436f86e30b62198c0fc89f10b020dca0fcc66d09b6172a0a1c9b1027a490c30082f1051a18242c0891704a2193c2d88372827b034459b8aa316820f244f5813d028610e40fc413d81a22d0459b89eb097a0a3455186551606297409e891683f33ce456c414381a229745518b3702122382074ce3b147e22ac03a89ea81a303a40a183190a9227dc2d989170512095c86082eb05e20bbc4d887cd138a07e4135828d0c160f2428b8e3702fe0d5c0688219044e08f44a883610706)) (q (ReplayFast.packedGroup 6 0x24bc31c900c845707cc02783030eaa1ae4109806722460784308858b0aa203bc77e822110f5012602488768427013c0f9821304531844033858b11210886077800503c20c0c3aa86b91ff1084e031804e83e703bc0278021126a221c18081f300c625620f9c3030eaa1ae406f86aa81df184407788e701de247c32b8fa3051503be48f8acb009e019c0e293a9000207cc00081e106061d5435c822101de464a0f9c3030eae17b40fa812503e507d617292831ed907ce01791f9123107160278611045104f677e81e1027a0002077c3030ea638ac4939183122502ee807802e814f35342f540498d5621ea010c5a500421ba44d540218b4a0cac18187550e5a0124297836f0a56143c293828b0eb6198c010802f221239fc2d8841901dd0086293832b00420a2c2d680630b4a0c0c3aa872d009214ac2eb850f0ea638ac38986b90bda0dc41d9832f1b460f5444740498092149c19580210516169418187531c561d6c33187550d7217b4667822d00c616b451081410c1a147405382910df217ac6178057087616c40178d2501de442c83e83b3083212dc36b804a814f0cac0108ccf045a288429380490c22029c2c683030eb6198c91585b1098e3f4a053c28b0b5a018c0a083030eaa1ae4308890f0d56036406f804b064a19bc998858d090e436a024c5270656008414583030eaa1b3435c875303e6333c2fa822d00c60504510804918ce029c48780bb0d55029e1958021199e08b4510852706061d6c331861104263f4c2d8858d24550126195802103e6018c37c8527051616b466783030ea638ac3ad8663185e07d402b85b10ae2370c01780ef1fa6442c6f881c5098608ac05383fd00921ab20f9c5270c2207bc68540bb80660a046338ee5059a3dfc08880bb05d607cc0d285132462197421f802e858f128c01742c59fce00ba10bc5ed0df640148e84065921611045c4821700c90afe7a28eed1ffd0abe22591ad05790a9609590f8807f00fc7bd42879e120a1c34c8629055d0a562f88764851f0c64473409381264702146c1e718c90a2620a8d2e850b1be44268e8484d3301c02c425986c23b82120c00d027e456c286423d8886147c5f0423b9ee24acc229422980ce0ffa111c2b70c61086e546826515f1086614882fc842b116478b8d5a83f316bc76941d183de095c0fb81d3164629e46aa8cf3095611cc3bf417981da0aca093ca7501be23d2089c69d248a2b5a076c2b101f2111422c404f81da08545ae861101e608540fc821901da0ee409385ab1fc23524027851720b208a429d81130882255c9c78f27243605e46cd860f12da06049b441799d4e3f9c7ab896c822716ac28b8112809f16ac28b8e791cca15042c5936502f21784027412781e603b410c83b9042a184415f81d1001e0e0c01d80fb08b6086c09341d181e608540fc90590a2e16ac11181d10453356c80781cf02f1088e0768b5d0429011e25a8046843307e4076821503c245cc8f3842f042a07843088329062e103440941f9842a03cc308805186fa3ef42c5837d1f7a0af402c935f03f20fe41aa805109fe2a848eb41b3872e101c855412781e6184402c82b9045103b607982150c22049c29d80ec824f06cc0798127159610bc30880591f7a0af410c412781e606cc10a861100b20afc093842f044608a67de821984320d52111c2bf0a763272093c12701e608540e8c53b0c220afc64e412781e616ac28b81b3042a18447de81270022008c01381cf03a2162c14281790aba4e82093c0f31f7a086430882bf0b56145c82c81b300b220f409385e1088605e404f8bfb06660b941234127824e08520d9c0f30c220ffc15e861101e60854111837d151601649af81b284470df454585af00b22b2c1608aa1047608641fc8051043713fc8eb4219a6be4d9a10ac6eb01e507e602c82bd0367121c1fc419f863605120cece651e6903ce308858d0c2203b615e8c9c81bb182c316406d9f3601b2050c5ab0d1e0372017c0ed005e0b9c0ce81b30236067c1e28059143213340508a35134629b487580f3083a07e2050c0a10366284a050ca07033e028450c8059083a12c42f88655005e38ec2d1867483f310bc6b241b382ae02820cfc0a1001212140cf41a186aa01620cfc0a10caa00bc173819d0236067c9108aab169e2d1421780f322f630520cfc1a1033d06ae3bd884883430284989802e833f06745558adf169e2d1421c8a18833b0164050802f01da0b9c32a90ed12820ad418381a10a9206747b2819f085e38ec29b853906aa0e6c80f839d004e004c04c80871e8a082c03b8e19079625ca0cfc2e70caa3d940cf41a1805e028407690ed056a1954183800908da2504173819d1eca16045a98a7d15de169c2f8863904822df47718f4d060a0c9a0ceca1503de06720cfcee3064e02ac1d5419d93da028407682b518b1050e1cd8eb722c103b607689dc82570dec1c1919c824f39940f6410d824e0944690410b83ce0852082c47d00b103c633a805881db0c64076812b04ae02842429177190d03b602c8a13063204ac08240a181da285c08580f1128a25842fd8933127a1de450c87ef014241c2078c0f101da2772078ca19021626dc12880f1142d042e50b83030eb61aa4076812b11ce042c10d891c8217078408640ed923a285c0768a19170a050c4d040ed821600bc50a8a171342) (ReplayFast.packedGroup 6 0x1434284813b002d0e560ab81b100d10e4e0ab806881bf051c06f80d486570cac118439188e60e4a1c6c02108a9015602a8cd48717055c0b9438989f202c498082c48703061c7dd42ff85fe084c25c8216855b12ac25682ac858f08ac9c48247058e008c91e433b80420b1a02cc38900b10cde1c6805886670e8402c4325884a016218fc3a500b10c6e2118058862f0e8c02c42fd88ee0162170c39100b104d62448134805f129401742cb894e00ba123c4a9005d08ae1dd802e83570efc017417d878200ba0a9c4c9005d0496092802e81b7111c01740a1889200ba03dc2e301b501960d3807a80bf028494940578c2e0cda028c26f15e5013e02f863a809717c404f400b80160a2c25a82cc8017002c025815309964ad402b8023048d012e02585ad1fc20144473400b80ca0b34032800b00b20ca411584b5009e1dcc3a086f10d220dbc19d8e1a80170194005822a80cb016419480510002019401784af05fa0352032c065009611042d6817d1ff60eec278939e80cb0144000832900ca0c5c01784af009e00bc02c84c10355019617080d5095e0194017422b81aa12d4115400b80b20c6c19480010b061444578800b00b20ca416590310e060dbc8e242fd866606aa028c05105f90bd62d782f50a8d0bf61be83b70b160bd65ae855080a30144306865b14d6054e01784af05150146028865a8097054c17e804b05e9054e17a82fd02a60c5e846806482a7000417a82fd0c7e0c5c192831f03ce054c8b743799c060162100c20100b10dce4d18d7f13990dc67f4802e80030004512421b8002086a093c001024d0d5600083d8869700048d44069800201a2018c001006101ce00080728677000459f433380024822195c00110850ca60008a28864f000448a43258002219a191c0011f4d0c7e00088b486370004477431780022322188c00127550c1e0009394860b0004966430380024eea180c00120ed0bfe0008f7c85fb000448342f580023b42179c00110950b860008872859f000457442cd8002280a165c00116950ab60008b5a85170004452427f800228ea126c001143d090e00089e484630004516422d80021fa2115c00116c508a60008af8842f00045bc421380022e3a0e2c001159d066e00089d2828f0004546413d800226fa079c00112b90356000890c81870004507409f800226a2036c0011249019e0008938809f000447a404b888249da023d181005d0086220802e802709ac2f5400584a22a62000c04f004200040338611008e004c002851718d64d5c156819a800b184400240478c22011c002c8e706061d5435c802100020a2c2d68147038e0cbc02c8471076611ec002404780020c0c3aa86b90042019c30885ab0a2e31ac0bf82ad03c238bc7eb819b1e4e0e54220921b156601b42d89083012a01dc0238acb1c760354880847f06822cf406c804b018620ec542821680970c0c3aa86b90a2e31ac0f0800100422b2c06a861100ce0ab43ad86631f9627e2023c5ab0c22145c63580671fae05fc8be40198486083412480188043008407980630601008600082e500ce18442d58517027a027c2c58ab3243615041268902800b0f5c01740018042000400289a48003011c0008005038a012c079802100c608c44e741c580421e7c78989bb00c6273a002c00500ce0b3a002c047000a0c5c54d4005800a0784023879f038a16ac31a800100ce2ddc3ab85ed1e26084c18f900d0962227c7f088928427271c03189b2808f051c0028a5b03c2229c4d580471409051e03386110b162f0c10940018002019c30888e72246078411581451456051c11489c0845700040338b770ebe1b9c11585a7045a262444c8251263108b603386110596239a115c00100ce2ddc30888e70eb6198c8918517200a0ab446384411cca3c9c90d85b10b8e344412884b513b1088612889e283e709444d7414783f63c6c63c41338a3a017c0428095044a12fa033c13300ce03ca099c067038a1844033858d03e614740a3826d0b5a09ac9c488e704260eec197813283e707cc28e805f028e09bc13685e90c22121c55442138042289a0f9c0670389051e0338147038b184414588e6828f14743068067004218440e28bab164e051c2c684cd090e385a0e2cb050c1a4a2428e80670c22239c2c681c500c6148431e41c58b5a019c010861111ce16341978133144d051e033802116f5019e033804e827b38bc1bc41298dba0162077cfab08b10126749802e8003249c02c8129005e03bc000804909b2013c220826b1fee21d2094cf15009103be02485bf1235000600080211322012402c80ef004200044ac83030eaa1ae435580d909b218444c090af05fe00ba000c0ef06061d5435c813d12be03bc00083030eaa1ae409481e104fe036413c85db009204f443d87570bda18d42fa932f0b46051c8068952828f0df429a900f1a4a00ba094c04909b218446624001838a00040f080ef00920c0c3aa86b91dfa254c258831e81df24ec0a3804901de0df402c847b09b20f5c094802e828f24bc49586390092051c49840ef804224d2024c21303e603bc18187550d72184411580d9009208b413f822103c229ca116c1f30426013c18187550d7208ac06c80ef0092019c3ab86110bda24ac31c900d059624ba115c1f3009e019c10980ef06061d5c30885ed0b16154411588771256)))) (q (q (q (ReplayFast.packedGroup 6 0x2ea0d3c37d090e2dbc34c826900424b2c7dc82ff19a104262c6832703de121c51c40d5842e084c06a81090389044e010822b10be08ac19d40f38886114a05ac0b50b160aec717839b016a162c5e183290462030c16685b305c201d470887231c1102d62c280b506520004288832703de0c1c04f8bb10a562f543958733001638ac360804704f23bf410d834b1091019e03387ab01e5040608080211cb1028e04a8e9c800f055c0d992cb1f72055c0d98009085e4b0432a86290c1216040f78113069e0b9c17183452596028c228844b07e60fa40d38fc51c32001c43a40a38012055c0d992c10caa18a4304858103de044c1a782e705c60d1446081e91d8200243148157036610bc96086090caa16040f7811311820d3c17182e703d202b41a282eb20ea15241408285075a2e4406c844d034e319c70c80a3122621c448741e9a59603b44de8fc123ad044e960842f25963efc799885d0162432471d869d24420234203834707ce0afc11e82151dea044a0e3c14d181106fe733864c836700242c081570c5206c60f78c9718b20c6c53c41aba34a475a0d3c2a10ac9062e4278c49063e31120bece5707de05b60d9842e82a728342608b8c827732441998c928273049401741378636093208ec31b1345045e77084528203008c1388e75039e062c92640eb820a29e206dc099213203aa062cd8f1b1a12346b440bf9fae196a059c3610f5d02861bb919d0231022e21783010b1a36aa03dc31b0ed501e62a1928303d901be0308246809f14244aa8fb6808f016c4738047059a0b9403c804f0b5e1e147b28501045a027c04580a1160a01ec04d806f03d23ac203dc05b04860b9402382cd06060bac18e86df0d7204f405f87f901b24372027c05b05ca011c16682570606090c11688e70b5e08c4045851503f2013c863826b027204f415c82d30165013e036805b11ce022c12b80a1009e047418581f5057201ea027c047059a01e4172805b160a145411680bf06123f7c8ad88011fca026c718850700de013402740bf82660c52050c05b0462095c1818243014204f415c80b385e23712050c08b0c1a0b9402d82c11319022e172805b0462090c181806d0652430430282eb027a09ac16d82d9023a0484837917c808f01b402d82430b4e095c023813d013e239c15c808b024a12b41298230811707d403dc05f1c31011e13585a700b6090c036825100f60ca4172809f11ce17c47ef843b046218d42d58047095a0a5471e871105d60b6c088849922f101ee1e2806d00b6090c03d813d04d60c4404f82310be20b9431a85b3218245e417584ad024a0b6a03dc54900da016c14081fb003230e202dc07915960004031832f0b5a01b4166813d0b46000c04f82bd00b607bc1938263037e3b8c67c857d049e0f446904079845a01e402385ad011501e603d824d016616b403c831b02220282059c24d095601ec031813d0602030c21e836c8143030c23990fc81170b94092802111420b9409280db07c2127c7f1407b8cb23ce412185ab051d011e092804680f330a417283e100f6021c0458163250a346c0508b05038e183c0718f6300524afc1af80788143071c2f390c706ee01e2045c1c705ca1924045809718520c6409d83e1008e04dc161833506860d0416d82730bce16642dc841704220bfc6ac8dcd1bca35dc6d980bf045e0bea045c08705ca0ed41de8d1b066a0b6c1ba85e9114101ee02380f505ca071c09d80b302ca4a1403d80ad00de011c17f848706022dbc709407b838e01dc03d8117218d011e023806100fe0224045808d002a040419784d2808f0b943248047065e054c1f080db018a17a405082db05be00a41228a64818b0b940b680db07c200bc12384f309f608ac0b28163250a01dc7d6802922ca031414c8ad482db17942f3930b048d054e0a98370808f0b94324813b008e06ac0808247082e4eba09dc2e5044a0b7c16e85e71f5d011e06d82e507c204ec9428fad218e00a416f804720a2192a09dc6590167069c05940db81b605f41234139a25e4a0c2a2412785ca42240928021048e0f84450817d235d040609282ca81bf031c92640b586520004001809f064632b2055c063057a0f0c13340698516066c40c80c280b70b9c0d88657057a01a2001c00301b2016c1c94069869e1924055888a80b706c417381630ece475a001c3950cae000c06c815702760af402d806912da16342c5853b016901a632b850b02ae036422c802100d2037c8f482e71c76018c1f581632482478a06fc1270982037a034cc190202313202dc00302ae0af42db8ef3053e03643b386570a16055c09d805b01da3cdc998806880b70b1422584d10bd6016c00dccd726e230d2001c65701b2055c09d831909b213c40018f2b0ece48ec0c88023003a009414f80ed1f0208dc09c801b197d04e62c68a010b15006e14d80d9199a30d46988c73014a0fec09c816d00363da211bcd27189e016e298858c8007195c06c813b09e2000c22c85e10bd22dcc0c2805b18860ccc622405b8202303c1998c10800703647c18657027613c40c2896d0006055c32b82371c75000e0ab80d912da195c09d812700ea000c62282e106521634225851520160e0c17982ae8007055c06c812712da195c09d8101000630445e082e100b600e419483970a2a0aba1cbc1570b190abe8e782ae8277) (ReplayFast.packedGroup 6 0x40ab842e80cb006c19d404b800200240ab80411cce025c010844d227e03d400d8e5700960612020c0010012055c32a8093016a43b405586210082025c03292cb00d734bc02bcccd009732d41998cbe8083000400480ab016a024c236804b196a010466683330291010602580b5199a00040ab86550012024c05a90ed015618841738041232e015c9108e57023632d4663896d078e038c072844d00ee01e4590806b0676006c90780d326de2ab203cc02704e2029c1cd4077800219540ec904280d73e2406d885e80af395c14482c91a5e3e041cd80990676006c5d491e3014d012e00081570caa21fc00086551c76055c217800102ae3ee402082e707be0fac19d806b19ba04d2020c001015602d4876832d00ae06b400486210126010402590fb014e00042f28b071081012e000804102ae012c07a80b51cae006c00080090156188405a90ed0126053422c8b330bca17a48f18103207901060008157009603d405a80411cae0e6c599814d0035010602580410002055c32a8fa3085d012e000809302ae012c05d4041800202ac19682e7016a43b404981570caa03d404f81531c7601dc0eb80cd0b1e3ef42c881ef05ba458c0a6814f008101de000865501560cb405a90ed001202e471d815701260b9c02b833d032e1884236807701c60394226814d243a168c31b807903de01ea03cc7b724ce396403c4077812611648f18001012611642f28655015602d487680091c76168c0d6833d032e0b9c0ab846d02ce18dc9db80770a860044106807b8ce213bc03d891e81734c4c00040ab800202d4876809305ce195431688530bc202e40559221017e047c346901f034102fe0008093016a02e44298097073a0682055c0010172024c05a86550c5a178422c80e505ce214c87680ab06920d3c12f806b1df649540d040ab800202e404980b50caa18b42f0845902ae012c07a80aa8173000405a80930caa18b42f0845905ce19248768157085e4b2c91083df1f72047c0e3833a816b000417381570caa001c05a8175085d02d6000800905ce195431480070126068472b839d1f120e6c19d8b3301563d141a740ab8342395c0e3407b895601ea04fccb319960ccc65e409380020b9c81685ab000219547d180010156002404f8621012643b4228844b05ce241446c851d226217ac87d82751cae0d6c81582d70b4102ae00081570cf602ac0008009013e024c87682e702361144196896c81570004004809f0c42112c04990ed1d6e0b9c08d845102ae11b42d580338b12487405580b503b631cc5fe8c1b26de333465480c101722b241fd817b046a319419282550066070c02c82a6816b16240558c7317fa306c9b78ccd195231f405c8ac907f605ec11a832504ee095432f82e104b502ae0a48000813f3274049c001000e491a047c125242501be00081e1056e09ac03782e505b20dac53c8f010b02164c882406f856e09ac128808f0372078412b8a79113e01bc696408f800206e412882571412227c50e8d2d21a60e6c17e82e10291022e00086090b021a2c859922e80e732846518317194d01c60a681b880df00043048515267a2b6a036cd8b1b2a11746c9406984ae36840cf8dae80cf0b84705406381d607da02fc0010c561824100405b939a268c4798af516e1011e0008653246a4904027400180020c0c12b8001058231fa01bc05d00dd00c672b833a801708ac12340039d12024c25b84c102220b12000c0310156027c05a851d000200840188003008e0b1c188800b006d011e0188acb03de0c9c2c68c64806f0c140394001818610f431b8031013e08c42f885ff098200dc02d8fe10016168c0368e39253638141d79253000100de01880c3046213040cd809f0be2195c00180690d563e8c7468761059900c6061804705fe018c0188213038a12ac18d86d88063017c02382ff00c600c401b89a304fe047423984ab10f900de01b8047016a09342f882ff060a0c6c25584730722425c3b785b1075e168c7e7405f808e00dc0318031139a0b3c114831b08e60cac24a404b804205340d682c500be091a023c063008e012a02fc0a320ad011e02380b480970af41aa4047960a044a01bc067006e177c2f0804700e2012c02f407185c602d42d18307206e196c07481ec80bf0934023800b00be030c18d80f080bf011c03180d5028d00de023800b00c602d402f822d006d017e2d183070462017c09b80c3049a4c5c2398a48806f011c00582e300c602d4033803700020c9c0f7858d1762397c09980e9011e16b4582836f041205f408a403780ce011c00582e300c602d428a85af0cb60df405f81f9020206cc0148637206e00dc16a8619013e017c20c92b30be22f7a033c04700c6012c1668067013e0934118813d0c6a01c2033c00b0002027c03689e10461018e03181090b5604242d68109016a019c15680211c520304193808a80cf168c0d3832700cd069e04f8001060a4a6a084c10903d210bc0d341e982120c020d3c1a703d2069c19381a70212008405a8e290182022a0f4c2ff01ea0c9c0f78da8834f042405a8515085e0c040d38ba306a20e0c0f482ff01ea21ba0f4c021235a017485e82c4834f0424180842f034e02d428a860d06f614ec81e8dfb052243e45b78e14834f042405a842f0a2a14fc243935f04d10426084837d02fa069a0d9c021195e)) (q (ReplayFast.packedGroup 6 0x50c134429f8b5e161a079cc97030a3332037c39f073203ca003c00700dd001600380048317001c8904069800e01a2000c18b000107ce00381f28443001c11040dd81ba000214ec0071aa9074600381d08383001c0e042998716000214ac0070fe10a3e14e80008247048c000414b82960002145c36b00010a2600388ba850f001c77b4285800e33ca140c0071f6509fe00391e081c3001c070427d800e2c5a13cc661000102f600380bc84ef001c68b4043808600020a2c007028909d6003897883bf001c0ef427387e6000206bc001000e035a138c0071b59099e0038db084c7001c8e6425f800e2fc212ec0070e09096e003882a84af1f5c0004255978e0002129c68b0001093e003880e849b001c4b7424593720002121c00721ad08f600390b68473001c1764237800e4e4a11ac00711a108c60038d08845b001c9804229800e379a112c0072531088e93d800084372164000421798ae000210ac0071f39084e00389c28423001c7a5420d800e1e8a0fcc0071aa107d6003914283db3a0400041eb800e23520f4c0071199078691a8000802b001c00a41dd800e3dca0edc007214907668c7800083af001c8c641c7800e438a0e2c0072111070e8458000837f38dc00041bb979200020dcc841000106de26f8000836b2e6c00041b39cb600020d6c0071d4906ae7368000834f18c4000419f800e0ba20cdc62b00010616312800082fb194c000417b8c4200020bac61f000105ce30e800082cf186c00041578c1600020a9c60900010526003893e828f001c584413d800e0c4a09bc007061d04ce0038b0e824f001c12e411f800e0c3208ec0070369046e00381b8822f001c4964115800e293a089c5810001043e00382568213001c4b141038c520002080c62f000103be0038b1481d7188c00040e98c4e0002048c1d90121039e00382b681bf001c70340db800e276a06ac64707ed01c6003807081a7008408b838c819b00bc123840f24e101de1f68238801701ac03d842f00ee03d40054077800e0c6c4938bbb1772384c00584b90956276c03b8b4c8187001c111800080f3025c0438099081201e2060cf8b203e0cea030c00108da213a020c84f000100c67c180308017001c0058257028a0104010803700c231fc00080070172114c24286290372235462740b9800e000415b8dad037a11441be813f140205cc217820080c300040038257028a01040108c570372235461e400b808201841c68021016e288c07380c7001501860008007090a06e446a8b2303de35e43148d7c80830004020838d00c22c8c0f780b90c52316205cc04100c207bc5918c6480c30004003838d004202ec01b814504ae31fc310862900c20aea020c001004202e4242804108a63e0c05fc00700021214010845302e6001c0008a11004200dc17e8c99197636b41708061145631842c08b22817302d406c80b9000e01ec0d189e6817301ac08786850d72275435589aa816b001c09340ab800e07bc591814504ae367a04fc0010a2e16ac32986610e021e4c0ee8bb724f5024e242800080f7001c000806b00f6095c091407b800e2c4c128898e80ef169c3e7406b85fa04145b8405d800e34240c38fb680970a441b340418002001c329850507121422019c31f111900260f78c5900d6326a003c0010066002400386290c420ad4025804101f603f40118095012e08247b88f8480830004019804b0012001c3148621056a112c020815700ba06dc0df90991f090176000804b0012001c314805388a225b2019c0331e6e0004004804b0896001c3108033011218a415a8095041e0184020815700ed00ce000804b02ae0174638867b0002012c638846f0002001c15a800901fa012c75b86290c421144225804102ae11b44b68053057600ca02ec001000e0ad4004804b0c521884225804102ae1e5490e805d00c201de33881ea80c33f5c72c923880bb0004003804102ae06ec19f85ab000200240038629189e01040ab8076800f0174000800710a50176000804b00ba01040ab911d1f7e161c0f78d8911a6369a02ec0010012012c2258c9d0c3a001c2c3853106f60e0c2f5807b233a01740308037099e302203dc0010096002464e80070b0e14ec30e844b02ae48740498e1900f6247a049c0010012012c64e861d000e161c298924708a23cdc1a181aa80f70c6c64b404b800201ec05d804b000e0024314804102ae03d404981a11cae0e741cd8097004a493460440938002055c0208fbf00020024025862900f6001c049809f13a2116204fc0010096055c03d80070caa027a049c0010096001c03d81570caa024c04fc587085e20c47b240938002012c003800904fa18a402081570caa07bc3e0842f1eca4b0417183451d8226f203dc0010082055c004807b0096001c869839b0c523efc0d0407b8002002402580070082434c1cd862902ae068403d8587085e16bc63892c1165101ee0008009009618a4003804121a60e6c0d080010012113402580070082055c2c3842f00f60a1a03ccedf0675012e00080090096188464e406b964612ec53c404b8002055c02090ed0f8a012c171833900d610bc17a807880f700ec0774079989e01de0f788d318c901ae0358057012e395c209833b1f8a006a025c00121da0104550807700ae395c32684130676025c025801b01be116203bc001245a) (ReplayFast.packedGroup 6 0x207c0d28af7184900a60128c970052191412980c280530064004815701360aac13681d9034a49841548091038a325c01291a51e6e022c0ce88a11c3200a417c82d08137026c0124091804a0064004809103120aa404dc5611939024601280190012055c64e85570ac237ca026c01902ae2632004c02500320014067842f03964b2c048813d0c8603ac0fa80ed040e03bc2f2800902da06e2004c0cf004a00640768207012207d432281cb259604f400282770816026c056838f02ca01340a58009024903be00c8bdd049d03b601280cf012219140e592cb027a0064644818f0499033e64e80cf004903463598018819f044c0d840c38636030a048c42f03964b2c910813c804f036c0f489fc804b04a400c815720b216ac28b936702fe1acc5fa80130256068496581cb01da04f41224019803203f4002802501264b2a012c01901f632740678005227605cc2f58c970a3a006407d802501fa025c64e8e63000a033c89d81730bd6161c298813a80330064013803b8122094a013c0270076030e0f78a7918b100ee01380d10076094418d8c97258231fa01dc0270636325c0e592cb2582030c068803b000a097c0d18d81193a03ac910811f14ce4ba448840d1804e03440a4831b192e4b040f98c7e81a343bc06d4091826e001200cc03b004e03bc2178c970122319c124841b1fba006406840ef807600140779221026f03ac64e40ef826e084c64740d1992e0c6c11c8de0812301d4061831b043a2d6201dc0d1000a009c08d8091010a021c107839d01de11440b781a100c24b041068e19193a00ec299817302e103be013811b23ad024606880270236475c002811b21a61144048839b0342018421b840b01dd034600280270236034404591d70eb205bc7a28e19041a01820b7c0050236434c22887591cc6068403092c11c320832068c0270236475c048c005037a114410480850132193421b81a0804f024c002c10f004e024400284f902de48ec56a4005821e03440028c7f050a0b84080c22112450016048810f01a2066400282851b8d001604880d1033237bc6f6817d020217840b7800508be13046a99039005d02460688090834f076407c416f84aa043c01340ef93fe0a52068c10f01a10016087800501a3054c080817d004d0016493800501de094463f4005800a06ac0134005800a0344125906f2436161a068c005041e09540134005924e319c0fd802704aa2af400282e10286371a013c0d1004e02460488c96804f32640cc842f004e0df4094c587193903460a981010c86069c068855f02da325c07bcd0518fd034664c80f7192e4b2c7dc8c93193631fc22e828481870b442178c96815305f428440918152024475b8c92815332640688c9081230c7c64c402799260c5c6484023994a329c18f8ca2803f02a40438083004e008c00880c3073e024400f86430c8e16ac2d683e101a60e14926804710fe09a200fc091044e004400f80231ec6030c1384123990206bc09140ff82fa05ba07bc31f1925024606180910402009c09481dd0152020c01180f901ee236413983e7273903de07f8027003e00440ab919d03360acc3218e0c81230044013801f01ee46740ab80c30152020c01181cf02fa086c0ee804f0566008404841cf84ce030c2c385af2562073c008801f00463fb4138c08524b9099e07b8011003e008c043802701860e7c217826911b23fb48ce81570152020c99e81e0847f011c21740f7810602a407b80ff81ce2b52061c0ff040e0044013801f233a020c01180c301f230ca061c0ff040e030c08981dd03de08fa0f0d1a5002d06be18b8c8281ff030c01181530152020c07f81af01ce04020d7c18515a9030e04380270186032e73185208153009c0438e630151031618d807a815302c405482010152069c29080e6815302a40588269010e020c065853b0a6e4ac40f08223035e03120f0c011003e008c7f680b104d2021c0428f5503c20e341628fc7044e2e4a0f0c7290fb5045e66580f3997a0c7c66840cb8152161a057c4b9098201ea054c0b104d202a40578085004e008c00f801102a6044c1c280c908aa38a472c90991ffa0364133803300be0c6c2d681b5123d032622780d6806732140198ebe818b3edc0de838c80bf325c1388bf700be03cc0f080c9018a066c06580e7089e32c4149826b04c2081492882a704f2043c08b40cb992e2fdc0f080e704e2017c07980c90336031422792511c5200f413c80cb22ce09ec2ac8f71011a2b5a13dc1e10a3a06ea065c259031a179c14881ba818b325c138819b04f209a422982ad0abe159c72b80cb00424acc04b81db04f61f4c9268035018a0fc4106823503d602f447489e084f7325c138819b04d2159c2af84532566026404b80e712420d5c09e808d04f2039491481ef1a0d0846148856a83c303241508bf7192e09c407980c9033607842c3411780be0abc4938211022e268c4958b691261084613d86b71c56249c48d891f042219420f0c19b089e039c01e853106f617ac82c919c8193325c0818ccc80bf024c64b8bf700be039c0be82710446078496982ad089e38a4064856e80bf017c64b42af87b60f3462f405f82fa050c02f81e104d209c42c3803d248e14c40da815b02e1032601e81530bce032413582910cfa46e47e38f74855b09a42298413105d0a9e29d81308543))) (q (q (ReplayFast.packedGroup 6 0x114c0108c4f01ea07bc14e80068017002c0be80030c8641d401c916706fe113c27a804d00e200e400190290016113c0ce817d1d6e08049658fb918ca0a74036400b82fa000c32190750072459c0389029071a116c22a80f504661794222800b04024b2c13983e90102493400d400b80e20134824400780e201a2001c07102fa00e4001800b000e03d41c68f2f00f9001e001800700de0bf4024406f82fa013401c84bd0982208c010838d058a0cec22980b70ece031c1ae919d02320304087818b0059012603880391c2d002e0be81db00dd001e0be80390015000e001800701b616940be892716e22d3453b84210219001e06d80030b4a17bc0be8635000e268c4988a63034609442588421013a0a0c5d087490e8e22bc52086e70e4e09ac19083b10091001e06d800302fa001c661897e800f036c31a80030bde068c0858971020a122a001c00702fa000c06d8b4916ea29c45b68cf1130212c431a85f10346480a003c07102fa190c01c91ed085e038481582010a4209a44318a00800705f40478473134604cc4c58db5171617c412886350006273406690011c7a041c17580070f11023e01c80ab02fa18d40478133022a051c25e85f112f5023e0be808f126a268c5348251097a12c4281408f82fa023c50d40cd96ae23ac25680b4811f17c431a817d03462da425e848b15c625dc13582510a0612ac4758021024a033404740e180e205f4321803923da10bc1009159040606dc2138a0080df05f401c80131eaa1da4037803b00ad01de03b915281bb41bc2d04005a4a2001206bc2110009001e0038004817302e400240d584320012068c28f0009033e1458004819734c400240c98b6e0012061cef30009026e0e4800481230a6c002408b85260012038c185000901760bd800480a305d4002404d82ce0012021c103000900fe14b8004807303a4002402f807a00e4017837d007e056c00980430096080421884d10035012e0028185221d010e0028013058a16ac7288649030a080201fc005002608c41a6820102ea04fa01cc14d174900be0098039005d00ee11180af022d00e601c844f002602c41ee8e51045a00ec1234039889e004c77c8a23029a091c01c84310077161c00d4039802600be2c38200802700140a9801302060614089802f0076012c0bb803f0072036409f82591df2113c0c6924500be039c0ad814d04c20a4412381bb0c9218dc3c085a300660b4403a80431d2a24ba01cc0050026044c01d804b11b205dc081845500724caa025c0050026040c017845304d2110c002802f002606140818f811cc614140ed403b800a00bc00981850206459c00c804d1dae00ec025814d01c6039402881ff04d1014600281850c92040c8b3815307c6113c71482470142398407080891f6e088a025c0050026061401d8649020600bc0a9811b04460174156812f00420f8c123403b800a004c0818185009a00bc00c8ed722ce191c06a8c951eba113c27a402f800a039c0028013020600bc8b38e3f1ca200ec22d86ef20b6048c14282fd08c900ee002801304be00bc058818502a60fa41f3837f0076032432486ef24a2056c14391fd02e100be0028013020602c472881851e4a10bc1a683a92482023407382291dea2a540dd925106d2131406b402d9b4a2f8c5e692ea8027014413b82990236054c009864705ca00b48f8800505320064009802d005e086408d815d0e2a035c2b4402f82a63e12016c00500320a64028811b00260b941318715048609fc0a8864703b6054c202804b00e2022c159835725764674016802f1f2a47dc5da408b83b6060c7c84071800a0a6408d80130e2a057400c80d70421012e002801902a6012c0384013800a00640a9801300e20a441b38361001101c628f829903b6054c2bd8f551ee20d941b1845900e20cea009c299023607140a980910026491481e40138532046c0488019013609ac04580128137006414c811b03b6098c11e8e6323fd004e0a9851d01ae004a048c00500320a44028829903b6054c9448009089615ba045c15904ea071a03bc4bb26f501c6038801a80a3014400c4057871a01c4162405182ae066c0be811b03ea076c02887ed22ce032a028c157033605f40ed8f55023607d454a825f0c8a014403882c500ae0de472b801a80af00140ab933d1ee20862028c45b08aa44c40a780d6809b116c22a837f01ae01dc68f40398072035a01dc0d7042d00a60e985c300a90096002810302ae3ef415d905905490066073800480130014134810300ad001600c8257000a00640128157005200242f291a5012e4b2c04d402981a200260148009023600640ab803b187e08d405e81e7033a316201dc0090236083461f402980760092002c009004a3274089811b000a475c3ac8c5911a60182004c00900320094014804d01224b2c028808b0ab60374322824c812300640ab8091012e06240c882c5013649842bf8e571811026e002801902ae0a8c9448c9d0342112c2b2409180a2022c2ad8c9c811700640ab91a480a3069c00c404d804a00140048029009a09dc64b825d01ed013600c8ff323ae327400c8157000a044c0988061053a3162014c0290116009400c8009009a102c0ab8005086e10bc96582770a3a02b438585ad00a247240b28451026a08ac1fa408b8052002401280190c8a0b9406e8561085e) (ReplayFast.packedGroup 6 0xe40098f8d016200ec0168287042a08941ab820b0022067c3e99247050100b600c8157001e17a48e18039007606a410d800b1f1a004c021810f008a00b40a2810109820bf40334045808600e40098003003206cc007810f02ae17a48e1803b00160a1409184d1013d00ee12f800e807300e4021800b000600ec07a8047033e1c2a01dc00f0086000c28492cb0bca00640ab91a5004a268c2f8842f0072002c0cf86491eca168c0e840398032055c00785e923861794021800b004a000c018850900ae4b0496580af234a062c5f14031888a000c07a84091f6e064c795804701120d5c3f68207039a4ac40d940238086002c0078003004600e40fe91e30a124b2a011c0430006114c22a84d10092031c09a864907ce4902005c019001e055c01080790046010c020838d08a6394479782a70062002c01b824703e205540da804b07ce10cc01d81dd03ee31040a082ef017d00ee010804308a60e3400c8157054e3cbc01d81f6806f008402180b708a600dc0ab835d07ba467498280d2807700840218453071a07c40aa804b03f1008e00c800f004a055c0f6807b008a008c16287670076468406d403b858a04440ab81ed139a0bbc1b980d900d5008e00c815703da4214007c01902ae000c00780210076001c011819b008a0024228804d12da1d9c0c890f3048d0136001815703360024228806f058901160108e5700da0cea011c0250076001c03d801913462734007802102ae010c1c6845301b20a9c018805f0002029402081ad1e5e008c17782f701b6042417e81f7182e32ec0f181e500b20cdc02240418042010c05b8453071a000c162833b174a05541ae804b0c920f8c069403b801e00ec021803f071900ee00c8157000607b40cd826301be01a2007c01902ae013400781ed0081003e0308019001e004c021803f0286115401d85e5088a061c07c8fb70512105c207805a80c3006400780130006015c049850525a600fc10d8fb708aa0a2420b840f0bca016e06e835680af0094504404d804a12dc11180af1411003e0128007009a003c057805380b6036a007c007009a003c07a8c4c809b001c07a80250032055c50480af009a335c021845304d217a40a192890ace025c1448178809b001c00c8025141203d40ab804d008600ec0a185591ee20d6c2b3808d012e0a2403891a506ae47cc8d6404d80320094003807b139a055c001819b08a2010405780db05de032a020c0f519ad003e00c8025134617c44e6826501ea01ec0ab8003004e0834057800f0082066c0e1804d00a60a541708e0e80a7055c06a856e809b11b421e85ff0c6e055c1c38f711d6e035c23484150aee1d34383404186de009c07a8003008600ec5d982790e9e08d2007c01902ae335c02187d30076114c5d9864d001e17a42b3809705123c32012c4d9009a0104021805301ea009402b80651b2a0c6c030406589b202bc25d80db15d629dc0af88f680c312ac26c8027017a07ac2f8839101e216c42d985a31f9e0a5202bc4d901ea010c23683af189e009c0f5843d241e4612012c0410086013426c802500c210bc54581ef053a3192012c04109b2014c07a8043004a015c06c845100be01942108a8907e201dc66b405780ae009400c804109b2014c07a804316660e6c73180970512006c038c767026a15cc1378c3280af0104021800908a2013401284d900a601bc07a801a804b00640208043009a395c004845100de11440b08025173d014e0208043009a015c03882c506761d9c72b8053001101c602b80210082010c02684d900da0024228807109b2015c0208043009a0084036800908a2103c26a819112d901c6123806f8ece25b2036c4131cae217a02bc4d9210a0b1426c806b018e015c965812c80d70cec80e80ba80af0cec16284d9000605548b8842e8083013426c80030082041402b8021071a114c05b800b0cf60b1432481551749015e26c80f5189633440d180af01b5010608280190006055c0cd804d00d602640438097051201b4037805704f2010409385670ab23afc8d28357033901be00c804d00d6025c001815703361364010838d08a6036415382b10062017c00084e3022e103c123804900960a740fb406d924e01b41c680d90636017a036c4d901ea01ba035c06b00d901be25d8cd080db000c0ab819b09b2008401b838d08a602dc06c803100be000427180f324e2028c42f8f2f06ba46741598005013501ae00181570336015c0208567040a08ea020c4d901ea010202bc4d901ea050c020c03b01b6068c020404d89b2004c0ed8f55073a013402b806d022e12ec03580c5199101b626c825e809b136400c804d124e097c021811b0026076c1ce827f02ae0024228844b0486026c12e8671054a0672026c04308da136400c81db1eaa098c0cb804d097a01a421e849309d604441d7801a80d3010c08d801304fe055c0018021058a0cec04d871f029a05440a78edd056602ec13e86490bce366c1f1867105a23332026c4d90026010c50685b304b63362024c0c702aa4a2a01fc013028600bc00440398302478a005c4091f7244f442f40078006024c2864003803201c40be80390006004c12f82008007000c00380db00e205f401c807d01a2313c01f808b0ece0414013921306a632a2003c0db00e205f401c806b24de01ea001c00300e200e4814817d0016)) (q (ReplayFast.packedGroup 5 0x66c226800b05ca08f44b640018086000c00c800d000a000400f8007002602c4004803f26560e0c0d940078086001400080830016000c00780070562414402080110012114c43f92c1088a3b64091842f25620a1403181f7015e0a746c8401180320014000800f0086007c006800b04d60144227803d06c2466c00a400f80860014000808300a211542f281e0800b002c00c826b008601440a185632512004c222809701f2005c0058043028600641358563088a0144944809701f23d1400991c3040a0364014805e80030064021800b0006000479c8005001e038c07280110012114c43f8021006202a2008c00d001600641358051089e14dc08c829f04b1003e00582e500063ce400c826b0086014422d816906c214dc1f68b00800b002c00180011e72010c0098005248e116a002c00b05ca006400980cf06620bac0018f390b46010c017803f024610640a2874302010006005801904d6014400781bd0002004c143811d042a060c8f54001801e010c001800114b20ac4737803d25960022000c00f01b2003400c800b000a004400e800900020dbc22780b9017a083411a81bf0a1e201200ec0050022003c0de800d002a113c7108035085e16b44de4015808602dc00c8453001606fc298805104d602cc006800309ea06ca008c0190086000c11b8229009e04bc0108037048d00162c4800f037a0034005801904d60144021809502d60c2c159820b06b20014093844f1c4200240918073005600d492084e7045e0f14142814500aa0bf45ed85b50cd5003e021800f002206043b380168023002c00c800f0616025413580510022004c0c18b5105650046021845b001600640078eb9001a025c596905308aa11141c68003002202440e092cb00860004019820c8023002c0068019012e2cb4185826b008601440018195056603d40ea823704664902007c04308aa111407c800e801b002c021801d00fe022400a80f9001a003e08e8016800f010c028800b00060214041808701fe3edc0108453005e001c12080ad1e720494214400b8032055c00881ed0016046c016400b80320094007801102ae002c0f680f500ae02bc01c81ef14f236ba01cca8b085d00b600c8025001e004401c86b702ae07b403d89a3139a002c029843d0bfe1974287802d0d3610ba01cc15703da087c1d980d90aa210ba016c15703da268c0f78a791afa08d4146820c804703d46278027015e335a008c0430022114c0078455005e002c011801900063a7c01680e30852010c2298455005e08fc0218453016e055c001869903660284044804f20e900b60ab813f033e0f9c32440118086002c00c800f0006) (q (ReplayFast.packedGroup 3 0xb5c93e4009802600340038001001600440048c4f08a203d466b80af12da009c06180c90ece484a008c00b000621fc0084013801a0014000800b000602dc22a820101ea004c43f8ba480270034002800108a6080480e801a801b0034008c0070002003e0ef8c4e801b02d40054007800a002c0018013000e0b94006809303b621fc1ce800908a2003c09c812503ad003e003800b00060034049887f03b600041c08cd7244201dc03a8ccc801b00140064007800a001c006c453005e1152003c09302350016000800b000617842f481c303da0014009811b106a21fc0044005800217840f68021004600042f081ed0006) (ReplayFast.packedGroup 2 0xc000800902a607b4003800e8007001c00582e5000a058c07180030015001600581210007000c13580188007000c004800102a6066c00582e503da07140038005014e114459a811880130024000829880130004005800d0026017400488351cae0e6c82a8f890036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29173 : (runProg 6 (evenMask 217) (s29173,get4 s29173 0) p29173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h22 h28 h30 h52 h56 h64 h68 h76 h84 h86 h90 h100 h106 h107 h110 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29173 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4310 u90 90) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z942,(R (R Z5263 u22 22) u86 86),Z942,Z942⟩,⟨(R u7 Z1995 7),(R (R Z6749 u4 4) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),(R Z7792 u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4910 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,(R (R Z5396 u90 90) u127 127),Z1341,Z1341⟩,⟨(R u12 Z2262 12),(R (R Z6831 u4 4) u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3390⟩,⟨⟨(R u12 Z547 12),(R Z5035 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1581,(R Z5592 u100 100),Z1581,Z1581⟩,⟨Z2499,Z6978,Z2499,Z2499⟩,Z3677⟩,⟨⟨(R u71 Z733 71),(R (R Z5159 u84 84) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1757,Z5823,Z1757,Z1757⟩,⟨Z2694,(R Z7434 u28 28),Z2694,Z2694⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4391,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5297 u22 22) u86 86) u127 127),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u56 Z2044 56),(R (R Z6766 u4 4) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3107⟩,⟨⟨(R u7 Z338 7),(R (R Z4931 u22 22) u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,(R Z5448 u100 100),Z1378,Z1378⟩,⟨Z2339,(R (R Z6848 u4 4) u68 68),Z2339,Z2339⟩,Z3501⟩,⟨⟨Z631,(R (R (R Z5067 u22 22) u84 84) u86 86),Z631,Z631⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5672 u100 100) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2548 121),Z7044,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3758⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5200 u22 22) u86 86) u90 90),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1819,(R (R Z6015 u4 4) u68 68),Z1819,Z1819⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7520 u52 52),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4527,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1165 71),(R (R Z5331 u90 90) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z6784 u4 4) u68 68),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u1 Z401 1),Z4959,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5482,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2413,(R (R Z6868 u4 4) u68 68),Z2413,Z2413⟩,Z3570⟩,⟨⟨Z663,(R (R Z5090 u84 84) u100 100),Z663,Z663⟩,⟨Z1651,(R (R Z5701 u100 100) u127 127),Z1651,Z1651⟩,⟨(R Z2608 u122 122),Z7211,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3828⟩,⟨⟨Z811,(R (R (R Z5221 u22 22) u86 86) u127 127),Z811,Z811⟩,⟨(R u117 Z1914 117),(R (R Z6714 u4 4) u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2882 56),(R Z7649 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R (R Z4197 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4619 u107 107) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1235,Z1235⟩,⟨Z2198,(R (R Z6802 u4 4) u68 68),Z2198,Z2198⟩,Z3333⟩,⟨⟨(R u12 Z454 12),(R Z4997 u100 100),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1499 u125 125),Z5535,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2461,Z6913,Z2461,Z2461⟩,Z3616⟩,⟨⟨(R Z700 u110 110),(R Z5119 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1695 65),Z5741,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,Z7278,Z2646,Z2646⟩,Z3866⟩,⟨⟨Z864,(R (R Z5241 u22 22) u86 86),Z864,Z864⟩,⟨Z1954,(R (R Z6732 u4 4) u68 68),Z1954,Z1954⟩,⟨(R u121 Z2956 121),(R Z7736 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4228 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4327,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5278 u22 22) u86 86) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z6753 u4 4) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),(R Z7825 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4916 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R (R Z5407 u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,(R (R Z6836 u4 4) u68 68),Z2295,Z2295⟩,Z3437⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5041 u127 127),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1590,Z5602,Z1590,Z1590⟩,⟨(R Z2503 u110 110),(R Z6996 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3719⟩,⟨⟨(R u71 Z742 71),(R (R Z5171 u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1767,Z5841,Z1767,Z1767⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R Z7451 u28 28) u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4424 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R (R Z5305 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2052,(R (R Z6771 u4 4) u68 68),Z2052,Z2052⟩,Z3117⟩,⟨⟨(R u71 Z362 71),(R Z4939 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1388,(R Z5455 u107 107),Z1388,Z1388⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z6854 u4 4) u52 52) u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3512⟩,⟨⟨Z641,(R (R Z5073 u84 84) u90 90),Z641,Z641⟩,⟨Z1635,(R (R (R Z5679 u100 100) u107 107) u127 127),Z1635,Z1635⟩,⟨(R Z2581 u52 52),(R Z7058 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3763⟩,⟨⟨Z788,(R (R (R Z5206 u22 22) u86 86) u90 90),Z788,Z788⟩,⟨(R Z1839 u52 52),Z6247,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 Z2789 62),Z7558,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4095⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4546,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5339 u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R (R Z6788 u4 4) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z421 65),Z4977,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),Z5489,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2429,(R (R Z6874 u4 4) u68 68),Z2429,Z2429⟩,Z3579⟩,⟨⟨(R Z675 u30 30),(R Z5096 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1655,(R Z5719 u107 107),Z1655,Z1655⟩,⟨Z2613,Z7235,Z2613,Z2613⟩,Z3832⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5226 u22 22) u86 86) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1926,(R (R Z6718 u4 4) u68 68),Z1926,Z1926⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7691 u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,(R (R (R Z4206 u22 22) u86 86) u100 100)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4648 u127 127),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u57 Z1248 57),(R Z5367 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R (R Z6810 u4 4) u68 68),Z2210,Z2210⟩,Z3341⟩,⟨⟨Z493,Z5005,Z493,Z493⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5557 u107 107),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2475 u64 64),Z6925,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3620⟩,⟨⟨(R Z704 u110 110),(R (R Z5127 u84 84) u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1703 65),(R Z5794 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z7302,Z2652,Z2652⟩,Z3875⟩,⟨⟨(R Z885 u22 22),(R (R (R Z5247 u22 22) u86 86) u100 100),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1963,(R (R Z6736 u4 4) u68 68),Z1963,Z1963⟩,⟨(R u121 Z2963 121),(R Z7742 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4248 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4343,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R (R (R (R Z5284 u22 22) u86 86) u107 107) u127 127),Z969,Z969⟩,⟨(R u71 Z2019 71),(R (R Z6757 u4 4) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R Z7832 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4922 u22 22) u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1369,Z5420,Z1369,Z1369⟩,⟨Z2316,(R (R (R Z6840 u4 4) u28 28) u68 68),Z2316,Z2316⟩,Z3454⟩,⟨⟨Z599,(R (R (R Z5058 u22 22) u84 84) u86 86),Z599,Z599⟩,⟨(R Z1602 u127 127),Z5633,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2509 57),(R Z7020 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩,⟨⟨(R u71 Z749 71),(R (R Z5182 u84 84) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,Z5855,Z1773,Z1773⟩,⟨(R u117 Z2749 117),Z7483,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R Z4055 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4486 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R Z5316 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),(R (R Z6775 u4 4) u68 68),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u71 Z369 71),(R Z4944 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1392,Z5462,Z1392,Z1392⟩,⟨(R u62 Z2362 62),(R (R Z6859 u4 4) u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3524⟩,⟨⟨Z649,(R (R (R Z5079 u84 84) u90 90) u107 107),Z649,Z649⟩,⟨Z1640,(R Z5685 u100 100),Z1640,Z1640⟩,⟨Z2589,Z7088,Z2589,Z2589⟩,Z3780⟩,⟨⟨Z800,(R (R (R Z5210 u22 22) u86 86) u100 100),Z800,Z800⟩,⟨Z1893,(R Z6395 u52 52),Z1893,Z1893⟩,⟨Z2825,(R Z7593 u28 28),Z2825,Z2825⟩,(R (R (R Z4123 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨Z194,(R Z4591 u107 107),Z194,Z194⟩,⟨(R u56 Z1200 56),(R Z5347 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u106 Z2177 106),(R (R Z6792 u4 4) u68 68),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z428 65),Z4985,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,(R Z5509 u100 100),Z1484,Z1484⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6878 u4 4) u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3594⟩,⟨⟨Z681,(R (R Z5103 u84 84) u100 100),Z681,Z681⟩,⟨(R u1 Z1663 1),Z5726,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2633,Z7245,Z2633,Z2633⟩,Z3854⟩,⟨⟨(R u65 Z845 65),(R (R Z5230 u22 22) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R (R Z6722 u4 4) u68 68),Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z7698,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4211 u22 22) u86 86)⟩⟩,⟨⟨⟨Z291,Z4687,Z291,Z291⟩,⟨(R u121 Z1279 121),(R (R Z5384 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,(R (R Z6815 u4 4) u68 68),Z2248,Z2248⟩,Z3376⟩,⟨⟨(R u12 Z500 12),(R Z5021 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1560,(R Z5565 u127 127),Z1560,Z1560⟩,⟨Z2485,(R Z6936 u28 28),Z2485,Z2485⟩,Z3654⟩,⟨⟨(R u7 Z713 7),(R (R Z5139 u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1718,(R (R Z5801 u107 107) u127 127),Z1718,Z1718⟩,⟨Z2658,(R Z7353 u28 28),Z2658,Z2658⟩,Z3879⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5252 u22 22) u86 86) u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1972 u110 110),(R (R Z6740 u4 4) u68 68),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7752 u28 28) u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4375 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z5291 u22 22) u86 86) u127 127),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨Z2030,(R (R Z6761 u4 4) u68 68),Z2030,Z2030⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7851 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4926 u22 22) u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1374,(R Z5442 u127 127),Z1374,Z1374⟩,⟨Z2321,(R (R (R Z6844 u4 4) u28 28) u68 68),Z2321,Z2321⟩,Z3470⟩,⟨⟨Z625,(R (R (R Z5062 u22 22) u84 84) u86 86),Z625,Z625⟩,⟨Z1606,(R Z5655 u100 100),Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z7037,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3741⟩,⟨⟨(R u12 Z759 12),(R (R (R Z5195 u22 22) u86 86) u90 90),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1814 u100 100),(R (R (R Z5991 u4 4) u28 28) u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7514,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4519 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R Z5322 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z6779 u4 4) u68 68),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u1 Z389 1),(R Z4954 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5475 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2402,(R (R Z6864 u4 4) u68 68),Z2402,Z2402⟩,Z3564⟩,⟨⟨Z653,(R (R Z5086 u84 84) u90 90),Z653,Z653⟩,⟨Z1644,(R Z5691 u100 100),Z1644,Z1644⟩,⟨Z2599,Z7154,Z2599,Z2599⟩,Z3789⟩,⟨⟨(R Z807 u76 76),(R (R Z5215 u22 22) u86 86),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u117 Z1903 117),Z6673,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2863 117),(R Z7630 u52 52),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R (R (R Z4191 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4596 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z5356 u90 90) u100 100),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R Z6796 u4 4) u28 28) u68 68),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z440,(R (R Z4993 u100 100) u107 107),Z440,Z440⟩,⟨(R Z1495 u125 125),(R Z5527 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2454,(R (R (R Z6883 u4 4) u52 52) u68 68),Z2454,Z2454⟩,Z3611⟩,⟨⟨Z689,(R Z5109 u84 84),Z689,Z689⟩,⟨(R u1 Z1678 1),Z5733,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2642,(R Z7254 u28 28),Z2642,Z2642⟩,Z3861⟩,⟨⟨(R u65 Z853 65),(R (R Z5236 u22 22) u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1948,(R (R Z6726 u4 4) u68 68),Z1948,Z1948⟩,⟨(R u57 Z2946 57),Z7729,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4223 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z297 u86 86),(R Z4906 u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5390 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u12 Z2252 12),(R (R Z6822 u4 4) u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3384⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5029,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1571,(R Z5586 u127 127),Z1571,Z1571⟩,⟨Z2489,(R Z6949 u28 28),Z2489,Z2489⟩,Z3666⟩,⟨⟨(R u7 Z720 7),(R Z5143 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R (R Z5816 u107 107) u127 127),Z1744,Z1744⟩,⟨Z2662,(R Z7401 u28 28),Z2662,Z2662⟩,Z3883⟩,⟨⟨Z917,(R (R (R Z5259 u22 22) u86 86) u107 107),Z917,Z917⟩,⟨(R u7 Z1981 7),(R (R Z6744 u4 4) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R Z7760 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4280 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4315,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R (R Z5266 u22 22) u86 86),Z943,Z943⟩,⟨(R u7 Z1997 7),(R (R Z6750 u4 4) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z7801 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4913 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1355,(R Z5401 u90 90),Z1355,Z1355⟩,⟨(R Z2263 u42 42),(R (R Z6832 u4 4) u68 68),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3425⟩,⟨⟨(R u12 Z550 12),Z5036,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1582,(R Z5593 u100 100),Z1582,Z1582⟩,⟨Z2500,(R Z6980 u52 52),Z2500,Z2500⟩,Z3696⟩,⟨⟨(R u71 Z736 71),(R (R Z5163 u84 84) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 Z1758 106),Z5826,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7440,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R (R Z3907 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4392,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R (R Z5298 u22 22) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u56 Z2047 56),(R (R Z6767 u4 4) u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3114⟩,⟨⟨(R u7 Z342 7),(R (R Z4932 u22 22) u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1381,(R Z5449 u100 100),Z1381,Z1381⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6849 u4 4) u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3505⟩,⟨⟨Z632,(R (R (R Z5068 u22 22) u84 84) u86 86),Z632,Z632⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5673 u100 100) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7049,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3759⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5201 u22 22) u86 86) u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1820,(R (R (R Z6021 u4 4) u52 52) u68 68),Z1820,Z1820⟩,⟨Z2772,(R Z7526 u28 28),Z2772,Z2772⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨Z88,Z4528,Z88,Z88⟩,⟨(R u71 Z1167 71),(R Z5332 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6785 u4 4) u68 68),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z402 1),(R Z4967 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1447,Z5483,Z1447,Z1447⟩,⟨Z2417,(R (R Z6869 u4 4) u68 68),Z2417,Z2417⟩,Z3572⟩,⟨⟨Z665,(R Z5091 u84 84),Z665,Z665⟩,⟨Z1652,(R (R Z5707 u100 100) u127 127),Z1652,Z1652⟩,⟨(R Z2610 u122 122),Z7223,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3829⟩,⟨⟨(R u1 Z814 1),(R (R Z5222 u22 22) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R (R Z6715 u4 4) u68 68),Z1919,Z1919⟩,⟨(R u56 Z2888 56),(R (R Z7650 u28 28) u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4199 u22 22) u86 86)⟩⟩,⟨⟨⟨Z247,Z4624,Z247,Z247⟩,⟨(R u57 Z1239 57),(R (R Z5364 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R (R Z6803 u4 4) u68 68),Z2204,Z2204⟩,Z3335⟩,⟨⟨(R u106 Z473 106),(R Z5000 u100 100),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u126 Z1530 126),Z5536,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2463,Z6919,Z2463,Z2463⟩,Z3617⟩,⟨⟨(R Z701 u110 110),(R Z5120 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1698 65),(R Z5752 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,Z7283,Z2647,Z2647⟩,Z3868⟩,⟨⟨Z866,(R (R Z5242 u22 22) u86 86),Z866,Z866⟩,⟨Z1956,(R (R Z6733 u4 4) u68 68),Z1956,Z1956⟩,⟨(R u121 Z2957 121),(R Z7737 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4231 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4339,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5279 u22 22) u86 86) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2013 71),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3048 121),Z7827,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4919 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R Z5410 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2299,(R (R (R Z6837 u4 4) u52 52) u68 68),Z2299,Z2299⟩,Z3443⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R Z5046 u127 127),(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,⟨Z1591,Z5627,Z1591,Z1591⟩,⟨(R Z2504 u110 110),(R Z6997 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3722⟩,⟨⟨(R u71 Z745 71),(R Z5172 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1768,(R Z5842 u127 127),Z1768,Z1768⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7472 u52 52),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,(R Z3971 u127 127)⟩⟩,⟨⟨⟨Z35,(R Z4434 u107 107),Z35,Z35⟩,⟨(R u7 Z1132 7),(R (R (R Z5306 u22 22) u86 86) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,(R (R Z6772 u4 4) u68 68),Z2058,Z2058⟩,(R Z3118 u122 122)⟩,⟨⟨(R u71 Z363 71),(R (R Z4940 u90 90) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,Z5456,Z1389,Z1389⟩,⟨(R u62 Z2351 62),(R (R Z6856 u4 4) u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3517⟩,⟨⟨Z644,(R (R Z5074 u84 84) u90 90),Z644,Z644⟩,⟨Z1637,(R Z5680 u100 100),Z1637,Z1637⟩,⟨(R Z2582 u52 52),Z7062,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3775⟩,⟨⟨Z794,(R (R (R (R Z5207 u22 22) u86 86) u90 90) u127 127),Z794,Z794⟩,⟨(R (R Z1843 u4 4) u52 52),Z6271,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7559 u52 52),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z4096⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4548,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5340 u90 90) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u106 Z2164 106),(R (R Z6789 u4 4) u68 68),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3231⟩,⟨⟨(R u65 Z422 65),(R Z4979 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u30 30),(R Z5493 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2431,(R (R Z6875 u4 4) u68 68),Z2431,Z2431⟩,Z3589⟩,⟨⟨(R Z676 u30 30),(R Z5097 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1656,(R Z5723 u107 107),Z1656,Z1656⟩,⟨Z2626,(R Z7238 u28 28),Z2626,Z2626⟩,Z3833⟩,⟨⟨(R u1 Z827 1),(R (R Z5227 u22 22) u86 86),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1928,(R (R Z6719 u4 4) u68 68),Z1928,Z1928⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7693 u28 28),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,(R (R (R Z4207 u22 22) u86 86) u100 100)⟩⟩,⟨⟨⟨(R Z271 u22 22),Z4666,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u121 Z1274 121),(R (R Z5372 u90 90) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,(R (R Z6811 u4 4) u68 68),Z2212,Z2212⟩,Z3372⟩,⟨⟨(R u12 Z496 12),Z5006,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1553,(R (R Z5558 u107 107) u127 127),Z1553,Z1553⟩,⟨(R Z2477 u64 64),Z6926,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3641⟩,⟨⟨Z705,(R (R Z5132 u84 84) u100 100),Z705,Z705⟩,⟨(R u65 Z1704 65),(R (R Z5795 u107 107) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,Z7314,Z2655,Z2655⟩,Z3876⟩,⟨⟨(R Z887 u22 22),(R (R (R (R Z5249 u22 22) u86 86) u100 100) u107 107),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1966,(R (R Z6737 u4 4) u68 68),Z1966,Z1966⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7743 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R (R Z4251 u22 22) u86 86) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4344,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R (R Z5285 u22 22) u86 86),Z971,Z971⟩,⟨(R u71 Z2021 71),(R (R Z6758 u4 4) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7843,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4923 u22 22) u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1370,Z5424,Z1370,Z1370⟩,⟨Z2318,(R (R (R Z6841 u4 4) u28 28) u68 68),Z2318,Z2318⟩,Z3456⟩,⟨⟨Z609,(R (R (R Z5059 u22 22) u84 84) u86 86),Z609,Z609⟩,⟨(R Z1603 u127 127),(R Z5637 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2515 57),(R Z7025 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3735⟩,⟨⟨(R u71 Z751 71),(R (R Z5192 u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,(R Z5862 u127 127),Z1779,Z1779⟩,⟨(R u117 Z2755 117),(R Z7484 u52 52),(R u117 Z2755 117),(R u117 Z2755 117)⟩,(R (R Z4056 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4488 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R (R Z5318 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z6776 u4 4) u68 68),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u71 Z370 71),(R Z4945 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,(R Z5463 u127 127),Z1393,Z1393⟩,⟨(R u62 Z2364 62),(R (R Z6860 u4 4) u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3545⟩,⟨⟨Z650,(R (R Z5080 u84 84) u90 90),Z650,Z650⟩,⟨Z1641,(R (R Z5686 u100 100) u127 127),Z1641,Z1641⟩,⟨Z2590,Z7091,Z2590,Z2590⟩,Z3783⟩,⟨⟨Z804,(R (R Z5211 u22 22) u86 86),Z804,Z804⟩,⟨(R Z1897 u53 53),Z6471,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2830 56),(R Z7594 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4592 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 Z1202 56),(R (R Z5352 u90 90) u100 100),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z6793 u4 4) u68 68),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z430 65),Z4986,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,Z5514,Z1485,Z1485⟩,⟨(R Z2451 u127 127),(R (R (R Z6879 u4 4) u52 52) u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3595⟩,⟨⟨Z683,(R Z5104 u84 84),Z683,Z683⟩,⟨(R u1 Z1672 1),Z5727,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),(R Z7250 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3858⟩,⟨⟨(R u65 Z847 65),(R (R Z5233 u22 22) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1939,(R (R Z6723 u4 4) u68 68),Z1939,Z1939⟩,⟨(R u57 Z2942 57),Z7714,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z4218 u22 22) u86 86) u107 107)⟩⟩,⟨⟨⟨(R Z294 u86 86),(R Z4732 u127 127),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u121 Z1280 121),(R (R Z5385 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2249 12),(R (R (R Z6816 u4 4) u52 52) u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3378⟩,⟨⟨(R u12 Z503 12),(R Z5022 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1563,Z5566,Z1563,Z1563⟩,⟨Z2486,Z6942,Z2486,Z2486⟩,Z3656⟩,⟨⟨(R u7 Z714 7),(R Z5140 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,(R Z5805 u107 107),Z1724,Z1724⟩,⟨Z2659,(R Z7356 u28 28),Z2659,Z2659⟩,Z3880⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5253 u22 22) u86 86) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1974 u110 110),(R (R Z6741 u4 4) u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3018,(R Z7754 u28 28),Z3018,Z3018⟩,(R (R Z4267 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R Z5292 u22 22) u86 86),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u56 Z2036 56),(R (R (R Z6762 u4 4) u52 52) u68 68),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3104⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4928 u22 22) u86 86) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1375,(R Z5443 u100 100),Z1375,Z1375⟩,⟨Z2332,(R (R (R Z6845 u4 4) u28 28) u68 68),Z2332,Z2332⟩,Z3472⟩,⟨⟨Z626,(R (R (R (R Z5064 u22 22) u84 84) u86 86) u107 107),Z626,Z626⟩,⟨Z1614,(R Z5656 u100 100),Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z7038,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3750⟩,⟨⟨(R u12 Z770 12),(R (R (R (R Z5196 u22 22) u86 86) u90 90) u100 100),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z6001 u4 4) u68 68),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7515,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4523,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1158 71),(R Z5325 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R (R Z6780 u4 4) u68 68),Z2083,Z2083⟩,(R u62 Z3181 62)⟩,⟨⟨(R u1 Z392 1),Z4955,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5479 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2404,(R (R Z6865 u4 4) u68 68),Z2404,Z2404⟩,Z3566⟩,⟨⟨Z654,(R (R (R Z5087 u84 84) u90 90) u127 127),Z654,Z654⟩,⟨Z1646,(R (R Z5692 u100 100) u127 127),Z1646,Z1646⟩,⟨Z2602,Z7176,Z2602,Z2602⟩,Z3823⟩,⟨⟨Z808,(R (R Z5216 u22 22) u86 86),Z808,Z808⟩,⟨(R u117 Z1905 117),Z6675,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2864 117),(R Z7632 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R (R (R Z4192 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4599 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R Z5357 u90 90) u100 100),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R Z6798 u4 4) u68 68),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3319⟩,⟨⟨(R u12 Z443 12),(R Z4994 u100 100),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1496 u125 125),(R Z5530 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2456,Z6884,Z2456,Z2456⟩,Z3613⟩,⟨⟨Z690,(R Z5110 u84 84),Z690,Z690⟩,⟨(R u65 Z1689 65),Z5736,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2643,(R Z7256 u28 28),Z2643,Z2643⟩,Z3862⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5238 u22 22) u86 86) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1949,(R (R Z6727 u4 4) u68 68),Z1949,Z1949⟩,⟨(R u57 Z2947 57),(R Z7730 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4224 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z298 u86 86),(R Z4907 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5391 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2259,(R (R Z6825 u4 4) u68 68),Z2259,Z2259⟩,Z3385⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5030,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1574,(R Z5587 u100 100),Z1574,Z1574⟩,⟨Z2490,(R Z6969 u52 52),Z2490,Z2490⟩,Z3672⟩,⟨⟨(R u7 Z722 7),(R (R Z5147 u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 Z1746 106),Z5817,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2663,Z7408,Z2663,Z2663⟩,Z3884⟩,⟨⟨Z926,(R (R Z5260 u22 22) u86 86),Z926,Z926⟩,⟨(R u7 Z1984 7),(R (R Z6745 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R (R Z7761 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4283 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4316,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,(R (R (R Z5267 u22 22) u86 86) u127 127),Z954,Z954⟩,⟨(R u71 Z2007 71),(R (R Z6751 u4 4) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),(R Z7810 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4914 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R (R Z5402 u90 90) u127 127),Z1358,Z1358⟩,⟨(R u106 Z2280 106),(R (R Z6834 u4 4) u68 68),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3433⟩,⟨⟨(R u12 Z553 12),Z5037,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1584,(R Z5596 u100 100),Z1584,Z1584⟩,⟨(R Z2501 u110 110),(R Z6993 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3716⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1761 u100 100),(R Z5827 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7447 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4414,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R (R Z5301 u22 22) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2048,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2048,Z2048⟩,Z3115⟩,⟨⟨(R u7 Z343 7),(R (R Z4935 u22 22) u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,(R Z5452 u100 100),Z1384,Z1384⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6851 u4 4) u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3509⟩,⟨⟨Z635,(R (R (R Z5071 u22 22) u84 84) u86 86),Z635,Z635⟩,⟨Z1633,(R (R Z5674 u100 100) u107 107),Z1633,Z1633⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7050,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3760⟩,⟨⟨Z782,(R (R (R Z5202 u22 22) u86 86) u90 90),Z782,Z782⟩,⟨Z1823,(R (R (R Z6023 u4 4) u52 52) u68 68),Z1823,Z1823⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7527 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z4091⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4531,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5333 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6786 u4 4) u68 68),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z415 65),Z4968,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z5486,Z1461,Z1461⟩,⟨Z2423,(R (R Z6870 u4 4) u68 68),Z2423,Z2423⟩,Z3574⟩,⟨⟨Z670,(R Z5094 u84 84),Z670,Z670⟩,⟨Z1653,(R Z5717 u107 107),Z1653,Z1653⟩,⟨(R Z2611 u122 122),Z7233,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3830⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5223 u22 22) u86 86) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R (R Z6716 u4 4) u68 68),Z1924,Z1924⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z7688 u28 28),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,(R (R Z4200 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4627,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u57 Z1242 57),(R Z5365 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R (R (R Z6804 u4 4) u52 52) u68 68),Z2207,Z2207⟩,Z3337⟩,⟨⟨(R u106 Z484 106),(R (R Z5001 u100 100) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u126 Z1536 126),(R Z5551 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2469,Z6920,Z2469,Z2469⟩,Z3618⟩,⟨⟨(R Z702 u110 110),(R Z5121 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1700 65),(R Z5789 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2648,Z7284,Z2648,Z2648⟩,Z3873⟩,⟨⟨Z878,(R (R Z5245 u22 22) u86 86),Z878,Z878⟩,⟨Z1957,(R (R Z6734 u4 4) u68 68),Z1957,Z1957⟩,⟨(R u121 Z2961 121),(R Z7738 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4235 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4340,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5280 u22 22) u86 86) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),(R (R Z6755 u4 4) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),(R Z7828 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4920 u84 84) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),(R (R Z5417 u90 90) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,(R (R Z6838 u4 4) u68 68),Z2310,Z2310⟩,Z3446⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u28 28),(R Z5056 u127 127),(R (R u12 (R Z571 u4 4) 12) u28 28),(R (R u12 (R Z571 u4 4) 12) u28 28)⟩,⟨Z1600,Z5630,Z1600,Z1600⟩,⟨(R Z2506 u110 110),(R Z6998 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3724⟩,⟨⟨(R u71 Z746 71),(R Z5176 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1770,(R Z5846 u127 127),Z1770,Z1770⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7474,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,(R Z4049 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4471 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5312 u22 22) u86 86) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,(R (R Z6773 u4 4) u68 68),Z2071,Z2071⟩,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z364 71),(R Z4941 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,Z5457,Z1390,Z1390⟩,⟨(R u62 Z2356 62),(R (R Z6857 u4 4) u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3519⟩,⟨⟨Z646,(R (R Z5075 u84 84) u90 90),Z646,Z646⟩,⟨Z1638,(R Z5681 u100 100),Z1638,Z1638⟩,⟨(R Z2584 u52 52),Z7071,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3776⟩,⟨⟨Z798,(R (R Z5208 u22 22) u86 86),Z798,Z798⟩,⟨(R (R Z1844 u4 4) u52 52),Z6329,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7562 u52 52),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4550 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5344 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 Z2166 106),(R (R Z6790 u4 4) u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4982 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u30 30),(R Z5498 u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R (R Z6876 u4 4) u52 52) u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3591⟩,⟨⟨Z679,(R (R Z5101 u84 84) u127 127),Z679,Z679⟩,⟨Z1657,(R (R Z5724 u107 107) u127 127),Z1657,Z1657⟩,⟨Z2629,Z7241,Z2629,Z2629⟩,Z3835⟩,⟨⟨(R u65 Z840 65),(R (R Z5228 u22 22) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R (R Z6720 u4 4) u68 68),Z1931,Z1931⟩,⟨(R u57 Z2938 57),(R Z7694 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4208 u22 22) u86 86) u100 100)⟩⟩,⟨⟨⟨Z284,(R Z4672 u127 127),Z284,Z284⟩,⟨(R u121 Z1276 121),(R (R Z5382 u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R (R Z6813 u4 4) u68 68),Z2242,Z2242⟩,Z3373⟩,⟨⟨(R u12 Z497 12),Z5007,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1554,Z5559,Z1554,Z1554⟩,⟨(R Z2478 u64 64),Z6931,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3645⟩,⟨⟨(R u7 Z707 7),(R (R Z5136 u84 84) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R Z5796 u107 107),Z1706,Z1706⟩,⟨Z2656,Z7337,Z2656,Z2656⟩,Z3877⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z5250 u22 22) u86 86) u100 100),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1969,(R (R (R Z6738 u4 4) u28 28) u68 68),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7750 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4347,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5286 u22 22) u86 86),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),(R (R Z6759 u4 4) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7844 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4924 u22 22) u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,(R Z5431 u100 100),Z1372,Z1372⟩,⟨Z2319,(R (R (R Z6842 u4 4) u28 28) u68 68),Z2319,Z2319⟩,Z3458⟩,⟨⟨Z620,(R (R (R Z5060 u22 22) u84 84) u86 86),Z620,Z620⟩,⟨(R Z1604 u127 127),(R Z5646 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2535 121),(R Z7032 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩,⟨⟨Z754,(R (R (R Z5193 u22 22) u86 86) u90 90),Z754,Z754⟩,⟨Z1791,(R (R Z5957 u4 4) u68 68),Z1791,Z1791⟩,⟨(R u117 Z2761 117),(R Z7486 u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4491 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R Z5319 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u120 120),(R (R (R Z6777 u4 4) u52 52) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R Z386 u68 68),(R Z4950 u90 90),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1427,(R Z5473 u107 107),Z1427,Z1427⟩,⟨(R u62 Z2368 62),(R (R (R Z6861 u4 4) u52 52) u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3546⟩,⟨⟨Z651,(R (R Z5082 u84 84) u90 90),Z651,Z651⟩,⟨Z1642,(R Z5687 u100 100),Z1642,Z1642⟩,⟨Z2596,Z7112,Z2596,Z2596⟩,Z3784⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5213 u22 22) u86 86) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u117 Z1900 117),(R Z6551 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2833 56),Z7613,(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1203 u22 22),(R (R (R Z5354 u90 90) u100 100) u107 107),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z6794 u4 4) u68 68),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z431 65),(R Z4990 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,(R Z5525 u100 100),Z1487,Z1487⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6880 u4 4) u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3596⟩,⟨⟨Z684,(R (R Z5106 u84 84) u107 107),Z684,Z684⟩,⟨(R u1 Z1674 1),Z5730,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2635 u52 52),(R Z7252 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3859⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5234 u22 22) u86 86) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1942,(R (R Z6724 u4 4) u68 68),Z1942,Z1942⟩,⟨(R u57 Z2944 57),Z7715,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4219 u22 22) u86 86) u107 107)⟩⟩,⟨⟨⟨Z295,(R (R (R Z4904 u22 22) u84 84) u86 86),Z295,Z295⟩,⟨(R Z1282 u90 90),(R (R Z5388 u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2250,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2250,Z2250⟩,Z3380⟩,⟨⟨Z519,(R Z5027 u107 107),Z519,Z519⟩,⟨Z1566,Z5570,Z1566,Z1566⟩,⟨Z2487,Z6947,Z2487,Z2487⟩,Z3658⟩,⟨⟨(R u7 Z716 7),(R Z5141 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1737 u42 42),(R (R Z5806 u107 107) u127 127),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2660,(R Z7358 u28 28),Z2660,Z2660⟩,Z3881⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5256 u22 22) u86 86) u100 100),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1975 u110 110),(R (R Z6742 u4 4) u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3019 57),(R Z7755 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4270 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4387 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5293 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2041,(R (R Z6763 u4 4) u68 68),Z2041,Z2041⟩,Z3105⟩,⟨⟨(R u7 Z336 7),(R (R Z4929 u22 22) u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,(R Z5446 u100 100),Z1376,Z1376⟩,⟨Z2334,(R (R (R (R Z6846 u4 4) u28 28) u52 52) u68 68),Z2334,Z2334⟩,Z3489⟩,⟨⟨Z628,(R (R (R Z5065 u22 22) u84 84) u86 86),Z628,Z628⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5658 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7039,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3754⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5197 u22 22) u86 86) u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z6003 u4 4) u68 68),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7516,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4524,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1161 71),(R (R Z5326 u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R (R Z6782 u4 4) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u1 Z396 1),(R Z4957 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5480 u107 107) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2407,(R (R Z6866 u4 4) u68 68),Z2407,Z2407⟩,Z3568⟩,⟨⟨Z657,(R Z5088 u84 84),Z657,Z657⟩,⟨Z1649,(R Z5696 u100 100),Z1649,Z1649⟩,⟨Z2605,(R Z7178 u28 28),Z2605,Z2605⟩,Z3826⟩,⟨⟨(R Z809 u76 76),(R (R Z5217 u22 22) u86 86),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u117 Z1909 117),Z6677,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7646 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4195 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4614 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5358 u90 90) u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2194,(R (R Z6799 u4 4) u68 68),Z2194,Z2194⟩,Z3325⟩,⟨⟨Z446,(R Z4995 u100 100),Z446,Z446⟩,⟨(R Z1497 u125 125),(R (R Z5531 u100 100) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2458,(R Z6891 u28 28),Z2458,Z2458⟩,Z3614⟩,⟨⟨Z692,(R Z5113 u84 84),Z692,Z692⟩,⟨(R u65 Z1692 65),(R Z5737 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2644,Z7261,Z2644,Z2644⟩,Z3863⟩,⟨⟨(R u65 Z856 65),(R (R Z5239 u22 22) u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,(R (R (R Z6729 u4 4) u52 52) u68 68),Z1951,Z1951⟩,⟨(R u57 Z2948 57),(R Z7732 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4226 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4908 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1312 u28 28),(R Z5392 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u12 Z2260 12),(R (R (R Z6827 u4 4) u52 52) u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3386⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5031,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1579,(R Z5590 u100 100),Z1579,Z1579⟩,⟨Z2497,(R Z6972 u28 28),Z2497,Z2497⟩,Z3674⟩,⟨⟨(R u7 Z723 7),(R (R Z5157 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 Z1755 106),Z5818,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2664,(R Z7409 u52 52),Z2664,Z2664⟩,Z3885⟩,⟨⟨Z938,(R (R Z5261 u22 22) u86 86),Z938,Z938⟩,⟨(R u7 Z1986 7),(R (R (R Z6746 u4 4) u52 52) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),(R Z7763 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4284 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4326,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R (R (R Z5277 u22 22) u86 86) u107 107),Z958,Z958⟩,⟨(R u71 Z2010 71),(R (R Z6752 u4 4) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3034 57),(R Z7813 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4915 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1361,(R Z5406 u90 90),Z1361,Z1361⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R Z6835 u4 4) u68 68),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3434⟩,⟨⟨(R u12 Z559 12),Z5040,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1585,(R (R Z5597 u100 100) u127 127),Z1585,Z1585⟩,⟨(R Z2502 u110 110),(R Z6995 u28 28),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3718⟩,⟨⟨(R u71 Z740 71),(R Z5165 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,(R Z5837 u127 127),Z1765,Z1765⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7449 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4419 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5302 u22 22) u86 86) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u56 Z2050 56),(R (R Z6770 u4 4) u68 68),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3116⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4936 u22 22) u86 86) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1385,(R (R Z5453 u100 100) u127 127),Z1385,Z1385⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6852 u4 4) u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3510⟩,⟨⟨Z638,(R (R (R (R Z5072 u22 22) u84 84) u86 86) u127 127),Z638,Z638⟩,⟨Z1634,(R (R Z5678 u100 100) u107 107),Z1634,Z1634⟩,⟨Z2560,Z7055,Z2560,Z2560⟩,Z3762⟩,⟨⟨Z787,(R (R (R Z5203 u22 22) u86 86) u90 90),Z787,Z787⟩,⟨Z1829,Z6079,Z1829,Z1829⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7529 u28 28) u52 52),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4536,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5335 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R (R Z6787 u4 4) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z418 65),Z4971,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),Z5488,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2426,(R (R (R Z6872 u4 4) u52 52) u68 68),Z2426,Z2426⟩,Z3575⟩,⟨⟨(R Z673 u30 30),(R Z5095 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1654,(R Z5718 u107 107),Z1654,Z1654⟩,⟨(R Z2612 u122 122),Z7234,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3831⟩,⟨⟨(R u1 Z823 1),(R (R Z5224 u22 22) u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R (R Z6717 u4 4) u68 68),Z1925,Z1925⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7690 u28 28),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,(R (R Z4203 u22 22) u86 86)⟩⟩,⟨⟨⟨Z269,(R Z4647 u127 127),Z269,Z269⟩,⟨(R u57 Z1245 57),(R Z5366 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2209,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2209,Z2209⟩,Z3339⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5004,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1542 126),(R Z5552 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2472,(R Z6922 u28 28),Z2472,Z2472⟩,Z3619⟩,⟨⟨(R Z703 u110 110),(R (R Z5126 u84 84) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1701 65),(R Z5790 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,(R Z7297 u28 28),Z2649,Z2649⟩,Z3874⟩,⟨⟨Z879,(R (R (R Z5246 u22 22) u86 86) u127 127),Z879,Z879⟩,⟨Z1962,(R (R Z6735 u4 4) u68 68),Z1962,Z1962⟩,⟨(R u121 Z2962 121),(R Z7740 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4247 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4342,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5283 u22 22) u86 86) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),(R (R Z6756 u4 4) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7830 u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4921 u22 22) u86 86) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1368,(R Z5419 u100 100),Z1368,Z1368⟩,⟨Z2313,(R (R (R Z6839 u4 4) u28 28) u68 68),Z2313,Z2313⟩,Z3447⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R (R (R Z5057 u22 22) u84 84) u86 86) u90 90),(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,⟨(R Z1601 u127 127),Z5632,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2507,(R (R Z6999 u28 28) u52 52),Z2507,Z2507⟩,Z3725⟩,⟨⟨(R u71 Z748 71),(R (R Z5177 u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1771,(R Z5852 u127 127),Z1771,Z1771⟩,⟨(R u117 Z2748 117),Z7480,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4478 u100 100) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R (R Z5315 u90 90) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z6774 u4 4) u68 68),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u71 Z368 71),(R (R Z4943 u90 90) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1391,Z5459,Z1391,Z1391⟩,⟨(R u62 Z2358 62),(R (R Z6858 u4 4) u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3522⟩,⟨⟨Z647,(R (R Z5077 u84 84) u90 90),Z647,Z647⟩,⟨Z1639,(R Z5682 u100 100),Z1639,Z1639⟩,⟨(R Z2586 u52 52),(R Z7072 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3778⟩,⟨⟨Z799,(R (R Z5209 u22 22) u86 86),Z799,Z799⟩,⟨Z1871,Z6387,Z1871,Z1871⟩,⟨(R u126 Z2815 126),(R Z7564 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4590 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,(R Z5346 u90 90),Z1182,Z1182⟩,⟨(R u106 Z2171 106),(R (R (R Z6791 u4 4) u52 52) u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z427 65),Z4983,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1481,(R Z5508 u127 127),Z1481,Z1481⟩,⟨(R Z2449 u107 107),(R (R Z6877 u4 4) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3593⟩,⟨⟨Z680,(R Z5102 u84 84),Z680,Z680⟩,⟨Z1658,Z5725,Z1658,Z1658⟩,⟨Z2632,Z7244,Z2632,Z2632⟩,Z3840⟩,⟨⟨(R u65 Z843 65),(R (R Z5229 u22 22) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1935,(R (R (R Z6721 u4 4) u28 28) u68 68),Z1935,Z1935⟩,⟨(R u57 Z2939 57),(R (R Z7695 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4210 u22 22) u86 86)⟩⟩,⟨⟨⟨Z288,Z4686,Z288,Z288⟩,⟨(R u121 Z1277 121),(R (R Z5383 u90 90) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,(R (R Z6814 u4 4) u68 68),Z2247,Z2247⟩,Z3375⟩,⟨⟨(R u12 Z499 12),Z5010,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1557,Z5561,Z1557,Z1557⟩,⟨(R Z2480 u64 64),Z6934,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3651⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5137 u84 84) u100 100) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z5800 u107 107),Z1712,Z1712⟩,⟨Z2657,(R Z7343 u28 28),Z2657,Z2657⟩,Z3878⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z5251 u22 22) u86 86) u100 100),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R Z1971 u110 110),(R (R Z6739 u4 4) u68 68),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7751 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4362,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R Z5290 u22 22) u86 86),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u71 Z2023 71),(R (R Z6760 u4 4) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7849 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4925 u22 22) u86 86) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,Z5436,Z1373,Z1373⟩,⟨Z2320,(R (R (R Z6843 u4 4) u28 28) u68 68),Z2320,Z2320⟩,Z3469⟩,⟨⟨Z621,(R (R (R (R Z5061 u22 22) u84 84) u86 86) u100 100),Z621,Z621⟩,⟨(R Z1605 u127 127),(R (R Z5654 u100 100) u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7036 u52 52),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3739⟩,⟨⟨Z758,(R (R (R Z5194 u22 22) u86 86) u90 90),Z758,Z758⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5959 u4 4) u68 68),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2764 117),Z7506,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4518 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R Z5320 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z6778 u4 4) u68 68),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z387,(R (R Z4951 u90 90) u127 127),Z387,Z387⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5474 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R (R Z6863 u4 4) u68 68),Z2401,Z2401⟩,Z3563⟩,⟨⟨Z652,(R (R Z5083 u84 84) u90 90),Z652,Z652⟩,⟨Z1643,(R Z5688 u100 100),Z1643,Z1643⟩,⟨Z2598,(R Z7133 u28 28),Z2598,Z2598⟩,Z3787⟩,⟨⟨(R Z806 u76 76),(R (R Z5214 u22 22) u86 86),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1902,(R Z6555 u28 28),Z1902,Z1902⟩,⟨(R u56 Z2834 56),Z7614,(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4595 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R Z5355 u90 90) u100 100),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z6795 u4 4) u68 68),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u126 Z3306 126)⟩,⟨⟨Z436,(R Z4991 u100 100),Z436,Z436⟩,⟨Z1490,(R Z5526 u100 100),Z1490,Z1490⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R (R Z6881 u4 4) u52 52) u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3610⟩,⟨⟨Z686,(R Z5108 u84 84),Z686,Z686⟩,⟨(R u1 Z1675 1),Z5732,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2640,(R Z7253 u28 28),Z2640,Z2640⟩,Z3860⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5235 u22 22) u86 86) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1945,(R (R Z6725 u4 4) u68 68),Z1945,Z1945⟩,⟨(R u57 Z2945 57),Z7727,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4220 u22 22) u86 86) u107 107)⟩⟩,⟨⟨⟨(R Z296 u86 86),(R (R Z4905 u84 84) u90 90),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1296,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1296,Z1296⟩,⟨(R u12 Z2251 12),(R (R Z6821 u4 4) u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3382⟩,⟨⟨(R Z540 u76 76),(R (R Z5028 u107 107) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1568,(R Z5571 u127 127),Z1568,Z1568⟩,⟨Z2488,Z6948,Z2488,Z2488⟩,Z3663⟩,⟨⟨(R u7 Z719 7),(R Z5142 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1743 106),(R (R Z5810 u107 107) u127 127),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2661,(R Z7359 u28 28),Z2661,Z2661⟩,Z3882⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R (R Z5257 u22 22) u86 86) u100 100) u127 127),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R Z1976 u110 110),(R (R Z6743 u4 4) u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3020 57),(R Z7759 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4388 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1044 u22 22),(R (R Z5296 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u56 Z2042 56),(R (R Z6764 u4 4) u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3106⟩,⟨⟨(R u7 Z337 7),(R (R Z4930 u22 22) u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1377,(R Z5447 u100 100),Z1377,Z1377⟩,⟨Z2336,(R (R (R Z6847 u4 4) u28 28) u68 68),Z2336,Z2336⟩,Z3500⟩,⟨⟨Z629,(R (R (R Z5066 u22 22) u84 84) u86 86),Z629,Z629⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5661 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z7041,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨Z774,(R (R (R (R Z5199 u22 22) u86 86) u90 90) u107 107),Z774,Z774⟩,⟨(R Z1817 u107 107),(R (R Z6013 u4 4) u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7518,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4526,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1163 71),(R (R Z5328 u90 90) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u1 Z398 1),Z4958,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5481,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2409,(R (R (R Z6867 u4 4) u52 52) u68 68),Z2409,Z2409⟩,Z3569⟩,⟨⟨Z659,(R Z5089 u84 84),Z659,Z659⟩,⟨Z1650,(R (R Z5697 u100 100) u127 127),Z1650,Z1650⟩,⟨(R Z2607 u122 122),Z7198,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3827⟩,⟨⟨(R Z810 u76 76),(R (R Z5220 u22 22) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u117 Z1911 117),(R (R Z6713 u4 4) u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2881 56),(R Z7647 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R (R Z4196 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4618 u107 107) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R Z5361 u90 90) u100 100),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2196,(R (R Z6801 u4 4) u68 68),Z2196,Z2196⟩,Z3326⟩,⟨⟨(R u12 Z452 12),(R Z4996 u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1498 u125 125),Z5534,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2459,Z6905,Z2459,Z2459⟩,Z3615⟩,⟨⟨Z695,(R (R Z5114 u84 84) u127 127),Z695,Z695⟩,⟨(R u65 Z1694 65),Z5738,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z7274,Z2645,Z2645⟩,Z3864⟩,⟨⟨Z859,(R (R Z5240 u22 22) u86 86),Z859,Z859⟩,⟨Z1953,(R (R Z6731 u4 4) u68 68),Z1953,Z1953⟩,⟨(R u121 Z2955 121),(R Z7735 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4227 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z4909 u84 84) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u12 Z2261 12),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3388⟩,⟨⟨(R Z545 u107 107),Z5034,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1580,(R Z5591 u100 100),Z1580,Z1580⟩,⟨Z2498,Z6976,Z2498,Z2498⟩,Z3675⟩,⟨⟨(R u7 Z725 7),(R (R Z5158 u84 84) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u106 Z1756 106),Z5821,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2665,(R Z7424 u28 28),Z2665,Z2665⟩,Z3886⟩,⟨⟨Z940,(R (R Z5262 u22 22) u86 86),Z940,Z940⟩,⟨(R u7 Z1987 7),(R (R Z6748 u4 4) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),(R (R Z7764 u28 28) u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4306 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29173 ok29173)
