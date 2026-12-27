import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s40569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 7969732107153134878732) (lf 57349)) (node (lf 6778363941) (lf 139647305891946) (lf 999913473465630800) (lf 6778363941)) (node (lf 1035937878814244998) (lf 100062672371766) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121032777) (lf 137999044902938) (lf 8121032777) (lf 8121032777))) (node (node (lf 109960827576452) (lf 3359103) (lf 972878684514615316) (lf 109960827576452)) (node (lf 103915728511141) (lf 1026937269984591896) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124504285802479684) (lf 900825485704495168) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 2007219) (lf 1130522266477199422) (lf 2007219) (lf 2007219))) (node (node (lf 3422773267) (lf 864785690750451723) (lf 972862188887408666) (lf 3422773267)) (node (lf 11437512784544503578646) (lf 900805693421453340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9002984002601856041108) (lf 1035944469373599828) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975227967) (lf 6272568599774962565128) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1279072873654468628) (lf 1116998270033264704) (lf 855785095679164458) (lf 1279072873654468628)) (node (lf 1144019320927797406) (lf 9150485875051465343020) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14967054545) (lf 1130517864806744072) (lf 14967054545) (lf 14967054545)) (node (lf 3260711) (lf 101164197412872) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3539291) (lf 936849886958714892) (lf 1597575)) (node (lf 1035927981061849222) (lf 94561892663320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 900825483422728250) (lf 44535120437257) (lf 44535120437257)) (node (lf 893035) (lf 138001058676774) (lf 893035) (lf 893035))) (node (node (lf 95118293082253) (lf 109960223064088) (lf 6125012669280108625942) (lf 95118293082253)) (node (lf 7449485359) (lf 125351439925272) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 1035933474257322048) (lf 14027448523) (lf 14027448523)) (node (lf 8523817079) (lf 134703462809670) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525670547) (lf 1144008871808172043) (lf 7969786163542802956324) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 85769021210652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 7114276950) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227907) (lf 7010456377123196321800) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 116554273030155) (lf 972874283515314224) (lf 2080595991)) (node (lf 4765294659) (lf 1116987273641672748) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 138001058463756) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 8191246156226359771144) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 7305586274501646270484) (lf 4630814725)) (node (lf 1400875) (lf 1035927976698888216) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 116554004594746) (lf 119311039013061) (lf 119311039013061)) (node (lf 110621361574202983892762670) (lf 1130522265135022122) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302667) (lf 9329000472) (lf 828759098526138390) (lf 1302667)) (node (lf 16040583343) (lf 8486276978811053899804) (lf 16040583343) (lf 16040583343)) (node (lf 1712335) (lf 8486457146985404858440) (lf 1712335) (lf 1712335)) (node (lf 2039929) (lf 138004682096744) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 109960223064122) (lf 828755801064947750) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 1144000075715657756) (lf 12953559213) (lf 12953559213)) (node (lf 51133398212635) (lf 1144039658134208602) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195149) (lf 738665112659066888) (lf 3195149) (lf 3195149))) (node (node (lf 12953313437) (lf 136348770959446) (lf 936859785516154954) (lf 12953313437)) (node (lf 6778560579) (lf 100061598400566) (lf 6778560579) (lf 6778560579)) (node (lf 1892455) (lf 138001058529300) (lf 1892455) (lf 1892455)) (node (lf 3211583) (lf 6051198665889813790732) (lf 3211583) (lf 3211583)))) (node (node (node (lf 581639) (lf 3375481) (lf 6494001592850987663380) (lf 581639)) (node (lf 26941055131661) (lf 105558888153112) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979607107) (lf 139646433181754) (lf 58829979607107) (lf 58829979607107)) (node (lf 15973613744) (lf 134703731900490) (lf 15973613744) (lf 15973613744))) (node (node (lf 5436219409) (lf 85771235803164) (lf 6272640667264605274138) (lf 5436219409)) (node (lf 417827) (lf 900805692213379100) (lf 417827) (lf 417827)) (node (lf 48933972369429) (lf 1026930673317609544) (lf 48933972369429) (lf 48933972369429)) (node (lf 2089211) (lf 5534689829625983565832) (lf 2089211) (lf 2089211))) (node (node (lf 32437539397651) (lf 9060565050) (lf 7453340380972290916390) (lf 32437539397651)) (node (lf 96111964126363120197550110) (lf 94565114003500) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 761885) (lf 1130480481410842632) (lf 761885) (lf 761885)) (node (lf 3277079) (lf 7305676339897124077576) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 1035953267949748324) (lf 8191291225207982391364) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 900819987072614454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805189808295) (lf 1130514567211335702) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342663) (lf 6272568601973985820684) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3490133) (lf 7010510422517748121612) (lf 286739)) (node (lf 125355869642914) (lf 85765799510040) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453701) (lf 1035927976699183158) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930564976683) (lf 1130500274499485732) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 352267) (lf 3539327) (lf 7305793440084505690132) (lf 352267)) (node (lf 103915460010125) (lf 1144030862041055256) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285802430476) (lf 954868680159297600) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2023603) (lf 1130534361105285182) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 954857684640038923) (lf 7305658340891777351716) (lf 12013707411)) (node (lf 105015777091751) (lf 9150485866255372320796) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 8486529211176512684116) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529086) (lf 7305586267904576503816) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10537361557) (lf 109960491614280) (lf 7674701312056231444522) (lf 10537361557)) (node (lf 21475369008) (lf 8412670155297269645356) (lf 21475369008) (lf 21475369008)) (node (lf 1810649) (lf 137997836943368) (lf 1810649) (lf 1810649)) (node (lf 3195179) (lf 7453340364479616499720) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3342687) (lf 7674755338759085572108) (lf 1335443)) (node (lf 2617548809) (lf 94564040146968) (lf 2617548809) (lf 2617548809)) (node (lf 57730333810761) (lf 1026926274868150330) (lf 57730333810761) (lf 57730333810761)) (node (lf 892973) (lf 1130517866820010022) (lf 892973) (lf 892973))) (node (node (lf 774698310208405636) (lf 116557561364504) (lf 693636812966674454) (lf 774698310208405636)) (node (lf 4228243495) (lf 1117019159478976536) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 8486529200181396406336) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 1130522267282505802) (lf 8523800679) (lf 8523800679))) (node (node (lf 116558702747794) (lf 954863185621057590) (lf 972878685588357156) (lf 116558702747794)) (node (lf 136352328261814) (lf 1035913683048022044) (lf 136352328261814) (lf 136352328261814)) (node (lf 48933972287513) (lf 125351439925334) (lf 48933972287513) (lf 48933972287513)) (node (lf 3318163) (lf 7969687068957837836296) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 1035944469373550603) (lf 104465953521726) (lf 6375596055)) (node (lf 5570650179) (lf 9150611975841031946284) (lf 5570650179) (lf 5570650179)) (node (lf 13134568226422340206660) (lf 1130517865075179532) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3506485) (lf 7969903241739952013320) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3506539) (lf 6125012668180596998164) (lf 13221568645)) (node (lf 58827831861283) (lf 105557411708952) (lf 58827831861283) (lf 58827831861283)) (node (lf 972891882211819716) (lf 116555346772026) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114718415) (lf 138001058758704) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433735) (lf 774704907143184412) (lf 972878684648833046) (lf 1433735)) (node (lf 3288702993) (lf 819740897981153308) (lf 3288702993) (lf 3288702993)) (node (lf 1712273) (lf 109957203279944) (lf 1712273) (lf 1712273)) (node (lf 206716307161176) (lf 6051162634893771505672) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100065692762246) (lf 116557561364538) (lf 7969786164642314584102) (lf 100065692762246)) (node (lf 1564735) (lf 7379517379178834346028) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 136347495776346) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 7010510420318724866056) (lf 3162383) (lf 3162383))) (node (node (lf 1286289) (lf 126452897726554) (lf 114361558171728) (lf 1286289)) (node (lf 6778691653) (lf 1116992771199549494) (lf 6778691653) (lf 6778691653)) (node (lf 57731273252903) (lf 1130525562193559572) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 828743704692031500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3473785) (lf 7453232284685629177876) (lf 1630343)) (node (lf 26941055082509) (lf 1116998268757737496) (lf 26941055082509) (lf 26941055082509)) (node (lf 13624688778) (lf 1144039658134208570) (lf 13624688778) (lf 13624688778)) (node (lf 974931) (lf 134704671424600) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 1026906486276390940) (lf 7305658335394219212826) (lf 14026940557)) (node (lf 12282388627) (lf 1026906483658801180) (lf 12282388627) (lf 12282388627)) (node (lf 12544200349672429731908) (lf 9150620998433449492552) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056429) (lf 828743704423596040) (lf 2056429) (lf 2056429))) (node (node (lf 85231410240267290920763402) (lf 136348770959418) (lf 7453376409769309945894) (lf 85231410240267290920763402)) (node (lf 106115691372719) (lf 7822284272944942678060) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 1130493675550572552) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 7010555456314998652936) (lf 3490073) (lf 3490073))) (node (node (lf 12013854883) (lf 1144039658134208523) (lf 999906876395864132) (lf 12013854883)) (node (lf 56630687899719) (lf 9150485880549023481910) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108012517094375590) (lf 1130534358420930582) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3195211) (lf 7453160222693544607756) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 7453250294686092181516) (lf 1106053)) (node (lf 125355869642884) (lf 85767678558232) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852103) (lf 1026920777712959542) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830516477995) (lf 1130512369127571492) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1400971) (lf 85763786211339) (lf 7674737328758622568468) (lf 1400971)) (node (lf 8707655931444491223180) (lf 7114244120) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376005711) (lf 9150539929242110165056) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 1103500669115629636) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 94567328858156) (lf 6494019616045590200356) (lf 14161207443)) (node (lf 105015642841255) (lf 8412670146501176623132) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151174) (lf 1035944469642133588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310257855) (lf 8191029983444245594120) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 103914386186381) (lf 1035937874518523976) (lf 855785096081817648) (lf 103914386186381)) (node (lf 12953575609) (lf 94564040491052) (lf 12953575609) (lf 12953575609)) (node (lf 1859683) (lf 1130485979237498892) (lf 1859683) (lf 1859683)) (node (lf 3326251) (lf 7453367386077380771848) (lf 3326251) (lf 3326251)))) (node (node (node (lf 872488965) (lf 3424613) (lf 972854492306014220) (lf 872488965)) (node (lf 7046750217) (lf 1116987273641295896) (lf 7046750217) (lf 7046750217)) (node (lf 99135754527527676485877828) (lf 954873077803057210) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 1130534359494672422) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 6039994379) (lf 828752501456273430) (lf 647185)) (node (lf 11879702695) (lf 1144050653250650136) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1035933474525855808) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 1130525566220091472) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 100064886997046) (lf 882795693897973796) (lf 1237015)) (node (lf 34638576115755) (lf 8486529180390187106332) (lf 34638576115755) (lf 34638576115755)) (node (lf 103972048106303450790821912) (lf 1117019159478976598) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3547567) (lf 6272631650169745866760) (lf 3547567) (lf 3547567))) (node (node (lf 1564831) (lf 9328869462) (lf 936856486981271620) (lf 1564831)) (node (lf 14161584323) (lf 9371981911925203976236) (lf 14161584323) (lf 14161584323)) (node (lf 13134568226422339960868) (lf 1130485979774369812) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3424567) (lf 8191291192222633558024) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 828752501322055700) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 6040272920) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 972891882211819656) (lf 125351037157434) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1144045712428351662) (lf 1130517867491098672) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695919) (lf 864776894657298443) (lf 7453367393773962166294) (lf 1695919)) (node (lf 12953460911) (lf 819740899860201500) (lf 12953460911) (lf 12953460911)) (node (lf 6107619411) (lf 1117002666804428872) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437688) (lf 828739306377019400) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 48929945346069) (lf 6040272907) (lf 891813892429758502) (lf 48929945346069)) (node (lf 69823350956091) (lf 8412535047308448284716) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584816600607743361050) (lf 9150621013826612281444) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293455) (lf 7674593206973476683784) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 9329000538) (lf 972881980096708670) (lf 1335331)) (node (lf 125908377182403) (lf 864791189785149494) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 1130494776001740822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 7453151215494289850380) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899086345) (lf 3219847) (lf 6494019607249497178132) (lf 4899086345)) (node (lf 11068532859376786243596) (lf 109957203165208) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7315529803) (lf 136347495776314) (lf 7315529803) (lf 7315529803)) (node (lf 1007667) (lf 16443179112) (lf 1007667) (lf 1007667))) (node (node (lf 1450129) (lf 85771235967004) (lf 8781397861293667696666) (lf 1450129)) (node (lf 20669825044) (lf 7379562406379015110684) (lf 20669825044) (lf 20669825044)) (node (lf 12544200349672429617172) (lf 9372062992111659581512) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2007261) (lf 7453151213295266594824) (lf 2007261) (lf 2007261))) (node (node (lf 711654513434574986) (lf 105559156588555) (lf 8781559997477323096102) (lf 711654513434574986)) (node (lf 140200686117023) (lf 864785693569187884) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913288357382577569822) (lf 134702523547656) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293467) (lf 792708308187611144) (lf 3293467) (lf 3293467))) (node (node (lf 8338730055520019054755) (lf 1117019159478976523) (lf 8191291226307494019142) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 8412670160794827784246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 1130500273828397082) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342667) (lf 6272586616372495335436) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 855785093665898508) (lf 1597573)) (node (lf 127005875298467) (lf 85769020735512) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 9150620988537844842550) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288167125515646877738) (lf 1130534359360454692) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1946296333) (lf 100064618266648) (lf 7674755343157132083220) (lf 1946296333)) (node (lf 1433647) (lf 7114276888) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1035933474257289280) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 1130514570432561222) (lf 2040053) (lf 2040053))) (node (node (lf 46731190542357) (lf 1035922479140667403) (lf 7010555471708161441828) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 9371900838335818137628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1144030862041235540) (lf 1777753) (lf 1777753)) (node (lf 1148555360443547838) (lf 6125012661583527231496) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12684861581) (lf 1117002667811340360) (lf 7305793455477668479024) (lf 12684861581)) (node (lf 12953559217) (lf 1116987273641639980) (lf 12953559217) (lf 12953559217)) (node (lf 15504023779) (lf 1130494775330652172) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 882780300735184904) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 6272568606372032331796) (lf 1409392645)) (node (lf 7046832137) (lf 954863182198259736) (lf 7046832137) (lf 7046832137)) (node (lf 110514274869385) (lf 1035937872303685690) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324303) (lf 1130511270018580522) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187975) (lf 126452897726488) (lf 7674593214670058078230) (lf 1187975)) (node (lf 12819226795) (lf 7822194192156302082076) (lf 12819226795) (lf 12819226795)) (node (lf 5436465225) (lf 9372062987713613070400) (lf 5436465225) (lf 5436465225)) (node (lf 16712130743) (lf 134704670769240) (lf 16712130743) (lf 16712130743))) (node (node (lf 47830836387863) (lf 100064618692662) (lf 7674755351953225105444) (lf 47830836387863)) (node (lf 11585104751532957909034) (lf 1035913683316555804) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711885001) (lf 1144050653250650198) (lf 16711885001) (lf 16711885001)) (node (lf 3227913) (lf 7305649318299359805448) (lf 3227913) (lf 3227913))) (node (node (lf 14966579355) (lf 126453166162006) (lf 972886383511928902) (lf 14966579355)) (node (lf 15235342531) (lf 864791188308705334) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820260004) (lf 1130494775867523092) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440955) (lf 999873891047030792) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3424627) (lf 7674584206371291693076) (lf 1105927)) (node (lf 94569476931722) (lf 136347495383064) (lf 94569476931722) (lf 94569476931722)) (node (lf 7181295691) (lf 125351037190202) (lf 7181295691) (lf 7181295691)) (node (lf 15906513073) (lf 134702926594110) (lf 15906513073) (lf 15906513073))) (node (node (lf 3288473613) (lf 954848891969896476) (lf 972859989864153110) (lf 3288473613)) (node (lf 864788446912544912) (lf 819740901202378780) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 109958277054536) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 7453115184498247565320) (lf 1040507) (lf 1040507))) (node (node (lf 10330573011789929414664) (lf 125353654517818) (lf 999900283486847014) (lf 10330573011789929414664)) (node (lf 69823216705591) (lf 900814488306401324) (lf 69823216705591) (lf 69823216705591)) (node (lf 761947) (lf 9372063007504822370404) (lf 761947) (lf 761947)) (node (lf 3277077) (lf 8781397851398063046664) (lf 3277077) (lf 3277077))) (node (node (lf 3422871587) (lf 139647037456474) (lf 891820485338775620) (lf 3422871587)) (node (lf 125908377182341) (lf 864791191127326774) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 138001058545686) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 666609717644263436) (lf 3211591) (lf 3211591)))) (node (node (node (lf 900799099506311300) (lf 3441021) (lf 792714905257377812) (lf 900799099506311300)) (node (lf 130304007577771) (lf 1117002666804314136) (lf 130304007577771) (lf 130304007577771)) (node (lf 6241738765) (lf 900825484362317888) (lf 6241738765) (lf 6241738765)) (node (lf 13651140118577370775602) (lf 1130511271360757822) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1543675923) (lf 819749699509993516) (lf 7674728324857902694426) (lf 1543675923)) (node (lf 34638307581975) (lf 9150449837458353291292) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 116555346788436) (lf 119311307415701) (lf 119311307415701)) (node (lf 1810621) (lf 666607518621007880) (lf 1810621) (lf 1810621))) (node (node (lf 1286173) (lf 1035933474257109003) (lf 7010555475006696325162) (lf 1286173)) (node (lf 1144019871287656622) (lf 900814489514475564) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 139652943691934) (lf 1130511267736879112) (lf 139652943691934) (lf 139652943691934)) (node (lf 3490077) (lf 909828288926007304) (lf 3490077) (lf 3490077))) (node (node (lf 368677) (lf 1144040758518464614) (lf 999907975907491910) (lf 368677)) (node (lf 127007083520195) (lf 9371900852629469298742) (lf 127007083520195) (lf 127007083520195)) (node (lf 7047274569) (lf 1130512368456482842) (lf 7047274569) (lf 7047274569)) (node (lf 3490125) (lf 6272631652368769122316) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 738667311682322444) (lf 155653)) (node (lf 125905692565667) (lf 1144050654123114616) (lf 999917871512141912) (lf 125905692565667)) (node (lf 1035941177416278150) (lf 1116992771199778870) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13282196222757368004680) (lf 1130534358689366042) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1138699) (lf 3383707) (lf 999900282278887444) (lf 1138699)) (node (lf 97318390243469) (lf 1035944469373550616) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249052440094292082700) (lf 9150485886046581620800) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 2056439) (lf 1130525565012131902) (lf 2056439) (lf 2056439))) (node (node (lf 5570256915) (lf 864785695783780396) (lf 6272640672762163413028) (lf 5570256915)) (node (lf 11437512780695877238806) (lf 8412616103305648078876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002017000365523092) (lf 116555346821204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975096895) (lf 6493929528659879837704) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1279072873654468620) (lf 954873081225707592) (lf 909828291207708714) (lf 1279072873654468620)) (node (lf 1581121) (lf 9371846803936382615596) (lf 1581121) (lf 1581121)) (node (lf 1827033) (lf 1103500665089097736) (lf 1827033) (lf 1827033)) (node (lf 3309863) (lf 1071957875511640072) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3244383) (lf 101164465848332) (lf 1204363)) (node (lf 1035927981531652230) (lf 900814488306286616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745221) (lf 954868679756480570) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742765) (lf 1130507971215212582) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293049477) (lf 109960491499544) (lf 828747003898052630) (lf 95118293049477)) (node (lf 3154468903) (lf 1117018059967332376) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 105560230543424) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 138001997692998) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 1144008872681259052) (lf 792723701350400036) (lf 117108525670533)) (node (lf 136902151184567) (lf 1116978477548617756) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106505241) (lf 136347495645270) (lf 48934106505241) (lf 48934106505241)) (node (lf 3252619) (lf 7231817306008113594376) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 116557561413716) (lf 891817192172601406) (lf 4228112411)) (node (lf 5033730115) (lf 1144008871808548908) (lf 5033730115) (lf 5033730115)) (node (lf 1035953273856082082) (lf 1130507969470382092) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391797) (lf 891787499989942280) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 7453160227091591118868) (lf 9463472261)) (node (lf 58826892337187) (lf 100062672109592) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912455598217) (lf 116554273030202) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718439) (lf 1130525563669954602) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433739) (lf 136348502523928) (lf 7969786155846221561878) (lf 1433739)) (node (lf 8781505959783715651750) (lf 774704904928591900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712329) (lf 954873079279550536) (lf 1712329) (lf 1712329)) (node (lf 66528440295513) (lf 5460866824533992112136) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 100615985488019) (lf 109955995090955) (lf 7010528451209908797478) (lf 100615985488019)) (node (lf 12953559197) (lf 9372062967922403770396) (lf 12953559197) (lf 12953559197)) (node (lf 52232909905995) (lf 126450951569498) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260685) (lf 6272640657369000624136) (lf 3260685) (lf 3260685))) (node (node (lf 1302685) (lf 139646433148939) (lf 111063023288394) (lf 1302685)) (node (lf 5704851525) (lf 1026920777309962294) (lf 5704851525) (lf 5704851525)) (node (lf 65428391796839) (lf 1130507970007253012) (lf 65428391796839) (lf 65428391796839)) (node (lf 3244351) (lf 6124985642184786214924) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122439) (lf 3408249) (lf 828753600833699860) (lf 1122439)) (node (lf 59926672416811) (lf 105559156588568) (lf 59926672416811) (lf 59926672416811)) (node (lf 99740291233317385788735498) (lf 1035953265466703930) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15839396016) (lf 138002266783818) (lf 15839396016) (lf 15839396016))) (node (node (lf 9731940489) (lf 85767946993675) (lf 6494001596149522546714) (lf 9731940489)) (node (lf 417811) (lf 954848888547131420) (lf 417811) (lf 417811)) (node (lf 51132995624981) (lf 9150611991234194735176) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007725) (lf 6051198663690790535176) (lf 1007725) (lf 1007725))) (node (node (lf 50029725442067) (lf 7114014731) (lf 7305793449980110340134) (lf 50029725442067)) (node (lf 96114251527134608856825886) (lf 1116987273641410604) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1810645) (lf 1130484879457419272) (lf 1810645) (lf 1810645)) (node (lf 3293463) (lf 7453250292487068925960) (lf 3293463) (lf 3293463))) (node (node (lf 12013838499) (lf 125351439925259) (lf 936856481612562500) (lf 12013838499)) (node (lf 1026937276495052932) (lf 8412616117599299239990) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720846534) (lf 1130517865746268182) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408201) (lf 6493929530858903093260) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 548883) (lf 3539285) (lf 7305658327697637818380) (lf 548883)) (node (lf 1026915284114751620) (lf 864776894657298456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 1116992771199811638) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076801099) (lf 134702523777060) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 614411) (lf 9060401163) (lf 7453367392674450538516) (lf 614411)) (node (lf 130303739076749) (lf 6040502296) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 8412670166292385923136) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 1103490773510832196) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 94563771711499) (lf 7453232293481722200100) (lf 14161191059)) (node (lf 105015777091735) (lf 9371846795140289593372) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 1026937270387376212) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902398014) (lf 7453160220494521352200) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10537361549) (lf 109960491647048) (lf 891806191687614506) (lf 10537361549)) (node (lf 106115691421873) (lf 8486457131592242069548) (lf 106115691421873) (lf 106115691421873)) (node (lf 1810641) (lf 1130534357481406472) (lf 1810641) (lf 1810641)) (node (lf 3244331) (lf 855758702970912776) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3514795) (lf 7969903243938975268876) (lf 1597587)) (node (lf 7046750245) (lf 1026915279751708696) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852041) (lf 105560230330426) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941733) (lf 1130522264866586662) (lf 1941733) (lf 1941733))) (node (node (lf 774704907479523466) (lf 9060401176) (lf 6125057705276382412822) (lf 774704907479523466)) (node (lf 7449468967) (lf 1144040757645852696) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 1026926275271098432) (lf 14966972619) (lf 14966972619)) (node (lf 8523800663) (lf 1130525565817438282) (lf 8523800663) (lf 8523800663))) (node (node (lf 116558232961156) (lf 954863185889493046) (lf 101166076461092) (lf 116558232961156)) (node (lf 16644513974) (lf 85769021243420) (lf 16644513974) (lf 16644513974)) (node (lf 66526426865689) (lf 1117018059967332438) (lf 66526426865689) (lf 66526426865689)) (node (lf 3350935) (lf 8191047997842755108872) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 116555346771979) (lf 1071961177267748926) (lf 6375858207)) (node (lf 6644392003) (lf 9371972904725949218860) (lf 6644392003) (lf 6644392003)) (node (lf 13134568226422340206628) (lf 1130525561656688652) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3522869) (lf 8191264170624869285896) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000375941) (lf 3539307) (lf 6125057704176870785044) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 109955995090968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7969930299079227113608) (lf 1117009263874179130) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718383) (lf 1130507971886301232) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695879) (lf 819740903416971292) (lf 101165136936982) (lf 1695879)) (node (lf 4362477585) (lf 7084369465202851627036) (lf 4362477585) (lf 4362477585)) (node (lf 1728595) (lf 1026930672914841672) (lf 1728595) (lf 1728595)) (node (lf 206716307046488) (lf 6124949611188743929864) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 100066162565254) (lf 5771837451) (lf 792724800862027814) (lf 100066162565254)) (node (lf 35738356244535) (lf 7822239236948668891180) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608357357961290) (lf 139646433312858) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211535) (lf 7231871349203642138632) (lf 3211535) (lf 3211535))) (node (node (lf 1581213) (lf 126450683035659) (lf 118759604682840) (lf 1581213)) (node (lf 97926681115941660810297348) (lf 1144014369366425654) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 56631493189671) (lf 1130534358286712852) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375425) (lf 7010429357724455305228) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3506553) (lf 7674593213570546450452) (lf 1122313)) (node (lf 11068532859376786292772) (lf 1144019866924613656) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 113263322349706) (lf 126450951569466) (lf 113263322349706) (lf 113263322349706)) (node (lf 974899) (lf 138003206307928) (lf 974899) (lf 974899))) (node (node (lf 1187977) (lf 1035913683047514123) (lf 7453232287984164061210) (lf 1187977)) (node (lf 20669939748) (lf 85769020981276) (lf 20669939748) (lf 20669939748)) (node (lf 12544200349672429731860) (lf 9371981927318366765128) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056413) (lf 7010429355525432049672) (lf 2056413) (lf 2056413))) (node (node (lf 85232590831888008332066826) (lf 139647037456442) (lf 7674737338654227218470) (lf 85232590831888008332066826)) (node (lf 106115691372703) (lf 864785692495446060) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364451415) (lf 1130494775062216712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 7305703361494888349704) (lf 3162395) (lf 3162395))) (node (node (lf 15235080355) (lf 1144039659006836836) (lf 909835983359918150) (lf 15235080355)) (node (lf 56630687883331) (lf 9371846809433940754486) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720617126) (lf 1130493676758532122) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244363) (lf 7674521151578461880332) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 7969759128750899150860) (lf 1138821)) (node (lf 1368103) (lf 85767946993688) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 9150611981338590085174) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261609034) (lf 1130514568150859812) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1663115) (lf 85771235328024) (lf 7969885233938512265236) (lf 1663115)) (node (lf 8707709976289488486540) (lf 136347495612440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747535) (lf 9371900858127027437632) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 1130525565414785092) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 1026915282100977708) (lf 7453250307880231714852) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 8486457122796149047324) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 9150621005030519259220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773386943) (lf 675614717875765256) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10537312397) (lf 1035937872303685643) (lf 972878686393663536) (lf 10537312397)) (node (lf 12953575601) (lf 1026915279752052780) (lf 12953575601) (lf 12953575601)) (node (lf 6913040483) (lf 1130488178260787212) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 7674728314962298044424) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 5682272796012252938260) (lf 1409359877)) (node (lf 3288637449) (lf 100059450884120) (lf 3288637449) (lf 3288637449)) (node (lf 99135754527523827993837576) (lf 109956934729786) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 69826438324327) (lf 1130500274902138922) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647199) (lf 9328869400) (lf 828753600967917590) (lf 647199)) (node (lf 12819243183) (lf 6715389547731715719196) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 9150620994035402981440) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 138002668781648) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238247673875) (lf 1026920777309929483) (lf 7453376408669798318116) (lf 30238247673875)) (node (lf 34638576115739) (lf 1026906484061798428) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564368585) (lf 1144040757645852758) (lf 14564368585) (lf 14564368585)) (node (lf 3383707) (lf 6493992579054663139336) (lf 3383707) (lf 3383707))) (node (node (lf 1826975) (lf 125353654517846) (lf 107764488405060) (lf 1826975)) (node (lf 15235326147) (lf 1116987273641803820) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 1130488178797658132) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522871) (lf 936823496263729160) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 7010501419716539875348) (lf 13221666949)) (node (lf 96218878664867) (lf 125351036928024) (lf 96218878664867) (lf 96218878664867)) (node (lf 972891882211803272) (lf 7114244154) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040960209) (lf 1130525564072607792) (lf 16040960209) (lf 16040960209))) (node (node (lf 7600842271574581133446) (lf 864776899690758172) (lf 7674728322658879438870) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 819740900128636956) (lf 12953460909) (lf 12953460909)) (node (lf 5839151171) (lf 1144024264971305032) (lf 5839151171) (lf 5839151171)) (node (lf 1121531563521802424) (lf 7010393326728413020168) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48929945346057) (lf 9328869434) (lf 909828290939273254) (lf 48929945346057)) (node (lf 69823350956087) (lf 8486322023603420708908) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825607806998102042) (lf 9371981942711529554020) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326223) (lf 7969741112153366380552) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 136347495645195) (lf 7674737355146901635140) (lf 2617548835)) (node (lf 125908377215173) (lf 864791190053584950) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214755541699262988326) (lf 1130496975025029142) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3547567) (lf 7674512144379207122956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899151881) (lf 3375485) (lf 828759098391920660) (lf 4899151881)) (node (lf 97318390292645) (lf 1026930672914726936) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436432397) (lf 139646433312826) (lf 5436432397) (lf 5436432397)) (node (lf 811091) (lf 16845832296) (lf 811091) (lf 811091))) (node (node (lf 1712273) (lf 1116978478823964700) (lf 828755800259641370) (lf 1712273)) (node (lf 1499191) (lf 864776896133988380) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 116554273046612) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007229) (lf 7674512142180183867400) (lf 2007229) (lf 2007229))) (node (node (lf 86871888846986) (lf 105562445135936) (lf 7969930279830390702118) (lf 86871888846986)) (node (lf 140200551833775) (lf 9150449846254446313516) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658223678075989245982) (lf 138001058430984) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326235) (lf 855785093397463048) (lf 3326235) (lf 3326235))) (node (node (lf 1351717) (lf 1117019160754192486) (lf 936857581124190278) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 8486457137089800208438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274597) (lf 138001058578458) (lf 7047274597) (lf 7047274597)) (node (lf 3391821) (lf 6493947545257412608012) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 882806691430170636) (lf 1138823)) (node (lf 127005875364007) (lf 1116978477548142616) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 9371981917422762115126) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176132714901618730) (lf 1130496976098770982) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1946263557) (lf 100064886702104) (lf 936830093333495828) (lf 1946263557)) (node (lf 3288719403) (lf 136347495645208) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 105560230510656) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 1130517868967493702) (lf 2007269) (lf 2007269))) (node (node (lf 5704458261) (lf 94565113888779) (lf 7305703376888051138596) (lf 5704458261)) (node (lf 9076653869361651925142) (lf 85767947468828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 9372062998708729348180) (lf 48934106603593) (lf 48934106603593)) (node (lf 1148555359906676926) (lf 6272586614173472079880) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14832345229) (lf 1117002668079775816) (lf 7969876242132420296752) (lf 14832345229)) (node (lf 12953526449) (lf 1026915279752085548) (lf 12953526449) (lf 12953526449)) (node (lf 15369789635) (lf 1130496974353940492) (lf 15369789635) (lf 15369789635)) (node (lf 3506477) (lf 7453376393276635529224) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483134469) (lf 3424615) (lf 6493929535256949604372) (lf 2483134469)) (node (lf 1333091880531165192) (lf 100061329932312) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 119311039013063) (lf 109958276907066) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826438291535) (lf 1130512369530224682) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302673) (lf 126450682494987) (lf 7969741119849947774998) (lf 1302673)) (node (lf 16040452267) (lf 774704903586414620) (lf 16040452267) (lf 16040452267)) (node (lf 1513254010252492816) (lf 954873077937373256) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17114783975) (lf 1130534362850115672) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832447000599) (lf 100064887128118) (lf 936838889426518052) (lf 47832447000599)) (node (lf 11585104751532957909018) (lf 9150620974244193681436) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136354006204616) (lf 1035953265466703962) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260681) (lf 7453223270889304653832) (lf 3260681) (lf 3260681))) (node (node (lf 12819095703) (lf 7114244107) (lf 999907981276201030) (lf 12819095703)) (node (lf 14161633475) (lf 900819985864540214) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 1130496974890811412) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473723) (lf 1071931485487693832) (lf 3473723) (lf 3473723)))) (node (node (node (lf 73735) (lf 3473779) (lf 7969732111551181389844) (lf 73735)) (node (lf 95668988559498) (lf 139646432919576) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107521091) (lf 126450683035706) (lf 6107521091) (lf 6107521091)) (node (lf 15973843152) (lf 138001461477438) (lf 15973843152) (lf 15973843152))) (node (node (lf 5435957261) (lf 954848888546885643) (lf 6272631660065350516762) (lf 5435957261)) (node (lf 1466419) (lf 9150404801462079504412) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1117002666804461640) (lf 14295916691) (lf 14295916691)) (node (lf 1007723) (lf 7674476113383164837896) (lf 1007723) (lf 1007723))) (node (node (lf 1261056275853246472) (lf 126452897726522) (lf 101166210678822) (lf 1261056275853246472)) (node (lf 69823216705583) (lf 94564040261676) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241869853) (lf 1117019159479009382) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 6494019600652427411464) (lf 3162391) (lf 3162391))) (node (node (lf 3422904355) (lf 139646433181707) (lf 7674755369545411149892) (lf 3422904355)) (node (lf 1026937276696404162) (lf 9150449851752004452406) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 135805726941383) (lf 1130507970141470742) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227975) (lf 8781316788803793485836) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900799099506311300) (lf 3473789) (lf 882806691967041556) (lf 900799099506311300)) (node (lf 103915460059301) (lf 1144024264971190296) (lf 103915460059301) (lf 103915460059301)) (node (lf 6241787973) (lf 900825484630753344) (lf 6241787973) (lf 6241787973)) (node (lf 2023669) (lf 1130512370872401982) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 94561892663303) (lf 882790196339834906) (lf 1812111379)) (node (lf 65425170161703) (lf 9371810766343270563868) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330671253) (lf 1117009263874195540) (lf 121510330671253) (lf 121510330671253)) (node (lf 1126034063100707004) (lf 5682272789415183171592) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 15944730714125) (lf 1035933476740448320) (lf 7305703380186586021930) (lf 15944730714125)) (node (lf 1144019871287656606) (lf 8412616112101741101100) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14967087321) (lf 1103490769484300296) (lf 14967087321) (lf 14967087321)) (node (lf 3522845) (lf 936849886690279432) (lf 3522845) (lf 3522845))) (node (node (lf 6778363941) (lf 136347495776267) (lf 1071965570348154950) (lf 6778363941)) (node (lf 127007486189767) (lf 100061598629942) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500738633) (lf 1130514567479771162) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178833) (lf 6493992581253686394892) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 6272640659568023879692) (lf 286725)) (node (lf 125905692565637) (lf 774704900767711256) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 1144014369366655030) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030211084363) (lf 1130494776941264932) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 106507) (lf 3408255) (lf 101165002719252) (lf 106507)) (node (lf 103915728511117) (lf 116555346771992) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124504285802479628) (lf 9371846814931498893376) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 2023651) (lf 134702925938750) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 900814492534374444) (lf 6494001601647080685604) (lf 10134659219)) (node (lf 105015777091763) (lf 8486403079600620503068) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834291348) (lf 1117009263874228308) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438225983) (lf 828744803935240200) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10478164980977407000588) (lf 954873081494143048) (lf 101166479114282) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 954857684774584364) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827025) (lf 1130522262853320712) (lf 1827025) (lf 1827025)) (node (lf 3408169) (lf 7231979435594699227144) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335435) (lf 3277151) (lf 7453367388276404027404) (lf 1335435)) (node (lf 8486322024707295297670) (lf 954857684640038936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 105558888153146) (lf 48933166948361) (lf 48933166948361)) (node (lf 893029) (lf 1130512369261789222) (lf 893029) (lf 893029))) (node (node (lf 6346382602072256233604) (lf 116557292929048) (lf 7010456384819777716246) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 1144039658134208536) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 1116998268757950528) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 1130534361642156102) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 100064886734902) (lf 855785095276511268) (lf 85771907383428)) (node (lf 12886417590) (lf 1144000075715493916) (lf 12886417590) (lf 12886417590)) (node (lf 66526426882073) (lf 139646433181782) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260675) (lf 7453178234893030866952) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 1026937269984591883) (lf 909831590682116158) (lf 6375596059)) (node (lf 5570601027) (lf 8486529189186280128556) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 1130512367516958732) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 8781541966586139164680) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 7969669061156398088212) (lf 10000343173)) (node (lf 58827831877675) (lf 1116992771199516696) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502109321) (lf 1026937269984591930) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911055) (lf 138000118644778) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695883) (lf 139647037456408) (lf 891813891356016662) (lf 1695883)) (node (lf 1450033) (lf 9150359765465805717532) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 9150539933640156676168) (lf 14027399313) (lf 14027399313)) (node (lf 1693419988264484952) (lf 5534653800828964536328) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 819742003734659206) (lf 109960491499578) (lf 828759099599880230) (lf 819742003734659206)) (node (lf 12684992669) (lf 819749694074175532) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905947) (lf 1117019159478976602) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 6494001586253917896712) (lf 3293453) (lf 3293453))) (node (node (lf 1581215) (lf 125351037190155) (lf 972891881070067792) (lf 1581215)) (node (lf 6778593349) (lf 1035927976698921014) (lf 6778593349) (lf 6778593349)) (node (lf 61029942616135) (lf 1130512368053829652) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277119) (lf 6272559594774731063308) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1237127) (lf 3424633) (lf 7231871355800711905300) (lf 1237127)) (node (lf 24741897609229) (lf 1026926274868150296) (lf 24741897609229) (lf 24741897609229)) (node (lf 113263322349706) (lf 125351439925306) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007735) (lf 134704134553680) (lf 1007735) (lf 1007735))) (node (node (lf 1187981) (lf 85771235835932) (lf 828753601236353050) (lf 1187981)) (node (lf 3959873587) (lf 85767678803996) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076821) (lf 9371972920119112007752) (lf 51133264076821) (lf 51133264076821)) (node (lf 893021) (lf 6124985639985762959368) (lf 893021) (lf 893021))) (node (node (lf 50031738724379) (lf 9329000506) (lf 7674728331454972461094) (lf 50031738724379)) (node (lf 96114251527134608588390430) (lf 1144008871808286764) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1810589) (lf 1130485978969063432) (lf 1810589) (lf 1810589)) (node (lf 3326231) (lf 8191120055436793167880) (lf 3326231) (lf 3326231))) (node (node (lf 15235063971) (lf 1117018059967332363) (lf 8191327254005001420868) (lf 15235063971)) (node (lf 1026937276696404100) (lf 8486403093894271664182) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1108016365720846502) (lf 1130525562327777302) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457353) (lf 828744804203675660) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548899) (lf 3359063) (lf 7453232280287582666764) (lf 548899)) (node (lf 125355399856260) (lf 900805692213133336) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259987013) (lf 1144014369366687798) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076801067) (lf 138001058660388) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1155211) (lf 126452897726475) (lf 7674728321559367811092) (lf 1155211)) (node (lf 6936768500368374268044) (lf 125351037157400) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 8486457142587358347328) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 1130512371275055172) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 94567328825388) (lf 7969741127546529169444) (lf 10403111059)) (node (lf 101717107859607) (lf 954848888681562140) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 9150611997831264501844) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310388959) (lf 7674521149379438624776) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12684861595) (lf 1026930675263766600) (lf 909820590197129258) (lf 12684861595)) (node (lf 12953575613) (lf 954857686116761644) (lf 12953575613) (lf 12953575613)) (node (lf 1777873) (lf 1103463281961631756) (lf 1777873) (lf 1777873)) (node (lf 3260715) (lf 8781505937789120135176) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3375461) (lf 909804097522712588) (lf 1597603)) (node (lf 3288653833) (lf 1035922479140667416) (lf 3288653833) (lf 3288653833)) (node (lf 57729796874249) (lf 1116998268757737530) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941677) (lf 1130525563401519142) (lf 1941677) (lf 1941677))) (node (node (lf 774704907278172292) (lf 9328836632) (lf 6272631657866327261206) (lf 774704907278172292)) (node (lf 7449600047) (lf 136347495776280) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 9150611986836148224064) (lf 16040714443) (lf 16040714443)) (node (lf 8523800631) (lf 138002266128458) (lf 8523800631) (lf 8523800631))) (node (node (lf 954848892909928580) (lf 100064618528822) (lf 1071957877390688292) (lf 954848892909928580)) (node (lf 136352328261814) (lf 1116978477548650524) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426767385) (lf 1144039658134208598) (lf 66526426767385) (lf 66526426767385)) (node (lf 3449251) (lf 693629116385280008) (lf 3449251) (lf 3449251))) (node (node (lf 1302683) (lf 6040502279) (lf 891820490707484740) (lf 1302683)) (node (lf 13356277955) (lf 1035922479409578028) (lf 13356277955) (lf 13356277955)) (node (lf 13134550210374361710628) (lf 137998105378828) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3359031) (lf 909801898499457032) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 6272631656766815633428) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 116553870163992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936859236700815496) (lf 1144030862041055290) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203773452495) (lf 1130512369932877872) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433759) (lf 85765799510027) (lf 1071957876451164182) (lf 1433759)) (node (lf 11215908654132681342992) (lf 7379517370382741323804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 1035937872303800392) (lf 5839167571) (lf 5839167571)) (node (lf 136905775325369) (lf 6272523563778688778248) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 819742003734659206) (lf 9328836666) (lf 855785095410728998) (lf 819742003734659206)) (node (lf 35738356244527) (lf 819749695953223724) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608357357961242) (lf 1144050653250650202) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244303) (lf 7305658325498614562824) (lf 3244303) (lf 3244303))) (node (node (lf 1581201) (lf 126453166162010) (lf 130854232637544) (lf 1581201)) (node (lf 117111478853827) (lf 7379562420672666271798) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 1130488178931875862) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 7231790286609372577804) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1677795333) (lf 3539321) (lf 7969741118750436147220) (lf 1677795333)) (node (lf 11068532859376786292748) (lf 954873077803057176) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436432453) (lf 1117019159478976570) (lf 5436432453) (lf 5436432453)) (node (lf 1007715) (lf 134705074077790) (lf 1007715) (lf 1007715))) (node (node (lf 11879456905) (lf 1035913685531148316) (lf 7674593216869081333786) (lf 11879456905)) (node (lf 20669939732) (lf 1116978477548388380) (lf 20669939732) (lf 20669939732)) (node (lf 12544182333624451366932) (lf 1117002666804592712) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056381) (lf 7231790284410349322248) (lf 2056381) (lf 2056381))) (node (node (lf 85232590957989897477251082) (lf 139647305891898) (lf 7969885243834116915238) (lf 85232590957989897477251082)) (node (lf 140200686117047) (lf 8412580083304722071596) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825364451407) (lf 1130496974085505032) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 7453277314084833198088) (lf 3195163) (lf 3195163))) (node (node (lf 12013887651) (lf 126450951569419) (lf 8781560015069509140550) (lf 12013887651)) (node (lf 56630687948871) (lf 954863182332723254) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 1130494776270176282) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260747) (lf 6051225687487578062860) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 7453277316283856453644) (lf 1204357)) (node (lf 6912663591) (lf 1026906483658555416) (lf 6912663591) (lf 6912663591)) (node (lf 44535120453641) (lf 9371972910223507357750) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609002) (lf 1130517866685792292) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1155085) (lf 94560952975371) (lf 8191246162823429537812) (lf 1155085)) (node (lf 8707709974640019669132) (lf 139646433148952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 105559156768832) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 134703328591940) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 1026915279751708683) (lf 7969759141945038684196) (lf 1220629)) (node (lf 105015642742935) (lf 954848890023739420) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215052822) (lf 9371981933915436531796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1148555360443678942) (lf 8781325793804024987656) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12684861589) (lf 109958276907019) (lf 101166881767472) (lf 12684861589)) (node (lf 106115557171377) (lf 1035922479141011500) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181475939) (lf 738667312957390860) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 7969876220142187741192) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483101701) (lf 3506533) (lf 6051207677487115059220) (lf 2483101701)) (node (lf 7046832165) (lf 864791188308672536) (lf 7046832165) (lf 7046832165)) (node (lf 114912455614661) (lf 109957203165242) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076833871) (lf 138001058709546) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81605370723245044590002182) (lf 125351036649483) (lf 7010510428015306260502) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 774704901707366428) (lf 16040468655) (lf 16040468655)) (node (lf 8781650092566125297862) (lf 1116998268758081600) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114800375) (lf 1130534362313244752) (lf 17114800375) (lf 17114800375))) (node (node (lf 47830433718291) (lf 1035927976698888203) (lf 7969885242734605287460) (lf 47830433718291)) (node (lf 34638576050203) (lf 9150611967044938924060) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 136347495776342) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 828752500516749320) (lf 3178761) (lf 3178761))) (node (node (lf 10671579287) (lf 126452897726550) (lf 909835988728627270) (lf 10671579287)) (node (lf 13624729795) (lf 1144008871808679980) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 1103472078591655956) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359035) (lf 8191327221019652587528) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3359091) (lf 7231862348601457147924) (lf 13221798021)) (node (lf 783720904639398026) (lf 126450682773528) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1663051) (lf 136347495612474) (lf 1663051) (lf 1663051)) (node (lf 16040960177) (lf 138000521297968) (lf 16040960177) (lf 16040960177))) (node (node (lf 1187857) (lf 900805696441352220) (lf 7674755344256643710998) (lf 1187857)) (node (lf 11879686289) (lf 8412535038512355262492) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 1026930672914874440) (lf 6107586627) (lf 6107586627)) (node (lf 136905573990584) (lf 7231754255613330292744) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 48929945329673) (lf 125351036928007) (lf 936849888703545382) (lf 48929945329673)) (node (lf 69823350956063) (lf 819749697295401004) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 1117018059967381604) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 8191102041038283653128) (lf 3178773) (lf 3178773))) (node (node (lf 2885984291) (lf 136348770959450) (lf 7969885260326791331908) (lf 2885984291)) (node (lf 117111478853765) (lf 8412580088802280210486) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526599) (lf 1130500273559961622) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195205) (lf 7969660049559096819724) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760533807327459983364) (lf 3391869) (lf 7305703368091958116372) (lf 79791760533807327459983364)) (node (lf 103915728511147) (lf 1035937872303685656) (lf 103915728511147) (lf 103915728511147)) (node (lf 6241738821) (lf 1144050653250650170) (lf 6241738821) (lf 6241738821)) (node (lf 811059) (lf 138004682702958) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 1144000075715018763) (lf 891813891624452122) (lf 14027202705)) (node (lf 34638307680295) (lf 8412580074508629049372) (lf 34638307680295) (lf 34638307680295)) (node (lf 117112149942421) (lf 1026937269984608340) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941725) (lf 7969660047360073564168) (lf 1941725) (lf 1941725))) (node (node (lf 85772310036618) (lf 1026926274868150283) (lf 972868785957175334) (lf 85772310036618)) (node (lf 140200551833759) (lf 7822320301741961707564) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114587343) (lf 1130507969201946632) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 882806691161735176) (lf 3375389) (lf 3375389))) (node (node (lf 303139) (lf 1144040758250029158) (lf 8191327255104513048646) (lf 303139)) (node (lf 98531217821735768226848774) (lf 954863183674900534) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 1130507970409906202) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440973) (lf 828747003226963980) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 891813890684928012) (lf 1204359)) (node (lf 819750800901554310) (lf 1144000075715018776) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852101) (lf 1144014369366818870) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 1130500274633703462) (lf 1941613) (lf 1941613))) (node (node (lf 3020136461) (lf 3892510731) (lf 972858890352525332) (lf 3020136461)) (node (lf 3288719399) (lf 139646433181720) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1116998268757917760) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 1103500669249847366) (lf 2007253) (lf 2007253))) (node (node (lf 5704491029) (lf 94567328989228) (lf 7453277329477995986980) (lf 5704491029)) (node (lf 9076626847213796245654) (lf 1026906483659030556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 125351037190230) (lf 66526426882133) (lf 66526426882133)) (node (lf 9408965512754617893054) (lf 6493947543058389352456) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8117414155484147122316) (lf 116557292945492) (lf 7969885249331675054128) (lf 8117414155484147122316)) (node (lf 869299194305118384) (lf 1035922479141044268) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789603) (lf 1130500272888872972) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 7674737322161552801800) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 828744804740546580) (lf 2483200005)) (node (lf 1333122666856742920) (lf 100061598367768) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 114912455614601) (lf 1117002666804314170) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503516619794991923246) (lf 1130514568553513002) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 126453166161944) (lf 747680008495218710) (lf 1433745)) (node (lf 12819226791) (lf 774704903854850076) (lf 12819226791) (lf 12819226791)) (node (lf 14027448521) (lf 954873078205808712) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 138003608305758) (lf 17114783927) (lf 17114783927))) (node (node (lf 84022336846697872777953286) (lf 1116992772475125814) (lf 972867686445547556) (lf 84022336846697872777953286)) (node (lf 11585104751532957843482) (lf 9371981903129110954012) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52233044189259) (lf 125351439925338) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326217) (lf 7969732104954111623176) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 136348502523990) (lf 108864000032838) (lf 14966579351)) (node (lf 15235375299) (lf 954863182198292534) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 1130500273425743892) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506491) (lf 5534689831825006821388) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 3539315) (lf 738671709728833556) (lf 188423)) (node (lf 1417261) (lf 900825483422728216) (lf 1417261) (lf 1417261)) (node (lf 7181393995) (lf 7114276922) (lf 7181393995) (lf 7181393995)) (node (lf 15973843120) (lf 134703329247300) (lf 15973843120) (lf 15973843120))) (node (node (lf 3288473609) (lf 954848892238331932) (lf 6493992588950267789338) (lf 3288473609)) (node (lf 450611) (lf 9371765730346996776988) (lf 450611) (lf 450611)) (node (lf 116562394103954) (lf 1144024264971337800) (lf 116562394103954) (lf 116562394103954)) (node (lf 1007707) (lf 8190984947447971807240) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 126450682773515) (lf 1071957877524906022) (lf 1269787)) (node (lf 69823216705567) (lf 1026915279751823404) (lf 69823216705567) (lf 69823216705567)) (node (lf 761941) (lf 9372063008604333998182) (lf 761941) (lf 761941)) (node (lf 3211543) (lf 828755799051681800) (lf 3211543) (lf 3211543))) (node (node (lf 6644129827) (lf 139647305891930) (lf 909834883848290372) (lf 6644129827)) (node (lf 954873085387358340) (lf 7822320307239519846454) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805726941351) (lf 1130511268676403222) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260743) (lf 6051207673089068548108) (lf 3260743) (lf 3260743)))) (node (node (node (lf 109960357789828) (lf 3506557) (lf 891813891221798932) (lf 109960357789828)) (node (lf 95119232770189) (lf 116554004594712) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436383245) (lf 8412616123096857378880) (lf 5436383245) (lf 5436383245)) (node (lf 2056437) (lf 1130514569895690302) (lf 2056437) (lf 2056437))) (node (node (lf 5570207763) (lf 94561892663307) (lf 7969885237237047148570) (lf 5570207763)) (node (lf 65425170161687) (lf 7822320292945868685340) (lf 65425170161687) (lf 65425170161687)) (node (lf 9003002018649834406084) (lf 1144030862041071700) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089087) (lf 6051207670890045292552) (lf 2089087) (lf 2089087))) (node (node (lf 51129237069837) (lf 105560230330379) (lf 7453277332776530870314) (lf 51129237069837)) (node (lf 1144019871287591070) (lf 8486403088396713525292) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14967087313) (lf 1130512367248523272) (lf 14967087313) (lf 14967087313)) (node (lf 3211559) (lf 972878683709308936) (lf 3211559) (lf 3211559))) (node (node (lf 827429) (lf 136348770959466) (lf 936859780147445834) (lf 827429)) (node (lf 927851487757353094) (lf 1026920777310191670) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121032805) (lf 1130517866014703642) (lf 8121032805) (lf 8121032805)) (node (lf 3244369) (lf 828752500785184780) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3473749) (lf 828753600296828940) (lf 548869)) (node (lf 94569074278532) (lf 819740897712504856) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 1026920777310224438) (lf 1646665) (lf 1646665)) (node (lf 61030211084331) (lf 1130496975964553252) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 221195) (lf 3441023) (lf 7969849205141493235732) (lf 221195)) (node (lf 130304007577741) (lf 1117009263874179096) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124504285399777292) (lf 954868679890862144) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2023635) (lf 138001460822078) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 900814492802809900) (lf 828753601907441700) (lf 10403094675)) (node (lf 101717107957927) (lf 900805694495195164) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775721031) (lf 1144030862041104468) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544902529118) (lf 7231799291609604079624) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1279072873654419468) (lf 109960223178824) (lf 7453340383171314171946) (lf 1279072873654419468)) (node (lf 21475369022) (lf 954857685043019820) (lf 21475369022) (lf 21475369022)) (node (lf 14832836817) (lf 1130525561388253192) (lf 14832836817) (lf 14832836817)) (node (lf 3457321) (lf 7305766411889671651336) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597579) (lf 3318163) (lf 7969885229540465754124) (lf 1597579)) (node (lf 3288653861) (lf 94563771711512) (lf 3288653861) (lf 3288653861)) (node (lf 57729259970569) (lf 105559156588602) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693613) (lf 1130514568285077542) (lf 7315693613) (lf 7315693613))) (node (node (lf 702640716170477700) (lf 116553869885451) (lf 8191048005539336503318) (lf 702640716170477700)) (node (lf 7449468971) (lf 126450951569432) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 1144019866924826688) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 1130517869235929162) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 900819990092513334) (lf 909828290805055524) (lf 954848892909928580)) (node (lf 136352328261814) (lf 1026906483659063324) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865737) (lf 1035953265466703958) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293443) (lf 7674539163777948139528) (lf 3293443) (lf 3293443))) (node (node (lf 4228112407) (lf 1035944471588290644) (lf 936853188446388286) (lf 4228112407)) (node (lf 5033746499) (lf 1026915280154820652) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 1130514566540247052) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 7674755336560062316552) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 675621314945531924) (lf 11074084997)) (node (lf 58827831894059) (lf 1144014369366392856) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311039013001) (lf 1035944469373550650) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911023) (lf 1130534359763107882) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302663) (lf 774704900767711243) (lf 936849887629803542) (lf 1302663)) (node (lf 4362477613) (lf 9371720694350722990108) (lf 4362477613) (lf 4362477613)) (node (lf 14027399313) (lf 9371900862525073948744) (lf 14027399313) (lf 14027399313)) (node (lf 206716307161192) (lf 5682227753418909384712) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 86871553228934) (lf 116553870163979) (lf 7305703377987562766374) (lf 86871553228934)) (node (lf 105565801250972) (lf 7084369473998944649260) (lf 105565801250972) (lf 105565801250972)) (node (lf 52232909840411) (lf 1144040757645852762) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 828753600028393480) (lf 3326221) (lf 3326221))) (node (node (lf 12953297041) (lf 125353654517850) (lf 999913478834339920) (lf 12953297041)) (node (lf 55531042054213) (lf 100062672142390) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 1130514567077117972) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309887) (lf 6493920523659648335884) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 3449251) (lf 7305658332095684329492) (lf 1368199)) (node (lf 59926403964941) (lf 105560230330392) (lf 59926403964941) (lf 59926403964941)) (node (lf 13826089098) (lf 1117018059967332410) (lf 13826089098) (lf 13826089098)) (node (lf 974947) (lf 138002669437008) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1026906483658555403) (lf 7010510430214329516058) (lf 11879456909)) (node (lf 12282388643) (lf 85767947239452) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 1035937872572366920) (lf 48933972254741) (lf 48933972254741)) (node (lf 208915397443676) (lf 6493920521460625080328) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 50031738740763) (lf 136347495383051) (lf 7969876236634862157862) (lf 50031738740763)) (node (lf 96114251522628260181950494) (lf 7379562415175108132908) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832803997) (lf 1130488177992351752) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 828759097586614280) (lf 3408153) (lf 3408153))) (node (node (lf 11476983971) (lf 1117018061242564708) (lf 972885278631592004) (lf 11476983971)) (node (lf 1630279) (lf 900819988146356278) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 137998776467478) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490121) (lf 7231799293808627335180) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 6494019602851450667020) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 954848888546885656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 8486529194683838267446) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 1130507971080994852) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1269899) (lf 85770966892568) (lf 7969876226739257507860) (lf 1269899)) (node (lf 8707709976289488486564) (lf 126450683002904) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 954868681233039424) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 1130514570298343492) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 94564040146955) (lf 747687705076613156) (lf 12013723795)) (node (lf 135802102669479) (lf 954848888949997596) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 9371972926716181774420) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310388927) (lf 7969669054559328321544) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 86322065875085) (lf 1026930675532202056) (lf 972870984980430890) (lf 86322065875085)) (node (lf 106115691389105) (lf 9150539918246993887276) (lf 106115691389105) (lf 106115691389105)) (node (lf 122060556402896) (lf 1130484879725854732) (lf 122060556402896) (lf 122060556402896)) (node (lf 3309867) (lf 7305793433487435923464) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 8781559983183671934988) (lf 7158066364012550996100)) (node (lf 7046832167) (lf 94565113888792) (lf 7046832167) (lf 7046832167)) (node (lf 57730333745161) (lf 1144019866924613690) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676909) (lf 137999850209318) (lf 15906676909) (lf 15906676909))) (node (node (lf 385041) (lf 6039994375) (lf 6493992586751244533782) (lf 385041)) (node (lf 11879702699) (lf 139646433312792) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 9371972915721065496640) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 1130534361910591562) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558702747780) (lf 100064886964278) (lf 7453367401470543560740) (lf 116558702747780)) (node (lf 16644571321) (lf 1144000075715526684) (lf 16644571321) (lf 16644571321)) (node (lf 12691760790363645214744) (lf 126450951569494) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3514795) (lf 6125057697579801018376) (lf 3514795) (lf 3514795))) (node (node (lf 1302679) (lf 9060434006) (lf 909834889216999492) (lf 1302679)) (node (lf 13624713411) (lf 9150620983040286703660) (lf 13624713411) (lf 13624713411)) (node (lf 13134568224772871192612) (lf 1130534357749841932) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408183) (lf 7969930263337716285448) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3309935) (lf 6493992585651732906004) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 5771837464) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 972888033719779464) (lf 6040502330) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203773452463) (lf 1130514568956166192) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695903) (lf 85771235573788) (lf 8191210135125922136086) (lf 1695903)) (node (lf 11879702701) (lf 7822239228152575868956) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 109958277021768) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437720) (lf 6493884492663606050824) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 13745439023113) (lf 9060433978) (lf 882806693175001126) (lf 13745439023113)) (node (lf 35738356244511) (lf 819749696221659180) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608357357895706) (lf 1035953265735155812) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260687) (lf 7453232278088559411208) (lf 3260687) (lf 3260687))) (node (node (lf 105563720745104) (lf 7114276875) (lf 7453367415764194721854) (lf 105563720745104)) (node (lf 125907571876035) (lf 7822284278442500816950) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798918) (lf 1130493676490096662) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440961) (lf 7305577262904345001996) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1677860873) (lf 3187075) (lf 747678908983590932) (lf 1677860873)) (node (lf 11068532857727317475340) (lf 109956934729752) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6241787979) (lf 1144040757645852730) (lf 6241787979) (lf 6241787979)) (node (lf 1007699) (lf 138003608961118) (lf 1007699) (lf 1007699))) (node (node (lf 14026940553) (lf 85769020735499) (lf 7969741122048971030554) (lf 14026940553)) (node (lf 169328146415636) (lf 1144000075715264540) (lf 169328146415636) (lf 169328146415636)) (node (lf 12544200348022960848916) (lf 1144024264971468872) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007277) (lf 7305577260705321746440) (lf 2007277) (lf 2007277))) (node (node (lf 85232590957989897410068490) (lf 954868679756480523) (lf 891803992664358950) (lf 85232590957989897410068490)) (node (lf 140200686117039) (lf 8486367059599694495788) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913148743045081579550) (lf 1130500272620437512) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277083) (lf 7969786148149640167432) (lf 3277083) (lf 3277083))) (node (node (lf 15235113123) (lf 126453166194790) (lf 7969930297422576746566) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 954863182601158710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 1130496975293464602) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293515) (lf 6125012663782550487052) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 7969786150348663422988) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1035913683047514136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 1035927976967716918) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176133265261412394) (lf 1130525563267301412) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 24740957921293) (lf 94567328481304) (lf 891794097059708948) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 125351037190168) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989323) (lf 1026926274868330560) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 1130534361507938372) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1946361877) (lf 1026915282369413164) (lf 828759099465662500) (lf 1946361877)) (node (lf 7010591510958326464662) (lf 9150539909450900865052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 1117009263874359380) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1148555360443678910) (lf 6051225685288554807304) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14832345237) (lf 109960491778120) (lf 1071957878195994672) (lf 14832345237)) (node (lf 12953559225) (lf 94565114232876) (lf 12953559225) (lf 12953559225)) (node (lf 7181492323) (lf 1130493675819008012) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 8191237149027105013768) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 6124994653782087483412) (lf 4630585349)) (node (lf 7046733833) (lf 900819985864507416) (lf 7046733833) (lf 7046733833)) (node (lf 119310502125765) (lf 1026930672914726970) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076833839) (lf 1130507971483648042) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187979) (lf 125353654517784) (lf 7231871356900223533078) (lf 1187979)) (node (lf 11745452199) (lf 7379472334386467536924) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 1144019866924957760) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 1130525566756962392) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238650343447) (lf 1035927979182309430) (lf 891802893152731172) (lf 30238650343447)) (node (lf 32439015923739) (lf 9371972895929856196636) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762026697) (lf 139646433312854) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211529) (lf 7010501413119470108680) (lf 3211529) (lf 3211529))) (node (node (lf 12819095707) (lf 126450683002891) (lf 936857586492899398) (lf 12819095707)) (node (lf 14161600707) (lf 9372062976718496792620) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260036) (lf 1130493676355878932) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391803) (lf 972852293282758664) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7231862348606289805445) (lf 3391859) (lf 7305649324896429572116) (lf 7231862348606289805445)) (node (lf 95669055742090) (lf 7114014744) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107553867) (lf 139646433148986) (lf 6107553867) (lf 6107553867)) (node (lf 16040730801) (lf 1130534360165761072) (lf 16040730801) (lf 16040730801))) (node (node (lf 1140957193) (lf 900805696709787676) (lf 936831192845123606) (lf 1140957193)) (node (lf 12953460881) (lf 8486322014807327686684) (lf 12953460881) (lf 12953460881)) (node (lf 6107586579) (lf 1035937872303833160) (lf 6107586579) (lf 6107586579)) (node (lf 2056315) (lf 7305541231908302716936) (lf 2056315) (lf 2056315))) (node (node (lf 1261021641035644936) (lf 125351036928011) (lf 972878685722574886) (lf 1261021641035644936)) (node (lf 34638576148527) (lf 9371765739143089799212) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241869909) (lf 1144039658134257764) (lf 6241869909) (lf 6241869909)) (node (lf 3195157) (lf 747672311913824264) (lf 3195157) (lf 3195157))) (node (node (lf 2886000675) (lf 139646433181703) (lf 8191246189211708604484) (lf 2886000675)) (node (lf 125907571875973) (lf 8486367065097252634678) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 134702523662358) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 8191020978444014092300) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79174032212100) (lf 3416479) (lf 7969786154746709934100) (lf 79174032212100)) (node (lf 97318390292621) (lf 109958276907032) (lf 97318390292621) (lf 97318390292621)) (node (lf 5033730061) (lf 7822320312737077985344) (lf 5033730061) (lf 5033730061)) (node (lf 679987) (lf 1103489673596534846) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 1144000076588236828) (lf 8191210137324945391642) (lf 1204243)) (node (lf 34638307680279) (lf 864776897476165660) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510599237829) (lf 1035944469373567060) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941693) (lf 8191020976244990836744) (lf 1941693) (lf 1941693))) (node (node (lf 86871821664394) (lf 1026926277485690944) (lf 828759099868315690) (lf 86871821664394)) (node (lf 864796144030826654) (lf 900814489246040108) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17114587295) (lf 1103489669972656136) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 891813890416492552) (lf 3440925) (lf 3440925))) (node (node (lf 6778298403) (lf 1144040757645852683) (lf 972886378143219782) (lf 6778298403)) (node (lf 98531217821735768159698950) (lf 9150539923744552026166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032807) (lf 1130511268944838682) (lf 8121032807) (lf 8121032807)) (node (lf 3457357) (lf 7453178237092054122508) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 909828289194442764) (lf 1335431)) (node (lf 1035923583015338118) (lf 819749693805658136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874309) (lf 9372062982216054931510) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742821) (lf 134702523793446) (lf 7315742821) (lf 7315742821))) (node (node (lf 80999653353768227677749252) (lf 9328607256) (lf 999880488116797460) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1035953265466703896) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1026926274868363328) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 1130525565549002822) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 1116987274916986924) (lf 7674638258362913259556) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 1035913683047989276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 126450683035734) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195139) (lf 828747002958528520) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 116554004594699) (lf 891809490222497840) (lf 1302559)) (node (lf 1597507) (lf 94565114265644) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 134702523580428) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 7969885227341442498568) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 7010438369321756573716) (lf 4630683653)) (node (lf 1333122667527831560) (lf 1026920777309929496) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 119310502125705) (lf 1144024264971190330) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503584176538181550126) (lf 1130517867088445482) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695889) (lf 7113736203) (lf 6494019608349008805910) (lf 1695889)) (node (lf 16040452263) (lf 8412490002516081475612) (lf 16040452263) (lf 16040452263)) (node (lf 14027448521) (lf 8412670170690432434248) (lf 14027448521) (lf 14027448521)) (node (lf 16577781943) (lf 1130534363252768862) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517438318590189256710) (lf 105562444922938) (lf 6494019617145101828134) (lf 84023517438318590189256710)) (node (lf 11585104749883086422042) (lf 1116978477548781596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52233044189211) (lf 1117018059967332442) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178765) (lf 8191093033839028895752) (lf 3178765) (lf 3178765))) (node (node (lf 14966841503) (lf 136347495612427) (lf 1071965575314260038) (lf 14966841503)) (node (lf 1613893) (lf 100061329965110) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 134702523645972) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3522875) (lf 5682263784414951669772) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3252619) (lf 6272640663966070390804) (lf 319495)) (node (lf 26941055131685) (lf 954868679756480536) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979639883) (lf 136347495645242) (lf 58829979639883) (lf 58829979639883)) (node (lf 130857723101360) (lf 134703463465030) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 5435957257) (lf 85767678558219) (lf 7453223280784909303834) (lf 5435957257)) (node (lf 483379) (lf 864776894657544220) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 8486529204579442917448) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 630578721601978376) (lf 1007675) (lf 1007675))) (node (node (lf 32437673631771) (lf 126453166161978) (lf 7305766428382346068006) (lf 32437673631771)) (node (lf 69823216672815) (lf 1035922479140782124) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820701) (lf 1144050653250650218) (lf 6241820701) (lf 6241820701)) (node (lf 3227927) (lf 7010528434717234380808) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 1035953265466703883) (lf 7969930296323065118788) (lf 11208532131)) (node (lf 1026930679425286276) (lf 900819986804178998) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 1130512368188047382) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 6124994649384040972300) (lf 3293511) (lf 3293511)))) (node (node (node (lf 109960827576454) (lf 3539325) (lf 936849887495585812) (lf 109960827576454)) (node (lf 130303739125901) (lf 116554273030168) (lf 130303739125901) (lf 130303739125901)) (node (lf 6241787917) (lf 8486403099391829803072) (lf 6241787917) (lf 6241787917)) (node (lf 2007267) (lf 1130517868430622782) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 94567328596012) (lf 936833391868379162) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 900805693153017884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002018649834406036) (lf 1026937269984641108) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975227999) (lf 6124994647185017716744) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1279038238836817932) (lf 105562445267008) (lf 7969786166841337839658) (lf 1279038238836817932)) (node (lf 9371810785588483047582) (lf 900814490588217388) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1827037) (lf 1130514566271811592) (lf 1827037) (lf 1827037)) (node (lf 3227943) (lf 999900281473581064) (lf 3227943) (lf 3227943))) (node (node (lf 3020201989) (lf 139647037456490) (lf 972891875701358672) (lf 3020201989)) (node (lf 8486430125394151096454) (lf 1035927976699150390) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258185) (lf 1130525562596212762) (lf 7047258185) (lf 7047258185)) (node (lf 3342673) (lf 7453223273088327909388) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p40569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37cc96d930d002a00a40e38077040e4cc299bce4926670af49844729857a019c99981df266e06c4394534f90be1d7a9a6c06700ed4d063af885f0e994cfe92b813c8f3f1e7c6b94729857a039499981df009a0234996806708861b841be838101a60e0c18a9327267e09749a1821f269a392424580670d161a0c2f184a307f601ec6ec805d0e511e7e11c8e728e530a849a082cd816a1d4416687290f3d4d366ec81a11be54d2e2c2865ea6934d1c6ff81a91b994d1e0d081a51bc94d163078de0a687021c0448deea683038406e8d80a67f077c0268206a66706c499952f5811a064c97a475b90de1d6a999c6e1057a0e04184933300864cc299ec04301514bde97b8734a67714340a0533980ce4cde184821ca66b21343b75333857a019c37083810612039403b93319c1a4cbe72482331ae54cb60f3825aa65717041fb53298dc20e3c97fc30906f1110e221930f1cad110e97f84430dda1ba4162828f05724c2473a52ff83624bfa992c08d014d4c8e0d0813ca5ff4c8c22182831cae4c946c586e125fe0df415e822d1c614c9e0c5930ca64b4c8c0269246a647110c990d30f26394c7e438876ca63b1bb43748293052e024415c9318a6370a5c98cc1e104b54c5e2558578a62b21bc3eb53138eda4c46438874aa61f06c437082b307260df2221c4431ce94c360478172a5df1a3c341806500ce0c74977444388864c22985c0bb05b14c2637081b107220df2983c0e300ed4c160db92da88874bf472384430566395c12f8e1904c236bc15e8e31009a491c1168d8a8eaf21c43ab4443a60e39d41c78e570362110c37082091c32089c718930506120e02983c1b10dc20df4982c443057a0acc7188e57044e082470c53039106215297ec09125f94c060218076908721dc42152ff872239d297ec2b904ad08462c28ebe8413082400b8210a5f71b84185839106f14bae2bc8ebe8887110c97792eaa5f304340bb52f790de1d2297ac04b01494bce24d849725e33a949348eaea5df1b8406380c907014bae37492eb05661972975c44325d21b841bc92eb1b1639d41c78e57045a08cc71892eda5a63862975d2cf00ed4ba637092d7817602f41c052d383be0872968c4f902554b3e374868b0cfa011c02485bc88874b44374868b0cfa16e42db84430cb611042328b79259e2dfa221c6e90cb601542218ec10d161a0c20d8ea524664b4c2f252d18dd21a2c341867d1d764b4496b85b90b6e1b3c7608055170210a42178eb50887110c6c552e780d20eb420052e580324b8e0168206a5c30124221473391021ccc439c8730dcd4b5e374868b0d0619f42db86cf079e2ecc5d0891f08d24b3a968d2d125ad4b7e513852114454b760758076a5b7023c0bb52d7a5a63aec34586831bd23b042f286e125ae14242858ebf1d4a06fc96cc4af0af14b5e2fb8b94a42b1a8490a52d5895e163a969c3091ce94b461858e74a59f117475752cd8d420dee28c86c886f30dec0668378a5971b841608651019e0df23d9c6430e2d1cc639887b2a54b4a943da41eb83d207ac34b52c98d3214dc36752c789d64b1640486c90e5f1cbc43552c382ca0602960c6a125514a2e94587b4a57f0bb495ec863257721dc3d152b990c61b22396c8650e5a1f3c1c252b78d721a6419186d0a56b1abc1f48510a56712dc32f52b18d721a6419186d283c7078c01752af8e661f2a956c6ad0e154aae39987cb070d1eb644187aca5531b6438547a58f4a0e1c39687cea54f2204952c8830f414a8e17681e58dce07943d252a1896e196a94fc13b06014a7616e929b842a0bfa42cc8590cf14a663bb880590ce201240bc81711061dd294bc6e10d6a1c5a78fcf731eba0cd478f52958f52056c3b4c72f0ed14a4e03985231e1d4a4634c86b70da20e3c330528f903e20ac3de528d9106205a945c88310c14a2607882d8a50f1a64367528590022036441880ca5071ddc940c8670f4949fe16b82d101a549f6014802b0b4549ee1a186faa4f30adc12a52778d3616dc37a84fca4eb1ab41a982fea4e7146c938c4cd09d149be00a802b07b949b6031926b81da01da934c09309520ed42355267820a0492932d2651f5e104c7cf5265a4ba3ecc20b8f9ca4c70494014820ca4c31b8492fc3410df5497621484111f45496e03483fc800f018c07580788003001c0018001091e104428583ef027e49663ee9257909a1d8292ac0c5019600ba929c6e710620796433887883c7078c0f28696a4a301a425483fca49f01a436786b70809493603180f3088e01e2925c0eb035e073a924c4b301a5491e075924580c601da921c0eb00c6111403c52418b0a48d236ac5390da948fe34c86d4a47b1b84639523b80c603b403d523990de1fea91bc58b0df548d66bf85471b0d119604983af08c948ce2518069086a0eb41ff523180c6128c21e83fe8887018c077844300f111962508464a45f128c21e83fca45b1b9c1c2887510ee1f32915c5590dba117431092298a96489e3738817244b220c43952238576095a910c6dd0c42117430b521f8d8e16ac90ec863105f21dc417521b8dce1e64429887aa4331b742b6855309321c1a90bc6dd0ab211742a844c5897a131406952158d8e1c24909c8612423220c440520f8d4a1494364520d8d4e1b22905c4d909b600ba904c66b05d5481e36f82e506960ce2902c3e90861) (ReplayFast.packedGroup 6 0x1b9c431887710e91e1e42987868f6b4f949fe87b5273224e460e93d90dda1ba49fb8db3036a06b496d93271b6200a46c782f91b8236e41cd821d056e36f465b8dbaa7ef1b849cc87b506b2280449c8c1d27b2500c0da81ad25b64c9c0b98029002a071c03b93f7280a0e6c6b9814f27bd5016a028d651baa08e46f354058dda1ba40a782f91ac235bc6b5821d056e35b465bc29304c232daa01d3990f6a4fdca019405027606bc6e654058f6a4e649fb89390296500c09d8dcca5ef02d497b8074a7cb24ec9fe87b5183a4f64a0293e51b6550163da939927ee501449c8c1d27b2053ca038dcd035e052aa03c93b27c95016a0287b5127630749ec93e51acd50169fe93990f6a03ac49c86eb0cfa1a349fb8077008e0124967850318222fd40fe811b1b6d4ff69fe8175811e041c0c48174a8071b8460083591a6d27fe426874e92731b844ff835912714ff63da8c1d27b24ff4a00cd6727ff018c02292dca7fb37cc1cd93fb9be208e470053f78dc2290c1ac8aaea7db01940828148a7334fb49fb8dcd273237fc0de896102954e6662e939924794fde4b293f7035a05ca9fbc18927da1bac33e868d27ee13fc29a832b27bd4fde62481b527da36c408d8a568e5f1cbc40453f385624b4a9f6cbc714ae04ec62953e7846637aa3dac7b527ce37d472d832507361bb43748e4b27e606b49938e0f052e07e45b053e78dc20de49f381b707020af415993ed27ee388472482271c194fb6370837927da4f9a9fcc6e1071e0de29ccc56b18a51ed69cc867d0d161b5c37482df06761ed444187a105d607cc0fe85b918214fae35086c6a7331b5c17293eb03e64e629fbcdf327eb06c49879305264e00a400a931d040d4fce04786ed0dd20b140d6817702e64c9c014801d002a071c1038077052635d412d822d056e388a715ce2b1c394fc644293ef90ee20629f5d3eb05ca1b5c19d87b50f7e220c3e987a111120bac0fe86d7255a19f434586e90b7234f42b58d28a7db1b841c781b707020b049c353eb85ca1b5c19d87b511061e8433e868b0dc21ba417581f303fa16e46ab53e98dc22abc54c856b15214aae95587b4a7cf0e446f953e5835a072c0b9486590ce21929f1c75101694f866fa81b51bb54f7e6ec93dd836a37ca401c87710054f6e16f82eca7a3096c71b4c1d870630749e8923ca7b330746154cb78dc232dc5b053d78bde31929eacded1bea1a3c3418dcd06420be460e8bc6a7a70e3c6f94cb7976a0d645aa4c1d8dc230741a58359196d30763708c1d06a22f62957c385255e1ed29e8c353178d4f3e16f82eaa79b39f424c8e88a797023c12c82570052033496d53c984820e6c9938d971b3a099470453c7835a4c9a0dac1b525f1063e047818ea78b023c01880331b46370c0c7c107031e05d29ddc2e506b20cea97ac0e525e94d266f7860f1bf54cfe16293490e524cfc710822f1ce54d2699f82c526923884113822d1c1a35cc02393baa46b48d46b3534985821b840d88381267e4bbc97e8315278a194410f848b094e12cc014930526864d243708381062a0df41c18dd900ba38d4733829b01c20b329e2c2c50f3e191407580d300264eea9e1c6e90b0a198a99dc4a701a54cc602e8e431c764cc40d4933aa74b126c24b93a4a7831b840dd830b07014efe1198e04a77b041c98253bb80c61ba403b80ef0cc54cfe99f82c126114ee623593b78942197a9cac2df27314cfe16293868c774cfc31d4781827a03fc07c8db28c77017c3a78781016a18ec10b4d97a72a365c6cd53b58dd24aca9d9ce3d24d238ea9d8c1d70b9a085a9d7c85f0efd4eb66e98dbb1ada4eae0a7813ca747037406c8d60a73f089c1168d68a72b09a41308e068e73217c39c535980ca052a97dcd7f24d235f2715d2fb0e524d649ca86e91ba238ac0d493a2a6b3020c04380891bda386c0db9358a72b035406e8d6b00c64e7a715c7291ba24e5422193a705421ba437081b126120e44068837905e64e842bc8e2d0a1238ac2c6865ea753183c71353a7893212749d2ce2724d238929d1d34b1c594e8602e80b5268205029cfc0dd01b235ac9808d98a72b03dc07f9394a73b1b8428685791c594e6e07080b4a7330bac952833aa72f220c3da5395a60a37b29c9c0cf07014e460498466a71f0bac9c6d2bd0d8d4e2e2bc8e42a713023405453878dd219729c2c5091a41365e12f8d96a707011400353818dc21a3c34181b126120c741c0537f9c4e173474c52259bda37ec2e692691bf11cce33c86e7244a2152385c7330e154c0e33c930310594df6074937b809a02929bcc77d26ef21c43c45375887a01e29b9c4af26b54dc602780a8a6df023402180a4a6db1bb43758043008a06729afc4a126bd4dae24c849d1d311cae3f080b50e561d4a391c72326d31d3405a5367816a0fc43a6936590be1f6a9b1c05f00c238929b0c1d104b54d7e0468466a6bb0e9c28683f6a6b71b842bc5359a5b60ae49abc02904b54d5624c849d26a3393c9348e4ca667183c1d3854708c54be604792f89b4349a474f47298e524c7497e93331b4238d299bc493093e38fc2c28e42a66303dc07f93051bdd368699b84430e524ccc98e82bd0dc206c41be8381062a36846ec80672662068402e80d904c20e0c153808926a24d54069848b05994d56374935381e6197a9a8c093123a183c731533180ce)) (q (ReplayFast.packedGroup 6 0x19e2a34c58d1cfd519e2398e7ca86f0b34098868f0d060d241909437036651961188ebca8c7075c19a825d0495518643787fb097551760d98dfea86f307417c943728c2518c1a8945ca8c706b4a31850d1bf249a422e8dfaa8c71b846025461a86e1b84a2f835102ca070c56e545f8dc22f2ca2ec56b177d0b3609881ad019e0334060868f0d061b846f6938103660c847118e2d059a30942a38e2724d211ac712802d0a1a096c70d8335177e0d4c62b4c258dc250dc1a5835318c10b360d98e2d274a033409893811c461a3c3418321035a37b4043819f019e030402d8c251c36096c12b802d04ba11ac713854726f60b4c70e80dd053e0b329bdc6e117a6329c1ac8c26984b06cc71680cd02624e0471181ad1bda1b8419a937b185e309c2b58c24a6f7033409893811c460a940d98e2d274a07049bd8e1d28b70e6c710537b835a37b4043819f0176030402d80dd059a0974130825f1b324dec7025459845a515e1188e54a8ab01440925453866a0d829e8c0cd018207440eb93d0a8a3391c9e48e18a89f194472b540da81a37c2a26c0cf0182119aa25c2a50536392aa24c0cf019a1b8424a84991d3e3afca23c5df0ca151163078eaa831f00c40198d99031e36e2a21c4671d3151061568e46a87f4fa49698e06a657033c06680c7018239f4934846b1cf600b41cf850d26560892969c0cd018e4b4a976c2f3019a031c9764ddd819e033406380c100b649a42358ddf005a0e7c1d782251bba1704a1ec40f07e150ee2e0821ea873127c97954378dc230341a88bc0a86b119c7555433909a1f12a18c2311d0d50be1c1825d05b150b672582f91ba94c4600780b526221c7aa15c75104961e3e413878ea63338247198091263150a60829424a84f0ad43285423a846380a9e4c1e1279105260328148a84b01940de8146a8470cd4723542188d6393aa0cc065020a5062a0fc1e1052550761578e1aa8370194a0cc1af028d1f863e487e0a82f023413b8256a82b4faca09d2bd279d5046026827d03c2081a989c335016a4c4c0b4540987360cbaa01c0b5247312ec91c8748a8030ad432d53f39c660cd472552ff8dc24bfa9f4c09127c94f563c08388a7a7039c16c53c9812209cc12c5321857e1972982c6c1065537060a78dc0a4330cd412547b781e21eda6dbc06727e52206159837c8f6f06b496d801d005206d4047868f0d064c3c3db832086bb022412541738f6a01b40b9835d110206d404786ed0d1e1a0c37481ad25b64c9c00e932106424f9414980f10f6f0ac4069821f09af191434586830dd2135a1aec17300da023c0d692db264e00a499741738f6e0d74706806d036a0d743db8dcf011e06b40b981891b6e053c03681ad2796381c51793c928051ede03687b50f6e081c440c1b50d1e1a0c01481df260a0c8240cc2c707111ede0478015035a05da26bc5e30946196a1aec06d011e1b840f9835d035a4b6c9938029265e07e45da44d586a20e121aec1f900da023c0f981ad264e4b6c014932f046e135c9f5886111062204431887710321edc350803500b61b5c5cf891b16c207d416f833b067e0d741ad824d09aa01bc51744d783e601b40da808f0f6a01ac36b86e1035a4b6c9938029243207e49978bb516c22ecc26b832316e14cbe37686e9052e0a54957c2af04b54866347868306364c3c99744d786a24aba26ac78b0f12217c43887210e9602d490c84d509ae003a957c2df272a0cec11992ae9b67221403ec8770f6d01b603e8db3280201b49fd532da7d649ae16f92be80db01f46d9806d0e8f018c022926a80db359c03693d300da1ed434786830e8e0e6c18d474780da1ed434786830e8e1e8e1cd831880db01b4a0287478f6a0c346f9406da8124c3c3d1806d00de37d49f4805b00fa36cc9ea82b101e20b6412e932d039e16342c18179032637f46ff8d93092212ec042809f0ffe1f243a3532d9b9a069c37080c103664cb46ff8def26860a94a088df90a1a326c62983511a6d504603387b505e649a46fd8497016a1d2c3a6875110e2217c41387890fd21d7c427824d03a20034004821f08c605042e085df0ad6190470153e98dc201cc3d182b306fa06fc9f48dfe8f4737d437087a2a81f01a425183ad07f91d163c788270e8950366f5940b81ce0a0c16c54098cfa1a0c367832f1be5501e04680e705064dea9fed30f1be11e0643287ce80fb1e046f9832f27fa01f46b353fda7fa1e043da9403029e373418694059bda08c470054038dae1b845578a5714ce0d449ca53fd8f021ed43708df3065e01f46b38233045237c46f69329061a37d46e6814f0f472abc52b835114cd01f608a86eb0cfa1a3403187a3143213fc2818537009201f23d1c0630dda1bac0ce936d260d1e066f987811bd60e6c6f882351c011e063c087a31acd4f960f382b704b51e8e9f292468f031ed46f98323022a1b849fe8aaf14ae22fc556878110ee218c9f585f7047208dc1188aa71be237ac6f6821905a64f94103478185be016c3da82f30dae1e8c3db82eb06760cfc0fa81f904520d6c1ae824d1bda1e2c186885f1b9a1d7c3c053fd829e3734186839b27ef37b41168df0a7cb045437686eb0cfa1a3402a804d0a06067450cca19022e046c58a4a19950a047450c53d9881e37da393c78f001e209c39353999bca1c146f44db18562087265bc6c71273) (q (ReplayFast.packedGroup 6 0xbdaa1fc14f027d0d860d682cd27d24d0c3fe819f00b60d7ca1e80b50e9e2134412944d28ba0d84723943f1c790d861af944d28ba06b416693e926861ff40cf805b287a02d43a588710f120cd4a3f824b04ba0d82a3fc35f059a0f9c06680c703a21a2c34185e3043d0d861af944d28ba0cd40d682cd27d24d0c3fe819f00b650f405a874f109a1f141f381dd01760334063868b0d06178c11182d905e60e0c1b0542f80b602d43a7884d0f8a1d3442f87db0e9621c43c4840f07420fc42e0821f04460744179824b285e0d82a38cde51b9236ac07f817b02d151863708c6118ae151c2868de0a8bb0b349f481ad289f05cca23d3491c0551063078462a87f067c0d781b31ba6390c28687050a8e15caa1ec2a5288150d63a6885f0fb60e7c016805b081e50ec1f8542185e608723fec35f093a126c0d98ebe86bf077406780c10cae0d7c24a848f0faf119c753435f83ba033c37080cd0cae19442e082cd035a4fa49a1819f0182016c3eb835f1c8a3acc1528415016a1d3442f87db08ce0fc41d38eac86bf1f5c06786e1019a19442e081ad059a4fa4060805b08361ff41af83f507e214341cf83a708d606bc6f0435fa686067c06780c10dc21f6c3ee885f109a1d343b080b5054a37bc0d78dd301fe143423381411c7a0d7c1ab854718c11ff602d80c1019e067c16693e9035a4d0c06686e10ca217043eb841b0ffa077432b81b309763ac23fec7fd0ffe217c3e487db0ea60fc405a839f074e0a942358e3ca7cf0a94a0147d78fae06c474347d783ba033c37080cd0cae19442e0805b08364bcc0d88e7f035e376c28687d707e94bce0d981b11d051f5ea3087d684c74ca473741dd84c607740d88e4a83bb0b3413180cf019a03040ee93551cae4cdc726849508ce393a0eec2cd27d2098c71982a5035a37c419a9343033e033c066805b0dae1b8405a874b10e21e249798e4d24d2393c99b8e570c1e31cc62e8251049e1c042a0854903b707740ed93d98c521cca99bc6e1288d4cae1528335001600340b7846104a14bce0d682cd27d24d0c1318e33054a067c02d80b50e9a217c3ed80cf0182395420d92f307e20e7c1d39420a5e7033c06686e10b821714a2752d3805a087217ec50d0e0a315a131c1ad059a4fa49a1819f019e0334060805b0dc2098c32885c10bbe0bf414f81af03664b4c05a874d10be1f6c97982391d7a379c9ae850d1d5a0fdc1cf846aa5e706b416693e926860a7c0cf805b016a1d2c438876d019e37e474f8e3b1bbe0cd407f816f0a8e4bb69c88e98a5a7033c06092d31d3e125ca2152d3819e030424d849528690bf60d98263059a033c06686e10ca2177c2e081ad27d24d0c0cf805b035e06c46ed94751d0e39ec741841b0a1a126c39583f484c706b416693e92686067c02d86d70dc21ca4a3a932b04c60b349f4872928ea0bf4969849928fd4b4e0d982cd0e524fa4a3a826305fa06b49a1819f00b602d43a7884d0f8a4bb4382945d1c860cd41b082f325a608cc70b52ed835a0b349f493430e5251d40cf805b016a1d3c42687c504c60d94179836325da08cca1f52ed835a0b3419a92d327cd0bf60d682cd27d24d0c0cf805b284606cc75f92f3016a1d3c42687c506c208cc9764263859a4fa43949475035a4d0c0cf80cf0182016ca3882631c06508c0d781b31bd23afc07f92f3016a1d2c3a6887110be1db43ed816f0a8e3abc934846b1d4a0e7c1d7850d07de103c74b426380b606b4166872927d251d4a389343033e033c0608263266e181c307860d28fe02d43a6885f0fb650f417e945d1bf606bc934846b1b9a37e41cf83af0a1a4f641f7543da8fe1c1431981b3019e030402d8eab24d211ac74f839f075e50f2a3fc49f29050bf6370833518c206b416693e92686067c02d86d7016a1d2c3a6874f10e2217c426876d0fb61f141b382f3035e0bf407f81690ab60bdc2688c569bbb097c5b242fd859a37746f042f785fa0bdc3995337a686067c3708def266e06bc0d980b51ba6390c3a6874f01fe1c1442f884d0ebe2094a1b93b30a1a05041a58c5684c74d0c0cf86e100da30741798263266e06bc0d98dd31c8603fc9d087050a1a352c2a393b284c7067c19a923d0e021c14131947f0f1221c43a580b5290712740d98da0a90349a4755547f858e093a131cc5d0dae12642a08549016a1d2c438878904a2093c0ee81db04c551c69f49343033e1b5c370932b836637d47448e371d0606bca388ddb016a03fc3a588710eda1e243f4932b0c1e151c23183a902d6352c006816f0756158437f824d066e098e1318732a657067ca3880b50e9a217c3ed8e7d265649a41798e7b28fb14349d0536ba6d63a9424a8eaea8f73a0c0de8ddaa8f31d2405a5477a6be39f2a3ad44b053e38da166c1af059951ce21684baa8e3125c24d8e7d28df49a473d546ba8d60aac1568e22a8d738c41548e889b433684755543da87a3a4aa2fc5471c9d50de38285470ae10bee3708e371c7a1c142a38d4685eb0bec17a87329c1b183c62e42cd859a38346e8531981ba037c6ea86571bc538361188de6859b1a3c3418131059a50dca358349064206b41188e01045208b417c81b328ca0334a2f8335263238341cd937b02ca070c5654e0d9c6a4f24706545fa8be2f02a36c60f1c6d50dea1b946b859a04c4066823127023a1a42bc87710ae) (ReplayFast.packedGroup 6 0x8e4722543b8122096c00f944c9d770bf475d82a5292e151c0d29319010e016c37094891d4e03fc06f8491016a1d243a5874d10de21c442f87fb0eda1e243ed877f02d250ec32885c129363a6499b8e2705f2075c10b543b9d4e124406280cb017e12c474c84152876525412554978a8e4c6401a86ed0dd20194a4b84a70cae51349c88e3d1c9e03cc069808d1b4e0a4c13088fea89b1bb4374809104ae096c06981e12899525e98c8ebb054a0bf42a381a5010e016c75380df092202d43a4886f0ff6525ca4d8e99266e389c1188eaca937124406f9499882a12eaa4bc0870a8e3a9c06f81a500b6124405a874d10be1f6c3a588710f121db40328035018a02fc2588e99082a50ec125949502d203dc0a3543b80b6074400681d707e250ec713549582f20974055809d1b4d51a604882cda7ca0b3298cd319292a0b04a348e82a92b51a474193091cdd524e01080d2a6330bf498c549184be4cfa98cd3190a8e39f416093091cc551ee9e08e6ea8ef4c3c7295469866a390c04893e50576517e12d8e2d03c208a470b545d9cfa0b049e08e62a89b03a414b538581220aec12d802d095a11aa98cc3351d77151c17e8eb79c7a02449f282bb05993a06253868b0d061b8404893e505761c9e2f4865085fb024c2568466859b096c71381e1026308a47094035835a04c406e80d701be00d46f88d931bfa4d7c32b945c806b04c406f80dd059a033c06681b1036600d49c882fd06c21c9c7408e831d563afc19a8e0c9d031c9c17e80cf272206c43708e8118ba318475b870528f53ade17e8e81019a033c166813101ba037c01a8361035e37a475a8c4f0a12163475d4e818e4e033406782cd0262037406f803506c20bf49c881b1035e0cd46ed8e891cfa183c75b93851d013ade0d8813101be1c9c19a94688e4f033406782cd0262037406f803506c20bf40d981b1035e4fa406386e11c6e38ec6e98e431c8e38fc3828d250a12390421d8cdd07fa0eb471c84271c890d8699b8e4d0cae3a6a17ec13101ae037c0678035272206cc0d881af01ba0b349f480cd0dc21ff41af9319066a0bf4a4183611d561c143938ea90a12315a393c0cf0262037c9c883610b1a3a9a1b0c0350366033406782cd0262037406b80df05fa520c9f4835f03621ff419a81af2632151c30783611d6e054c52b43618262037c0d9858d1d610bf699b87271d3500d60d981b1035e04c406f80d7059a4fa43708361006a5134a2f833518ba313c63094610c1e1c1405782fd1bc9518675f850d1bd1517e7418ddb1d1239fc6d1850d26be51ec690544d8dc238dc6e98e431c8e14343828d24806b0d840d981af036204c406f80d701ba0b349f4923d26324f6419a82fd015e151c01a8e5285fb511417e94499b564d7c75842fd8dc20bf2a22cdaf26be3ad2057ceaf1d561c14a304035859a4fa409880d701be06cc91e81b127b20cd40d7931901fe0d8405781ad268603341d385471d7e36ac30780351c2e501c0e0940aa7b33a0c73f8da30a8e51da98cd4891b224d7c6f1523d9c86366c71f854726be38f21b0c1b3035e06c409880df01ba0b349f4931903ba0d8491e865727e61f5c729523d9cfe3ac419a87d78a1a313a1b0c13101ba06cc06b83610e4f195c6ce8e5326be517a1b0c131019e06cc06f80c11d62151c3eb41dd9c66195c71f403580b600d40ea872704a104c616681ad019e033409881dd1bf249a499b945c83bb04c40ee81ad059a4fa49a1819f019e033402d923d035e06c40d99473289202d43a5874f10e221343b687890fd22094a47933727b205aca268360a7b3523c93486d70dc25244a46944501fe05bc19a83371d0639f430794411a9600341d483ab0ac21bfc9ec824ca91b37a4a468e88a92338dc9d98e43286e391aa47cddf1c7639eca46c0ff066a05baa26c16b02da03fc19a8ddaa88b376c6f0932b2881510e3829444a5a71c142b847538ea602d291ec13103ba06b416693e92686067c06780cd018e030402d81af036206cc3fe947306be512419a80b50e961d3c438884d0eda1e243e2944325a649a4a419489247a03fc0b4523d866a1b5c2ad948b1d561514382923d289a0d9aa45c55b066a1b5c370860f0a92076e639824f04a21c040ed54899bca151c6f054839d7e151c97852d3a7d20d7c19a8ea51d3e151c3828e9906ce11ac17992d2a8870b3406680cf026206cc06093371d3e151ca215473a8e60a941538e7b266e3a22a39d3e91c6e38ec99b943ca66750f49995449819e0334a3994391d3e5124a405473a66e195c74f84911d353a8e99b86571d4651cc74d47fd9cf63a0c93485471cf90d7e9d985471c8504c60d682cd27d24d0c0cf805b06be1ff40988e031bde520c15380b4a8f7183c73e436181fe374a098c13106c20d7c16693e903624bcc71b8e892912376c2868e7d0c1e151c69053339c6e0a9c744413186c21ff41af81ad059a4fa49a1819f00b604c40dd947b1c6e3a2415380b50e9621c43f49489266639f2a44c1ad059a4fa49a187fd033e016c1b0835f1d1238dc15380b5019e033406380c1286b11aca1a83af1cf14e669a186e1291231840b780ff27315226a1183351ba6390c382850d0ae5521e05d80c1015552163828366a9071ff41af82cd035a033c06680c7018251742359435075e37daa3fc415029e01d2a26c6070c1a)))) (q (q (ReplayFast.packedGroup 6 0x16c157941704ae096c6d5825d03a200c404f845b02c6003a17ac24f05ea14fc30682f70ffa035c06f94a727b11ff629f824f05ea183417b8723054e024ca1c81a5010e016c05a874910de1fec73387290ffa5264a578e7e9ccf093ca1c8087034a14fc17a860d05ee1c8c153805b016a1d2443787fb006a0ac47448e6724d2524a733ce7f2652399a4b5c0b50ea31d2443787fb29310bde0d28087066a0bdc158934701260bdc068846b005a0ac4152943900b602d4959874f0ea21c1442688270f8a213c1b3863f05e6019c2e0822085ef49a44b580d701be511438282f70d161a0c37085e318dd25ae152923d26e225aa959c6e92566024ca578eb4a47b50e402d80b50ea2209c427874f109a1f1403393310e0a0d9c179923d0c7d4cc601a8e89287249a475294ab1d6948f62e082228c1b0bd4998860c9c6b1714717460d85ea183471a80dd01ae037c9ec930f247938d629f824f0c1a1c8c15382f524d2024ca1c81a5010e016c05a874d10be1dfca34949d295a38d4a57c4a108cd52b6a1c8087034a1c8c15394ab80b602d43a4886f0ff6526a715ce2b1c415276712822d1c9951a61279439010e069429f860d0e460a9c02d80b50e9a217c3bf874910de1fec17a9269006a3a24a349493a9324c3c73d54699c6a3a6a744c09328d138d6153803500b61b847148e7f03ae17341c082f3042d1836127868305ea49a434585ed0a7e069404386e1066a0a94306870518de4dc474480df1c693a26382943900b602d43a4874f10de21343fd87c51d120d9a9b8c4a127213a2604984670e0a1b8434192690d1617b4637943909423a242e694991c513a2610a8e248c1b183406b80df2889183671882a50d0649a434585ed2872016c05a874d0e9e217c42687db0f8a18349348ea5012650e401a93711d123ad4a34c4a101ea4f06a49846a9d13016c20a8e88a6e31b84637821506cd3a26049856b0c0f0fbc2a2c39f08d114fe12785450a7e4fa4a538e368a7f1514303853f05720abc711822d1c9514fe30382f5012614fa71ace290b9a3a6a391c4431d11181e2a282f524d2093ca1c81a5010e016c7238e1b1c6e0aac9b886070e4638d29b8c2f52663024c9b84e358ebe00d4370838105e64cc46e993c11c69151617a80930a8a4dc60688466a68f037406f923da9424d7c728496b8dd2197a306ce31045a395a2a2c2f5049e181c2a293e92872021c0d2805b287a02d43a88827109e391c382863f05ef1704033809305ee087a303c093006a035406e80d701be48f412d801f01a6128472894171b51151612782f50126151429f8705049e50e404381a5069251ac02d80b50ea2209c427835f1c36173431f45458126391c29fc25b05ef00b423442f58a8e25ac17a8e7d057a0acca4b42f58a8e4d1c71e896b053203241278eaf0a7e1514a1c81a5010e00d402d86d70dc20cd43828c730c0e183417a82b11c9e037405a874f109a1f141b382f305ee51a217ac24f0a8e3abc38293471c7a0cd44b5829928720694043805b05ea4dc405a5469829652229b8c6e100de296a17ac5471c4e1b84382833518e61834303853f0a8a069436b874f109a1f1417a8366a68f093ca1c8087034a25ac14c805b0a8e0abc72780dd01864f947138eaf057239f43828ebb0b8e3ab275dc0b50ea2209c427863e92d74d1c12785471d5e14fc2a29439034a021c01a805b28d238f41538ebb12d639f4a4e80b50e961d3c438884d0f121f14a539370a93b0374a4e496b9c7a1b8419a870512da25aca54c0f301a53aee12785471d5e51a471e82a7268e50e40d2808700b63aec05a80dd1c9e4c3c73e83350e0a128c74c86e109ae3ab42e28c6e9d77093c2a394691c7a4d1c01a86e1015e39f41be8ebb1c4e529e9878728815f1d3c42687c509463a640658eaf054e069419a870506ce02bc179814aa8d3151ca345371806a1b8471393711cfa3aec1be53719c4e075c15381a5010e1b5c19a8705049609441b386230c1a0bd29a3c24f1d253aee1168e63071e393a749c6e90cb5093e17e824f1d76195c72982391d79093e75d824f056a0afca53424f9d763ac401a86e1049e3a4c721937103464d1c7418381261e0c54a53ce5328cb08b471653718dc219442e08ebb1d565294741937128ca4c66246805b074e4c62a52c6e10ca2170424680df010e016c15280b50e961d34438885f0eda1e243ed932b28f6519674f933728ca38b2a3dc05b263310541f84e939d760244a2f424f9d763aac75880c5017e3a4c741945f1c86093ca3d9346849f00d4370837d1d763aac06f9319010e016c127829b1ca651de1c78e6e849f123412753719d56123406f808700b61f6c42f874d016a0a6ca3b4e939d7602fc062848d01be4c64043805b0346517c72182a5049f02d43a588710f1211742368473049e3a4c6d5825d26e1517e9f2945ea94708e474354a181ba035c6ce4ebb9d760afc15a80d10186151c23394979c9e51761168e269d77151ca4b945d27223aec2a38e7d261e527e3748662a8bb3aeca4f8547034a021c01a86e1091612c42568e991cfa517475383812912037c17980ff0a1a4e8414d949ca93f151ca4f9391006a1b8473e8e3d06fa02449f282571c4e0b4c1168e4ea93f031425682cd859a38f2a4ed30f1c9d3aee2a38ebb292f129c9c894958cae393c11c8eaca89b) (q (ReplayFast.packedGroup 6 0x4ca2098c1311c46003401a86e10af2058c04384af096612ac73d87231cfa17341d39319297a50c63ec88710fd104c600680350262122c2478493091a51249784131801a00d437081310af13ade04882af01a5181e02d84151d6d0fae19a89528263068c0068163010e016c25784b3095651ac05a874b10e21fa40988e251c4e38c41d394b48263021c0d1805b016a1d2c43887890d0612cc34584af0bda12ac06581310c0e3a62098c0870346016c05a874b10e21db40b1803502620cd40b78c5b01ee03fc2e681471bd104c604381a300b602d43a6885f0fb6258491e85cd27924c64098400d87d648e400693e7a862388a91cc491091a3682006c00d07d6058c01a93e728d6530c93480870346016c05a874b10e21fa40b186e124725314a31833518c252dc0d1808702c61d2c438876d066a05bc07b8069006a051ca4654c5880e01a41cf83fca96f5104a5b54638e9e213441281a302c6518c4b054c38dc23a7c752870518c2276419a8e3b29830abca5d53e78346021c01a805b276a0ad4034926929764f9c0d18163010e00d41549403085a3ab47228473066a36b44a980e701a5500e02d9402a7cf38bc21693e71c3552ee04882571b4b0b54069400d87d6058c043805b0dae1b842458da51d0639ec0d29269096239f4a358723016a1d2c438876d0f121fa4a5e800b001a0ea41d5816f297638dc19b860f1a96093437f862908de1ccaa5fc4731b4552f6a208e37297711cc29f8da2a96f1c147555463a5a63aac721853f08e636aa6d2c3eb00b636949ccc4b71d253a360b186e11d3e3894752870518c20cd471d93c9045238426d2c1a30916021c25684b11d32389415480b50e9621c43c48607855202fc062808708da11cc7468da50a7e013c71d946301510fae043805b07ce123c20a8607276a51ac1f58e83034a500a1f5c3e70c0e4ed4a358415091e058c043815d006a016c0d180b50e961d343a7887110be21343b687db104a3adc07883eb012611ac010802b01a60abc0a3939887d71d3442f87db0e9621c43f4868307ce1a2c2f6848f02c6021c1f5947b296e4dfc2e694b5a88252d2a5cce1b0a7e3662a5bc74d10be1f6c24781630d060f9c34585ed07d651eca59ce310b923b021f5c6e1074e0fac7558eaf0e0a351a75bc3e707de0fd41cf83a7294e4dfc7574607882a123c043805b0c0e3a0c71181a51d6e51aca014eb7891e021c02d84ad1cfa3adc98c85c91d0d3ade3ed885f0e9a02d423982a31b9f368c29f8e368c0f123c1f384b7010e00d402d81a31d6e51ac25a80b50c0e373c06580c5028e517e01584689b9f021c0d1805b016a1d3c42688250e9621c43b680d1018a058c0ae939928be4f242868dcf04523742303c74d10be1f6c0628415091e016c3034eb78346034406580c5091e021c01a805b1d6e52cc05a82a5055238b470d850d04b637440148146a967105424792389d6f12b40d18415091e021c02d94b3016a0a941548eb7296b386c29f84731b3152ce02d874b0e9a21c442f876d0fb652c41f74de79bce1724716850d1ba1379e75e850d1bcd52c60d18163010e002c1d3816f066a3adaa4ec0b5268204fa0b1c1630dc200d4a4e8578a95f0e7c1d394a71d4d52b62c28e7ea95716149878e7ea94f024c23552efa5de034aa4ec163096612947495499894a12bc74d549380ce0ac4069548b8b0a3942a3bc58528d336a429f8e3ea8a3391c29f8daea76b1a2c34186e12769076e3c481daa66f0afc99b54498d161a0c37082b50ca24dcc2f453d9a7b215e2a22d3c31d470ac475154178cae08c475953d9895e12cc7524ea98832105475485811d4d076e19a82a5010e1b5c37085490a82183c0ed53b5856a1c9a9a3c4a509663ad2998c0930956119a959d3e925664ca601a935aa5671294a4c8e3ea47b0ab404381a300b602d43a6885f0fb600d43708e3d1c3648f496c8e3aa47b00d437085cd263238fc733c4a50af12586723809127ca38c4114945092b70f9c24a848f1c7a3a04753445b853e0aa470e42f78dd20aeca1d866285eb1b8401a824e84c71b84127c4b30af1058e12782f502c60bdc2a28e8308b6098a2a2c95b010e068c19a854492b7035c06f94488a8b024c2a293b5295e3ac22a2d2691d7e3a7c24e82a700b602d43a6885f0fb61dfc4ad80670e9e21343e2874b10e21e2401a82b11d123ac42a2947b0b82087c11181d105e6094431983668a8b024c2a2495b9d7e0a9c74f803500b61a2c3418e2d0bda075c2e6821712b60bcc17c814b1bc90bde17a81631c86024c9f28e2d05ee024c157945e82c7093c17a8ebf006a1a2c3418eab02c6035406e80d701be394c6d58eb1261e0234741853f1c86183c19a89611cce0ac406984a31d3e178c75e85c518d5399e75f8e2d1cce171c75e4e678d161a0c2f28c6a8ffb38b475f868b0d063a7c2f6860d8b9a31aa29fc2af282d058e12782f51d56058c741853f04c738b413187288a7f0bd422dc2f7006a1b84159947706f9058e12782f51d7e1264043805b03460ab405a874b10e21db43c4816327d2390c307833529160944004816882c7093c17a8ebf0932021c0d1805b055a02d43a588710f1238b40b18e430c1e0cd40eb825082c70bd4716824f1d7e126404381a300b60ab405a816305ef08b4729416381221d2c438871f0e9221bc39f82f5010e) (ReplayFast.packedGroup 6 0x12dc057d49f001b058c01a86e1058a003403393e9056202bc24581310fd20d84703872309320ea407a80d313ba18e44e84e07a872058c01a875112c34dcc70a47e98262122c15883e7092a0ea4744865726d50ea69c88ea68263122c2478493091a4bc499b92ec815f04c405781a3261e52ac3bf40afa61e02bc098800d05624fa403382c502c600d437f836112c238341d487e892c339fc39180f51d123a7c06943a9866a15144a983a88fd31b847238e371c7e1c1407a89dd01a51bfea4c810103ba11bc37f85450ea11bfe73f84a31cf5151637083350e0a3182237c1011d6a128c75241dd9c7e128c71d4101894e12c474d40afa61e04c400682b127d2058c043803500b602bc0ee9333016a1d2c43887e902024acc043805b001a4fa41588131015e077499980b500ce058c01a86e108de0cd463089530e0a0ea606980f51d690776162805b0dc2194432b81dd0b8239fca578eb3054a106c9b340af826200349f4808700b602bc0819333016a0ea473f84a51d050ea63a588710fd204c4081800d27d2058c0438e350a8a1294255934707563a9a081c4b3094e3ac2057c131001a0ac49f48163010e00d402d83a9266602d43a588710fd202bc080ce371cfe1c8c74483ab1cf902be043805b016a1d2c43887890eda15a405f8131001a0ac40338163006a1b5c370846f066a3174630942f02de05b438287031d2e002408181011d6a119412580af0c461844a0b446f8e9e2134412816325a625821d4c0870dae1b8425684a71d4e39fc7038e3e826300d4370846f02624c3c2bc877e82634c3c237800d0562021c01a805b026251cc05a874910de1fec1d486ff1c1a3a0c9b98e7a9d3f48f473e4e0da7d2058c01a86e10af21d4674f8e431d7e49a419a8e0d1d551bfe99b94451d3d0ea6043805b08de0034158813128e602d43a588710fd21d2443787fb27d2058c36b86e10dfe1d4471b87231cf649a41d48e7c8dff11bc751800c826311bc00693e902c6021c02d81310dfe4ccc05a874b10e21fa49598e370e460eac9c88e7ca5671d2c43887e9001a4fa401a86e10af215160b180871d7e390c2a283ab1d551bfe00682b127d24ca474181631c86529419a86ff1d5504c6237800d05624fa40338163010e016c0989333016a1d2c43887e90ea238dc39183ab1cfa024ca1a475188de003415893e900ce058c0ae80350dc203c4069895313ba1c14a11413188de00341588067006a04c407880d3011a024ca338da282630034158846f0dc219442e0806702c6021c01a805b01e2034c049895313ba04c41ad80b48dff254c233446fa61e1d421d5c3a728810ea630794bd18ba352c1d483ab066e1bfc23784710e651d463a893989ccf390c2578e3a9c6b4fa4721874910de1fec9594751801a4fa40b1808700b61b5c37084b3095a12c43bf87511cf638ec74f8e991c0f0cd41528c5d18c202d430486110e061d2c438876d02da518c0b7477f834606947414751801a0ac49f48067010e016c3a880b50c8a087c0ef877f054a3a1c11b8e0e8eff391411b8e0682631d3442f87db0e9621c43b6931928f652c473e400da61e058c01a800d026239fc07a877f0916195c9e68e3528dd1dfe00681311cfe00d4370877f1cce3a0a3bfc00d026239fc07a8e2302c6021c01a805b0dae1b840d2877f0cae51ac39180b50e9621c43b687890fd238d473d806924d239f491e80d3055e38dc0eb860f288231746a5824d00160ea41d583370dfe18a40b594178ac21cca91ec09128da274271ac7231c461a2c34183e70b9a17b44e489cd1a86316c06982af1c6e0b3c1228b9c8eff00340988e7f1c46021c02d84a10946129c73e8e7b28d61c8c1d385cd016a1d3442f87db07e2106c7434131801a058c01a86e10262122c2bc877e9c2b122c9c8936a8eff122c3bf94391d7e127424c948129851dfe24593b524d2195c75884971d4d04c6098800d2652058c34586830dc2031406884a5095e12cc2559347293238a475385ed0b9a350c62d8d470c1e0d4491e8ca10b970b4c12b4131801a058c01a86e102621dfc2e58e2d1c5238c438280f518c227644ee80d3066a50722e5c1a3010e016c00681310efe51ac05a874f109a20940b186e10b9649a470a8e35066a3174a218c609c6b01a401a8e3526c33ac472180f51d6d38d60d1816325a538560d1808700b602d43a588710f121db40b18eb512c203d419a81d712a605b4125809d02f209740558dae8b9751ac0b180350d161a0c37085ed2986172c2e689c918b6351c19a87052982390a2e5c74b10e21e243b681a302c6021c36b86e11d7e258419a81d718ba31840b6816f0496316c38180fb0206040412e86230b961ccc6e5817d25ea36ba3bfc657282e38a2098c00d02c61b84098946b0efe3a342518eb11c523ad43828c61066a38fc9e482291c291dfe0b1868b0d061b841f385ed0efe38b471887051c6a351a3bfc1a3010e016c05a874d10be1dfc06880c502c61b84a6385cd18b6351c19a83590e0a390c9b08216a98f068c043805b016a1d2c438876d02c600d436b86e11d7e3ad44b084a1015e0cd4a62cc5d296f31840b6816f0c1252d6308870328c7158408181010e6504c60d1800d010e016c25684a709623a9c7148e9b074e0aa405a874d10be1f6c09883f108363aca098c5c91d65003600681310916))) (q (ReplayFast.packedGroup 6 0x37dc6c9804f01520b4c70082372819118600684b302c612b424580c50cae309415a803508c2389c1668dfb1d560aa4044863888c3003425981630916031415a803508c206d40bb802904b627241528da98552386a4e4c3a70116105432b8c2500b601c405a874d10be1f6c6f383ee88c3003425981630916195c6128ded055201c42e48e008263195c61282b5001a00d40988df51cfe023c0bb801d05ee00349f08df5011e00d40bb81071b86053c9e2817300b6122c25684b3096239f474189c91cf504c632b8c25056a003401a846102621fee6fe8467811e05dc00e82f781e2034a098c657184a1184006803508ce04c499b8df9011e3832098c657184a11849da926908ce04c41528089001a00d4a24816324720bdc756842d2805119e32b8c2508c204c41528089001a016c247932902c602d417b874910de1feca4d8dff1d56023c2334c25801a00d406b80df1b524c9c6fe4461801a12cc0b184b1095a122c06580c502620a94044805b016a1d3442f875f08c2309470ac00d006a016c6fc81b502ee377c01480f7020e37140a7813d05e636c2612c00d006a016c17b8dfb1d5606d40bb8de101ee041c286943f1b8d11860988089054a003425981630916016c05a874b10e21c7c25884ad018a1e7c044800d02e600d402d8df91c4a3a640bb81d708c203dc083800f006637123cfc00d0966058c256848b018a00d417b8dfb1d56389c31cc1b502ee378407b82f928f904c632b82b5001a00d431c879f27d238fc6f78131011e3094706c0f1292530960068def036a374c047803502ee041c6dd814f006605cc02d84ad096612c41668e4308b22726230894f882a143403a83ef0fd34c5439a4361801a00d46fa8e37011e0d823cfc639056a003401a879f276a01a41f394bb276638fc70d8e4501161234154842d26e6058ca01479f856a031425682f7059918e606b80df28d1116600680351bf238ec1b0d35702ed0bde006845d02e5058e0d381ab1bca06d46ff40af9c7a4f24709407180b6022c3959318801b00d400680d501ba037c03880af294239440468e4902030b04253930925dd02be9878071801a037c06e816302020d84038948b1c1a394a038c163001a0d8408080710e46037c01a80af0562037406b82f71d1239f4307806f153101c61b08335006a058c00680dd01ae037c08082f701aa02bc4a99493001a058c03884bd186902be05793e68753388c391868b0d0617b473d85cd1a8502be0578361801a03741b094a11c6602349f28e1d001a0374a2b436182c6003406b80df02021b84a2894771b9e0d849f48e430e0a01bc54e4361801a035ca5c80df28ee0404a28803502c6035437083610752530c03493610e0a277406982af046239121d4c68b0d061b841f385cd0bda27246a3870526c10d860b1800d01ba035c06f810105ee1a2c34186e1094617b474685cd1a8e0d84382841b1d790d8625f8cd685ef394473f8eb528d20cd42a28c5d1d62183c75384ab0751040608084a70cae003406e803501be0d840578e4a85eb4c7c3ec4101801a037c06b80dd1ca239fca3480af866a00340b1806f14a10036006810105ea02bc221872905ee08b49d340af85ea0404006803500d61b841608381015e0bf431c83090b0a1e7c22c46398b0a116411693a51c59116672784971ca50bd608081630dc20bd422c94390fd2253c19a8c5d18c218e4108494f820211649e692691c29116617a8101091602bc4a7933705fa116473d84951cf9116617e8163066a525422c8c5c929f02bc2c28c2528ca253a612c101129e08b49d2496184c22d6a4a7c00d020200d44a78e4d26a2125c751495b984a4dea4a7c101001a125424d8e4f2662394a17ac101006a0bd4a1c87e90422127424c89611b411fa608087e91d6a126470a92691d4d0bde9aa8e5685eb0404006803505ee253c9d9849705ea390a4a7c49b12b64cc472142f789160bda1b0ce511c660aeca1d4101801a0d84080894f0e5238aa4a7c10106c200d403586e105820e044a783090f3d253e1b0894f1b5b08e4717494f845a0d82080c94f0fd24acc043805b06c2003408093e928ea02d43a588710f121db474094a3057e019c0068163010e00d419a895302de00241258261293e129c06980e9047236b2740d3e9289938169d48e30820304044a7c00d270d04063f492b306c20034080944b1c0a253a080c7e925663a040808361001a3a7c74b52b3834652b43bf4e819d02253c006944b06c238160b1808700b602d43a588710eda1e241168e23066a254c0b7816d001205e4125825d04c2097c6cc937d1c093a061f38361129e3a0474b494f86c21fa41168e2886c300344a783611c931ca4a2b8e1c86c3253c3f4800d1ca2129c1608e551c920d841188e1c9c9300d416084a70dc219441c0868b0d060f9c2f483091c91253e0069387001a392c0d192b327d2253a959c7e9001a39442538e4b0346058c043803500b61b5c370845b016a1d2c438876d25664d4417b93291c664fcca628e52a567003472581a30fd239441f38e81129f253c719523d866a0be45e04e2b845a38aa751d3731ca53a7e01a82f69c0f1c142e68d46929f021c02d800d289602d43a588710eda09040b1803527e6253c0b780f701fe381a74bc22d1c3538d6729850d1ba9383672585451cad381e0a38dd48fd3) (q (ReplayFast.packedGroup 6 0x1c401a8361011e05dc00e8103293e0afca54410381520d844b580710f3e040c15d8727292d25ae00680350dc215e40b1479f806a4c9ca504727874e1254045845b011e00d40bb810701ee06d402d80b50e961d34438885f0e3e1d7c31d87270ec337446dc939d287d1c9e047803502ee041c07b805b03ae003c019822d1b7918ee74b8e3286c301c400693fa82070f9c34586830dc21c9a054c071001a00d402d80c50196034424584a7096612c46128163015206d40bb802901ee041c12d84670206393474c8ddf1b8a022c0a780b50e9a217c3af822d027a5084712410380e203440628035015205dc014825b08ce041c0da800d0966058c25380cb0206087c2e0836088cf512ca3a8e3286c3379475982391ca10776612805b1b76374c71f803328fd040e038845b001a12cc0b184a7184a03440628035015205dc014825b036a03dc0838de701121a3c3418321261a1e7c0e5895a815300342598163094e3094258848b00b637c46fd8dfd1bf20a7c045896a80e300340b9803500b602a40388df527c21c8c0478177278a00ac0838dc3029e040c04482a70c1e39f4934846b1cf6122c25084ab184a39fc741841503524bda081c07106c20abc71b4071815200d40ee807127d20ac4233939108dd01c60ee800d006a01c4081809324d211ac6fc802b02ed040e03880a928d6077401a868f0d061b8408181b508ce0c842bc82af036a00340b986e102c6116430393b31b42389c6f0870505f22f2c12282cf16ad181e047803502ee041c07b81b5001a05cc02d808b0932183c70d8dbb1ba6053c17c813d0ec221343a780b501ae4c9c6cd4459801a058c047803502ee041c07b81b500b6391c75f8e05011250e43b0884d0e9e181c05a4103801a00d46fc846f00d25302038c1dd006a1b842bc868301521a2c1f385ed28d60774006803500b61b840b1807108aa024c235802b073e0ebc96d8df71c0637fc912840f093a1c141f889f70fb6217c3a680b501ae30949af8d9280e31a0c054868b07ce17b4a3581dd001a05cc01a868f0dc24dac0388459036a119c19082af0206022431d860f26fe3aac6f087051c5518ee047803502ee03dc0da800d02c637a4a308e3105f24e84303c0d708c11166341868b07ce17b400680350dc237f47018ded1bfe11bc07a87050b9a024415789f501a501c605483e726d600340b1946b03ba05cc01a805b0d1e1a0c06f8071011e06d40bb8467064203dc08382af0206116404480b50e9a217c3ed875f0c0e3814286934480e3037c1f3936b001a380c6f68dfb0b9a01c2237c00d289d07760068173006a034431d8e1527d2392423781dd0c1e3a3474c84a31d4d392606880cb01524fa472480c5006a05dc014821f0d161a0c1f385e29c9300340b980351bfa380c74493489c2b003431d8e2f02c6034406280a902e600d4a358e1508de39240da8177005203dc083825b03ba183c7408e8da4d23a2474d4e819c1a30942518e989c9337f42518df89c5f0344062800d02e600d42529347095637f475381770c1e00a412d8e3e9c2b1a0c054868b07ce17b431d80d1001a00d43708e151d123ad46fe8e291d6217340da87051bc638ae2868d329c2b00340b180a928d603440628173006a1a3c3418e15036a05dc190802901ee041c12d8e0d01ae040c230860f264e369a081c6830d160f9c2f68e430262040a70ac00d02e6380c6f69349279208a46f54e0d891600340b9805b1bce022405a874d10be1d7c702860f1c4e37843fd8dc69c0b016c6f48dcb0ff638c26f3c48b01a2031402d806b059a386c6e9808b05f202d49a093ac9bcb105406f848b01a2031402d8071059a37846e380890066053c97b463b81524e6217bc0d1018a00d40bb802904b6041c07b81b5001a05cc3478683064218ec25582f71393069c6f48de1129f183c6e942f7a87a037c245800d02e6016c17b8131011202d43a6885f0ebe381402d85cd1bd2372c3fdc2f927550bde1f386830d1617b406f848b01a2031402d86e100e23abc71382cd1bc2371c0eb808905ed18ee1f380c5006a05dc01584b708d212d2230d3271b5d1166006816307ce1a0c34585ed287a016c3708ebf1c8638b46f28dc9011217340eb82f785f2053c31d8c1a8263391c2e68e1a82071b847238e1b1ba61c1417c8c1a8153003401a82b50cae30940548df51cfe023c0bb801d05ee00349f08df5011e00d40bb81071b86053c9e2805b091612b425984b11cfa3a0c73d83a7129d02a632b82b5001a00d405487fb015200341ad8103015204c400680350d1e1a0c9da806924fe256c19081b528090d6e047808d0126364c2398dfa820700d470640a98262195c612800d006a1b84062848b095a12cc0b18459015237f40818ea7036a05dc0458de301ee14346928c4f06b6118222cc00d0966058c258848b0196031432b8c25056a00d402d84591bf2022415281b502ee02d46ef80f7020e1d346e2885f029e1d7c09e8e1505f23892054c00d0966058c256848b018a04c432b8c25056a00d437080a9059a37ec7558089054a06d40bb8de101ee14346928c4f08c30d649d040a988c24fa400684b302c6122c06580c50cae309415a803500b602a40da8177005203dc083821f0b824c6403887dd054a21347218dd31b761d8431cc50d287d02a600680bf018a0ad4162846d08e6) (ReplayFast.packedGroup 6 0xbec6c341c7801a0bec6bf40a980f202a49a181c710e21df417d8250862b4db496e42fb80ca051c17bc01525b90946258936300ca00346b58d7d03ae052c17982170b9236220e3c65700ca040c0e38e7f08e6063c6d141c789661e243b685470dae1b8419a803518c231740b7816d0c4652d2081c7890eda151c00686d70dc235ac6ba81d7066a52dc128407980ca02a49a1800d1ada38f46f78e1b00be040c723849900f2084405a81c7001a35b40768def00ca1bac72182cd00fe10f417b42118dc21d3c4268825271638f472384991bde50dc71b4079801a35b471e8e470932386c02f80650152084405a8079038f16140e38e3e80f300346b680ed1c7a01943758e430a8e0b341f384a30dfe036c6cd804300f20bde21f858e859b391c34586831c7617b409882fa842300346b68e470932386c02f80ed1c6e01943a6874f10be21343ed88250422399c1d3813107e2101c03c8015028d084624c943681030124040410380ca040a0eec0d30046051a081c657020638fa0e3c0db1b36063e0219306820738f40068d6d08da11cc71c8d9b00924c1a054c0a9054a0a8c71140a99b5238da038ce630a8e39ba01ac24b0012075c0b78e270a8e38b2006c071015200d49f4810305ee4c9c98e800d267e4fd46cb400d815201c417b8729006a040c04782bd00ce4c34370837d0702071c06984b3062a00346ea81a91ca5040e03881dd015301c401a80a90126040c0da8177005611ac068938082e721343ac410189664ed2006c071001a040417b82fd0e5104060068093006a040c0bb802b08d603440c7400d80e200340b9930f0f3d003603880a9006a1b8415e837d27d20844006808f261a0bdc39481c70202527a006c071001a37bc14d93fc842301c405480350dc20af41be806700b60844047930d02ee4ef407b81c701a6122c1cf80b50112022c166439f80e200d437082bd07020c24179805b0e9a217c3af839f1b8204f21cfc071006a1b8415e8381061200349ef42f7a61e01c2108c0710152077601a86e1057a0e04184800d1be505ce06e8071001a4ff2054c00d02e602a40388103031e0ae4160896b088618ec307945c831f06d49c080708207150c054c071001a00d434786830dc20acc1be8381071e4f7418e4071801a00d40548df5011e05dc015807108d239f2038c00d01524f846fa808f006a05dc0838dc3029e03dc00e802900e21e7c0b9808b13ea388c9f48e3708ce183c39182bf031e040c0d493c31d05040e02d81030169063e2458495266e39ea081c05b0e9a217c3af9421027902a6038800d006a1b84054810300ce4fa423382fd031e49a4049800d006a1ba40ee8df902ee00ac9dc41dd812600d410881dd28be05da0eec00d006a016c3708df11b9a4d0c70180dd093a02d43a6885f0fb60774a53839f075e37dc20783ef0a1a15e46ff4211806a0774a53802b028d077637493b6831f4c5c0b1410380e202a4934845502064d441168e24820701c40548103012600d434786830dc2150c0da8177064200ac23582f7094212ac6f18e291d6a3ac417c87050a1a3012081c00d006a12b4a53802b25b64fda054c00d02e602a408193e908de06d44e480a902064fa4237808f006a05dc08380f7005600a4038879f036a50f40ee805b0dc2063c74c8de11b8e38f4019814f0112084405a848b287215e4755421180ce016c3a4874d10de217c39a875f00ea04f420382f30421063e054810327d211bc047803502ee041c07b802b005201c43cf81b5001a05cc4b5943d03ba016c370808b031e02d4245849709324baa0c7c00d02e64fa44a7806700b601ac3a4874d10de217c39a875f031e183c71d8dbb275a00cc0a782f300ea101c108c21d01a20ff20c7c2391d81040e0ee8071001a00d43708543036a040c0d3816325b2377a081c07103ba040ca2e9350820702a4a3580710a86023c0da879f006a05dc01480f7020e040c22c818f092e126424682111d69063e9e5825d0116023c01a8177020e03dc98681790f3e06d402d80b50e921d34437885f0e7e1d7c230822d031e027c6cc827d277d118602d8dd51b7a1fec70e44598c0e4ca422c41dd815201c400681730ec24fa423781b50f3e2724237808f006a05dc08381b5287a0f9c9b5805b0c72077471e8de11b8e0224019814f016a1d2443787351d5201d20eec0350dc215e4a1e805b011602d43a4886f0e6a00340b981b5011e00d40bb8107094a38bc0ee84730c1e118231cc46f011e00d40bb810701ee06d41f3936b001a05cc02d8c25011602d43a6885f0ebe253c31c860f28c250fc6e5463980b636ec31c8e42929f253c6f44c2580b638f46f08dc71d5602240a7850d293925ae7278e330c1e395a3b0c0a900e200342a1876102c625ac17b8e2e8ec301c4054946b0a86023c01a8177020e03dc01481b50f3e1b840818579015251ac0388543011e06d43cf803502ee00a407b810702060f9c9b5805b1b4202d43a6885f0ebe1d84054807128d6150c0da808f006a05dc07b879f07ce4dac1168c249b431a0c1f3868b0bda022c7578de11d564dfc28689b6984b393ca168dd51c6a022c9d0410381a2096c70640a980e2003401a80a902063094033949f057e4cdc6fc808f2951309603889f51b5a38724fac07128b11c9e07986628a8700349fb43618a8614f439941038152))))) (q (q (q (ReplayFast.packedGroup 6 0x68c043838328a60bcc0a280f702de1dbc426878d0592092a199c3350076116c0d180870dda1ba4149846f0666098406c8b5b11f62d842a3845f1c5a02d40eb942a88df003491a89611ac111ae19a80f30b0a003437686e91ade394c2a3895302ce0a3c7048b5b04ca4cf46ce44618b0a116c0d1800d1ada38cc70d8e4300be125c2a3835b001a35b403185851c86021c6cd80d9016a1d3c42688250b1a15bc72085090a0e374c71d8147005648ba131c74f016901b601d806d04c60e7a22cc48d27350ea622e8b5a873f0d6c17b435f84ba4dbc97a81791b9203ec0b4435b8086018c98342f78dda1ba414982f7066a0ccc2398e511d6209842a38b5a86671bb437482931b3a36ac2a38b5b0663365c0b3c047248d01b622d81a3010e00346b58d811ada35bc02f80e1091a0cd40eb80b50e9621c43b6878904960974130825f1ac235a4046804d25ea03946b180a501f605e40b4403b807638046f6800d1ace08ac0578dea807700ec036868f0d0606bc1908e5b02c70e6c19240af808e49b201dc68f0d06058c01d8e2702ce0c846f082f9066202bc75643319d5e1a2c34186e1066a2f2c5e386330bca2f1201dc06d03661a3c34181670642058c01d83e700da0334060868b0662096c0168e93026217949184131801a1b846b58d651b1648d46c382f902610cc6198833508b20cca198ce471c36374c17c833086672f1c5e0860f2905058e036819f019e033434786830dc219442e081631c4e3ab40d783211bc202bc15481b31d5502be11580ae85530be407f82a900be1b8419a81d717822f2c10b856b08c21e0a0b1c06d019a0304347868302ce0c840b193c904ae0b4c4ad81b30a8e385c716822b1d79058e03681b30d1e1a0c0b383210cae00ec1f3806d02c60ccc4ad835f08860cd41ad433383820b4ca43416386660bdc19a835b08860be40b142f79c7e0b362398d9a82cf06bc036403b810e01b40679363276a4dac0b38e7d1c461c8c73d93d1074e17340d78ddb01fe0b343078e371b9e4f24707803b001e1c7c43887d926ba4bca166c0cf276a0ea42a381b31d05059e341806d019e4ed434585ed019a030434786e1059a389c757937f035e059a166c06d036601b406793b50176033406380c105ee0e7c054810104b5059e1908de105f22f1460d833506a238f42e58bd682c7516c4ad40a9859a390a036c06d001a058c6ba406d82ce01b404882af04b6007c37480a90cb603d425180d282c701b404882af02c6096a054c06d01220abc12d801f0a7e059c05480ed020102a60068d7f01520e7c1fec0f507d71294069416381da058a1cfc6830d1617b400686e11ad6362c6be92351c0e361a0b3c06d073e12c40b3439f81220abc12d801f2975059e32b806d01220abc12d853f276a02fc0b181668667378c2398d9082cf00340548d7e82c7007c080c01700ed02a600680799b0211cc6b0406d8d161a0c0368079073e068c3bf8e7d1c4638dc39193730c1e17b473d83a90b9a059c6354079815237d403c816281531dfc03cd373020101b6006807900da0e7c054833300d20ff46ba8e5b01da0e6c1f581ce87fb1a3c34183210dc20cd41fe8e271bc23abc17c8bcb0e0a4b647554461904e1d8c0a043fd866a0f9c347868306420ff4230846b18ba253c30782f91c6111ae1f383fd0dc215e422144618d1e1a0c19083e7095e1166221875112b615141cd8e748887151ca4482f91c590ff619a86e117822f1c2a3860f27b23afa199c0a900da0e7c341800d0d1617b41998d751cfa388c73d872300c603b42e6860f07fa0ea2199c68300da1a2c2f680a9073e1a3c03c8321066a0ccc7138de11d5e4dfc17c8bc4866702a4036839f0d1e1a0c03c832106650d86564835315bd0cce19a833306b7110c5e043338d061a2c2f683331c62183c60e8e21073630aa199c2f91bbe37a44a7860c815301b41cf868f0d0601e419086e11c6e38f470d8dd31c8e0be405483e725b20cc63708e4306be04c63828c0c8153391c34586830dae1b8471d85ed02622f146048c1b182e0ccc2a485410e02182c302873280db1a3c34180790642003415a8657015237d46fd8d671bde37f403180ed00da12c41ad80d280db37b46e682f900da184430486d70dc204046fc8dff0a1a30145df8bfb0e060cc41b040a980f202a422c806909624dcc32b82b50d1e1a0c19082fb01da034c04684611cfa52fc73f4461866a24944a989652912117417c8e2688b31a3c3418321276a040422c8e7d1c4639ec7418ddb0a1a151c5fd82150c8a347a22cc101066a1184a4484591c4e3a6475582f90a1a2efa230c95b1782313c1cd8a510276376222cd4890a8e38b417c844388ba2f1a17dc68f0d060c840068d6b1aca35d491a923c81530ad43478683064200346b68e371c7a386c6e9806301da0be405484b101a624ec22e89308153374c0808e3b1c8614342a38bfa80f301e4054839f05f6094218ac31524950ff6635816516720fae9b6807685ef0cd437082f70c1e31cc38287fc85ef1a0c34585ed1d4a3afc2a382f6873f511c03642f7866a1514a598c5a84a3003434586831ad635d46bf8d8b066a183c62e923526e617b43068d7c815301e4032800d056a03c405493b501a64dcc17d8d67001a48d41f58d748153003405482fb1acd071e17b8144815312cc00681c70152) (q (ReplayFast.packedGroup 6 0x39e2038c079006a019c0e080f702020c5434786830636256c9e18070820303ac33e868300fe0cbc29c86ce81ef070407582c9066a00d49f4807908ce068c9a180670dda1ba41c1839d02ce01fc03b828f002e0054022804326da03dc080814b05e6514c3e387c50f82209c42688710ee21fbc3c681031c9e371c6d38d9702f62ad2081c1a3028a4cac2c2824f02065104a46410383b6395c70c81d50205052e033867d0d161a0c19582210d9e10fc2f14145866a068ca3885470a8a5232080c067035e0c340a240f7838200d403380eb00f21bb41ce8077259e010c022801700fe101c37493e902ce0a3c1c182c9066a119c0d19343057e040410f821d02961704179830d2786514c3e187c70f8a217c413884d0fb61dc43c6947104a2384c0ea80f684a3068c99584970a8e0fc4a4741c185920cd403c803527d2003437686e91ade09440e082cb184e0b1c5ad8d73051e077c17b42cb801a4904a4f41c1806a1bb41ce82f7002e0702128c00d0dd2362c9a5825083834fa416580e5011a00346b780670dda1ba415f82f703be35a4147825f014a2d6c0e0924924690bde00681011afa0afc033821d061a4f0c6b292350fae361a165c00d1ade35fc37686e90526358413083a916c10b2601a93e900ce00346b680eb1c7a01dc02180491b3611dc71c4079806a4fa403386ed0dd203c403c82cb04220b249808294859303c415880670d1e1a0c16c82c907360bda165d3e9001a362c12885851d2501e6078803500ce003403c82fb1afd01e601a80f100ce0b2c03c82fba60203c415893e90dda1ba417d839b02ce0a5416c42fb81e20ac4033868f0d060b2417bc017002636c410f831b09ae0b360d780d28423019c02392dc80f3040432b8211001a35f403c83a7020200346be86571b0236242098061066a0a9407882b127d24d0c33e868b0dc21ba416682d9281609746b485b903aa48643c5885f0fb60fc42e08651096648d42f98c58859b00341cd8d7280f3003432b80788597195c01a93e9001a35b471f82cb00860b32165c00d27d235b4164c0f12699093e24684991d69092e05d80bf0af1084624a848d1d35052e030895511f607ec708413188264d9a080c4b1266d00ee0d9824e806b00d401d8ded1be200346b38167044e37aa054c091244500d601d80351c46392c0068d7502ce089c707406d80c6011c03d403580da00ec374934b00da00ec00680351afe3abc7558705049600346bf8167026100d6080806d007600340a58211006a02a46c3824b81d6018c0488167059201da054c49908b6068c34786830dc2151c382895b13b20c840d78315010e003405480e5039e05e40c98d630ae203ec414816b0f921dca054c6e113ae4e8c1254035807601b4108810102961a3c34182510152390c1cf83350c1e0ccc17b8c5d183a0b2c01a40a9807601b4080814b0d1e1a0c2a3854512b6386c05482cb835e0c82128c00d1ada48d42a28d8684230944198414b801a362c17d8e56820300ec00681011afe389c7278167044e384a098ce131c9e1bb437086e91c7a0a3c19a8ddc820300ec1c1806d001a1b84108835f026235ac71680630a8e1c144eb818f020104c61af82510706017c080835b28224e7a080c49904a2024422d81a3010e1bb437482cb019202f4066813102ce0a5c0808258826300346c393a30e0a02d43a7884d0f8a0d94179814b02610d7e128800d1b160bee0b382fa84a302440068d6f01d6059c12882c9802e010c997825884a300349228d6e842300ec036800d06620d7c10880a91ad6386c716839f066600d42a2421180761bb4036868f0d061ba405d81af03820c84164813102ce0a3c9b740a9807601b4198835f09321a3c341821101520c841ad81308153126410880e5011a01b401d82c300ca034c0548251066a183c1cf803518b902a60068d6d0152128c1cf421180be00ec198806d08b6068c043800d0666366c6b680a901b20e7c251821101690d7e00686ed0dd2362c72394231d7e059c2a3828f1c32097c5ad4331801a35bc719846b073d0bee71882271c310bde6138c2b0a8e183c75f42cb81221bb4374931b04ad092e2b880b513fe2092081c335010e1e240ed824b04c236ba036c6e90dda00ec03680910576095c12d81e1052e007c00b8103260e0aec048825b03c20aa6006939f1ad5040e00693071add01b60d1868f0d061b8403680cd019e19442e081031c4e38f40d781b3064237841548eaa82071b8403680cf019a194405d80c700761a2c34186e9035e06cc16482cb02060bea165ce331c3608bc72242c980760b2419982fb08d60bda164c6ed0dd20a4c3478683064200346b68e331c36390c6e9854705f20cc45a741038086198c9ba85e880db00ec22d81a3010e00340368d7f1c4e38f402f81d7066a0d6c07bce3d1c9e00346bf86ed0dc21ba41498da704c203645ad824b16ca1e24438874b016a15b475585851d4e123c74c84b908fa2d6421c8e8e80db00ec036858508c211ac199835b01ed00d6235833501e6161422d81a3010e151c716805f006a21c43a587c108ae02d408182cb066a1174615410380c6161422d81a30706514c179814b088500d6043876d0f120d7c01a40f7866a161401d845b0346021c0068d6b05f648d46c3805f03ae125c08188710e961f0405a80f70596309a07bc065066a) (ReplayFast.packedGroup 6 0x358e30b89ec9ac3133c2a84c4f811a03940694c2b802a081a612c3ad086e496a60ec04f26490d9e19a8366983701441064c179836068460b4c1b983642940d490f69837069c0d181ab214d305e0d281a3219d30360d983eb81e60faa5e5c05d0a1a125c92c8140978f1a6c1064bc5978a46742129198978b103c20c919a821b04340a44bbf809e4e22223c44700fd176e32a86fa8bab17542ed869696cb1bdc32d4adf8ace1bea564c6bd0add0ee61dc83b70d2d2ad604482a5262527fe0cc887893eb0e6437d49d983321bea1ffc4a307fd275e14393889393491c0d78015028d25ae324856e92c30acc078839305b1071e0e3826a92b701940dd80d292ab00a4092494f872a1bea47dc42b00ea1cf438a84ba91070ad416c42cd80ca0b3243fc0cd039d21f632c86fa90f70a9c9b448798cb248da43bc011264921d60df837690e3012c992485f81ce013442f486f8362073a433c3450c5a0a521fec2b3037e0ff242fc2832711214e0df885290bb0e841f7485b80aa0f7242cc55d0da52156257814490a70b049244851895e100a427c3ad095e496a426c2df0671211e251925a90830bac41fd2bb107b1f341c2428b827e495c007428985160a2437d483b875a496a41cc3ad07b920ce01683de90631a6437d482b8dee198a414c50d0281209e273811e8ff71fec1bb417382e6003a412c3ad0289207e00f8206902b0cdc3994813809a4c92404c4b1075a0ffa3ffc6110f411ff602392448ff70b042b747f980864c92148c4c30cc50a3614886f70519029602680e50512066405247f7a4a616ba3f9c0e527111fc6946854a8fcf013407493248fcb0eb41ef47db81d24e223ebc04b01591f5636987d38ed60e1a3e8c19903361bea1d9c3b307621a5a3e4c04d0f91029e02680a68f930a2c9c447c785fe1f163d687a08f87011492247c18cf21efe94093ce8f6f012c0c980a6863f4ddc3e04317862e1a2418f470b8db21c2a3d9c08924310eae04583aa8f6301849d84497892e4d723d5c6d924291e7e34c924e8f3b014493147998dbe4e523cac6df27751e3600692348f131b6495647838856497236ac6990da901d602d80748c371b6c30d46178db6185a30cc6db0c31185636d86148c271b6c30945538dba154a2a7c6dd0a9d152e36e854a82d3021c0b4424d811209320b5c08702d505be043816e87e701841f943f180c20fc204fc085013d0fbe03083ee87ef01841fb43f580c20fd20b6c08702d9085e02f8216828301740a0413f80ba04fa09ec05d0279118e04584628e0f1b6438343398dbe0ce22a8c6dd0aa1153636e854c867f1b7c19f433d8dbe0cf219dc6df06751c2636c87088eff219c42c477d90ce20ea3bdc8670f611de643388308d9f21dc367477390ee1fca3b7c8770f29183642f860c8edb21bca3c476b8fa61f423b0c7d30f7d1d7e3e987aa8eb31f4c3ce47518fa61dea3a7c82b103d1d3641588088e9720ac3fc474990561f9a3a0c82b0ef11cfe42988468e4b214c41e472390a61fda390c8530fc91c7e42988328c23220c308471d9106210238dc88310711c663e488508e2f1f2440a47158f921ffa381c827109d1c06413883e8dff213441246e7909a204a305c8710c151b5e43887d48da721fc37346d190fa1b9a367c8750dcd19f643d86e68cf321e4373463b90ba19e231cc85b0cf1184642a8678801f1c94007460d8e42003a305c71f001d182607f805d2645181e0338db08c0b1adc96445cb8dc21eca2dfc09124f116f6034922e815b023405645b98d3616e210ec067043911a60498468844b019c112422180ce088210fc067043d088e033822284b7024412d42558122095212bc09104ad096604882588b771b8438e45b78dc21c6a2b8c6e10e2d15be37087148adb1b8438c44ff8d3a13fa1ffc06907fd0536032814c80ff018c03f40a5811a0292055c08d0155051e03281468a931a6c2db45458d3616fa2a1c69b0b7514fe34d85bc8a0b1a7428245018d3a140227ec69d09f9140e34e850280f7018c03d44b98d321b42252c6990da505c60478170880301a4200440380d2100a246c45500f111be04892ae88d7003497d44678d6e4a1a230c3b524a1117e023923a88b701249214459801a362a22bc00d1b0d110e0068d84880b00346c0439f801a35fa1b2c00d1af90d7e0068d78866700346b74331801a35b218ac00d1ad50bee0068d6885ef00346b242cb801a358a164c00d1ac109460068d74849f00346c4418f80ca063a0edcef102f63b620e3c7a70383214c3cc417786820a3a0aec1af26b1052e03281af038d029e04680e5014d05160348404820706cc2bc4101904e1f1a05ac7c90fe101e6987803480ef21bc3b5403580ee00d4047800d035a05dc00e801525ba35fc6ba808b035a4c340c48179264e06d40068d6f1aca4e8c6b08d63053e01740d3803900f2027c3a088710e96116405a8d81092e16146c34079801a097413093cb1ad901de03b8067006a023c0d6817700521edc6d84077806a023c0d68177002a007407881b50d1e1a0c190800d00f201dc6ba4079811e06b40bb8015003a03c40ae87b500f201dc07bc00d1ae501e6078839b00ee256c038c00d08ba35fa01ac03500e237ec0068d6701d6019c03b80430092364c23b8df680e301c401a800d1aea03ac73e806700ee010c0248da308ee))) (q (ReplayFast.packedGroup 6 0x224c17282ed0f421eb447082e51c9d24ae0118013024a030c012821d1c5e24ac4978e49113d24be4958023002604940618025043a02dc9228e2f125e253409d90371dc208b41cd903a925f3934495c92505be0bb43d487411256156c498492b8302059449841579152055c492889b119624ac16f82ed0f521d342af8e47125d22a67288117023a22a2728c89302362372727c6b30276393c18041578186009410e8e2f1cae233c17282ed0f521da444980230026049405b92450122023c1c8815700e6235c29c8e511ca5395e0118013024a030c012821d016e49147178e4d113e0b7417687a90ed20e6c1c8815700e6251429c8e51206e08b481d4e519ca2054c17c906c82af055c77582f91dc939360118013024a38bc0618025043a39347244e539c9e40fa728ceeb02a6421a726c2e50122023c17687a11c9a393c09d82f9136205948244e4fa0720cd48194e4d85ca1eb49cb833b02ca26c4725c6b3253d3926172808f11660bb40b287a1206641249cb82f90675391e266851f09d5390e2af86b30276147c08c8513250a13aa720c24508ba444a71fc595048a38f622e86189c7713ac71cc2ed1c6f1d7c4054e35811a02440478fed21b6098486e4e33802638c601282069c5f0304011814c9c5b2f1c14a4e2b8c5a0a4a714c73f0f75389e33e871f0b51389614a8e23802600941064d859b0a185270ec6df0d9d383e36f8e0e9c3701f43d7473186021cc44364e1985be4a8a70bc7c50601385639784ea93bf277c2744e13856e079c10f4e1185623822707c623048a21cc9cb83389c1b07b40f786969c13077c10f4e078fb60d149924e05892a0e9c1fb943108c537fe078839b05b137f60738277271137de35487089beb03c46f9c1b101a537c607881b301a537ae83f842120f537a625884029bcf48743634de58b2a16ba6f1c47308da3f326f0c9392419377e9f8854c9bbb0c94252474584c2027c3a2835c9bb7068407f81689bb30acc16c4827807e209a6d6c0910572034a6c5c0f901fe3efa6bec62d2711359e0ea826506b927de2cf89f18d7e1a5a4e5c49d0b8a0fc24dbc2871353039c9c44979a5021f3a4aec5930b5524d62b186fa91d7158c27e48bb8d7212e2094c12f002a04a21bdc37b126a1d0404288bb11d6021c0c1437b9afa24d41bd89f70db21b4249acdad117724d445d88491acd22ee49a861d0aca22ec4e58087011602143a5874f0fea26a46c584fd077e156424349358aca25744f888bb13961a641bd89f7010e022c94389b70d061ae4268856b0df624d42a9928f12f137563488548917725744f889cb0a3214d445d89a90aae046c6c84dd38ef221126e8c2ef0cea16ba6e7c62b0cc5373631586fa9b971a641f2c3450c5a1bea1edc3db00320f926e4c68b0df5371e1d783dc9b8b4a1c6e1c6850b7127b616e875f05d5277e3a686d092bb27b4431837b13ee4fac4ae85fd13bd27b64ae89df108627b46d8c61f1add36ae401882f0b5219cc2744da18aba0f242434d8b86f627dc043808b099636ac4e54d7f8ad6154a19ec351067925764ae886300fa36824c9c1f305d5185e31188730e3a185a4aec95d132635fc6d88dc11352362c29588ba9b830f4c2824db186f64b344fb4d7f8aaa15946bf88eb10421d446d84dbd85ba0d4c1804db1810e02140c1499386f627dc35089931b621b226ddc67d0e7e18621d8c6910b72152402a83b107b936c629089b69b5f1c743c94dad8ac223aa4aec11512b936ae2a9856b136d25764ae8da99b3a1ee494093da9b4b19dc1764da38a3a4b1a6d0c95d1b3b021c0448d729b331d043684d97877e13f26c9c3d324ed3646043808b0fea133c40d880509d5362e1bd89f71aeb1a843644d6185720df2446c59d0b3600ba1bdc37b13951c3e1678da486f70dec36e85591afa489a1bdcd8b111a020c1bd88eb0e1e120c2db47f58aae3582387c34906f623ac6c5888d0106021c044895d090615bc33d870f0679120e325864912310dee1bd89a9011602142af8d75096e130c4c983c309061fd44029273136d360632580d29aeb35fc6c5837b1352157c04380850b1e14640c18d750eee15b443286bd0d6a24d490689f09aeb0d241bd89a90abe021c042808903061dd44ae93970679358e3c0838686f70dec47585611b02272a1bdcd8b06f615bc324864b111a020c48cc1c90386034a1bdc6b513e21af449a89b70d3a362c6bf86e1123223ac6ba86fb06f635f46b185b71b26130c6c889930fea1484432920c9b27197c0d8838d01e2073a1bdcd7f1b161ad44f886bd126a26dc34f884510ca0dec26189930a4248321bdc84510ca0dec2c74d918116021425b8561090935d604380851ace212c2b087510305246634e8085011236444bc86fb0c3a18ac3168d6713be35b448c4979868635d44bc834b12b936463dc8865241e22ea387cd7f0dc21eec39f8d6700fa1f341a4870f1b21359e30e8d669b231bec32e8343058a0e144bc4d8b810e022c2b489cb136e362626885529b0f04740c247598eb209ba6c2c73f0cf93606043808b0aa213444db4d7f810e022c2aa8563139635844d44d7d8c4227b26bcc6d30cca1b226bac08701120cf44ae4d7385be0cfa6b7c08b011235926b6c84b0eb235ae0fd826e9ad324e43644d63811602243188d629acf022c044862b13be27b46b2c5950c31) (q (ReplayFast.packedGroup 6 0x31c9ad52cda71a3922960c02100221a7434d83e089f7008400884fb07b947c603180691f423ed420b8fb8a3af4254034806323ae47c42c08fa11f7210349598f96a3e342548eb91f125824b34204801d00224b4496e52eba9220cc296ec0631f314b4e06580630042529c967c48d073d4b3684a91d723e24b04963c0631f653b6e7d384771db54b060318413081a4acc7c951f1a3ae425403480631f3a47c420f92b31f1d224e2ab8892a3e3475c03180691f45475e03491d70842103c2c6858323e1475e8eb90949ccf399c9ed52b389f243ca8ebc01d00224b4403492b3082a160c8eb52b38b1a160c8f052af8cd60bb284fd09f085610b48fb509fa3de10bc8f9509580d2018c84f8eef212a4244949c42d212d425684f806300d23bbc84a9097085e1604849509fa526105420d8419213a426c2c0909ea527018c77b806325254ab628588aaa527160c2c28ef508223bca947c7a70f0e08f2942c40d1f2549e62ca861f0b5549de2cc85b89ee33dc47ab47498e9221aa936d2bb05e117ae2f586850bcd49ae935842f083246f2935d1b90836472a43bc0b910ed498e01080111b9a0f7a92ec6770cd614426e6c69b1b9949463508706a49f0084008862b07bd412635d9048a4970d44960524981960084a53524390c6490695d82eaa47b07f49e7523ba4d61b2a91cc7a527b548d603480631eee104c7c0523180d201940318f1308263c22917c06900c617e4913c3e91f4539e63158548826f189c73c4133826e04cc9885225882a46ea911c20d243b18bc37d5219823613c290ac6b9250d210616e88408fff1ffc175519b844e08a47b751999c9e0baa8c1c22d02aa413a8b5cf0302a23b9a87bc06700ca018c87b8eff02aa40da87bc06700c6054c0a88ee4a14f269c10a89289133429c44c492d936a085449650f3803a004409550ef829e431a86bc11b1339434e1c290cf8ed622227b8c2271ee1433695d82eca153106c86b50a7842a22e2852c6fb0ace0f72851c06900ce106c118916a91b308bc799488f91b2223a489c1f903fa244a83cd0791dce08c483050a19c6e4f6a843c8b911420fa44555057845a08a488b504980d2019c32185eaa08701a4033903f8b3217a2716c6f31c5940ee9229039802e08727f6c3a108160fba3b8c56709f91d160218fec8e870ebca53409f8d7a15c2002c1eb0439000e19a8261000a05a400180090e8900163b893350f1e1d0c3d98005013d05be2a3816ea06706ac15694848e8b0a6c3a24141834203fc0a04ff580ba06a49f14ff3877a1a5a7f6c0e300f51e4612687910e3218f27f5c4ad077a529a7f3c67d1fcb1cfc3094f218e7e2072775c71d0f413b067608a1502362c42760c117023a2a02447c88f023a229246cc1170236236275fd05720b6142c81a41dd80ca077275ac067043e00940694eb390c620bc2d44817902e060a758c09d1d113abe35a92869d57190c35d856e9d531a8c3624e9b8c4a3a6a753c3c71ba213b433986770b5e393c1764dd1900e202c38f875f1ba13a961e38ea38b2a16a271dc6690cd638ea74fc6bd06da15b274dc3c50bf616a26d6c1b11b593a6635086c49d2f16642a44e938be2164c31285a909021d2c41a4dc78b72152402a8dc69d1f18a404e84898cfa1c8c2444e8d879e0f5c0174e89830e4a642774e8386a60e1a740c04f015939fe7a3914f081e45424a4d14122a6183c8ae49259c56055a467d28105d5099e36d896482af099c4a48969124a030c012821d02ae23fc71780c1011a072c467809d1fca408c80385f70c0217f417c895f128a256480c84c30c560e04321865a9293099c4928e2f0126008c009808f0396233c4a68e7f0a6a2524093889f099a046409d8e432066410c2a389529cff055c4a689251c5e031406184a50d6e1ad44af865112da259431990cd0276227a4e8c24513a139f62af81191c8d39ee1a485cb8d76172a73cc1fb0b6138fe3108e3e9ceb39d47f5846d1fcd39d6239847721a538d635a84b892631adc25c48f1874e4c42465c0c31193009410e426782ae23240e58267119624c40b2808d011e02747fa42679c5e055c46481cb11e2099c31485610dbe1b4c3af8e3527b5099e061808d01220094047855b02ca0b9436f90f31fea428c13386d30ec20cec17c821d21c923c647281570126024473a88f091f31b4c3af88f89ceb091422e9182921b15746b448f984024f3a464c8f902ae38bc488808f112e072c4648165214604ec4864e6f85da399e3af886d0d912476310891c9cc702340098091004a083414a4e57811a0244149828d0c5e388a729c53309f939462d58e4f8e3e1e9a715c341011a02441698e2a9c9b0b7408b82ec9c930b741764e35822e22ca497c5f70bfa2782495d2bb279d23b62ca85aa82af055c19548e1811a02440478165013a38d47f9825f1fe1055e0e58156913711742a54893899e13aa0abc0c3004a087471781571256224c47081171135238608b889f1166059445688ed0a6a2382476c0b70026491404790a11df608c485448e1816e004c92280c5004e023c47088ed21de142c3cf90e891db0be4114879891c3023c78c82f907223c82449c023002604940618025043a02dc92288cb112614d4470813b0ac64a4c46b8dc10c0a23a410688ed03fa0854855492b8046004c0928e2f0122023c49588cb119e) (ReplayFast.packedGroup 6 0x143e0c6851900b2101c0348067004200441ee83df0a6a22ac84388c30a1a143c2f590430c621aec46289d98e0e484c36448779e1206342be840700b2104c20a92c100c6008400883df1dbe47c405c801110ee4e240e5862f13b13c2602c92490826105403184731f593a762c386fa9d170214045900c90fb200c274421789ba1a5a0c6c05910fa01640c684fb029e1614455850d00b2106c20c9202831b13ec0c6805902a24ab20c6c05910fa063402c80630b0a42447da418d80c6016427d8115031a3e542048faf0b1616142828fb50a1a435a0c6c059080e15f443e80631b06110c06380b908ca493c7d482170b0a48dc7da91d70a1a073c0c6908f1e5115f627d80630afa3a2c74e814f02a23df274ece8b00b201940318f0508324322745c4fb0afa018c02c80651d163c1420a858d21dd3a2e031857d09f6053c2c68e8a914b03dc37d457d8afa018c4528e8ba46a3dea452c57d00b2018c2c685851efa3dfc28388aa8afb016420d841500d249ac2c691c8853b06a4286813e80b30a7402c80690afa46f4216858d236d0a7602c84fb00ca01a42be90c5029e3a748dc8585053a46ea2bec05909f601a42be88a51d164674217919e9d17229402c806900ce3a2c2178ed7845a45ba745c06900ce08b48b648a589f601642c6857d00d2019c452916f045a467a452c42d214515f674588a50af93a2e20380691d1616349278ea1a5e2108421391f29d17101c03492d08afb01a40318365022a101c01080111d16427c6bb887907ba0f7c2c584ff0d2216e4140857c9d1716241cd806900c60d9406480c70172073c37d83451bfd276606380b9039e16244ec48a5880e01a49608ea1084e3a2a40fc0b900224e222bec011103d0a7628488aa80b301a403184fb1eee01640348063114a3e7c2c680651e1215f407c829d1117072c197429d80ce01a40318f4d00ca3c2406380b90b06073c7d0839b072216340d48f6b1f0e3e7414e80e105f2124444593a0914b018c03480651e120544455405980c601a49638f9d00b21e0c7cf42ab807205ec08f4217804200442b183dc80b3018c03492c71f3a01947848f771af60d94452813b027216242c18fa10afa4c0437d862d0922019c03480631e9a3b5c02c829d05563dac32a8fa480b34bec033806900c63d340648059003e4da49d78217245d4bee064806900c6007c044922f84aa3d8276bc0b900d2018c00880db27123b5a10bc1d7054648bc10b457d880e0084008853507ba15f2452d2c70b12229403480631eee35ec1b292fb0df64c061cb832ea5f7101c034806325f6493c7c752fb877e15f2452c535114a101c0348063004200441ee83c31f1d4bde943868709fd4b1e031806900ca3c242c2858d1f4214247cf52858d22140a4dec6570bd51d263628749086515f603480630afa4a147c7457d8f1a3e642048fb289f726f427d857d20eb01a403190751f1e1634942cf9d083e3e8a83ac06320ea16343c68f98a0eb16342068409258d1e36209928485ef15a406580c700ca018c010801d05ee529c96d850d0f1a26ba4ded075084e10844de857d00d216348f95075937a13ec034907525e3474c21691d8a5df18ac74b52b390d21b2a848c50d115526f620d8415081e13ec2be858d23c513ee2be84fb080e0084008909107ba13e44de84150836163484d49bd80c6101c010801107ba13e40328ee11df2143429a860113794a4e3b58384a12301a4031907525663bbe84892931ddd4bb60c59324a5674acc2be5263848a481a8f2c75f05e1423e2a389aea0eb16342be4bc59dd241f420a907e8afb15f42038021003a00442b2856307ba41d40968bc4a1131a943645075803a0044096806900c641d47778425211141d620c840b1dd92f1603480631dea424c207908e8afb13ec2be85690b1d15f620391e5001a15f4207841b08324bbc8f3909d249e4bc491b457da3ca01a4033857d22da10bc8b7457d8afa4794006840700d24bb483a926317894bb611691e4a5a74afc36352d1a49e35da8f2c06323ca019c7a9857d1ede08bc7db51e5a3ca4bc4203806325a24b0492792d3082e093c37d52d3880e4b44960806900c60d9437d52d180d2018c97691f5882e108c7c751f18196032401094a7261200d28f2c06900c647928ebc3970df515f603480630afa475c8f2ceef1dea105c77c51d78afa475c20d84192139475e0349093085e425a2bed2f10af93a7674e8419082a471274ed1b9085646da2bec57d09f521f6034806323f2499443e84111f6535de6bb91d5085e47626bbc425084e47da2bec40700d215f49608d77212a3a742128e8aa12b103c20d841923cd15f62b4857c90fb01a403192651f6d15f6969887d0b1d13ee203909523ae47c48fa8415081e106496884fb23ca15f48ef52d1a12a475c8f891f525e24b42979ce4f0b614b46203840f08324b44977d2c11d214b4620c841b081e003420386fb249e479a8fcc419083610548ff51f5a3ae47c4034909f23ae47c42c2806923ea10bc8fc51f1a3ae4254203806900c647c496892ef25ee3e7c7ce841d25e63e3a97bc06323e24b4420392f71f5e10249798f94a5ef018c8f892d1080e10442058f9325e713ec931d26325e30074008819502494bbe8eb858523e14bb6034806325bb3e8c2058f989aef01a40318d831af6102c6bb52d18196)))) (q (q (ReplayFast.packedGroup 6 0x1644cc538186a6437a2dfc029005616fc12d4759819a033c3ac537f80560064095537d822a0bb29bdc2dd05dd4dd608d82eca6e74f543644d658c3e35929b7c32f1c154db635683530e114dae35386c6a6831b6c2cb86a310ae4d029b1d2a510994d8636f8e18a6bb0d449f5928b10994d6e3a688349edb21cc6dd928d1ed94d5e1de83af0a9107be0f781e10b711d663ac825aa6ab14742938ccea6a34a9c384534d8d924d2643192bb100636929a3d2430d954d163d28e48a6871b6481d534190c61b1a99ec6a1255a211299bc8630d954abe367867910c64a0495786c6a6671664995532f844e1742995c6b70bc54ca694082f0a64f1e841755323823a046c50e531b8b2e36ea98cd26d10c53ca635a896a8f073ca43c153179d6213ba989c11d16554c1e08e811b1415368e2668da2a5f7006410652f18cf61bea6b9cd73254a4f3a8c6c3e90b9d186e2cb86330c35444e2cb86af0c21368e08e86a51b45437e6b1920ca1b7081429f50d7a5020bb284ac1ad01a5421e33c92811c9140ee367886327d540be3b0833e9b771b6c6dd501586a21e6274cc6d90d9e218c74c4fff8d42487a7fcd28305e1235602c88d49f4313c4758ce3705e13a9602c89829d271ad42b64db39b661c22747c6db0c3e3a3a6d2cda509d53a3e2ca8dba9d171b643508d689d1324e43654e538d4a35a2721c3271cd138b62af8eb0853f157c7444003853e000a703c5611d1d2ad60d18ab4831b17bc0c64e038dde38b26fdc0eb00fd37e61e28e92979706a45e54367854a0d9a6fac61f210d37be25b8fa0855703ec1554ded856240ea3c6c41b0f1935de84a8d7682df06940b74de58c3e3a926bec0e91af936461598df49aff13347214d6d89a235fa3d9c2a50f650eae24a83aa8f630a9c3d8449780c2125a4ebc5631ca507a60f490d6923b187c6f2478986a61e2248dc0e91c0d231e2ab8d908f3703a44eb4457810e022c6fd92691bf202246f793e91bda4e14701868b0d064bc217bc0c700c601a41b280cb0dc20bdc2bc84568bcf18a448e42678dbe099a13fc27f0bcd1e4e042808911de231c6b688e68bcf1e4c2f39388890b246c2428085011618b4315879b04123ffa3cdc62b0c5a1e6a242c48512360214044862d0c5608243cd8ff88bcf005c00c82550b7f0344a5344858bce18b42df8485202a034415d94a7076a3a2a80ac5bf04aa00b4a5384ad09523a2e36d861d011602242f592fb06f5246e48d80e51d153db633985509d1718b43159389009a02ac3cd80870116062c86f491b9d1602fca53802d003218b43c980ad0c56083c48d4e8b8c5a02ac9c4801700320134a5380d104aa246e04380890c561e6c0c590da8f3707f40fc8914890b187404580850112246c31589e3040209bc3cd874b090e12141e483c5096e26ac4ca8d6f8dea4b023c9c0bd017e09543acc02d294d179e30e80870116021404485690bce246c31589e3040209bc3c9928d0a9e273a2f3c5690c3a021404486db2662179c74581f30da61d646b74e8b81160224042901122263a2c4db918d008608dc7b14e8b8112022c8898085202218b48be8f6d01c63a2a7b6c0850112022c808938900863a2e1198f628bcf4cc4316808b010a16fc2f380bd04aa005c0f08f6d01ce40b4745822b1ffd3db60458085202a021c04580e31eda02b22f3c62d0b7e4cc431593070bce082498945e7810e02140458ff7037216fc7458655055e40b481782550b8e007c0f7837b1d6e12bc2f35313810a022c80acfff1d16089c80a530989660aec06953078b7e021c04580ab2712005c021804d04aa0abc7b6c18b21d63db479d822d22393db611382291ed94bee2cb8dbaa5e317342f6837aa5a312bc6124d6f8c3a021c045862d0c5624546b788490e9e153c487491b8c5a246a963c6d90dba276a397c72f241d4b0e08a82f0a58314cc2c752ad90ca1b1a935c4b9250e17942f182bd061212bc612854324cb077c10e4d6d9ada35ba927c11b1c8d492635286c4a46b1aac38352318a6a119a917c687250d480e1b6809ea3f317cc0fd862712b947c61588222a37717cc0fd8627233b08f44ae882f0f0943be01480150419435e1838220a18b077c11050a98d2a0c72851c39b11850fce1d083f2a13f03a4055509180a204b2847d1c3239a183c8c250878792379283ac56309fd410e35786a50d5635727dac55d14fe156c5074fa98d7e10027d0c4151d413e1e35f85990bc53ca679492648f073ca47d987831f6d3ca68fc909e9e130f2468947f981c61fe276fc07315613ace2ad92c29593168401745bf83ce16fa4dac37d15920dda4d3c1f903fa2afa462c62d05b1230e07881cf05b20f962b283e490ef497c0e7457d80fe001c05f850f8032496a27bc6250b51063635185931d661b1a02cc06509ee063402c850f0832106c86c450f80ca018c78784171e2513de2c6818d09ee019403192311e1913de02c818d00ca1054854418d80b2143c2078415083613dc8f1858d0319143e27b9075031913ee2ab84cf09d113de43b818d0afa016427d850f029e230c27b806700c616347a885c90b0626d42868fb089ef101c927814f080e231429a84f723e24b0401080110df60f7c82186bf072e0ca2462c02100220f8446290430d9a14ea462c06700c6230c46285c90b1a3d42462c11b134d230e031858d1f65) (q (ReplayFast.packedGroup 6 0x2e3c5cc851f146154f697982eaaa7711449d29244aa73156466c55378ab219e274dc5951d3549061009240aa6b4ffc22555338ab22a6aa98c58f0ca615baa97c58f0aea2462309c5950c254f0625693c0aa5b130c228552b8ab235a2a94c6bf0bc9549e36c8d198db63462a92c3250971548e35c93faa9b7536c4395521a19e1c22a8fc6b727f554762ac855d1a09546e2ba85b68907120c2b75453899e514aa38c56709fd3c8679092169bc30b74a388de0a78b08049e2891ca8e31464a3884fea9431b6c2ac94a0a90b52142d54ac98b3e2b22a4cc3bf29314ace95985aa9b2f080431387ff0996080435382dd05d61e9c3af871f10da16bc6cb86c8aa330efca8bd199123954163bc928105e20bac08a86752a0a140aa8ac6270c3e2ecaa89cf211ac954462f7930312b9543e1008d78aa1b190c755865d07fa196a959c71f25654ae635392b8aa17189c30f8b8caa131b6c4f64df5a9b61e82407d35b1be91fc63f8882c8a270bb440785128fff0b743ff4ddf8d5613442b58ddf25514e5622e9394a783024c9e05507864a38d29bac2dd26e91dfe16e86b30efd430e0a790c2aa0b0efc2d755038f124a9e95393f2aa03165430a532984024ca413748ed83fa23b2a23c6db288d23b69f98e4f11d953fe8cc88eca9fb1b7436d8d3ca9f725e417654f9842a17427f9c4ad1fe6529aa7bcf210c2553d62f8895ca9e7393c2d7448188ba1202a78d2812919421e08d9086a9df28ac09d8b92a9db1ad46ee4ba78c422e9aa75cbf1150204ec67a54e9815e1132a73c3b9028916c61e484fb26b616c2a72c6db24a637d271cc11b1c71538e15f8004a9c3015410352138d92484c384526b8b3249aaa6fc6310ad2500a99ec7cd10311c1e383933ca9bb1d5c3ec54dba51a1532a6cc6772935535e3f994d5809e0672971c05525c60f72a69c6a91999501608d9404a9a31b6436d8d5ea99f12aca5354cd878649ca9a3c1f9268d4fde2b493f68f17192425f865a8c1b0afc10e435d83aa18343c5835ca99714aca1d54c98c5649daa63c5691d5553161df94c38c561512a60c6290c422e323f9c7f3033952fe2679216a97b005c01683dca97735a4a51c66913bd27c634d859913e1523e36d948e9af335e43af94a305d552e62fb8601198152de36e86db1a0552d635386a317e552ce16e86a705fd52c61638384a95f016445054ada4b617aaa55c147062d52a6047808d0339529636e86db1a9135e64368d78a94719c43358d68a94321cc9469216976b18843148bb4a93f18843148bb2a927132c33b9492a93b18ac41850d3a1a61c22a4dc1f905d548d62b59234a933132c27e47078bea4fac9a18861242214f629e8706a92f17a42f294958962496aa49d37d0a0552460f9938ea72b13449ca5329a6521e5aa47c6d90dba352aa46c1f927e550fe36e943ea9171b3c3e68388a91316642a1480fa576203aa43c3af08d1435e86b86650ce239ba920d3eb243f487c4318675248152163359198a90718ac9abc4a126ad5206727895ca8f3189ca3c547f9666189c56154638402518a9a2c117268951f632385eb28f70ac432e5479840227b2a3bc6bf0b421a5aa3ac0e70cbd51ce37a865aa8e30454951546f8d421a94692546d8852108c20b91d2a8c719e4940877905de518c2d7546b80a60f7a99ec5f5267a4f8aa34c1151c9135be2618d6ea1af35a433c866b21ad50c62cb9430a8cf50ac48e54658c3e188c55f5463877e04542815461894212b4330545f8c56196aa2ec5591a0d1cb639686c6a8b7196c4628660a8b3191c48c545786a621026f3c61f1bce3a8aa29c4d119f5514638f91f8a89f189c367544d899e512e2668d22a89318b432d5447a4a63a8aa22c7030fbd510e08d84eaa4131d7c90454418d4635a2383c6330d521c1aa1fc4cf13bd4ae616e8857257136ae1e48daaa87b187c745543b82364d32a1cc01924894e8ea0093a2a86f130c330526d90c6045c9364ded81da37b2a1ace3909e14ee69dc8834a8630fa42fa85210d9221a439285cea85f1464757542d85ba1ac4308518d8b2e18cc8c6542b9c9e0bc2a00d4010cc5509ea138662a8471afc18e54218b2250760f985b8a81b5034368541782362832a08c201273f4e7c906540d8e9a493aa02ce39249d500e35a856e9fcf18c47f353fd8d6a4fee29c9286a7ef15bc3188612a75f1a8c9d753f584024fce16e82ea9fe70eec7f953f1a3ca1b4a9f3d2770bd619847c38db6a7cb080417853e38b2e18cc30953e187924a8424040f581ea0b629efc4c30cb54f7604e826e93db27b43694ba78c4a18a45d353d9840237d29ead21b04dd4f4608e934c93270b744c953cd8c624f26162865ca78b393c17753bb906a20dc3af874d27760bba9e1c2c5051d4d3671d934ca77f0a3c149804d264a03a433153bd844e0e129a2c35326894eee33b84eea7731d3427853b7a57a1b129abd357294d4ed61d79255294d4ece0fe895ca7631284a5353af8bde1b1a9d6c7a90ebe1d34369866f09dd0636312818ca7571af42b6531b8c424c6a9d4c3c90c4a277a9d3c6251ad14e96224804908a14e8e25686508fa71f4c44453a1899e133468e539f85ba490a9cec2c10cbd4e6e36d85950c3e3f9a9ccc16516054c6698c86c8a72b15ac2a5470b8d5615ac385538b868220c26cbc5191b2d437e1a590de9333) (ReplayFast.packedGroup 6 0x2292699c1ad25b50ffe1ff8cb896bf4e4401a492b8c56135c394c59d2b651c1e821956089af0a5414b82cf04b5071e0e392ef0e0e0f44315927700aa166426b851903961a6c10381df0e52525c343819520e91c1eadc81c68c2f0d449a893ce838f072c383949f0c2e071a383c1cb09ae1c1c495869b0c56146439495cf176a34dc0ca8b5f20ea0b7c26595591a661a8c2cb85590e6534ce67585211a652d7e61f852d14b524ae383955509ad11e623c86188e0f1a6c31581cb09ae14645af872912561c1c9a395a10a32065413e90750f9a1a4495d941c84d709141354707a02e1c1c9ded3eb16d70d446b14729aab61ca434688ea92572dac31481f92ae24fac9a18863125655ba5afc4d703962d7c9719549268f575c9f552e3a972147429385f71999408eaa3851d0a4e31e2637d12b204609948c24b5f8db255145b586290ab24d0c33c95a125025662394d5b72b05135e394859925de18ac93b92e307a2015410381df0d36007c01284d716be1304a2c94ac96bf2d9432295d289af556c34184d728b21792394cb5f2b9e2ed40e58c6f038d10ce0398432838f32e45db8c750e520b1c0fc81c72b3131beae28c6f2b9a0b7c2ac8d4719ba17d49a34c6f98de4ef463055c597622e8c9dec6a32a552d7e0e58b5f0c2f185c9de4b6f848a566477586148c2f185caea8c5f0ab2571230bc6d9196a32cc6168ca5048a18cc22e85590c2d2d7e0e58b5f16de35d4aebc86d0ed620625b7cd7510c64aec3148e8b2b3255ba5afcd7510da1dac5b5827d0e0f2d845ad8b5f0e0e2d625b5cb6716de2dac5b887078c421c1aaeac351049956be19995af0591570e16f95c2aba718aca008918849b07e412655d184be0e12ae7c6df0db631caae6c1f91af1572e36f87c0ab8b1b646388c5f03f21174ae2541da83a4f3aae4d3cf2b8f097c426558f848221329ded58f27795716ae2862310e619e438e928127c64f3c63655c598e20d4412653bd96c62dcc5d78bb306a21aa42cb86330e122214443888925761df43b593cf277a1742ac6c351296145fea308660a22b225c0398906a02f56344d45013a00245fc80b826522414006800825f04d2404a800d00104c24452ae1c35106754bae199803525d60beaae0c047000d56fe05b80c305b156f6a53859b1b8d56ee1578256ab630344ad855b98c564bbc9719276ab6f0124003530b819a4c2aac8d5911bb156d6a308882ab6718ac2dc55b1817e0b62ad7d2fd267e098419855ad848a35ca615c029185556ae234859b075e14faad3c0f9027d56961698296aafb197426087b0a8a70f742cd85b8a6f30ae412d52eba5fa4baa0ebc1cb03ad4a6e16f929aa14b529c01a4dbd8d1a1bea60fc7a505d51f6e15e821e83af075c3ed862b28a60134103859d0a911ec616086508e5342945db44598d5a36f21ffcc750696307a13ec351070d0936ad294b083af1f6c97787450c561a6c12e83452b4e1594aad868b0a7e11a413e82832afa0e7c01a83310cbe0ccc22c83790e520a6c1ff860f05e60c541b281d70f624de412655a9881a3e7aa29c7db2985512ea29944b1a091f169f987c51b79569e315859b0fb61522ad2c92b0f9955c62fb860118fd26a62fb8b7c8e631a843988d748fb70234315869b135249dc2b287db05060a2432e82f709ae51629b1c24526c54f4e35f95870d2d2f6eab88bda8fb71f6c331940127a5568e1a88bbaab4318042fb8c38ab3f00cc03a50578bee33aa7b3cf671e6a415c883559d85be383aacdcc232b3307e49e7559799220d446255595863a564e0888696ab2302f405d837ca14b357c1228c749353013c85289a92b215636300958cab2342943ed8dceab1f2e04ac6c5f9175d561e173958caafb561437d47db809e1f6aa30c0bd017e19427b3d57d1ecd429685282832b0e51843a1558d85d200baac3d0a505060d14315869b2b0d562e3288660ab130afc10f5587aab61974ac2d2cb0069484e350921293b31a844ec5583865e03da5edcc2d06b22f6a852c04f214944a68ab912904523df2ac0c1bb06f92f5e5ec863317ad55fe638863318d955f611982271e8d42961a2862b0d3616e4345859b21495546943923f0d720c92534d55114d155ee7c09195045a456aabcc4d10ad64ad2abbc567241600bc09084feaaeb0d2c52d4f67a28a415c7b3557398460d645e7557186a60d445e4556f8ab2309aab6c56510610426084810b0d2d55ae35b85e8aad30ba418c556783620df2aafd55f228a08c47b35363a79e0d449b152a7a54e4db2ab2c5590e15558e19794aaaac31a8c699484186962102aafc22f04723d1aaaec51d1219556e2b286faaab3349466e85231539555e5c88b790a4628a2aaad5572aaa14a428d8a94aaaf33f45448523198d51762ae945c94d329a46485551aaa21474aa8852b14c1550eaa1851d0a562a2aaaaccd30a3e29eaaa9c4af08a1552eaa5851d0a562a42aa8cc870a4a297aaa1ca7f0a4a33caaa0d5432a8214a428f8cd094d3327428f8a689a6f33bc2908d36aa9f149c2968a7caa9b55345bb852d144d553629085251445365e3538d96970b2e1428e852b144d2e165c285251449552e67c852515095526aa485270a3a2ddaaa4cb850a422dd29aad3551986148467c554798ee148464355459912149c63d554399f62a1c2918cc4aa8329e428d8a92aa7f))) (q (ReplayFast.packedGroup 6 0x3fc1d384950a1a151c5e584971c0a1f643ee931f24ae05bc0b5813f048e092404c809b02653d6e95b86991ed23de47ad89590bfe547c4a24f5b802600941068091011e0d447ad89769ef3004c012820d0122023c4f5896d1eb707f47ad4f69802600941068f37018a009c85280c3018208d44618f689ebb279c0098091004a023c4b4820d03fa3cdc7adcf17066a3cc279cc5cb1e7238d44fe809301223d747bc86430c1e3e0a17ac091011e3c6c7808f65092e0bd40b74f398c86030c01293390bd53b367668f3104d23d6a6bdcd7b1e7227f27cdc0c5018215e279cc0932d163e6a6bdc08d1af60d9406180c1002602440129685256e083479c968f11860a32b47d5bf046a3daab42c0c3004a08747a680132d095a362f989e6ad1711744ea5689804e004c26184512c861132b43cfa50b8e3d32b42c22b041a3ce2b41c0c501863abc2338650ad0302447b080931f363e9430789fd266627ba947d28f05dd59fe3168830acfb159c1a195e0acf71b6c31085610d9d23b630f88ecacf31b94b22c5fd2c8959de37086faa1b718bc1ec90daaceb0d44a90d52104f951cea39858ea43f28e408e8a0683b3189490f41d383a60764175538d8d4e4e349f956738cea0baab2ed315102133eeb2e8cfb0d32072c1978e708fd31fa4b0156718c662ab249cc939275d596e31385eca6074c0c2d44cfb8d3a596c67d852b022e2c32b37c5931c4d00de06f8036a88f187ca234cfb8d321a7467d811d164559b63538d62acd7046c58b56699be2196ab2ed6690d321a74b2e8cfaacd31a6c34c966902362a4ab34c5fd2ccf14ac5465665898e198ab31c69902362aa2b30c6472675597e323865cacbb1a6c34e85fd19e9596e34e96599422047453e56578d7e0c82b2ac2df2ca7091419f565183fa5052a7cc6b129f1593e315945f07fa197238dd5cf23e219722e8c2dd0d620854a4d85d10e361e829e1c34b240e0e1412093c2ac9b157c951564b8dbe48b256fc69d068a2b7ab24c1fb24f1001615e800487770eeca53559586320c740dd9595028d17b6100921e86231a5c2f681eb062120ce00b883286230af4188821cac8f05943cc564583fa487a935c62f0b71452e94b926b280537c62598df0a21f1a6c3e8862f177d3dc68878f711e81443e887822d0452448a887d10f0466452ab21c3e30a660f7a920c6a10c4e49021fed40307fa4a5ab20c6f50df20a4a071c04301c558fe0fe8b5c8fe342941d7803489ef155c2678595079213dc22e87f0ac7b014c27e563b86b20b9419c489b89a2226ab1cc5670a0558de04882bb2675468e8d185c9229958d66988aa90a3e344ab19c2bb04b558c62518402a19f0f1427b4e83a19e3a0ab17c0f30b1d47b62af86cea2e314d49435169a3da45a42e29170a3db17242e391ecac5b006403d562b83fa07e45a848c99192034ab14c223043e0c3c0f5562781fe04fa95ec0ff02d5426e29086a50c021b1495e949aa12f426c20a9096ac4b0f7c0158124ac47142c297540f886a503ab10c03100e9587e6b4961d8d4e1a945ef561b813a28c2223c2e506750ade077844683cf079c15b821cac33011409544a989520ed40a25617846e3b92b0ac3af299d017e02e805f060505de3168176ab9f0afc11150cd82364332a42c55b2b9d487e90f86672909487e90f86c6ac27190c2f156118b32532497792e52c1f0154a4b8219040d54fe2b184c325812e165c2953eac1b15849a1560b8ac23a22af5c51d2bd635d23e2c6ad0f89539e3128d54a83b05aca0e807483d307a40a294e7005a0c3c110560983521424ad3560789363fb2b02c48f0a163fb2b01c495074e0fba427c435109d0e361c686fa905306a441447e390061f8ab00c36d065557fe3169260abfb07f4a8b55fb869657d2ab1c3492ac557e602c8986abef047472455f585be0ceaaf9c40f23c549ee2b3927aabe30f4c73c55ef8abe13c2a49c6df05be1842823d2bb0dbe0b7c30886cf0aaa524a770d03700ca018c82382311dc1385670a86c4abdb18b4169865cabd7218c4019270aad7166403480672ad54a16942853eabd318acaf3c3d31d2d5796706825aabc7177cac4436783460d9a309c61f0c25540630f9500abc31b846e64ea38c3e3a8a495c62f1255577e93480348267017409951838452460a935c6b724d5577601e84170742169c27383ca806f108401b80749c73493c16f8e38abb7014c9378126abb3167c92d55d5808a01eaae9c3452ab5193e35d864f0ae1573e0b2854cab9b18acae2d50d0b9556a608e93daa99b1574a6655a180a60f7299dc0f32675560e7599283a5064f6aab8c1cd29f5358e6b186c6aadf0b7c737c1171cdd36063248d80a73b0acc9ce55618aea25aa94cc55b099e046427592991d6537c615a8df0a9f70dc41b780d2a84f53ec13e50c9a84e196a840d0811efa053c86455599aee3e54ad48fb682271a1c344811281c7038c9c455498b360f442a44c898ab215746445547848a2132001c0d90005514ea298544a87f155ca1f554598fe18cc64054ad8d261a1418d549f8a4a14b44c454598ab222caa0ed31f0e6d17762ee8696a6a3133c277534786a228ca821c1bf06f9405e35f85e89a6f11a401a492b8b3a080c2dc48a5a7d2075c2f241ef83de096a0ebc64704b5071e0e5832f038e0d140eb862b0d3615944958205000e) (q (ReplayFast.packedGroup 6 0x25a447989fd001208dc11c82310186009404b821f043a1afc06c8e2b123e057e311826b0f7e1e5a06cc981279e1e8495d928d272e1f3406c815f2bea40541a48a030ada27044ea85690ab613442a6415f866a0e1206cc09b1ae5025e47980d902be025c04680230122023c8709005220605eca2a905e82bf024c0468023011e442c80690eb02f6515483440d9811a008c047900b21d244240bd945520cd025e004808d011e025c7f7809b82ca275204bc3a7092a183c124824700b6020c04780d70062025c87890e3011e11cc32b90ec812f057c0b093108013026c004809702d2036418f89f313fa0094061821f01260a8c117968b1e9d0c7e31586b90cc60c2e2c6928685eb27444a9423b8b923e9206cc09700121a6c06180c10126036495b809b259e230a06cc96904760cbc16281690476260406180d913e6009410f808f05ea454487a822b066a20fc9e742f5812602342e285c9200e454c8ae865708e6455206cc16913e60094061821f0026024492380d8847705a44f989fd004a030c10f80b7002602447158969123e091492280d882d3002400980252992081c00494c903e6025c2cc901702d20b1410982f504761e1495d93cf12d10bd67158599202e1afc34d80c50186030401384b90612429446141698d36030405b808d012218aca648e332c820a4c376834510ed025e0048097018a030c060801b016e232481f85eb0d6e1aec318816881b33d842e48f42812f2494004809b018a030c17a95250d6a025c32880d92d010bd619380c301820ddc0128225127a26044b489f30696468a151cf6b0b923d1214dcecd05363b2412f8ece853709841328f3281b3030c0628651004a0894b4385c901b1076e049808d1de23b0c23b8eec82db030c060815706ed05a649e8a030d5a25a449296751301050604680911f8a3f0412f8fc682673f042d38fcc816b25b44ee892311c223da004c009013702dc0099244801304cc04d80091af60504b4685c50b921bf417980c3011a004c0488025011e38d410f820d1e5e3d0c78c8ecb1eb2075413280b51e920d9c18f87b2816b1bf418587131dfe02d47aa41418186004c0488025011e27844f9895f256e25ec10f820d03fa4f3c78b8f311e5e4aec19a822f107904ce04d80090186030409989f313f2257c95b837d12f60d440618013004a087c1068f4904563cda099c09b001235ec2e485f30186030401289e713d6256495b837d12ee0d4410f8f4882632364797409b801235ec06080230026009404d80d90b9224dc45e814d041a04c409d822b1df9036606180c50ca2030c012822501263d3c04880d88137030c01282250126024404d81331e9e036606c8f590b8a27ba099c6fd0182024c01180910b92278449b8131029a17fc45e813b1e023c2c78a82a3092a0e9c3078641288a272a098c5c91371026e09885c91372172449b80c101260234011814d117a04ec7628f0b045e026c78141318186009411280c1004604c449b89b9029a3bfc09d88bc8263008c06080c3004a0894098814d1dfd04c60618025044a1bf405a8f550e2604c428585831ea504c60488f43011e3c647a48335054a068407f80931e9e1bf406080b70262101cb0187d90fba4c7ca19816906c605e41c181ce826326242f889b2816b023c78c81a101263d3c1d38495004e004c28685470ae6208c9b283ef080e10341ef8f4a812f030c01282250182008c04b86b513e605344e085c90b8a3bfc7ac850d0e1a3d5204bc0c3004a08940608381012e24ec4f78a0112ca17241ac8f48812f38bc0618025044a03140488651012e02d406c85c9126e27e41ac895e81b33d0c3078f58816b3d7c3078f8c812f030c012822501263e247858f4f22d20be449b4009816a025c0048f391af6030c060838101b24adc1be40d9812627544fe89c10a1a11747d54097812e02d679c8f9a812f00240498091011e025c78d8f631e023d942a380d8812f02d404b40d98182008c0a686bf061612e44ea40b58182008c0a340979af63c4404b82a705363c5478180931e160234762809b88e6195c786409781263c2c1d3808f1df6126c2a3808d1d8a1704041809b08c6025cb45409b834a126c0988f0d0fd64d941fb85070b1a3c3a04bc6b701263c2c0468ec5004e004c23b8f0707be4b241f140099e7217046bd8061012602340418027002602440478f5d1eb638bc04d8f9b182e036477d8ec51e023c447858547054a126c1d381311e1a00241d58f1508ee5a0c783844107bd00261528547066a1fbc3f680b50f1e4cd43a9816f02da025c00487b28263018406d813081b33d6c717809b0b8202340118091011e036476e8f2b1eca0cd415281330fb24ddc98f8d671bb63cfc0bc817b28aa3bda099c0931f560e9c24a802700260fc4203840d07be3e5a06cc6b70b82024c01380130122023c24d850d01b23c947b18335054a04cc1fb83f50742101c7c8917107c104ce04780931e4a02447b1808d1db21f649bb931f1ace376c79d81790f3a076a06cc5c1011a023c24b87d9263e04cc06c8ec7066a03fc0b74133892e1f7437f92570a1a126c0d38091011e3c6c07f854702820bd41ac857281b3170424b93650936069c0308083011e0a9404c936901b2036c78e8f27119626f204dc0931f12023476986b7004e004ca8f917107c211dc7c240998342) (ReplayFast.packedGroup 6 0x237634c832f1b3d236645988bd04e61fb434c82d311b2237423b88e1865e397246ec699065e398246cc69927620cbc73248cb809604b2464c69b0d3a230602a83e2917b0b4c45448b385a60a0c454c69926dd225e34d86f305aa18b43878eb7011a3892433c2371ce1213e34c8e428fff1ffc34d90ef0d320b4c1978e71046e382a41fc0df11f51ffe00a82d505a61ffa41ec4b10289208e28e8cca8fff49143f7c699065e35c23f6c02d0032380a3e0c7c12256456c3f5c2291f011f063e0823104563cd23e0d107046e3d1a3dfca1702362c4a395d55f2af504c69a38a34813741e404d8ef9045a41ba04dc09b045e3b9206ccf710e56036409847b386a6568a3c7cbf9189a0d2c649472b9ee208d411b822b1e891bfe35594d28c8318943674573882a10247cc454d81da020224bc41f23dd118e076807e87c3005c01683e087ef1884a5041698b32190c75586bb02d2178a1f8c5950d4e1ffa18fc31f12050eae352955c87031a44343961286c7133428e84ea869f0474b26434da41a4a2c903431f91a625fc4b9893f048a024c0468091011e02748088ff108ba05944b2426b8ac2156447242678ac2157446e420f87a637544eb41618aca59da0a0c5630a663702004c009018202dc1358141039e05841628e2303b6179c133831f12e61564107431f8712522c3e78865063d083e0498091291625cc4bb8903127e25fc1008e4083b70234048886682c3030405b8141039e09ac009802503b6058410741db828209ac0468091051a179c0ed811504ce0d341a78e1911fd0d3e133867925464a0416f82f1040225621a6c091011a0a341a68559001225cc4e389530bde080416f801b139a307c73d89dc869b156448841db8122023414680c1016e05040e7856504d60024009808f0fe61bdc14881da854714cc83a414184d600240a081db8c0200242fe898e828338ac1358013004a083c1a68141054602dc92280230396049406280c1004e130cb4486612bc6190c2bc8d6f11520f8c06c81da82830d340098023039604941358e2b004e0a4433183df0b16163428288a90026009c1ef80b700f60094107809103b644540fc8141012e41321a6c0130046072c0928e2b04d60024046839b0bfa22dc4748917022e02747e442a3925e0022135c0c5004e004c012869b0c5609ac715815705460d341c98399214a081c91b927721910d3631580c50186004c012865d0ca20a9610394c8854718ac34d86e11d3e15fc2c289f51b9d09ae06080b7039e18ac2b2869b04d659dc1a285e704ce002415287cd10c60c7c1518973127e25fc481845d048a1f04a108dba8547099c3158093011a02441a6889f1166230444b83890f82117412282a2869b483c1c48387058a0d2414885cb293e51044dc431fa8b2156490789b0854b030405b81cf0c56159434d826b2cee0d142f382670012023404892bb0d9e51642ac897312a624444d886a50a4a4f3c9b981f3058a40042c68662854709a4808426b8c561a6c06080b7039e002436080c50186009c1be81c7214a230c14842498aba15644d142479d061e22121c45d0c4253dc2a54169a5de18ac427865a829b009c01184dc813708c411c9060812f0994130904e801300240628027012e496ca8f8144812f00240a68097123e026c12189fd12d209144ea845d048e3aac0b485690c56270444d951313cd091e4b4898101860304049809114060df41a891868137247c04889fd011a023c0e588f3013a25a4122809b1fe1090e2ac89d4812f05344fe80091c5618b40b48a03130218844ea855912d20d4404b4169818a009c321865b0986496a0a6c009018a009c0a240998d121a4c2f140978dbe0234048964b0f820b140f9828c80631acc09d8e1680370b7ca13400d88363a82004c009001a030c06080970d3205a4018801b1186395a00dc01b02d202dc06182d9046e08e402d8093011a020c0098091004a023c1038099222e447486e911b1ff6444410f830d061212541d3841b01ae1704857911907e20684152872a806308dc11c801b0d7205a406180b700260244012808f097200c40a682d9040e026486e911106120cd488c414d818202dc0a64031818202dc0a682370472016c06180b70126023404180130122009404782d9040e026486e911b1ff6444488e830d061212541d380d7006242bc88c8965034203fc47f82a504864c420a6c345039d006e00d81690649026606180b70026009416c820701b1006e00d80c1018a02dc06188c90126023404180230122023c71a8931029a15e43288231228245648599153200e43948a8915d0b8a02620b4d2b7124903661188239046e441204bc097039627f4004823100b6031406180c1003602dc049808d01060244047898101b2232449e89691c5e0ddc1a5914321ce40248b090b522be092412380d70062068407f849511e103664c0809713fa002411c823100b6030c05b8093011a020c048802501b225a40b482d9123e091489f917d22f6403c8bc821f083612541d380d7069e0d342e0936682d3003406180b7011a004c04880251c06058446295d282c30d1472b40d9812e27f40048239046200340468091004a25a406c834502c259041468293295218bc60d4161868a02340098091004a380c06180b7118a556a06cc0c3016e024416c891f048a44fc1849176812f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18b41698c932b4938be35b9333207e49dc15f92649c53114c41284509c4b0b947254e198a6a13fa6d5c55b02ca536a09cc55d1b5504d609c81352621385e2c994f89c131a6c90e44a7894e0ffa702c62d24bd1c0e2f885930c4a494c867463d8e0618f2397c55f02321cbc1b149358d3a24d2701c5f9042a45ba6f9c577039a3602414c82923dd23ee1a088fa9bdb0474af74de3813a158490d82709baf58cc1464dd5898614ea6dfcdbf0a42553a6dfcdbf0a4a14ac65d4dbf94da14745374a47acd2198a12fca4704be3f826cfcc2b21213666a15895c9b1f1ae48b841eb86360c7415e81ea9b1b14d491f4bcb979615b23c2c6a7196d08f63c2823c9b1707f46b8c67d0da61c7c3af8d709af7189c100882f257635c6b3985aa9adf504c6ba4d6782362e22653c5e10bc9324e104820d0c5a507a617c4cd0d4a385260dc69305d20b9c7468e78982f164c357863a981b0b7ca9e464d8d7615d4326856e97b717bc351938e97970e746f8857094d73e4c2398f90949339d48684a47812a097c8568269217d28161dc925a90eb0af443a487f817a21fa3dfc7bf023a045c5414a0381ca02aa500d65d0a5d27e635d856c8ff71fec2b640b18fb21cdc1f780b100e927be1a58359190927ae028804d0339278633c866d0b51185630a8e290671274631286211aad272e6cc8eb2937b0ee420049b18bfa33924d7c6290c4a2e6a4d1c4ad0e8525b60fe896d05e10ef61de8468931f0f24afe497b8c5a0b4c3314977a8de1a9435189af1a3e26c44bb95cd1a3925de35296450c3e34824b6ce4f0b592596316866292b300ac00c81249277046c08b8b0e926f1bdc1ce492fa18e41fc0a78f7a92474204491903d02aa3c12491c15302a23ba248bc6870d2a0c6a47dc2d3073920a647884211f3d1f7e314809d0ac24f523c8c6911cf11d8e317853e83cb0794a4647538c6257b2398c35905ca04ec29287308e330914b1d463f8a3a18fa220c56709fe1104b1c463f899a0f242ae84e88c070b748668863241d1786349868506310ffe1608df2861b018c2229576826304c41ff835306b22922099c1df1c220824a7092ee80df01bc099830c80df3f1c0378fd88bbb183c25545d983ce36dc14a406f82663b0c0378d8f1b1a08c47e18fc90562428a0f5c1eb043d126e024924486cf12b415a87de861f1c4c125430d9d8608e47ec42738bb2178434b42638bae17720cfc493055a4da2080c0ef00fd01be0808fd900de08c47e1416f8dea198a080c1331d8501be0378fbd017603340808ec3248a005c3c8821c820301bc7de80cd1f92067c186926480df03340b782f302663b0c080806f00e63f6c0cf81ad0366077c7048d8b1fae578c2e08fcf1052143424d87650fc20fd20b7c0bb019a087400b81df248a067c76141019fb23b0c0668d8f1b1a06cc11b82391fae3f047e48fc724ca0c34184830705e60c3c7de8fcb035a37fc7df8d8b04e618247e2875d0ec60cd498f810102de40cc7e88ff31fb5067e48b8fc080df3f647e480cd04623f0c0378fbd061a180a037c05d00de06c47e582ad03663f5c382849f035a3efc043819f019a098c3a994330e3218fc2e082231c260bcc1b38fc48c07087401481488b7703c4166443f80ce0c4c34b83b30222482c26e41339f9224dc7de843f1f9e23ec4978fcb1fb200240318167248e248c7e08133002e08d43018fc71fa60ac46f68657056e303410f830f1fb63f547eb85bb1f0e142c3828d2c887f23ec7ec80eb1f92059c03f8fc1087e08d47e38ded07360c3c943832e926f23ec3c8814a9247116c7ea804901d601ec97084391fa6248c7e748fb91f63f0a497cfc9057a0c2481c924691f723ec1158fd8922f08dc7ec48ff821e564a3efc06301da034a380c1b11185180e11b82351d863f1c7e489231faa116c7e680af1f8201043018063001237c47eb82b50742245c24780611b1e36341cd88c3035a06bc7df8fbd010e03fc28683ef0fb2182c23681d51fa24e147e2460392463f5422d8fcd0742245c7ed88ff0b8a272c7e387df015e1c0409986030d8250247e4492381d60f9c25b85191246112403f49238092491a48bc415082210247618fd508b63f323c8c30d1f9112ae1538790877712ac1dd49118872020247fc239046a3b0c47dc1671f8123dea588979293523c64788f95082a477a478c409081e3eba459c6db116523866498c2f194e4a6457d48dd982a32bc1a58c6891b323645ea8359185123661a9835117850ffe098957514d504c60988a4684c32f6c1ff425f84c2099412f8fe284c33f7413090ae91934c8c54448bd917a045c08d8ab8917b289408e8a0491671b7436f8c5c912f378c84647ff8ffe426423b8fd28fff11f42368fd08fdf01e446147ed85a61fb43f7869905a61ffc1938897117a213a44bc2d30d321ffc193814b1bae22cc6df806319f6142c2848e5f1cda06cc44b47ff8d320b4c19782d30ffe39a445ec45b056e0d6c46e88e108fa39923ffc8b31b7e018c3ff8cfb283619ec3408dd70636142c28481b11cbe39b444bc4af112d22ce3ff88b28bbf12c4af185df005a0512459c69d2c31219e00b93248fdb1fb434c82d3065e219a3f6c8b305a6237446c88b3117a09cc3f682d3119211f4470c69911c1236645988bd04e61fb434d869d11822362472c58d1cd1236645982d311b2) (q (ReplayFast.packedGroup 6 0x164103820d04160d048028563024a24b422788a0925b0464ab580c70a324ac487b90a70a3e24b24c3d23f02312506063806500c60e6c49149058cca19bc70a457b85be2f6a093c6252011046609389990af6016409380c705ee04644c3920f10c64aec4a08563279e56640fe8905131a244e1a08e08903f046c73341199d4a14ac02c80c7130e422443188030232072c46a457b824e52ba105c011003e41841034127818e130c4bd84c30022007c7f986f5200215ec0939017040e031c065806700c656cca6487c10d0a43241c7856c824f3fcc26185630aca207c008802107c6007c105801d024e223c489905520b211f40374ff38986031c17b806900ce018c0108011003e081c80b8ff30f8211341ca8dcd2c854186063834105ee004400f8bc72445417e29593d09dcf045c9694229a0c23b9c114904ea093158cb3b503d8a724ac27fbc3e52711144e09d82dd0a2526767528059130e01a40328063003a004409589230236160c7fb4929a14e267449480c700ce019400e8011027642ec87b903983960492819c51f24e1405e0318069098611347f980210022373cb214efda18641da064ceff044e3bf2063c01f0022031c03380630172032416c820701b140568b885350d0e41d2063c0c9202a0bdc06387ed11854056316806700c6004400f80d9178e198c17b80c70172073c1a29236a0230b74a02500f86965744903500d868a0a3a805c621196d402636e9536a00b0d14317956ca00301a403184508b6b189465b444f85ee01a403180210022114422792370b6a0f8a7fdc50d1eed3fde81e907d0a1a420a7f9c06900c654b27f8c4c30cbd3fbe2b192c09fc7158c2c74fe1822a14127eec2331ea53f6e02994d49da73b4c6a885ff19d13b4e2fc85f319c515ce2b98fb32be647ca347c6930d121a3c34a85e929c602626f7c2b91da515ce6f785731f453f6631892a69faf04ec3e24fa18dca3e826c9c5670a0914de34286870a6e364a08cc55f02320d8a7eac59d03be16e27e9c2df25764f3c42b81f30b2256ca7e8cea31ba7374c3094fcf8dde196a7e6c08f21293f2e2b184dc8de31bc42c74fc9816e01ea24bc40d092d3f1e8f391f7081247fa7e2cded023a23727e1c08501163fda24ec49d07e930163528c049f8318b41484fbf8a663ef62b185049ceb482c28143cb89ce00fc1e54a499cea29247f4847d21a93eae0d9858e9f4b130ca9a4f9b8ada129c2c7485590aa112a7c6c04d041926d64da85b69f13157c08e93f095df02449844acb8a123aea0bdc17b15962bba2d6c59303fa16b27c2d4130d893de6a1283209ee31b644f64f6d8ac2157457e4a459eda3dc4522851d14753dc628f852b18053db651c8bed0a4a2fda04bc09700dd3da62b88df10ad93d969d682ec9ec708045ed4f61aae224da382c62f0e0a24ac7464f5f8d121a4c2f24f5daa2a2ea43118d549eb707f491e85f329011f8e0fe86ab0c2d10c628d92730fc610c2591c34515da0b7c36f8b2d0ab22c8c59f862110e61344946889b0ad215ac5a18eab22262cea7aac0bf1e9f033c0e74f498be2164c8674f458ad248aa327c3730c9d16b62f985ac9e7f392495295fa9e730d2c95595fa9e6f4edc9ed4f358f6630fa799c6a30bee1b1a798c5f71609375e7868dd68ff706c43fd4f2fa73a0df26fac6f909464b523c0c3870f024faa382c7050a91232699188c9022e2c6257dc02b003204b256ec5fd0c0231f2382c88d040a15121b0c1651bea4f6a15ec917057a1c120bdcacb06c1000e0bd800295972b7457d835915953cae49d811d14fd3c962ad8165022e3c7694181809e37317c9ed87a90ed201cc0ad4893a142224a78cc3450df21bcc37686f72c5e06b443b4f179e2e045cb354f17950e047450d4f158dbe3a2256ec35106962b726fbd2111bed3c4634981ea9e1f07f477b4b6b9502187c5424ae396d635d2504cf0f15c6046c5044f0f823a045c5264e3795d6047462448dd9c6e0bba46cc8d911b93b4e34486810d1e1a54af248a58d261a2434786951c1a2292288c4d10ad61442602c6a70d42301209cc6250271129e07984a68ae7104c2b9489b8ab2226a767c5fd2ca1361e76985ca8347157c6c340038346000a70cc5631c3126f633f89bc86cf024c1b34ebda63a56ba756c0d72c4105de16981769cab0544b044e458a0e581a383c6c10e0d38063168ece85eb06c407982c127820bdc25380091d5a023c70085851d7a151c9878e550dda0234374963705264cfc17a8e449e1b03a460e4f0b8dd24f7a783c62728c53c0636e8f6c9df718b426b4ef78c3e53fa778c62529c93bb637a95308b6318942d84d6b8c4e35aa76ec62726513b4e824950c8e0f1a843834ecf86825692766cdbf2a810b9e17394769d970eb41db85029d8f039460e4ec581ca4bb20f1c05103c53aee0d0962687170e2c37d47058d0e42a20d5c1ab0e0a3aea478c4bf0c5619141fd93e6905320a447884190822102c7c9482990523b14212841d1f393b168e9842b1f1d20a641491d49d87158c29a858e937b1a14349868b13793ace091812115913a8615e822290eb3aac43a85ca9d0717bc6734e6d8bfa342a19dc677067539a63168ade9ccb0d2c7124e618692392a72fc6b12535384610f8e110b3a16e272ec65d0cb636dc72bd40f0bd5390e16b862b2cc9390632192029c67) (ReplayFast.packedGroup 6 0x361c32786f71d6d3e260348b7716fe2d64352920f0b2a0b7c430861109a22de2729cb4917764004100941291f33e6c3728f888d8701a436182f311f22c245818aff2c3a394a47cc0b90d3a406c80f862511f1407e34e86e107ca407c2928c8317024fd43d087ad1cca30f280fc06928f22dda47cc6e107ca0bcc80f88f900d2587c66846c380d21b0c5848b0315fe1a94729c525274d1b0e80d86250d862fa45ef852520711b0e80d80b90d3a1b841f286bd1ca615b42b885770c961b0a729c37306ea1b0e36185191ca6527c4cd4e538c720fac70746c3a03e23e43618cd091f301a447c80691ca62e0280dc0b90d3a1b841f28f9b16f618a480d503980d2587c5f4501f80d230f47298c32a03701a46718e531995405e0b28cdaa00b045c957500197d228dc9078bde9fe71344a424dab9b5615ba7f3c16509a20fda7f0c165242d3f6e6718b03199629cc352956e9e0b2b842ad8c349db730f4641834b17d13b667828ed908e611b480d4ed9a35e11f480f401d803a3b6c236847d1db13c1681091c108ee46c24c8d0c1216208cc782416d86da05b44c84fd18aee15b2699cd3303393b862b384ff0a0a136c26c8d331dc13ade2ba8eb69f9b0efc6c94f9b99c629cc2928cca9f1301a46718ccb19aa1a94a954f6999b629c42928cc8982f305c981875f077e3f849ed4f618a6a53b2289c6b30a253b867ed83de9dab2eeca088b589d6f159ca5488d49d6708045c04ea5839a2612746c11d282d39d616b8e749d0718b491b897a9ceb22e44c2951a9ccf2c2428e8afe9c2b07340694e0f8aca1cca6f9c6a5196d37c607380aa9b7717cc9d94011802239d2577c01115dd36b60088fcc9b5700447cd41e38022078a6c8c0111ed11c1600887049b0300447b04cbd80223aca253c011094d313e0088df2979700445e54a478022291a60dc01118352b260088ac887ff00441ff4a6b80224f4a446c0111119277e00895cc87fb00441fe499d8022593a4ccc0112cc1264600894fa931b0044ab8498780224cea4c2c0111b01260e0088df092830044abb44838022120a49cc0112b0d24b60088e8c925300446d6492780223ada48cc0111b211c3e008870e91ff004462748d5802224621f5c01107d5214e00888529173004493f40d38022034a262c011098900be008802e9157004490548a18c5a361a44cc62119c120063138800911f1574a6548159d62493a400c2011f111cce008952e8e031d341b146c3aa1e2dda31fd09f28ea02aa31cc0110d7a120a2e1c63f18f113de08b9238889f091430a433b8c62184a09cc52b02710cde0fe859305ef0b74a16932680cf156c439939702ca3aac2e5856906920cec03342b9a98e36aa12dc25b2c660ae42b8412b960e4f4467640b9817204ac65e8cbf19860bdc7a2845d0ab22004a01412b802202e42ae83370792113c095898b19b213dc66b84672b8a172c28c862d06922de42e184e90cee383a2e1c8070e3e4f6227bc12b19b20f242ae85f3288d04ae1e486250255113e61a844f18750cde66a84cf066e3aac2b4922b19c10cde66a84cf0aba337c6708597066e3d14a01433788ba18840348fe685ef134465d40b980d202e466a8cbd19b618942ae8679100a18fc66440b981721564361862505ee330c4c28cc508ba16546dd824516ea1c043168d8719810bde19b8eab0ad2133c1e486250ab201a427b845d05ee152c4cd881d1b0e1cfc3168e3f170113de6769355287d0cde267806909ee18e46768ce90b2a117431285591b764e6c1fb83370b861cca400c631273518e6312806905ee3a0a27bc4cf079218942ac8069102a11742ca84f71d4620042b4882d0e3e18c42b7928d0e3a1a7ca5f8619066e18e240ac0692cde339a400c45d1fa11c0603489388d87156405c8069197e338c2678ce10c4211741fb922b0ad23aac66f86a30b2e205498d40b9986e30f461a8c310792189405c943e889f11742ac83c9099e3abc28c84fb100e200439f928d0c26537c2a542f78b2a117426783c90aba277ca2383f71d1e1b0c40a413982724cda105c51d186504aea17943e823347a48ee854721f5032e66283c919c5031e1008b02817330cc28e8c3080d31b7c36d8c3a80cf156ca6d40658dba48a2031c1ad0312073a02cc3930e01008610c9528803f23fc0a3401d94d63b52008c01f0232031c033806500c624b41918011115652bca8f8899003a008428590ab1dfe08dc85e4021818e04644968323002252bca8f88990042007c03380631ea6443411b9174803b007c034806700c644247a6823722dd004601080c7023224b419192870d6e004402c89288023046401080c7250e1a1c00e8011207241d202cc021003e019c031801d0022137c095894101b100864968059018e0464191806700ca007400885390a6a22844c195f9124e04ac08d813b1dc1007e00f80110232081c106956b0416016417b806700c640142b190f3111e00844c888b90a72250404d40218232082c2b182f7003e00441068207200a223c879844f00d2019c0108539212641b42e4909c8043004417b801f018e0464496820d040e401405c820b264a158c879888f00de032c01094a700b20c8c22781f300ce249c46a898305ba08547e2847720d124b649681190a6a261a496c1190daa01644ce88a0889f031c08c85190d320bdc00e8011003e))) (q (ReplayFast.packedGroup 6 0x1afc360832f0cfe086c7558d6f035e0c6a6b7c00906fa034c18d84c90b76198266bcc1f1aae35bc66b86431361335e60f8d571ade191c32286310d82335c2b485630dfa494444292bb1b461a5416d937d09fd368e82186bf065e0c6c0de85789adf1afc33f821b0bc6211c26c83ad11d5355e2b186910b3e305c1ef88ea99af158c35f800902de163c2608cd70c8e129c46a82cd065e0c6c48b82e9182e049427f4cd78ac6163c260816f0d7e002433f821b01a60b340d8832f0636245c04c940f11d533262f585e5095e5762653c28f1f1a0a4a411c6010bfa208a423c847194e496a33fc5eb1ebe1794345867f0b3e281442380d1194f02fca2d49b18c0226c2641d38301ed313e5d38c4e8b0f1bd42c3865a989f218c4328c4f1cda31eeb3d9009161d313e2ae86ce984318847364c1f8bfa1804539888f197d305eb1e84fe97d32e9c367416f81e213240b7962e97c3292c2fd8a52979b078c2814af38c8e034a542c52d19a5282e507967b1509169e983934d0abe2bd457985a714152de628e852515112c062af94ca95e3130c0818fee8e5f2a94687872f166d2b8e32283fb0bd527be2518a04932f15ac925464f8c9a193c46a45a7899a046c352908910c6200c27685a72631262e74f84b324050d86268836092f318a46f143618ab60d824a2c5250a3a2a0240fcb11142a207c57449078abe368a47cc55f0aae2c9a46ec6bf05660ad465347c5a79e25e426a4011824200423cac6d90db6355a3c0c36b01a51cc6266811d11ba13aa359c5610ab22c022e1c2dd2921111e2ac8cd480cf082c5f48067161230f40188cf119b60d642ad81651bbe3342033c1cb0416320c0188cf117d2019c584934514f1019e105803119e2338c5f48c3d06b20de40338c83088e29e41948e5b1cd23acc7eb8cd0888f082c6628be90aba01a48438a7884171acc10587810b8623e42238731120e3da403486250f291cc68008a4a8d67082c47c8b031d9e2b82223cd7510c601f4398894506b2111c0b287c50d65251661b8f05287a30ea398cae1141a1cc457f490d8c4a1b4a47cc5c3041625123c0c20b121a25144868031017223e43c08c7d15e201a4312879518f51e063c086b31e7123e66108c371e0a23e24a2c03119ca2c2c35380690c4a15842fe8cb6921b00c45f58be317762b345e6827d0f9a18942b08e1c9047208c65f47818bfa1e0247cc06911af18943ea47c586b235d4431807d1ade504442681f30f8a2de2105c1cb04151f1612081768b8700c45f58be31d9e2eea105c8f911ae00c405c820b0b860de43e28a5d0e6231e23e2c90715c60ca472d8e69121a288c53782010f8a1424a81490d85ca1cc45bb8201183d241e53987311995235e47c85c31842292c8008a4b241a21843d68c33027611622e1c031190a30fc53d90df0a4a334a105c20b11f2235c483890d18ee408c35386c910c6200c2e1490d9d9a2b8a483c6a7197e207c539420b91f230dc618862504161a9c034890c91af00c46728cc70c4a235c669481f8a56207a47cc03117c60de405c88f90d3a0ca472d83e51ca523e63128bdd17be235e03483aa8f2b05942ad87948f670474969479590e64e5c3ca46b3a732335230cce6715f902e605c8bcd017227bc61040b99e6a0d2c3d98bea806302e401885ed8d6a45c219dc2eb0f4e1cfc19d95ec818f35ac23b86188063031c61e8ce3133600c405c869d0ac6365caff8cd117d22e0447c8b09202e336c17286b300d213442f68cec8c7718b449a40c7999218946648031128a031c31d898b1b2d18ee05c863b17c20b9410082eb17b61e849cb8cd70b960d24aa38cd88c771a742b195ff16f10fc608b8f36818f251447c80b90d3a00c42b195ff1992031c6cb88d7120e262431d89968573313c74f40c7999223e44a280b90d3a00c42b195ff2c3a305c75b80c702ca0ae42688ccf040256b215cc16505ca01a415c85ed1ec6339a063c06915fe031c58384d107e13adeb0e8069159a2f7c16f820109a20ae45f285932a21305eb0e8069156e2ddc5a484d105722df42c985ef182e50b428c8eb68bdb165412285ec9d6f2184362463b82ca134431d4b5985ba2f6a4a2c0b90d3a00c42b18cc9128a57fc6cb806918662d6461a8c3b1776134410083f09b2f3a7c627920299bf1a7493d4cc9986e23e45818ccb0d4a0b7c5398f9b1cdd23e60e58031806223e453c48998c4a226260bc6a505be164c2f78c1691f300c453988178c4a5912361c5f719bd019e30f8cec806300c42b0803100ce30f408b90171e39150640b855080cf00c42a0862500cd18ee7908e3e8bdb40bc31d406780d21b3c431920f275e30cc66680671991150601881791f363f6c61b40318d8600c45849679160500c62a082f311f202e434e86e107ca17b45c08edb19a24fd416e80308bdb150447c80b90d3a1b841f2855500d217b42928b77199e2d9e2ca8d968bdb150417988f901721a7437083e5241a3b54431886100fa1eb42f6941116cd17b6732920716ee0914667454191f202e434e86e107ca394c2f68b811d6630f46768cdb279e09143d38d730e7e15046b245ed81721a7437083e51f123adc2f690018a4a30ca2f6c5ed1d6f54e41228eb710c6483c2ac8cc89d6f01f442195010c62027c1a4884c8bdb02e43728945186617b410086390d4a17bc98c8c39022a) (q (ReplayFast.packedGroup 6 0x3b925dac6d90e0e35a443e8bb52982133408e8abb0c462c8218dc2c5003e1b040e395b90802194c36c94c303e6117c544853b06352a2636093550c0218642fb8b7d0c46378a18dd5591eda3a2c6a994c1023a2a2216cc62b0b3a335c342869306360c8416c957d1b9d0b661c782b305b256c426490c89aaf00b400c820728a512d625a80349a9f0484b1c4bb59a9e218c3648d750cd62ed4951483d907a54ea6a9c6a12631353e40186cf09e2530266fc4b12a75335e10f958928f524b631580090a8a1ca44964ca98b3a087c2f04ca78c42340a634c0bd264929be38386c910c6200ca478d69298237b42fb8a6e989f17dc67b4c1f983e308633b84cf099a3f1458d4c1fa58a13a2598d2cf1b9d2b0635f86470436179243ecd751d16218c43e94c0907b20f432d4a898c522ada537c6291581216e3158e7910b616e24a2c4b71b9d1dbe349876e920f00242a285b907b2223247dca0d14de241c5364825ab8256dc2a2481f8bee180453a47db9856051a3b7c6850635175e004831dabda25ec25388fa86370c742eb831a8d870ac4b1446538c02415a2ebcfd50fb5042693e810886eb1af41ba8fd086d331442928a5285af2514b338cf481c73a04071845283e307c467b8525150507c6295851d151d011636d9440803f007c022800905ae18c423f81030c92192c2fe82c30bee318c6a786df0c4207c446a8b3083e30da42b08d690a4a07c223fc6a10bfa17dc654967518c50da635281f085af007c010804509864f7c330861d0c5a09b44b0809e84db56ec1628103291e56442fe85f71952318c6a78ba506a2135491682450f9a46243b7847f04d90ae62fb8ca8808b007c01084c30572158c7f78533039a0114a9d9245095e209422942b9803e002416b82b90042130c4bd81cb02061a842fe82c3103e0da429585f71a110da62b086a10db235d46b488630c524aec5c495a916b9040e2fe810285af072c901801f0042130c330870727be523c16b861d12f604a405585fd03e23b041d5806f103e02745c442c38bee2a7a0f8c5f71a4d040e2fb8d52804317f430086c2803f008400f81f1039604a2010c01f02061324260865304120082081c01f020609cc16181cb15110b0e00485d71fc509ce00485d71fdd040e00f81cb0d7e007c0f88e4104e62a247f18d570206191425785e284e725642b1869d001214cc7f78045039a499ca678125127254ecb2b803509b609ca125c0091172597c06941f1849607c400f8e41098613242608c1f1361008626484c10ca600240e280d3117226641b4821b05863d7c0108258983f208c3298ba703963a2c579c6011ed9194e00495ed0c8e16860e280d2849707c400f81cb106625ec5d38e41049626c44118e8a8497007c720865315e6092c2d0844895e70024a39816f038a19145794af1801219844adc1c511710ef659b809d1755092e00f81f11c821afc1ed8653077a092c429d53b0b430fec08143bd877a1684a394653803e39040f8897b174e14640e58653106715742b08559161d194e2fe86528b43191c2d046539d823a2c4708d41112631a22d0c1c5001238520f8c833003e39040f889b10d421b6434e86bf12b613042b185030a0a1a34348869509b2146450294970bc608643298af119be2e9c42940218b4200825f0c3411c6520ce0f8883312b6007c72089b10d421b6435f8009281e2bc45d381cb10a614646ab81c51332178a578c2d32bda0d0431681d7194d256e4ad801f03e2390435f856303962a247d58d570af24b6432285e29513007c4bd8ba71c8226c435086d90a32214a4adcfe303e2146400f897b1c8226c435086d9174e072c429cd690c021aca0f8cfbf09860024a9f801f12f608240f885d7839a0e4c429866083e3585401a81f10d220a8a0a1c6bf06320c6c10d814303b907c600483cd07aa24e44ad80218432008405481f08b4f17f455244b5a59e3af21fbc16507ed007e2eb8643003e1914081401f803e169c2eb864509692766004870f12c911063488cbd0881256e34e88ab14d501161ea8453008a141225aceab15e10ef632283fb096a0ef42f144b58c8a0fec25a48e18bfa343a46ec6f70cb90fe6377866282231bac1fc85d502223f2a2d3c01f0bae190c4ad85df0b4e160c2618451274a092c92245a7803e175c4ad85df0c8e191432185a70b12211e261816f2a75169e00484c311aa211c2c7851913b20b149b98c890b4e238446e45a79d16169c61048478d42211a4eccfc1291e313c6ba90890cfd256e2eb86430c8e1b04197895b05d2559ca0d831692b71b0419785d70c8e191432186310d7e002418c831d12b60c3c1a4800902de235428c92130e5f19fc2fe872e8baf007c9ef862d098619849858fcf1e16175c10d88c291bb2a5454489071439211e352867f8bfa34b22ebc01f0d820cbc26186611f9e3c2c35f85e50bc2237402c40998a4a14b4619401f983e2b74360800919ae146419780990c62190c322864713621a844ec921306a2007c16d8be11cde235433f401f8c8626c428c863124260d2435f83190636190c4d885190c62484c1a485d70c8a1a749c88035035e007a33fcae50ad62b9a04cccd70b061afc33f821b1b46307c66b85190ac63aac4d88d7510c64aec6b782db0132211c9be8eca9b4702fc260945a9adf3aac35f867f04361b041978d6f0362) (ReplayFast.packedGroup 6 0x3d922a2c5450db619e4940801f0bfa58ac9e78bc29247007cb158d7881c7427c07149078bfa305242dc5fd0f29151600f85fd182110fe36f86db18d5082e35286a717fd04ae2a2812b0d82248c2b389070a8a248c300812b0d82082c0e3967d087e17dc42d8c38887f04ac21f49238c0201a42a2812b04163cc421f8561125a18842b18922925b04ac2fb8ce6924719e46f092810d224fcc0f995b2920f0d1448348fbacf6218a2a2c54511f60d1409586c10aca241e43c802091f704aca5c85f70c0201a4095801f17ca339c58282dd0c420d3a43ec55f023a50d242dcce716fa216c63f4879abc2071a42dc245240e0d2c955454582564b8c0958601087e01a4a5c8021273e07ccad98591257213340fc8b76887f007c2fb8be48257216c105859924d604ac317892b2b821b0400f8545064e03dc49a843f05021caa2a2c54510b5175e36085d690b71b04004820b13be071c300887d299207cc97783bf003e216c359887890b71b040e3885a90fb18a43108b7e90f301a44f6485b80d22f9c5a48acd0c4620f66f18e07058a2512105c601003e082a411c3530fa91e363228660801b00343c68f8f083e3e72103cfd5040d207e2ac8b268ca700241ebc6bb2ac2190c2e58eab06e20dbc45c83eb0cc10dae04e811d00dd04ae1b5801f0012277ca6481f307ae04ac3008c77198e2f7432982dd103e515a095c36b07ae53240f992ef0012277c315801f0256149c28e8e5d20462f7c7ec8cd2903f08bc3d087ad24e904ae1b592ef077e1b0400489df038e18040348f6d02561884a5d47db8ab22fba3d8d39f17f119be33784e88e031c0433b887c8e03490c6ba43d78a8a0f5a329d3f317b9175e19585d68b67395c32d443f9b6e597c10e43d7ab720daa1e7d5a9023a1c043d4436b86d61804018436b904626c421f83cf0b660f5c1b545b392f657b43238009038a261a105c6c1041515162eb801f260910fe00f83cf0c022f8c5bd83dd83f24e7a1ebd38115b90eae31183aa869b09141a643cf803e1b042fd820a86e70024450436b803e18045f143138aba15645c342d9868a3822125c599207e0eb4a4b411186823a0a00fc11106ea027c00486bd2ac2034c264801f0c5603c43314045a1ae1efc0228a18813f0dcc325809e83d703440a241bb8d0a1a4c34586910d3607ac0828147019a06ec65441d78d462ec2088c01f0c56075c12584c32192007c31581d702221a6c0048705002a0a4416a92450d82130c4bd832f01ee0f947aa424b803e18ac0eb829102220b54261897b00121c149ef8c1b0d8223c419783ff0285044600f862b03ae130ca0082912512007c31581d709864f7c721811107ba12c4099924505b211341e7824a85b3007c31581d727be130c721811107ba12cc25888470d360a442568133248a2cc44fa85550a32072c004820f1856223473c83bf14dd092e00f81d70c56130c721811103960a44107869b0a8a16e41df868b107a14644fa855514dd04ce3158291098600541eb94e912590446721862b27be0a440048c1b0d363a5c35f94c911e2092c1e7836b214a04cc81f9657063204444a741d7803e18ac3608009038e075c2b1954907b224e416c892b115610fc4bd86630cb60b5403d832f1e9e03dc49a89f12b120c4a21fc01f03ae0b64315856307b21b040e384c9264a16cc34d9549098210fc4958cd700f60cbc07b89350e560c4e31580090e1e0a0418985b88b671304315856307b2002449588ab2a9224e44f890a5263a195c92d8f86887f0b4c92f931d21490b6600f862b087e500433181d7251218ac32d86630ac61a6c41282d907ba12b496789f487bb18ac86443d9802a0f641ee8906887f1b0400f81c7096e18ac0eb856305b2194c36c843f077e530c61583dc887f18047988e0713510f76aa4869b00121524348868b0d0a2f3216cc62b2a921afc97794c90b32583a108c41b08263bca0ebc6c1003e071c16c81d70ca652e457986a1087e07cc10883bf0f610c6e61084e884230b6400f862b0636198c16a843f00da081432d82c50d82071c0eb8653297208444958cd70b6612c419792e3003e152436085e1069214ec1ee443f803e18ac18d865b0c620b6436081c703ae194ca5c82111256335c2a2926f2192033c971956324250c6e16c86c1003e071c0eb94b9042218ac4958cd709820c6c32e843f03e608142d983bf0ca61a8457994b90f634b8c60f45b38c5600242a48685111a1ec41979568887f24ac6eb85448637130426482d9003e18ac34d831b00da0a04ade92cf10f10f769098d752ab221b494995448637130400482d90e1e1b0400f81c703ae52e4108862b1256335c2dc832f062717840dd876e8423007c315869b12f60d04412881f0a563a0c2c6844283af007c31583b112561a6c36080090d7e4bbca6485992bb6015442d8dc7075a40fc7c381d704220c4c6e78f0d05261bb421f89f1060e3b3429d89231efa46e420d88fa8627007c97783ad1f0e1914a6486bf207e084400486570502246435f903f006a27c47048307062616243c1892311f50b6600f862b1aae007c31595b910b6167466b82d90636373c32e84c10ca203341ee85b325c203621eec01f0fb6530a18dc2c5003e1b040e395b910b618ac2ce8cd715e6194c36c831b077e0f74ad08049176a180454486190bee08dc1158cc1023a)))) (q (q (ReplayFast.packedGroup 6 0x18b409595e70e021b0419381d110560a1480c91a702f6191c322821d005a529c220c4732349074600f8005058625ec1b98379008a18b409595e70e021b041938e5b126905ee00f8005058625ec1b98379008a18b409595e70e021b041939125003e0014161897b06e60de43608327008a18b409595e70e02198416a817b03a20e76115914c82070f540288504808b0114002862d0256007c00482c312f6040c34d8705005611a41ce80d1019e1e2c1bf803507c9040e2208005058625ec316812b073a1e2c08193df0c6211fa1cec005058611343f68045073a1b841f2439d88820e72226c965000911060228009063610fe322864711a90dbe0f3821d03be0a3a18dc2c3289200120e8c661000a0b3c1b985c112f6097400f81e7043a00b40e894a70e020de48d391a52356460424985dc8587130c09542b98d4e1a8c60740bba79e4fcc5e14045800a04ac02280bb017e131c4ec40458256001402280cf097e25ec0e7417b897e0344316864515c619845b2821d10ce1762022c0050c5a04ac004817b0dc2361c16182b90d361c14495801500564c940a2836f09863f042bb9245108e113428c83bf08821bec2aa80051df607cc00f81330d92218c43088030f5a0c6c5058c4f008a17dc21f8c471cca2fca220c009050256cc0d886851b2110fe31085f719610dbe34d86e102210ae6002817b02560d341b780050c5a00246c382b902563f04162801f02664dca1a6c2d31f8105ee002843f003e1b04095834d180a18b41ce94c903e63f049ef82c50c6205ec5348a4510824a9c5bc8c5682f705ec98c93230f6105ee909931902f604c4ab78a08887f0014095843f0e5e007c602862d0e024f7c31886c124261c243e98a68887f007c2eb8004873b04ac002862d048d0d360048705002a24ac316834105a657b4992963305250b0e31680090e1e261432e42738d021a3a123c4c32191038e2f78a8c800b091c0718005025600242618fef0a6609cc714857701d64ffc4c280d30546198434382b31b21091e09582c30c560a4412384c328024a22123c12b01c60b0c315878b048d0b0e00282c303960d321c0c55d0ab233fa1a6c01f02660d3416b839d0d92218c03e83d90aba0e021ecc55d18890e761a682d7073a2e9c1ec434d974e007c2f781f1087e15741a6443f873a0f6600f81331ad10d366238d1117e632341a68b8a873b1b7c36d93d7087d0e065f88d0b1712498c64542c3974e0014161836f8bfa0b5a161c83d0089091e00f86c10656091a139c4c30aea192442985b6848f130c00482471b0219545784247898600244ad866284172f2cab0898c82671a8c10540e3800a04ac07181330c56091a136c62b0012159caf883d307b21a446a7888c848f4f7c14881cb2b6904ce0028103026604ac261800508fe18c49ef86610c3a09b2099c1cb01c704ac00284c301c618ac9ef90c9096204cc2618dcf0c564f7c86484b1095a12cca30869b2b6a211c9228b310b1227d2071c005020609cc002812b09860b0c7f785330ad2038c00f86c1064e0ae41238440858709cc00286d90256007c360832705720dbc28c80e308820d4c1c387cd0f9e1f2c5f4877b242215741c084c484e704ac0028ba7073a146407186d9003e1b041048273065617f4220849f0586151436989a70ebe39321cec12b06de09ce2618fef0012291c37b81cd0ac614cc7d58273003e1b04a9d832b095e22e41ce44c58ac22c4a1b7c83d0db20dba15cc5fd057111064a289a887030d4c9b685c729650dc63108ad883cb133c7f040058256007c0f283710702001475585cb037e190c35d800910ea0ddc2f282b3088219821c0c12b03ca0dc42b384c31fde14cc7d581c90a6654ec1fd857886e304ac00f83710c86172c75581bf0986194c33082b306ed0dc60f2812b00120dc431588f10986208a1b8c3710aaa079409583810a32130c2c781cb0ad2007c3608a4514d2091c2624381920e238433f83810c06169a483c1e503961c044834923a91a2db2483cd7510da1dac43092110d4204ac26183710e1218c433082c5070a322242dc32b07390dc609584c306e2190c42985ca86e3079409584c300120dc431588f11047500446a437183ca0dc40e58ba7003e1b0442d8a4514d2208c262cb790cfd0e0600f890686e3216c1b7cba71245001600486e10d76361c32185cb06e21bbc1b784c50cc222e41fd8ae3070200124d8c6611b6e17aa429c9610cc120f62fe849f8aba158458841ab893e06aa380c01f0bfa23621eed46528fd0daea858b890c46342a0f2c12b00120794af489df25de53241df8e8103e6367c419836a875715742b08ace86d7007c1b583ab07ba5304a848b8c87bb0f7456395eb15750f7616e95f7023a21f428e93ad0c422e5a1d5cb5716962d3428e870086d70eaca46939f0ebe4a0441e851d06d60f74590483da982549c36943ab803e20f45678ad915a21b6c1d5483d86d653045fa86db10790f7636d86230cf107960f283dd0bfa158455f43dd8aaa04ac2fe89b107ba5234261858f25761f3440c89ed0ca6073442949ed8ac22bd21eec51907b926c600f856115a907965d381e5135217f455f94fd05ba4a8c08b8a2a9353007c2fe8b50928b082400f85fd2c562b5404e8ffc924735a435389228a8b3b04094905083cb15142fe94fd03c924b616e811d0792) (q (ReplayFast.packedGroup 6 0x4d0450b403d8d4e1b1c43192bb1c924e3443087ad05ba017cb3d803c83ef1a9c00286c710c620bc2b1851905ba4b4c08a8505077e3a8c0fb81412cf6083e5088521141907deb3d8a14826303f4008800503ee149429586a702622c320fbc0110a5a149407e86a70a3200143638863257607dc1078e4d15fd083e317820e83ef00142b186a70d8e218c95d85cf1bce0efca34850482630b7477340fd800a0044098830308fe1a9c363886d0ed621843d6886300fa4aec1a2817905ba4fcc724805f03e600f407e869b0c5e05849e18a4d14b613940b9c621268503f636d8a8109ca18843c2403d807a1b1c43188430db616546d88de703ee215c07e83a502e6209a23fc6a7000a1b1c43192bb0a321a74724811520ea1a341f24303800a0044181813088b30d2cb3643038d4e1b1c436876b10c21eb443192bb05ba4fcc72481510606089c1c44371a8d20502098c6c100220dc453486c106521a7438083e506f204c472d437180221b0453486c106e2159c1a2845910f10dc616e80110a5a149435380050d820dc403344598d3a1c041f2953f06f24cc401a4371992e0cb636388630db616546f38857077e11fa008c00506e200445ec832d0e922d52196c00506e200445218bd90d9621b43b5886b0ed2218c95d832d0c6a2b62196c3710022290c3d8888f17e900461b8801114ce001435386c510c21eb443192bb14ae0d2c3fd401180220dc400286a70d8a21843d688632576131c7244011865a004400286a70d8a21843d6886325760dc400287fb291a136a196c0050d82210400286a70d8a218c95d937506e21b04196845907b2342a008c0050d4e1b1443192bb06e20044a468b7080230dc44bf80050d4e1b1443192bb0d821f2c655801126ea323a3e5c0050d4e1b14431867fa5760f660fe93f286e300141ec8371146a1b2c436876b0cfe206450f467f800a0f641b886cb10c619fcb3d8a068cff0f641b886c1065a0014415867f147d18d61c48117108e0bc21b8c37107b2188431a4749abae1b2a31ac83d000a18d4365886d0ed620645a587cb168918d60028635107a1b2c436876b10c64aec3a493cf10322d123a4c6cb10c2218c0f981f903a253245a98b4516921a8c2cb8073208e2d341df83e90e9120f65a380050d96218c95d9599177118d631a86cb10c621b4417876b2c5649e440c8b508c6b20ac5ea437187b220f436d8371000a3a2436588650c690dc600286cb10c659ec1b848478466056a41ec83d000a1b04420c32d0cfd20f61ec80050f6220ac4478bf088b318b41a284589057165430f81fd25651fee35393f30e5a089ca59447f8996275a1ecc6a7000a1b1443192bb13261b041ec8005065a11fa3f5d1f12b9e197a23fd4c90c561c6c23f467f8d3639cc1f24011868a159c43c81d10e0a0f4c49582050021180e0f9938c88ff472ca61912b22b6116c3f544598ac624d43fd883d1cd50f66002860310560f6435386c510c64aec43087ad0cfe393486f8a5287b3180c22c882b000a1a9c36282dd10c21eb436d86211ad211fc180834b07b111664158603000a1a9c36288610f5a218c95d82dd0f62526c5c98a2b29de392c22c830306922eac10a85cb17491ec6360832d068a18b43d88841126a20f622d80f68f63159c1a2862d0ff5180e00286a70d8a218c95d860310561ec4532482b800a1a9c4154603800a1a9c3628863105e4aec301883c9083213c73583e4907b207c4914603800a1a9c36288610f5a20f464b8a650c0604ec16e870111b20c0241ec00510571b14411c863105e207e0fe92788ff724d434680f70a06275c9c146038c06325a3e9c45d1fca201a3e5c11b24751ec67268af48f270f1c27644e389c64d023c5c87f11fd1cbe0188cc68c07180c64546358ac2402456945cf963a393454643ed8b2e18d41f685ce8e031b84734468f87d2462a340c62916c119fe50a8b1d15ea399457442478986091a010c0211da5144635585108cab1a044524653806233922eec0871f85135e37686e909ad04d602e81348bb31b6c6c245d78dbe272a186c04906190f761ee87928b4f0ac470842438ab2090a0f8c1f12c6915e6072910e8a8b157477844db86962d82263c11716422bdc7328aea898b131428e852b149d13165268525188112fe29685211521124e0028e89120a52da23fc55d29d511360a790d888831fec2b6439d8ac21564595436f8cf232dc3bc86670d4a1a9c2d48bfc8637158459b42d582924fb426d90748587158440f42858aba1312136c5610aba2c520bdcbfd0a4a28fa095c2dd10f9011635286a717f9001602280050c5a05ec09586e115bd04ae095804502f609b434e8005003e1b04161897b064e0de43808e5b07c905ee095804505860014316817b0f162764123c5771fdd05ee00282c312f605ec316812b1f820b547a7824683a30f4ca61417b800a0b0c4bd80450c5a04acaf383730d3a007c360832702f60d142b3831b0c8e1c041bc8e5b0bb60a120bdc005058625ec360801f064e0114316812b2bce0dcc3808379234e05ec0e886450c8e0a14a05901927221102142c62d105646441b7822f229907468d3897b0cc226c4167940b1b6e40648a682311ee611f4239843924d2473a0bdc01f000a0b0c4bd837306f20114316812b2bce1c043608327224a0e7400f8005058625ec1b98379008a) (ReplayFast.packedGroup 6 0x19ac351887d15ad186695d88031bda13a4a6c8ab289c7532431584c3052256cc72194010cb625ec3428a8b0ca205b44928a8883ef53243948221002207dc00286a70d8e218c95d82dd25a60474a46826d05a638043fc80d884db188456141f785ba1a9ca648a43000a07dc136828509c64b4a0fbd4c914861ca41108011000a07dc30c8e8b143a001435386c510c64aecafb88030c561a6c52289cb05a6498470087450b12206250ec6a70d8a218c95d95f710062c2c1e18a1c8c33001435386c510c64aecafb88030986530c4bd83bf09f6296a0fbc011000a1b04293851d03ee1864a64862b098656cc4bd93df0b2218c458f85d115752a2e2618cde95133f4473a41f7800a1a9c0fb4a6f823a4aba534c6791c3a1b6c6244a5ba91a2af2076c0ed052d29261958f66948b1a9c9db948c94870744521846314860044315869b0ac61b0419580f713e9290e00286c1065637ec50f4a3f838a3a9251ac5751c29287e895919504663e0250eca1d24322c6250cc561090d285e55c948d159d285633292ac8cdf19bc367463f8156518431f4a0f8c4228ba219cb25143a2cf41f4843294171a8436c82c3174e32da340c6210d01281e04e8b8e93ef1af47bc93aa8b47009401385a293e318ac14849ed8c864f7a3d9c7b3006127ae1ad80af0525278622e8a9a93972ae455d94cd156d26c64f587f285cb0b94b2949a98c42539a4c6c6e11c1a096a1e0c5610ab22cb20bdc3c102f525ae51585251725256e0e780f11d8e0a324a6d44d09dd175e2ad85d6928b554c71448758ac22cea065c8750195225e44b8d548c1f0fa430741b981524bf42b841b7a61a06dc0dc856c860709b42ae886310ca0c0a1d9c0972099085e1d982169247158438148f18c4a23c2270c6c109c23e6a483c6a50d46349a482d46126a523c63148baa91c3425c77c47e58ac623ac60b87e491b315749d4401d90ce00740a78a4885370344112425f84be053c14d48ad9bd258c432d445f80da117c39348a594da0f24539488d90ea0f0c446489f9bea100a44bcc67048a2ea2447d57f18e922362fa85fb1a11125e24b946d111a478c20891d8892f3f1c24b91df08264752446c41d081647ca43ac3c5078634323c7c78f2ae60d441a98bbc90d7247c12289689083024c0468ed88f9721043e5444da13a11347db48398a8e3eb2415c783107210ae215882b085e108c2148f928f6355646bb91f50f61000e8d09101231e474484e80032061219e3ff88972115089e77182271dc910ae415842b084a10747d9442b9f3210ac8f1482b9056219c20f84211f6d219e7d7842723fd215e9c8933112d520f641e8f4690a72a4c54d856b1561213e2b1925e908f455c0a990b28b8f3d342058f4a8b8b17142e385c9237d17168a885c522b908ee11d8f4d0b8a3d62420c8411ea210948b24841885610747a5483da2a210548aa482ba3ce477c2168f94903320648cd8f3d045a448240cd1491fba44323fdc7fb045a3bf23fdd06d029e42ea18ece2b06391f6e23092ce8477171c11d47cb9ea6459c2109172881f3d4c8b3840f22d91ece92d88288ae7374c93c400d801a15ca3d8cd7725b9183e8fd91eb0c1e462a1b2c40506be10241b247919a5634fc2b58d588f0b21446f4940282b301cc0ac4749878e4ee46f246b381a24e4a344d225238d10c61e184308c6b2534292889e8c23527c4568521114511fe359847f0ab215845978b1b231a2ca22e7c5630a0a130ca9f8fa51f564b62295cd2d0a4a2a92270c52d0a422a3226dc5610ab22af2263c5610ab22b9a23fc55912ed11662b08ae8874b27dc5648a6a86e31a94a18436f8aba1f6a1aed3cf17810cb6363886310ca20bc4f043298ce613ba181c62118f50b563168e6283ef0b743d9417b9b62184c6b282a706b904ce34496331bde15c2098c6f90dee4a1202fc4d1285900f636d85950b5252643084011802200f402f8a430a4a300202fc03d00be004425f8a772a961a9c00286c710c64aec4328e49022a050454c81271541017e008852b0a4a00f43538519000a1b0467c82d50d8e218c95d83291c920544865403d80221b0401e8a4500be00f409880110a3228ec2908303146d017e01e8131147e001451d86a500be281c30f86db196e156c51e405f826200f40088a3f0c3e1b6c28c800500be156451e4131807a00443608a45002200f4098852d0a4a14641818bde826304c40088525007a00145e8852515a215840bd861f0db632dc3ea81331cf63012098c011007a1b0452280110a3200f4292852d0262159c36d800517be370408a862117f615649574131802200f429286db0a3200140bd861f00be15645fd405f86de4abc1df81151b2500f601e8011000a017c3608b8501331a9c36388632576523201ec03d0132017c3538011000a1b1c431886525760dc496f8623026214848048a8a82634024538403d8132017c00880050d4e1b1c4328ba7007a402454b4099802207dc002845901320044098851906070f4c3c888ea83ef04c4008852d0a4a00143538c790282045496641318ac60044296852500be1b6c0988b7716ce332a098c0050022149435386c710c6017c36d8ba702621b3c2ac8d1c82631a9c16e832c81fb283c28e8a1080bf03f40088005026207dc35386c710c64aec16e938d1c9207cc01e8ec10c5e59ec507927709c2))) (q (ReplayFast.packedGroup 6 0x5941724303957e25ac1f88a2a85532d745e183691489096624f825906060aa418782d714890c3e5c983cf17110c0e56a8bf1079e2ff2154cabf16222c7428e8a4484b32ba46228c510a3a186204cc005013107de28c8fcc83cb379c4318861077e411a04cc81703ee02640e5805713a22cdc18d81e50f2a29bc68742498aba19020fbc1cb102e026402b81e5093e3b049968a5315d2417c62241e5868218b416981771c0224d49f487f905520cca0ebca570a4a314a04cc8170396015c04c81d706360ef459b8bab03f223c400f8a031b2a401455241d78396015c04c81d7003e4fac43192bb0d421b643148cb72b3211620ebc01f03ad02660028098826f393c09b40998d8202640fe832a8133079402b8c1501322eaa0f2c1cb03ca015c9208a0a83cb015c40b81d7974e072cb068abe83a307f45ac41319d82080445e4057a99200ee09881e50aca096437082d903ee00ec00286c103a222cc02b8249041e179c65b40578c56130c32d86bd06ea558404f848301a60c3c19780568263079412c81f70d8200ec0eb83ab0262027c2b286e105b256dc1978303004a56fc10f8f6686071af4ab0809f11a9075e0fb825906ea1af40f2803b0d361b0404f95610a760c0c05b95b303ba075a181c56509060fac399425983ca159401d80050d8218ac0e383ab298627c426183d3068a0efc162865b219212cc2c785190e0e4dcc36282591912218c0f88e991a321b3a107c6a50d4626e20f2c1f700760794107862b0d361b041ba904902620d1c164809112b50b2635e956106ea027c069870f04db13246e7420f84da07940e8820f007600149f58861242221b43b581e503a209b41648a1d26850b2631082c90a4230ec640899719b10b26181838a84db09b40f281d10c5600ec0fb80050d820b2429f81310d1624d2164c2c9077e523c38386c510d21c84b05843316150b263838621168231ccab78aae84db0b2434581e50c5600ec0fb86c104da24d4098c32f02610b26315853f04db079400287070d8a21a439281d1059209b49a142c983ca00140e8862b00761b04ad5832f25ce0efc362886d0ed6218440688690e4218841648303071e0d8c53b8c3b2ade2c1a1c7c86d0ed609f46354363a40a0fa423891b4860709f41c742c9871632c46409579194509b623f839c84b318a43108b7083af0cbc0eb420f841e14942908a7a841f2a1454a41f183e2218c3628665294507c6401866e83cb20cc0f294b7000a0b24136820f03e2134465341f1841e1a9436381f110c5083e3108cf883e31b8c7e941e5906600140f8851d03ca0b2436f86db18a5079628e838f041e1e843af928d10da1b1c35189771a5e079458f420f8c4256a459041f1800a07c410786a50d8a218c401825906c5083e78a820e83e307c4317800506061b2c431886110060e5435284cd24e20efc29f859129250e56310861916410e3e3108c528717188464d4343899a524a181c20f185e0b463108e3684db1884624420f8c322b920f8c0050d8209b40f8954b0d461b6c310820e84db20cc002826d0dca53043108629287628ba164ccb70d4a1a8c58f8a6f19ed09b624982599d121b7436d9313296d083e3638303196d075e348868b1e21015e31595b30e52335c2f0403b80760e4c01d81f70c565324ad987290d261a1466b87a2807727c40fb80570076480c0ddc611147d00ee36081c700760b4c12c803b08c607dc2b18df100ae1a6c31594c904da083caa6809d05920b4201dc6c1038e09640eb94c900ae07dc12c85192a9a083c04e86290ac2523c2b1862b120a01fc0dd839702620efc01d84b7091100ee2c7803b0cbd09663608ecd00ad09562b38015024634ca02bd4c904b2015c1cc839304a90b461c595b30b4e1782136c38f072a095212cd4c300ae03c41cd8399297a0b44040821f290e4b3c6e685892251015ea64805683771a6c37d95ab25d5015e360805709c6015c0dd81d78c5e0d0414b869b109e1a2c7638762837707dc0dd8e9f0366262c0e68583013e37ec75a881883771c1c00286c503ae218c95d82588263150c0dd813084cf1a6c6e485b883af099c35081d684cf523c26d8cb704da1a04ab78a0e84b318a4383948f196e566426342558c5624d40dbd5ab006902d6ab49425062d015e12a862b036e1a6c29f868b0b3a015c1a0828f24be58cc2c5865e80af06dc29f859d04b204a402b8015015a001c5214057836e07dc29f86930b3a015c04f836d043e27da02bc1290a7e166c2ce80050c7e241403f8057005e099c2f38e99016906de0db825586860eaa0dbc62b142e576ca5e81f7000a1b047408a49013e0db435e81b704aa14ec0014a499d02576c31594bd120a020412c8a438d8214ec80988bd20ee3bd4119905a943b1584107c20f0a5a149457f4a1786823b1c14b44e38686138a4e5cc43023629420fbc1f707560d0c008432b865644aa271c56703a221e21d5c62b0d36556c34595b283ef0eac0fb851909c600421d5c1f7148636fa0fbc01103ee38043fc94c90e520b4c11086c1149107de00294c9148607dca5a86c510c64aec50b8561000a1b1443194c110ca29a20fbc3ab0a3a149c28c81f70022138c5ef43aba9921ca411080110d820eac1698e010ff2292230cc11d13950eae52181f70756532400294c50c31272e71d93490d89186630c88630d8a) (q (ReplayFast.packedGroup 6 0x19e4940923d18650af6196803119a6332c5bb831917be4fd43d09397057a333a18ccb77065a332c0188cd3063231e421f924107d510fe2fe83eba56e334218ccb77065a332c100803119a60b1c18c432d840e190c2cc8cd307d62ddc93581f3065a1afc21f8cd1074a30ccae58621199d10fe196801f282a30ca1f5c32d04ba15ea1d2c55d22e232ea196cbdf040e191c97794c903e60cb4495821d04961adc668800527190cb65ef82070c86334c3568ccf0c622ddc619871906b236ca173cccf0b4a165430f8031065a334a103c20705ce332c66785950c3e07f40188cd3065a334495b8c7906320b14163865d0c5a2dda196c0051ffd0c663e28c3285cf081c35f859925de178ca07945e840f262417389df25de18aca648cd300aa07cc18c95ed040e16ca18ccbdf18f24f24a2b42e799961a5466886b72a4a332c5ef803119a6333caf68b7727ea1e849cb82bd8e3230ca0afc1f902bd004e0098fc884e75854232858e84c70c9435c832e83771a1434981bb2959086e7b9914d046246a210cc62b2906196c7f584ad0e8639e2106c20d04323e8c1178f4c843308e476b420da33e3dac118914683ef33a4678863319d9078e15f962904c60c1c13941dd80c2022c24a936883af02f405f80ef02474a1c35a958a824307e45c440a3800a1a5435f802f8b4a04841a28123005e02641698055192639a41ad824e805f048401786c1065e0d1434e83e50d1a03dc05182a3000d048e09083450c5a00bc2b3869d1b7a140a090c5a5174e5912050c32d03ee3a22017c1950242048c34a869d0b4a1b0401784f501420cbc0eb843f05ce08349da86950b8244ac0ee8655063107768e691c30932461484781d52cb612aa0ebc6c10b4a1a5401784f501420cbc34e81230ace39cc17385db041a287c0919245000e02dc0eb40a18242048c34e83eb0c8e1914050402f8d2a159c2d286c1005e13f434681dd013239a410441dd8ace13f426c868d0242048c34e832f09b6086410d820d1282495405b80c10cd649140ee955b057a3bb43218585286e1eca017c6950b4a1b040f183eb065e0e9401380c3018a00bc2c18eaa874b048c34a81e30d82169427983eb065e10fc090869d074a0b6c28c8115257e1b2a21fcf0b19050fae1f5809883c71a7434a8123024213cc2d286c10c8e1914050832f0c861914323802f004e10fa017c4f3005e1634420402f8242048c34e8cbd127200bc5358219214a5604a1140a18132388c10481e308b22f8485280a10f011a5621980108d1f001481d46899462091452c4681851226c2337c1552306054c81b466b83b656fa1fec65707f919a67aa840281db18b4076466781361134333815102aa3c0c1178efe8ccf1fec7a9822f1edd1136226815102aa3c4a320c1e723e20a32280d22f0a0103b61ad80ed00fd18fe75095cf252d18d610a813b206d18662018401017e58b2252c6b9094915062a084008c2b40747688415204118463448f7e816b1af41b680b51d3d136e34384da8c1f41fc83d840920f902460628027028a002404889f31382266c29f868e8bb3031401381450012024c04889fd13e62704307899a8a7f21ac4fe42a58026009471582a485273584440829286fb0b1c4bc420384060df44eb42038c5e1674101853e86fb1a4486d88aa857b0af41be45cf85be18522e1c5970485166e2cb85d88af71afcb084573937a4b9c2a444938986124a2a1c5f3167509a60188c84812f01bc04b826920e115064ac8eca8a6f14d4958452182361d22271c6df0db6295a26dc6910d2a5652263c80f0799124e523953e89130f6c006448391fe0a4a12ac3e9226d028e051825486334de49f4831888ff0334067865086fb0df448b41e388b2078a238c68325e1116601692fa8867072c1d543f1841202620f2c1e50d8d0fb629985ce87d757b410443d78d4e170c1d443ab800a0ea40f981d88753205c02b82c307520fac00f83d71be60eaa1f5c81700ae53f21d5c01f07ae4d0c40b80571a5a34a436d8873196e1c7433383aa87af015c40b86210752319400f8d2916660b7c35292d3022e2a821e7c76b04f90f361e484ee877b1f343e78a150d9d0eae33486bd12ee11749fb922a87530264008432d865a199c3328e26873b1584312892c872b027422e902c871f2a041e18a7287170f144524369a55e199433892d286c7080404e900286c316dc49b934a865713fc60b962509f90c6e08d881483db17cc70b413383da04ca187c6af07d90166987805885d314dc964414385d2050a186c5990edd0c0e1a28ee0855b156c2a041ab855a06aa15cc55f0e610166159805884b305e479541d7879a0c320ddc6c30641026600281cb013206ec7158a3f2bd906ee04c830304b207f404f8e4106ea3a7c2b492030c620c3c6bd886303ae3bdc33582df0d8a13140dd86350571075e0eb82df17b634bc5538b391a86045c1b041d798a6075c924430f861e3bdc2b982df07510c3e5b0857b17590c0e12c81fd0d820caa172c5750aee22e446e885a857328d4a9f425980ae026412c92031d3e390431885690572027c1ba898b1c2a22dc4e38f2511d10ae66328c6318a231642cb82a989a2090a12cc09902ae0f5c02b80990572096415482df060607e4acc8f850f424a349cb82e521361494018953f0ad22a8444d8a9685cb2c746948bfd1a3a) (ReplayFast.packedGroup 6 0xca403f410f821e506a194c4c922aa03948038329066311cc8a943298992455405f847d0e86453a190d41921650bbe0aa9062853f45548a8841322b50a568a8841b22b50a4687281b5216506f67ea860c8303007cb2d41618d6e14ea038c75925b50086636802100e104ce36f86d30ec2572c0f9922d109a0b14120825080e32ebc0998cb3074a356a010c2ef004204cc65989f318da0d446ae864b0c9235146ad8d3111aa13441fb8b3a804318b414f813300424b2c0388c6d02c215941f282d91aa21fb46898aa92cc64f6c3d087a9272e1d34426824104a207cc784855d0c4a40cc0c0416180e2344c0b08b3a80e30084099869d18da01c4965829080e318b434e8c6d004206f432f84c300e20a461f2829480e34c749af8d5b1a8a1d14038402180420a5463641618abe34c46368e39155100861778133068a1594010816110f10086177813302c233a4010869d1d0a0f6c4468e7680430f940108e8682c30d14316829109861fb40b083e5274656120b0c161065e3962177c62d053f06f432e4295826632cc14a8b3a837b31b4316813319660b143f681bd1aba0d4426a87cd00fa351417780cf09823cbc19083e5053e2cea190c32f1cb50bbe4f9870f05de070c59d42ef98da04cc0de8cb31aba0b1426a87cd1a8a01f414fc1652b850a5627b8aa884372d7c37d41bd8fda0b3c6368133196627cc37083e5167606f43878375183235140b28f3f022e2aa20dec0cf0aea26d20dcc2ef27761ea42d781878e9a0ca20c0c55d0f4e1ea438f874d0b5e19cc1e68cfb09d1058e31486788267072c636887516762aa408b93db0f521d040c081651a8902be9f4809f0266262c74f825b03720c840de81e111fe380204ac11b1f423a9a02ac05502c6163c2b280951fc602bc0948186815f025436080af1fc63b320c3c005213901562c780af0aca02541d495c11fc6061c02a882a830f02bc2c78565012a0ea4ae0842a82c73f8c2c78565015e044e7468afd022e29b204ac1631fc602bc04a85a50196044c0f9858f0aca155478b86251ba2061c1e68673277616ba0c3d42b123a345a04acfe3022607cc057858f0aca155410d8f17022607cc057858f0aca15547f1829f1fc6163c0578295022607cc2b2855506622c2409482f10f521d040c3809504321ffa198c3c3052b044c2c785650aaa3f8c1988d05165a047414a880b12990cc67f18113015e163c2b28f1703e615942aa829510164d4414fcb17198a0bc43d48741030e281c10295c110550a560f991e48437032c59a8d3f1a1a133c08e9316822702bc2c785650aaa1be437a8fe30c62044c0b180cb04362cd469f8d0d099e047414f84ef1c5a02544038ba9052a1cfc12092211aa9086e7f180af0226058c06583db0b1e15947f181291e2e07f482a41638b1e1bd43319287247e1ae40b141138b1e1bd46e28fe3015e163c2b285550dea53243188663298616e41df854d101216443c1944b1612331466d8ced023a13bc31087d2815f163c37a82910b1e3f8c2b280af02261124934821b02520ea407884530ff2491400c879f1e2e219a10dc4b10891044e08980bf19bd044e2c786f50522163c4d185651d8e3f8c09480af07521bac37882b501e254ec1d684390f3e3c5c08987ef01a6249c851834d001231bc48f4113838a0cbc8289085046e3ba2057c58f0aca3f8c378833101e20ccc02a89a3025202bc22884b1075a23043cf82b5096236b4057805906ca03040e281af2616177c382832f062e044c10d80110ada09821b2c7ef01a60d347184333866202bc22943318b1e1bd414843158a464ad2128c62d2019025e12f8097076508be00b8954843b022443d40b9ac8e275203dc1fd005707e45d440278032009c370807b017200ac01a92cf25d21acc1ff938680570064015802d24d24ed49b883648173006403d80f70956006403d802d043a0c5405c84f3093102e600c807b005a12ac10e83150d161a0c370822f27f211bc967848d04a20cc4934846b01720cd42f485c905a61ed41228b7c845f12ac00c807b045e0cca10ec6e90c0e4c8410e44f38d161a0c109822f0bd21f6c19944ab803201ec12744999776085461c407b8dc201ec05f92d716bd10feae3872c87d71b4c9048cb68633392c01d42e79c961dec3e783868593166435b949724ca034415f925b2665081e95d8803087d057e09d803b807626241648c7902be365c5ef41ef8c462dba0afc3eb05ce332c315831916ee30cc179803b040e33344c4899d0c62192cae781ef199e08542cb824502be20942e882391e850c6618c83eb99a20b2463c8207199a17dc3018098807700ec5bb8cd3059231e41038ccd03f230cc9e787a10ebe1eb443683eb17be4adc7998cd087d70d6472f403b9866334c18c8cd105ce332c1038ccd0bee50540f9803a86330b2463c82e7199618ac1038ccd256e2f7c38d897b042a209418a858b27150b261f58b770632334c1c182e71996262416480112a0e334221fc2ed0cee510a1f5cccf18660e96163815e863330cc10386ff06a20c64a90432d879e222218cc207199a18cc66742e783fa30cc1038ccd0b264f3c3d3871f0be60af631285aa840f0af4196803119a6332c1038631199e0c6466886a1000a0b9c3d586c703e6218c4219501048205dc63c835118650c661968ccb199e187c03486b7074a))))) (q (q (q (ReplayFast.packedGroup 6 0x38847a38105020e03748aa914524d2217c8a8841913fe141c025906300463c341d4914f09ce053c72241079e8e037c08240d7835a0ca401c900701ae4c9400a817081af00e40c59006807300e422a80d722b2161406d403980720ed42de80da81670ca44884039866645448ab804b20c6008c20380db08ca453c8ad84e7007242cc2c291590a0e39143ec87dd0eae1b9c155853121ca007c0864039a2a20e84025906309ce018401c808500460ca407c850b020e45640d9810f1fda0fcc05985c52b4e0a2c577875d0eca0b848a086d70e2e07541e58bdb0a61043e2738a00820f395492c8e4481af3d1c06b8105a2ae454c02590631e8e00cc011810503324552082c4a11e8e1d0c8ab804b20c600cc011914f084a01d439a93151c8a0abc8a840dba2aa04148aa833124d2036c0259063007245548a8848f22ae008c194883f09363d1a06dd15501b6041623e914e81b7036c19484450101036e8aa80db00463d1c23e914f020a3ab439e84730e2a454c0839151091e12ea083c43708c104168aa846f1e8d038e72294dd104d012e190818922ae012c011810f020e43940718193020a455413c87350eb62b2c14340e381c6453c0c491570846456a087c0e3229e06248ab8329021e101c21281a6821f038c8a7804b021e45642c2825722a9043e0ba90e50312455c01183290a122b2c3b292570e2e1cec29784df032a012c0118ead1196401a082c0e3021e453a071c0e322aa059c8a8818922ae4b847a384190312038c8aa92e11e8e012c786900702ce4544029915700463ab439a873b0eb61b9c0cb84df025a041408390b321ca142c75d41978312455c01196230641038e0b380e3032e062425b819308a256820cbc04b15f5038e26f91510312455c208848f0046065c01d852f0daa0f4c408915b262a038c1fa416782ce503c8aa41678512401c239816685130ca40258870831306242c69155021e453c27c810f229e012c1948c1d2b42401c1d783308313012c2998128821f095c025ce211c3e043c803832900963fda087d3ff021e453c0bc818921ca0c8401181a1051216142c6915922ae2b2c3ae931f257a151c232915285133d1c8aa828922b501de0d080230eb601dc3b686091bb60a641ab82f306ee4532144c0d7004610b475684730e7a454c38a8743091612ea087c28922ae11f4087428986420a2428582b2855f130c2304289855e1f7414482b3a2a211dc0b342af8046495c75d818921c90a26b028e4522aa0a1e2c2915884ff32642f98c9684f33d1c0118ead0e561f04a039006827f12cc069400ba62a1d6c1f7800b027d095e194847d10e2401a0d3d5d51e8d067e7fc817e8333124441f41978a0e142c8ac9429216506563e18f4683270ca43e14167a4d2454a0a7d65d0a61051e20c850b02171fa475640e381c62a4a011c10b1e8e1124011810f8b1a4552085c02322aa0adc011915501ff16148ac915725c2453c199843d22b6454472287d90dae4ffc0b390632bba441a056c129024a042c27e4023804602b41ad8f46815b02b40878023065216248ab887105dd02b6194810f01fe02b40e740ff80460d6c07f9151035e42cc0d991590a1a043c25b8f47107a211c0a79063025214cc01d40ad821e008c0e287f91e8e064c97a80ad20c600540a781472165064e7108e1f0652008c08781c50ff20a2443b82871ecd04be70f8e21025e27d4395412f809e0ca40c9410f8046043c0cc819b0652387c71086fb025e453c02781938f9226dc7b3412f825e3884011819b1c3e066437d810f1e8e037c0c990630316439407d817901fe4544247806104fe1a048a08f67156a01648a6410f86b6008a07fc02306b6008c07f87b720c503fe7a380ff229e043c254812e821f3d1c0a790b3035e4d6407f914f021e506c0ca8e1f1c42136c011808d096e0ca41fd81430baa2464330419588c204be236915281ff008c1d687b720c6053c0aa90b322ae06bc21b92d126b206d42308fa922b243948a9854722b6007c21684b919b5008e1ff914f004603fc067819f1e8e211c612900701fe06cc8ac819f004642cc1ff914f1e8e211c0a7906309f206c48a6845300ba036c0428e1f1c42456c0978129032a065c2ed419f87fe453c194849a81ff008c859845307fe453c80384b706520c5c07f9157108e05447a390632706456c2038439033e4534159839306fe0b340e7419fa2a2142c004805d01b602140d3825722b2260c8ae85c5033e4d9424e425781b602140978367066104be8ae85c5035503fe1ff914f08a6008c859805d200e036c1948e1f1c42116c7a3814f20c601648a6812f039e018c0bc8195032e160c87286fb22b203fc2488ab522820abc13c8256825f0ffc8a780232166116c7a3814f20c613e402981cb025d0c5e70f8059062d0b36707800922b5008e22983b30932123425b883d200e06bc0a3802326b20ca48ad801f08e6454c16685c50bd622ec67443b3835e051c00a83b2893312348038453035e051c01193590652456c00f847322a60b342e285eb0daa0082246d41920c6401c1ff914f093210dc21c848d22ad12662308330891b05547a342cd856a12b4166446f885a456a229c45322b511ae702820888a70ca41ff914f0936557a224d157108e0554a0c906287ff11f480343f78ece056a1d9c32924890d961ad90068667) (q (ReplayFast.packedGroup 6 0x1a142ce92330ade071c2ec887f123216ec0dd822500150166a2f80150d36016431580150b7202aca6486850d160ad4315869b0b4e230c2f081b3088211fa055c0150c560e4c1cc80a90cb602cc133401581ba02ac02b8014815718ac1c883970152197c05981b71b9902a634d862b0982162c10d401593e203740e581cd00fe532401081c50c561a6c05a80150cbe162c07b838d261a3d9c70980a9111e07dc78f8edf00e659c2054d197225a08cc7c1401581ba27c40e6807f002a0afc7b3401581ba0714a6480b50186261c4f880b30ca212cc0e584b1039a01fc07b8913015602a47b3821f002e00a4092941b01ae005453c825f1701030e06180c50ca102d60e681c501be28fc3258649124a3ad405a40df8dc218ac34d865f06c2162c1c640dd8c56197402b94c901ba192432586e101be159446a82d912d2247c4fe83a51301037e13694c901ba18ac0e785770362370c2b640dd93e218ac0e3890508fe073a06bc28d0c2218545e280d704be01cc4c88ffb1731036e2c5857f00aa197a06bd61b143502ce2c4857f00a902c65b18bb706a22dca057c1fd03f22eaa03bcb3f166a23b456d407580f6382a011c1fd004501860028de680030854000405b8d6e5492027d2bb24790136169862d06820db44c58e9f0d7a027c0d980af0905012e0028df28073399470d9262806f0b143e2403392ba20dc3af82eb0ce235c2011c1f914550056828907304663ba2005c02104c2468c8d44001802a453c000805b086a455401b915308e6401c7638e21075a013c011800b1e8e101c02590630066037c03a87370eae05e476290e501f6047c26f80e0802b016c203800b1e8e00dc8a980231c3e3884236915522b608dc88380150e6e3ab413c90070e56013403b40158096418c00a91570046002c7a3803722a6456c11b910706521d5c23b9007102605e40c58039104d005602d8001006e454c21d8437002a455202dc0b122aa0004030925b0032016c8a7803722a60ca470f8e2108ee041480340b1806e454c02d801480c3016c8a78001006e454c251846d22a9016e00083ad24b612bc8ac940f22aa5254973800b1e8e00dc8a9802300b606d4872854722b610b4538405b800212bc8ac800b281e455424585c12166018402d872a80c3002c7a380df22ba00dc8a9808b22822524153863d1fe9016e8ae8001095e45640058f4701be170402d803722a6022c194806103564532030c0cf01a20e4c4b088c504ea09dc755829280170004059800b22aa00dc8a9801588da453a005c2b701fd000602590630046002c00a800100c24b848a782b722ae364c2738a7c80c33d1c14a804b20c600cc0008015001600dc8a99151074e018404580231c3e388408596030162401c3f0818b0e7a4394acf80fb01ba182c8a281f50fa2441c026879a80030a7c06d900722aa000407180df01ad038e01b915300164544b0187e10e7a036c80380010096418c011959f01af063c7a34015802a038c8aa4015800205742c680011c3e388406b400b802a002c00081af1c3e38849ac80d789b6035a071c03722a611b48a784731d8e401a06bc04b20ea455c0d7906300460ca40e79359036a4ac48728f1701fa550c0b284c4802b002c000803722a6012c8318023283606d400a858321ca45642c692470a8e20f45388a130a660962005c001006e454c0259063004605e40058f470066038c06b81b521ca160c2c6915922aa20f40d2854701be5072071d157000206bc0258e1f1c42038c9ac84db094a51c476640e3a2a2455c28391590016161422840e18af20f8a005c9c90003012c83190b301f200dc8a99151092a008c000915501c2453c23b9007001639fc08382868017012c83180f9006e454c24a802300861fe4762924d02f243948ab81a10816142c413800b0ea90386859800122aa454407090070b0a45640d4810d1e8e116c8ab850b0096418c01b91530046569c3b287e101c6580a086c03722a6008c2c6814722ad0386859800122aa00dc8a99151092a012c83180231c3e3884786818b21ca0684070914525c23d1c01980dd021a16348ab410d8832142c03a800b0e690386786804f00ef1e6c3e840018096418c07c803722a645441d380610116008c194847308da401c8a7804f1d8e2efc7628179033643940d0807701be03847a3914508b609dc14191572282441c285800103aa0a2a03bc1a10096418c07c9151006e454c03b875d269e4c7c0ee816b0532151c8ac81b311fe12cc8ae82a1054e451413b914080ef068425b804b20c603e401b915322a21254030808b0046569c14e850b22b2455c0d9845b1e8e20f40198075025e01dc39a41059afa4c9448d955a81c7105c8ad403981f6439201bc0390b1a455401b926922a100de0119487229e04347a380370e72037c02d80e3200e00e408790b3283606d40d7801521ca021c09681a5020904b6247809306524da414c80d3095a457410e82a1228237f48a2410f8072035c0119487229e04347a380370e6a1d6c14e810481af012c06b9062821b038c1b24107853a14343b287e110b9038e07180da820b160c8ac40e38b1a00e206bc0f901f60a4201cd2690072401c082804306524c94998915922ae4544283804b20c6035c87280fb004605e4071914f22b6268c2e285eb151d041699891590072401c8ab84551c3e) (ReplayFast.packedGroup 6 0x18b433191b304c60c2a05cc0370bfe1a6431683411f6a03b416985a5078a0f6c1af8e05028603f450980b90a32036a0a1c3c50bfe07f42d28b6b181a293207ec11d01eb07f4178896d030e1ea201bc03714ed029691695cb0da60b140f987612b1e0a3a01bc1430d320294318803701ea18b407e803114f618cc53a84670cb6051c3458e9c828f029431880f50c5a050c07e803114f618cc53a865b2bda119c49886b7006e1a6499585e51d3a4bfcaef40fd814a18c40a188a3133a517c53d863314ea4bbca07933281eb03f451180a5028616940fd803114f618cc53a86b701ea4adc51b82dd028e545a07ac5a5006229ec51181fb14ba4d8c5254037814a18c40a186990dee1bb437c8037000600c453d863314ea1adc498865d0cb6253c07a95b1056251f47af8a04806f03f4525834114ba1bdc05286310b4a07f40188a7b006e1972052c0030062019c53d80a514ba292c3f1803a814b292c0a7800300ce07f416f80a50675053e00180670b2a288c0f78a4a828f45c41c5414394f2051c0a180690062019c53d861f0d1d050e0a18a79000a228c03481c713be29d4351900a828f000c53c967900cd050e5068a79000a228c0a18a7b0062277c53a86a311f61b1a0a1ca0d000a23ec9f541418a6a158c34688eb1c3209ccadb87b7096904be001812d86561a1c8b840d7835a035a08fd0c50c81043e1e98202821b15741e641078ab2041a02ac05528e5042e2cc926a807b187c01e41078c421202082c379004f009c69b40ff83e60faa07ec00300cd02ee00180308133007c9f54067986e019c05d8be301324adc63e40998132111c3298351049a2dec44c81328177194c1ac80bb18fa03f43d093cf03e603fc3d7807d109a09040bb810681ff03f43d093cf03e602ec63e865306b21ab416f82ff042607e45bd82d31c021d1406c40fd8ca60d643d6803b1c4a29ca05dc0bb0ca61e2401d856b19a902ee32982f30132221444492bb00fa1dac05d920709aa07cc80780fe8133194c581809918fa0d4427b8a7281332c0c03382df0ca602649e787a10f5a03f495b8be30d5a0d6417f82132b820824539879d05a6045c04d40fd80ce02649e787a1272e2c0c16f80fd2562146429b8cbf057200ea07ec65317c658ec120817701fa2dea04ccb03020e194c95b8be306b207cc0bb8241109a1ee49408e4d14e5019e3298ce300ce007ca0a81f30752194c6718067003e50540f98105013231f2083c1f916f504163298ce30d42019c00f86c710da1dac431807d282a07cc1a8935d09aa10fc07fc241058a09445bd40fd99c2194c38c94f10f7103e697794c91c5e0eb416440edab8203b2078c6211c79038e10085950c460b7c12293cf2a2e1e9c0e0873f018d03860f983a881bf0f1431285ff03fa4bcc1ec40dd9d6213b206bc18b0f15031610095ca81874fec13186d481830a0432e405187a6158c0a0853300a202b205cc5ff03fa16c205ac64d0d6a4fec8b88e350d321b842cc914b016a02e4a44824b24de0c1c10b40b998564b9426e925b03c6525a05ad14b0c9a1ad49fd91711c6a4a1c34c86e10c5e3a5c612824b0762078a059c3cf0da502ae08987bf07d25962054cd2f08ba347a052ca7108ba29da048c55d1c8e48641e1803a80f3278455640598b023aba005c59703dd000e005862b0d36000c2c685890cc6500403c928905021becb3b956700b101e631580030b1a198c2c4869b072627d402cc2190069000e005862b0d36000c2c2857f148e198c32d809300f227d42ed82812b7d000e059800b03e618ac34d8059098613042c5935701221bb4001834903620e340548631094e0b0400480a5068a071c1bb85e702d21af405580b90d4602d46b1897e817327344af85592b9502d600486a30b2e358c481893f05be113a055c02113fa165c05540a58d361bb4315838d0692002c05280b303e609ac05a956702d203040618b23017225a2061c009041e358a060c93f11a6591c4b940b58012179c05a831f077a0e1a05ac009123e23cc4fe839513a902a631580590b161a6c9ab80910dda000c1c6800b02de19741408dd8812318ac34d923701520bd403c865c80b3015432d4003816a18ac37c858f098613040b7800b00da000c0e283990cba016449280d3057e1caa02cc31d185652ac0ef9589054a2662001c00b0df2163c261816f00da02d431580910502197402c827b000501660de872a800705bc34d8219006a02441f281cf035e0304315800b0502197443f8f19040a1be42c784c300da02d426080a50166245c1868059028629ac2a4812507a23b348c98f7d0472000a048c6f90b1e130c0b783470166070c0e38169275616dc0088091130902d698080b38c561a6c059858d0b1648fc943868323ae098a059c62b01661524a2f8663018602d4b418a4700a9030e9878035095a1fc205ac62b0b12198c078945f00161a6ca4e89f50502220a059c00b0c561a2c3429287097216342c48663280252741408dfe8017002cad9868b0c5637142c486850b1a198c34d89f52a4a18ac0058dc50b1a198c078869b2b661a2c2c489f52802517ca6480591b96220a00ac6a921a5002e00a9409001502ae318865111aa15b44fe89690a7e0d242e740599eaa073c1ba8650801701640558015299218ac34d84c30982195c2c2805726ae16e4a6180790d22))) (q (ReplayFast.packedGroup 6 0x2a205ecb7520222d22055c053006e37ec414409180521efc10a813b216e3f7c23e90b880a748fc02986f50736036a030c22b2c2d014e0018053039a05c2029d23f07360e44a8f92b10d3212a401a805300c2006422c924701b10186a8f8061028a12f42c74053844603440f44023ac560244011813b00a6141c820402383fa269c011962b1afe048204dc20d0136199c05540a9806e044c3fd8ef4812307e40fe8d6700450186257879e80bf1b7402f40538412411482d813b2c55010609b93f4804f119c0a092b1247e072c00180bd03e6024410a806121de0524862879d0246009c054839b0081009e0918003017a08240e5879d00a6009c508811d17c229f41ea85008247050495881cb000602f40f98091042a01848778149041243143ce937b1dca41b481b87a702a61c94546875303d9024651d809117fa1894091406180c208220a0c003017a0824030923f0396000c05e879d151e2c7c08b92b1218a0e6c04d41238be6366205ec0bd02461f0c3a381d6824748fc95881cb017a08bc1108140817b4ac491f81cb00a6000c0ae80bd0722053c1cb839b02462c745fe8117042a01bc04e8b93023e0a5c6dc86f50205048e0fe85f302d62b4410a8625024605ec89e416b8be607f408b905c829f2c7c5ff8d27022e07f4037903520a6027417c8b95023e412a091c5f3233902f65088a8f151a17cc7008363144d014e0e592b1017a08840298222817b072c0a7940710261f9c05e40c98736032205ec0bd017e048a0a7d23f06b605061cd80d8822305ac1108223023e014e00b8c68808305543fd4029a43e045c08d8ace804f4ac401d8053004e28ec35882150052053c0c780410c324b9c0884041a562009c51d80530d620854014814f031e00ec0a080ff27060404020418f947618fc54a83590285050601392b1147600a472487a70e3e014c1df85ad00062a32014c1cb004e284408a811d202a29f2013c03b00a617e40e592b100e6009c04882151bf6045495880a9044200a40a4844c81533d4c0a8815d1dfd024608b8ad0808341ac836841d20c9009e01d80272b6e18640808496804f00ec039805303964ac401381291dea14a45f686b1042a053c772863f2aaa0d6462040278076014c2fc92b1004e01045a681f905e2000c3d3945117f901062b192b11802024417887a70e3e49e402040918ac64ac40fe804197fa05044894027a56248fc2b1805307220104013810280830b7401d85f900e6085494780030081014e0e592b117fe02442b1818b0076072c9588bff0122150497b81cb25622ffc06f8d27151e01cc4ac87b100a604940c783411c1202a4234839e831f2c7c3eb8b95185607e404e8ec8831756dc9c1850481232a3c58f8e4d0f521d3408b803b19ee14a404841898006349a0c3c55d03fa18941e481b882f7054c0aa90348193032440c404183fa01020bac78325ce10aa0b9c35b0ffa0a5a0b8c4c32a7505be00183da82d337ec2214111ac621f2a081c3412cfd03fe20785c7084a10648b140ad8802100c016829a81431a64088406186b6011c5f0404592323642020c1f9172500f6001804500c2010401e800502e614aa022c00300c21b6c020803d000a188407f83a9196e1a9402289071366193a030c04100060182020c16f02e21b7401e800500821a942da404182de12fc020816902e21b742b1803d0a32001431280a10c4a2a4400283a9164207cc0818117015a0bc41df92f2828f0efc08a8fbc8143051c050416f8c3e05a401e8519000a511c1df81471f7905a601e80052a86552c36e800305ae187c6c540619a5214945504041806e149401d403d8ab205a4002897702de05c403086c710c620bc93c8041077e14642aa8861007a165442186e502f614944d6965b02e905ee417927900820efc2ca88430dca59244578175a08e0b8c23a817a82e334842928a9882d305bc00281691a3a149454b416992ee1b1c43192bb0aaa146402b81f302d24b0c6e0416f8ab2550a0b4c00309c103260b5866f02d20544064416b8452089c119822d209505a6337916a812b0f1c04a41678da61fdc3af9672829f0b743e38e4881af035c0c58f548287053c0a18167207a28cca8f8a550a72085400184c314a625ec02a8a21128a01ac8dd4167829e030c0a1c03714ae050c0b383c5288e15645284167829e059c0b48a5305d200dc0b585f914a905ae0b39231029d05a60b485ff006d05a60a781670c0a17cc52a4167828629342f98a55149e053c2338519099a138c46c414f8006294c52b8a590c3e59120a3c11506d1050e0018a5281fb164c1ec81fd0be63942056c0ad0a0902e605c80fd145e165401b861d0b4a07f42ff85ab106a1d340a18a27006e533451285350fca119c1db8400828702e407e8a2f0b2a187401b85ff03fa16ac41a874d0b4a082451394cd144a14d42338255145903f601b80b9144e03f451688ad0be20fa4096c5a503fa082489b40fd817200dc35b9171145e289430f83c703fa17fc6068a2081b7162406d40b98d32169405c85630a6a03f41f283030d1a13f4a3595b708b207f417d40fd8ac6169429a812c81731a6405c83e50b4a00dc1e283db1bf60d7a05cc5a5006e02e41ed83c50c5a1a640fe85ff01fa118c1af913123661164140826310624a1c2c38e9d292a003207ec0370bfe169405c83db078a) (q (ReplayFast.packedGroup 6 0x2269e78c60810f2a7403984070c5620946a385f9080e34942b99226810b046c1034083953a148c692407989be51740fe8d2506362a72038cf571f4617347dd406383fa355202acd49167e31c47f98d3480a7000c4d44043a79e3bac71f402f80862ab40018aa30c3e00bc3168a9b0dba156422e867d0da24e6c391874f0c62014c9f08a8680a72a6c3808a9310a6226a021caad1536286c5498fe7028500be03c9533155a28c431181430d1200bcae5931b154607cca648020805f28c455680e30285009e36c837c8033010c029807110c61dcc00c80831355006602180530c4a00640028087011220bc03e8027077e16a433a833f12c5009e9f780550ee620bc02180530c4a0064002802707060044045808513ae26547a483c506f6286435f802f11dd015602980870116132c02a89ce80a7010c00c80051b62211443280628087000c038886300fa010a013c01900a6000c0028027011a4dac4994027803210cc013408d8032014c04c801f0006009c04689e88123007c031408d9c8200f4754837a80a7009c431800300fa014c0214083811602143128da080a710cc00c40439b3a255a013c00312ea014c4688087011625f40138db1120221240218e690e9e25bc3fa897080e300640028063807a1b2a029c01902f2000c1d589748033018c029889500c6014c00189150032021c042811702fe1ddc940806f83fa0bc2031c1f90032021c0428003012e045c0cf40198032014c00183dc80a70064037805300c6238c2ab88da80c7156c2af89a080a7020c02980630d6a01bc2aa85351b5615a400c8071119a156c4a8407180a60064043808b1b3a36a43de81150e9e38642658553011a238a037c05300c61ad400c8083010e022c03785630a6a36ac2b480711042153c47189511b52023608b88b080e300643a887611b3a021c0428183119901be043808b00e21dd4946939700de36744a840718032021c042807111c6068c4d040718032021c042818311b6224408d88c70a3e237a037c7f50aa213444cf406380c6006447a89db010e022c04289c309a20ab2031c063258e021c045808900de21243a78091000601c42ad86211e0101c6045808900e22712037c053011a0244001806e8123021c04589cf1ada26ea037c087011602246d8861b138a0dec3fa86b700dd02360298019010e022c042808910421d3c3a88003011a36c430d89c506f6156c35b818522e23b02046c9cf13c6156c31286d080e31584747406fa2e22692031c019010e022c04488cd11de018c31687bb0e7e36c430d88e706f649dc0f98d7280c7006404680870112233419e88d0803300644b380191b3a1ef43a789d30032021c04589bf09a201562ac85508033159400c8dcb0087022c042808908ae010c6cd80711b4d010e9e3845680330214044801908ae4f2c9e38d9a803302342b280910a720154242809b0b1e072400c80630f6e17741dd9615299e275c9bf40198aca14e40e48fab0b1e1bdca8f806f014e1fcc0ce801900862152053c0d7014e49a4a6794390895029e0458085205211ec812406f8dee14e42b2808b010a535c5df961500de40ac2729015114e054497c8fe88137130c04840558122020c29c84c3148e0152048c0ab012255b424285650aba029c05e85650136250c05487970ef2527423389571e920dea054c085011235ac0018956812302440548565014e02f404d80ad1296148c4a140bd8106021c045890b11fa36746d487bd022a1d3c83a890f0d0e36246b685691b562482056c09b08ce250c4a58087010a0dec44f83e9204e064487e409b810e022404d40ab8a6a029c048c0a9023636a447e8003012102a60428089112a22746ce87bb038235ac00188b4814f021c0448909128e026e0fc8d7281230214044811b1dba36a44ab40718b7e01c2046c053002e14d404688a70396236c08b8da9128d023600b8519011a02440e58890812f22fc01388b48123005c28c808d023636a40e588cc811b157c04687772502201408e8da4811b021c04281a280a7014c4fd8db110961d846ce896680a7000c4f24027810a02246d88daf1ad50096219818100210006000893c8047009404685a309ae1a5a00ec1b3027d005e0e580170ac6014c097401783964ac40ae84670252014c01392b1002e15f42308851080602b497384012c62163c05f80190aaa4c94011801d006e1f2c10a921f10cd0076094801c804704a43df80230122025a00bc12900a6009c95880170f7e0a1401180971bf6024204bccc120222f92048c0730a463bd2011c2850f7e00dc5208a8305ba0f0c28d9434802f014c01392b1012212dc00b80371f6a02a41f485f9297a029c1108e02802f48fc0298091020204a4958839b002e431404d4017a47e04a4029809102020e6c00b8027256203240f3811f012e22f475f8003004502a602981010f6200da00bd23f020212dc094802725621f9c0748f0d264a005c11080c9006e3ed41f485f901fe0854053c4311471024691f812900a64ac4048835b015220a4089839b014e044450140a986b604a4a5e8c1d0442039c04d40918252014c95880912b6e52f411080a902ea00da054d23f2b6e0e6c3334091a47e04a40298027256202ac0488dfb105203241cd8f6d03ce047c04b80bc812348fc0948027256257048628829012218d41cd8bdd0a3e) (ReplayFast.packedGroup 6 0x4fc0504141879204dc06380a1202a2dd416380be826b18740508135223e4dc488e847704e204fe80a8b74826b12dc236866105fa4472081c55d026e07f40638103010e0282081c0c716ea02fc66193631861031e37b80a10dd21bd4b3f86f70dea1ba4050812f018e2dfc08185a50062031c09a8be719de4fd416e86ad0f421eb4180815f006d040e2d28031018e04d45f38cef06b230ea063c1350dea1ba430e80a1027e000c081806703fa00dc033859500d20b7c9e79517119e1e843cb88450f5a031c5a482451ad611e40b140c780ce16540188141048a031a0a0c2df17060d6418c413f814204d400b800300ce02845dd82dd131e14d461841378dee028437486f52cfd04d695b80a0825f527403340a1825e000c03380a10d2904be001806719b6014c2ac8c3d025b07f4ae5412391c20844777411f81fa343408886990dc20f940e580bf1712342c1d28c4482232c4467f8ec12b063112087c00319e9042e3108caa81fb03f4086809110c6042c04f80772ac2000c1a282d511a9042e085801f000600f45d3855d0d9e07c41e494fc8217007c001882f0dfa0dac08586cf0dba19b467f90cf0089042e1c08d7b062503f6086809110c620cc45986cf075207cc048886325764f3c16882f080ef044435a86bd021a000c03b8c1303fa043a03bc6e10cf60f9435a86bd021a1aec010800302165294a2580fd285a1e84afb8b350a8601da088c6b50d7a043435d80210006042ca52944b00f60bdc087c6b50d7a0434a8e80fd18060c6c01740fd80061ad435e86bb021e0084a258bf701fa3432087c6bd021b03a4008410b8b26165c6aa40ffa456355207ec3370dc603f2076c6dd29b503a600183f12bda0d0416a8a3e81cf18846084071847601c206cc0172aa1035e3578342819b062406b80cd01b233da066cd8f019a347c5ff900925020f6206dd5230649036654780998236026206bc0210d2a0244431882f003e07f493c8d2e819b18940c440bf8006322c0fe80cd1922035c5e7809110c620bc0018c8b017e32342f785930579035e0668c910006322c05f81d1191903360018c8b03fa030c6438a5f0006322c05f8c8d0be603343168c77115a01cc1f4913708be3e8a066c00319162da405f8c8d23f220dc3af959a817f02fc64880031916323c00880050193208c04840bf8d6e4fec63b8003191617fc0fe8c8f0006322c93c88370ebe4f3c61140bdab8244d2056c34501d902ae16e8e490a261e842b487ad1cc215b2054c6a50a29029e1f586650ce24e3a00cc0190269003e00c800e814307f400f80a110c60242050c82f257649e49e78c3a81330f240fe8625030e19d433b85af26b60432045c117005d01663138d708047169437e8045080e008c045820900b207f404c40598b9624c402c83092a0d026604c86fd0116008cadf80450bfe029c1fe8407014204b2053c6fd008a101c3c240998dfa011405485f1014e022c01181fd013220dc3af93cf184e008c0fe86fd008a02a42f880a70b4a082489184070f0a44dc1f482c7172102a605380a90116008c2d28ca1173a080410482c7224502a637e85ff0089029e35a92871d56190c2c08660814344ec23184151e81026693c8d4323f22e7a045c017004607342c180988047008c37e808b1c6a011420385a5064a02842e5830900b1028631684070d6a1e14203866322e2118c244408b8dc2028202cc6b51d56190c664402380b21bf42d280450bda3a4c71a808b064a0dd41828309013e101c35a86e10d32008c4f786430bd5008e35a8699099255840698e23029a008a045c6fd011625ec2c28e928117009400b8323008a07f404580a71d56190c2c09290814f18941e280a6811720dc3af808a814f2474a7a8d428137005c6ee408d8a520252025c535002d0116012804b000600c404693fd00890266794816d1d25011631686f513aa352469f8ba10402026c26180990a6654fc0538575008a1984321898501d638a2053c6870d7a13f427f8c0b077e045416e93c4813735243168ba10402033c06689d5048e3414a8e944b11aa3c5c26340998a8a3412046c0250096000c01893fd13aa34fc24989d51b0e3524682951d0042348c30f8dbb106a1d34927802e8097012c0e583a9086607cc0018c59164e347416f808d19fe147415c408d80061b8434e856308d5012e05d804b011a025e0018c58811b012c36f89770006130c4e38005002234f404f8621196e0e0416185331c1d012e002804b12a6596c0ec8b5b03e622841d48c5b0e0206341e48c428097001436f965b12ee1b1c43192bb279e07cc1d480110c4a012c35e809f03b6558446a408ba7e60d72041c0050d8e218c95d93cf15ce59ec62e404b973e020c0258b9081071654189897703c901e60be826e804b00946a680790106005c043d17104c6363203ccd0700f2021a041c0251a9a020c29c8cdc804b0094043c0031a81009604380251745021e00280871a82015c0f9808b28ba523c6a5862107d5022e0438d41010633744ee810e8107020c6a6860100063504043c1fd03b1020e043808b153a020c0468d07023634942668097021618bc0f98e97077e037204bcd251a0e2a745d181f928ba0c6a046d231010d022e6a080870d6e01e48b88d06811308542fc867f03fa08f2043c0871a8207f40438d411a8e02243d3871f1e91)))) (q (q (ReplayFast.packedGroup 6 0x15c2fd80a32cb62e7202bc03b000e007c012806901fa1c040018079193e301c5cd8d3b0122172c431886d06924aec03e876b070a572462c403b80d201e401d401f80f201a400880bb012e02ec034809110c64aec00f8079279e07cc02b93bd193d02ee05d80df00d20244431882f003e3a8c1df861f0b2a21843509047277a031a05dc0df00d20244431882f003e3a8c1df86fd0db2038474d80ba81bf037c034801f277a3172070c2491885037e03c8ca2818f01e40348a63027202fa03cc1cb000d01a60018d3f03fa00dc0018d3f00d2031c1e280dd004a1b8403c83e5000d037631286d902cd031e03480031a7e189401880450db24fc448681150ebe0bac33a87f7077e0f247df8d04817b0efc1e280bb87da00c2034c0792a3a001c0348701004901a662f80031a7e189405d8031078a07f403440bb98be000c69f80bb0f4248f205dc0031a7e54746a485951a461aac62f82df2926132c4eb83bf2bf901e662f82df000634fc0038ba1040201e402282eb25761f34ac681cb194901e60018d3f1742080462f8625078a01a62ff8c0c80370d4c3d24007800e028400d8007005e284c011802500d228f403c8627040215847b84079800e01e400d802f018602e2034c007003600bc6c7801b000e00bc35c8023004a1b645098a7f10024fec05c4051878e00c200dc3ab0006031c048886325760ea40f993cf012d001e0038031003602ec03483a903e601440638b2724da0242034c0bb00d202ec05e801a81770eac00dc0070062006c03c80c28037001c0228079194a2cb408b801b18bd001e00380bb022e037469185231e35037605d811712ee14b40709318817b000c5808cfe8177001c59689770a5a1b2443192bb00062c9c91e8ae6800f02ec034800701762c6c2918079080e03743348b2907d217c403981fd017a3e8a06ec00708cd02ee05d8079010d02ee0948117000e101c00180730176119c2948cff1a02008ca938922817737ec77a40b5812a020e0018c9e800f01cc01b80790a6a04a449d80070d9a1464203815b0ece4aec17682db01060b2c7aa858d140a048a041c4071bf5001e2038f550b1a020c774845b000e143c3074083880e01ac6f5883b178901e605a807901d2009435080e1010502d695b80b480f301e40018d3f0c5a317c16f89d50176352478785ff092600c205dc0031a7e317c596802f022e0b7c0c38d0480f32e845968c5f000634fc3138201279e1e9c3d081c1272e3524122965500f2572a05ac003016a02ec06e8b2d181634fc1ce8d0481bb02ec00180e907561e546038b2719fe23e416e811d269a0d3c2938031069a26ba05dc0030176031e1d58c07000a0f5a05dc003016a302c69f80bb1a7e00dc1ec87a1272e0b4c31683410ac659dc0128c5f2c7609049df40bb816a302c16e8ba1040202ec06f803107da54646a440bb8dfa037c02240b5802e14d403380310a3202d45fd8b1b19e60b74001887d078e347205ac01700ce146405a80bb142628f416e800305722a5c10080b8817702d400b80670062146405d8003180e02560fe80948177000c05d40b5802e14d403380310a322c3c5f78a7f04b204ec72680b50f5102ee08d84cd26ea40443d488f90e9a1e4a05ac76902b102860018a968133000c603406980062c9a033c539002d011e0018d1c80770bcc008403780ce1a6c37986ef006e011c1048bc703c227aa01bc0370132028434c869d1e2e1a64445403780ce4ffc377803b0de601a414b80990d361a6401b40998142019c075803b0d361bcc34c86ef02e60fc4197406986b6019e05d8099016a1a6c34e83db006201a4033409989860262050c0990142239404c40bb81321a6434e8dd4816b026434c869d014237546c140a18d321a742618ecc813300ec1fc407581e624a2034c42f084a3a52033ce91084e3ae201dc699281200ec0028e7080771a6434d803b0fda01ea01dc7ed0d36082401d839b115100ee34d8699041201d201bc07b1b69009e0fd80268063019c0e580670142005c01b80690a6a044c9ed87a90e9a00c401d82df0f421eb404c92b7014200ec01b853517ba39f456640998d560d6494f40698142019c00b853500d2044c01b803b020630e45708c311cfa202c05a91e480d3072c033c0bb0132028435b80690006119c03391710a3200ec61884cd11b102ee04c80bb006200ec35580c7016a04ba05dc09901421adc01b80b5279e1ea43a69171007631dc2ae924e816b031c0f981fd24ee019a04cc10318fe026466080371872157471c803a813300c4050810301321ae401d8be505ba0d4c1738036813345c40504031820602d404c80c7014203e405086b7013200c45f582dd00ce02848b8872f006e046c0c340998206026405ac0bb19d5026601d80b500ce028401b86b922e2026439740b5814200dc35c80c724ee3a5c23381f322e20efc28c80b5198e046c26680dc825f1f149e686168207000c03385f3020601a444c8d8a8207040c2ac804482071b940018067020636ec41692110e3a1b9461d8c350a7a4f8a081c00300ce0b7c37281fd233236ea063c6f70dea1ba4050812f026e169401881031706031c1348cef074a30fa081c103026e07f42d28209018e1874034867d0cf24fc40e09281022a0bac33a87f70792050409a86592b6204fc138847d08ee4e4489c413f826e) (q (ReplayFast.packedGroup 6 0x15d43f5832700021c3a05ac0210133000c002807580624a846fc406d81ae18ea021c0c900c60804021405583620154167804d261e009202ac055009a0cba02ac96500aa03ac26184c100ea01b414682510ff1015602680f7007a2594264886e809b18b41a081cb1c560b4c4bd95ed277e130426482bb0b41004600180050022013405d80550c4a02d404c83512aca001a00ec20105e2051c06e4005800a0072011c0050045006e002801a805f00140174001800a0002058c00501610086002802080f7001403d40e5800a0f02065c00501950386002944a81bf001478b40d7800a2c8a06ac0052b2d034e00294d0819b00144e040c9800a3152063c0051859030e0028ac48177001465a40b5800a34d2055c005171d02a60028b72814f00145db40a3800a32e2050c00518e9027e0028d388137001468d4099800a31c204bc00516c502560028bc881230014625408d800a2be2045c00515d901e60028b4280c700145cc4055800a357a029c005162d01360028c71000e072c59f808b2b05011e00280528023000c002801d00c6014c0028c71000a001c0088b3f279e05943d387a10f321c7c9468055069236ec2b489f90041011600289a88073001400183c900390046001800518e201e45d9801d04024f3c3af8007294a15644864005800600441d481f3002201140028817058601340534011902e00440488865000e00e402390088073072c40b80450022001401c89d1277a042a008c1cb00210136002881713a25054023c62118c9011600180fd008e1c04086809110ca0112023c003021a1af404f83752ac20ea41048e230c5a034c3878726808b2e9c80480068073001c0488865201100ae1e18030803b007404b8006803b00bc00e8b35022e26a400385d718cd0076633800702f21bf400e8099011900760038d2b09a22ea4017801d195a279c6aa803918263d1431c402389fe132c3438023000d007600e8f5d18ce225c04a8b3505be2ea4015949b0f4e07049ee401d809a304c633804513ce355469588a10042165c2b18d0d00ee035c00e87a1132500760bb82411c020b7c36f825b008e094c265877f0f720ce41a485710ada039400e40958706025204ccb350e02025e69584d10f2203fa046c0951ab2343400385570706025c04680791ab1025e370803d175256746aa4095839632b2046cf5d0aba32b41a58c130d7a0d242b886310b96355444b859b0041008e2e5856d0ae200842b486310b8500367578583001a1ad42b68e3507225492006d4030d6a15b40468eaf0a7200c401180951bf6003204aceaf0a7214d40b740238d6a1b84a4a8e35060a008a046c58d1d5d022679185471f21020e01880030911007e316801e80f31b8401e403b89b2167c01d405780fa000c64b805700f21adc233951f193645c428c803100d202fc2908a6080fb15640034079993a000c64b8011000a032464d40698bfe00c202bcc9703fa033402b8c9d17b60b745e8809110c620bc3128dba80af001c64b8057017e01a408a901480d3325c13f81fd019a18946cc4057819a07f445984cf066e2f4435c8a61011a4fec0184037806e0422023c0371319011601b95fe807b00dc1f2403b806e0c42012c0371185008e01b83b8803f00dc37d401b85be31d200cc1fd0241001e00180790036327c00d807914c6007c0188073000e2f4c00c8325011224c4650400780324adc00d801f0062298c0398023194200640038565004a14d40c58c950a460fa47cf88512c623b0a012c01b003e00c453180bf0a5202d2011c01b0106007c00d80310032119c28c8a63012a021c05f401f803214e491f80190a72005c06d401b8036007c04c801b004600ec16e835305ce011a00dc03d004a0804011803b0032006ca8f8031011a310c9b18d02803700f400c80250402189c01d8045003614e4018808d29ea340200dc03b004600943138201003200f402286d90036015c3af86d300d20234018952306dd01a68fc8d0080af0064178811b242a2fba022c8370ebe4f3c4e582f0807b006401282010c4e008c00d8d8f003214d423380070136302434385931c321dc408a83bf29e60bc200dc01b27e900960128b910046009401e8b4f06a60b74173803a807b000c012803b00321ae45cd93fb041200c403981fd0032555c6fd80951e7a14d45c340258032001c2b28345004a007c01e80311bf659fc2ff824e807b0064a918025804a0e0c0618018804b006400383450aca008c37e8383020a59fa011c019004a008c00f8099000600f400c80250046007c1c18f61003100f600c8025004600ec35a804519fe046c2948d1d274202aa01dc019007a028401d8a2904020b1c3e28142807709745148007068a006454c803b0ace000c3168a9708e24b2405c403b803200ec01ec0250046028201dca7f0aba188436d80b30285007e0018d1d006e0064003801f173634f431094fd152e00ec29a952307ca00c42918168807733fc1c0940c803f000c69e83a5012d00660038069003e009402280fd00061c0401d80570d4617d403e89c7180e2e6c048809f10c621a443092bb0e4a203469e859706ea00f431c8575152e34742b480d307d20dc418a830f09a603542e9925d015218dc0e982eb03fe006203ec057003e011403486a30bea1b1c431882f1e91015e003801f004a01a407e8701008a) (ReplayFast.packedGroup 6 0xd67d880bb23c1009e061811901d6044a00dc0e11eee038400d91bc8043046c04283f6803b24c4002401b81d246da008c0d90009003e233800580060012004c073047d001600385590036001c010856b09a21aac0238011008a002436c801d0002001436988730e160194076875f101a0d4c1aa80b103f20bc4288851701f6003a010c011008a001c002806301921564062400f80ba1b4c3af820127ca059c1758151007e0e8c170800f0279004601380370002009c022801b0db200240728873251a001c010856b11360042013c62d068a011c01d80270c76130c01a953e8037000400d807901ca0014312800901a6028436887d50e82010c0538053013a1f7c19a8182808700ec000801b0012001431280e501a61b3c3e68389058a3f0200dc0070002009c01d801b0142034c00286250ab24a8cae5811500a60a8c1a2868d0c7500e6312803880770044002810300d249e43bc8090806f039400080d30012235c0024009808e00040638037011a0394002862501461b640044037808e00ec0138037007a130ca9f862d006900de0238005006e031c312806e8077011c06380050152080416f8005004e010c01d4021813e0d44064401d80aa009c00e806d2c720efc15180050c4a0084002806f820601a4606406d8042001408a93db2502024200ec055003a009c0bc868d00d9008600080c90142001c2b584d1020d007602a800101a6009c2b383e7000a01bc313820100f60284064801d00ee008404595050123049c003408b8d22001c045888500d235ea045c047018e0324100856b246a540c31880950d7e178a00ec0270a6601f4486875f003901ee002806f01c60042037c047000202c4054809700c6029c355832d255215ac003400985be0024951405581ca015400286250259015600080d301ca001405080c90c4a21cc9468007272a0042029c001014e08040024047809a000c017801100f6000c00280270086519a01cc0372cdd009e01c81cb004d00e60018027009a01ec017800101a6011c082402780720004023802701361b6403780ab0122014c02a406f8002009c04d80390122035412640278002011c013875f00de028436c885880df1b7c42c40278006001491e802680ab03940594027804e000402380a100061b640028011000e16542ab81fd0fed00e605f855d0002028c36c80470da61d7c0018005247a031a013c027007202fa013c001004e00e4048809b05be0d4402988f70155014e000809b06a2011c03e8132804f00e402980010136000c013800480a70394000804701a6014c04d80b30121014e00080d30c5a03940238053017a037c08e835101ae0292029c00101a60394023808b0cf2000c940806f000900d69988035037e0152013c0ab017e009c02940e181e6038407c8f7a81e703fc7c0403180623dd407991ac806300c40758f7681bf037c04d4113a1fe48042a391fc821b3e9c2a38fb0821700048bf41099bee1e82045c08b023a0242083d22b002103be2ae80b7005613c205ec0e526c10126024838e8103421405e907b25ce41f407080f91dd241fc0778080817b032c05e907f2c6241f206fc11d00f100be0e5802f01be01340e5802f00063b04034813104123b041ed80372261037e03380de81873ee441c8f2c805f012c01781cb022e012c02680c30006001400880e30115041607293f0820707f400240ff81e6472207ec53b02c212e2018c409006103e6209803081e7105401840f1883200c2075c421006103a6216803081c3106c01840dd884a00c2039c073006103362fc80308197107c01840bd881a00c205dc427006102de2948030816b102c01840998a4600c203bc3e9006101d6358929c80bf047c687405580023cba024c5a50715010e00080bc8077545c008400fa4ae003a01bc3c50061008e77182312095002608b802e8003000403b800d0006001431280070ab200442ca845d01c2008c2b785690a96206c40e8779100a1c8c39f80f1001200c40658f49219e121c083891d004210a4132837309f602aa004c007001a004422e800101c2156403b80230ade15a42a5881b0ef2215cab08003000a207c2618577001a000c00489d90cc222e40214023801a001c0088003000a18c432180210be6117400180050c2621143bc881e8003001c0068003000a1b842b180010c62192c3218649004200442c9845d0c2621143bc8f49006254fc29985690e261c3412182a90046132c0668037182e235409240018ac600340018005000e156436e80010c5a00442ca803b2a7e15a491584cb0cee1344783806280770034000803b0006001400385590dba00c402486bb0e060082024c00d0006215c003801108ba18b4021c20900f60cbc893403b801a000431686f7007655842b8816d016e5804105403ba4060004316800d0006055c01d80312a7e1c44172403b801a1aec010869f000e004400285951e9220b4021805f09a2524c04a4001801a004401d804d000100ee003845d0ab20034001800500761aec01093df00e900ee003800d0ae200ec02489611fe10126010845d0ab2026201dc57110ae5584003800d000627b40028031078a1174370820900f644bc48e883b106a00ec899874b07be041c02484151e750006003800d0022117400080550ae100060038559001a1af435d8021016a130ca9f82471fe2))) (q (ReplayFast.packedGroup 5 0x9c2308dfb0b06018c0098023035a4c3401488d524b6167c5604029802e1e32013c055003a01746fd80828027023c04980130045006600c801a804b010400dc02f0035008e01380068037008c02d8dfb0046163401280230056016c07e801a804b00a401180f70056016c01880fd080600b406880cf004a1caa016c221044600b40f5400581720012032cdcb0009005e00b95b080c7001400b952480c3005c5eb405da7f60012012c0170049016e29c800480af1ae400240558d6e0012029c0171955014600b80be809f005c532404d802e299a025c01716d9012600b8cae808f005c6144045aa460012020c01701b6001201fc519250e001201dc0050a32485201bc01700ad00a600286d50052471401d8037236d00ee01d803f0c323dea01fc03b0052471406e92e7236100ee002802908cd00de07880b51ef656dc8d84029800600dc8d8802b0052012201bc16f005714d40024029800a00ac7bd88bb005100ae015802f91760012015c00527fe052c6fd907f218e054429c91c4805301ac014815d125d00a600280290a724e0c0398f7a805300148e284a5005241fc9f690c702a64ffc7bd402982aa05447bd814b218d008e91f8004803b005c04380048033005c192400d800a005c00c800d003a1e3c0028017001a2fe4011807500b63452011c7af25760f64001805e803b00740118003002e02fc9a28a808047007400c8017000a02fc9a2805b002e02fc1a983d90f421eb403a8a82803b001400b80190006016c5f88bf30be600743128028803b000c5f886e51eb62ef200cc0052a46000c006802f0046044400e88c90032282200ec017000a0034a9380bf003a00140fe802b017100be7da80050006008c08b849f2a4607f4015c09900e64a5417840238ac2008c08740298db2362a011c005001a33f436c8a7d03fa045c31293f0803b513c99e4019802e02fc13e804f0f99005e0028067009a000c00e80170056006200bc005003a082401b81cb0252005c011803b019602ec77182b720b1008e1048037039604a4017905c803b001400e8209006e072c0948323002e00fc023845b07c2008c82e80291d82010445e4023800a011400e8037039604a4191803b004608e4303904e808f00dc0e5812920aa00ec8984045806e072c0948ee300763d0201fc0050396007419180170a3258ac00c812b134d006601b8018803b001400e8067007d010e02880f4807f072c01b802f02520202011c061004500ee03480031d81006e973801a806f012c0024035849e0d7c0658404804f009c01a8037007602ec0868f268077476c2a390f8806f03a40658088806b00d407480cb1f2d) (q (ReplayFast.packedGroup 4 0x13ac01d800301cd005600886a9110a1c241a88013007e050c00e8179001a002e011801e8013007400b800b0032015c000800317562a9402f8049015e046c16382f10f4e1e1c02e80cd0011002e00180190016005c010801506a2050c08d802100ae009c17887a90e9a017407740278016005c010801506a207e4b1f401580221aa400a8709058e22144438a2b25761df408d82ed05e219d411a932e8017000c00b804b0022011c00580528043005c010801d002e000c0904021803a014400886a90c2e000c62240178c4a005c2f986d900fa362a00bc021002d008e02e8072802f00740008017189900860fe85f30aba1894019401f8abe008200dc0690085005e3128f5a8023006400186330b821b643188045019a008c127801100e62a840fe8017152201dc89b801f0aaa00e2008c6310c66004400c85c1008a008c06680171f4601c403b801b1f160d44629402380fe118c080810a803f000c104862d0182007a008c633009a008c01b8077019a170431880730022005c7d182b708c6198200bd631080622b4330862d002d008e02280230b820182011c2f30031006e184801a8027015c00c400f801e1634001800f00aa007402e85830b1237ec013846100260f6c01a8023035a01949864013801e009c00980291849004e007805500ba) (ReplayFast.packedGroup 3 0x94001800f00120014000800b0db200340fe806900fa18946b84005800200240088007155607f436c8069000a157402c4007800e046c0088557003500460048a9f016e046c003889318c5003600e8d088017007468a4009803a005c004805100060004027804902361aa400e8051000e011c02984cf27b6165ca4987a08013007400180190002002c0048017001a3b0459b801115d20d4408493da801b00f402280cd015a093a005c01d002a00040018179001a005c0098aa5007e002a00ac01d02f2003408e855f002e1b6400a92bb100647b4afb82ed0cee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40569 : (runProg 6 (evenMask 217) (s40569,get4 s40569 0) p40569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h64 h76 h80 h84 h90 h93 h102 h107 h109 h112 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s40569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,Z6955,(R u1 Z3 1)⟩,⟨(R u26 Z882 26),(R Z4720 u117 117),(R Z7846 u116 116),(R u26 Z882 26)⟩,⟨(R Z1815 u107 107),(R (R Z5477 u107 107) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u20 Z2686 20),(R Z6288 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3880,(R Z7133 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1113,(R Z4862 u76 76),Z1113,Z1113⟩,⟨(R u38 Z1945 38),(R Z5594 u117 117),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u121 Z2953 121),Z6588,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4203,(R Z7393 u116 116),(R u1 Z404 1)⟩,⟨(R Z1364 u28 28),(R Z4994 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2186,(R Z5763 u109 109),Z2186,Z2186⟩,⟨Z3229,Z6752,Z3229,Z3229⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4464,(R Z7643 u28 28),(R (R Z675 u16 16) u30 30)⟩,⟨(R Z1605 u93 93),Z5256,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u112 Z2485 112),Z6012,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3503,(R (R Z6846 u28 28) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,(R Z6996 u28 28),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R Z4770 u76 76) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1831,(R Z5509 u93 93),Z1831,Z1831⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6412 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨Z287,(R Z4002 u76 76),Z7175,Z287⟩,⟨(R u7 Z1139 7),(R (R Z4890 u76 76) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),(R Z5627 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3019 57),(R Z6646 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z473,Z4251,Z7518,Z473⟩,⟨Z1393,(R (R Z5025 u107 107) u117 117),Z1393,Z1393⟩,⟨Z2250,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2250,Z2250⟩,⟨Z3321,Z6770,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),(R Z4559 u109 109),(R Z7728 u116 116),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5290 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z6064 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,Z6866,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,Z7046,(R u1 Z45 1)⟩,⟨Z1023,(R Z4808 u76 76),Z1023,Z1023⟩,⟨Z1855,(R (R Z5542 u93 93) u107 107),Z1855,Z1855⟩,⟨Z2851,Z6480,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4036 u76 76) u117 117),(R Z7238 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),Z4932,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z5667,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨Z3071,(R Z6712 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z519,(R Z4374 u93 93),(R Z7568 u28 28),Z519⟩,⟨(R u126 Z1541 126),(R Z5053 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2304,(R Z5827 u109 109),Z2304,Z2304⟩,⟨Z3373,(R Z6804 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z787 80),(R Z4616 u107 107),(R Z7754 u28 28),(R u80 Z787 80)⟩,⟨(R u38 Z1718 38),(R (R Z5423 u93 93) u109 109),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2613,(R Z6132 u28 28),Z2613,Z2613⟩,⟨Z3608,Z6887,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,Z7096,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R (R Z4829 u76 76) u107 107),Z1079,Z1079⟩,⟨Z1888,(R (R Z5565 u93 93) u109 109),Z1888,Z1888⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z6546 u28 28),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4088 u107 107),Z7320,(R u7 Z344 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z4967 u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2140,(R Z5694 u117 117),Z2140,Z2140⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6731,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z605,(R (R Z4406 u93 93) u117 117),Z7599,Z605⟩,⟨Z1574,(R (R Z5231 u93 93) u117 117),Z1574,Z1574⟩,⟨(R u62 (R u38 Z2368 38) 62),Z5956,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3427,Z6822,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),Z4676,Z7809,(R u65 Z843 65)⟩,⟨Z1762,(R Z5446 u109 109),Z1762,Z1762⟩,⟨Z2659,Z6212,Z2659,Z2659⟩,⟨Z3651,Z6905,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,Z6962,(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4737 u76 76) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1819,(R Z5483 u109 109),Z1819,Z1819⟩,⟨Z2729,Z6360,Z2729,Z2729⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3886,Z7145,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R Z4867 u76 76),Z1119,Z1119⟩,⟨(R u38 Z1950 38),(R Z5609 u109 109),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u121 Z2957 121),Z6600,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4215,Z7494,(R u65 Z421 65)⟩,⟨Z1372,Z5000,Z1372,Z1372⟩,⟨Z2196,Z5774,Z2196,Z2196⟩,⟨(R Z3233 u64 64),Z6757,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4480 u107 107),Z7655,(R u80 Z679 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5271,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u112 (R u80 Z2493 80) 112),(R Z6024 u116 116),(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3519,Z6850,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,Z7022,(R u65 Z31 65)⟩,⟨(R u20 Z973 20),(R (R Z4776 u76 76) u109 109),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1835,(R Z5515 u93 93),Z1835,Z1835⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6432,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4012 u76 76),(R Z7186 u116 116),(R Z296 u102 102)⟩,⟨(R u7 Z1146 7),(R Z4896 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z5638,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),Z6660,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4330,(R Z7527 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5031 u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2257,(R (R Z5803 u107 107) u117 117),Z2257,Z2257⟩,⟨Z3326,Z6775,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),Z4571,(R (R Z7739 u28 28) u116 116),(R u7 Z723 7)⟩,⟨(R u1 Z1677 1),Z5301,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2581 u58 58),Z6084,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3569,Z6870,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3808,Z7055,(R u65 Z65 65)⟩,⟨Z1041,(R (R Z4813 u76 76) u93 93),Z1041,Z1041⟩,⟨(R Z1865 u116 116),(R (R Z5547 u93 93) u117 117),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u120 Z2859 120),(R Z6496 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4056,(R Z7253 u28 28),(R u71 Z328 71)⟩,⟨(R u20 Z1194 20),(R Z4952 u93 93),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u120 (R u112 Z2076 112) 120),(R (R Z5672 u107 107) u109 109),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6717,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4384 u93 93),Z7584,(R (R Z543 u76 76) u107 107)⟩,⟨Z1553,Z5210,Z1553,Z1553⟩,⟨Z2313,(R (R Z5833 u109 109) u117 117),Z2313,Z2313⟩,⟨Z3382,Z6809,Z3382,Z3382⟩⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R Z4630 u109 109),(R (R Z7761 u28 28) u116 116),(R u112 (R u80 Z799 80) 112)⟩,⟨(R u38 Z1729 38),(R Z5429 u93 93),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2623,Z6160,Z2623,Z2623⟩,⟨Z3613,(R Z6891 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,Z7101,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R Z4836 u76 76),Z1088,Z1088⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5576 u93 93),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2940 57),(R Z6554 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4100,Z7325,(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z4973 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2157 u58 58),Z5700,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3197 126),(R Z6738 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z620,(R Z4416 u93 93),Z7612,Z620⟩,⟨Z1584,Z5237,Z1584,Z1584⟩,⟨Z2401,Z5976,Z2401,Z2401⟩,⟨Z3437,Z6830,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z851 65),Z4691,(R Z7815 u116 116),(R u65 Z851 65)⟩,⟨Z1773,Z5452,Z1773,Z1773⟩,⟨(R Z2663 u116 116),Z6232,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3663,Z6911,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,Z6976,(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4742 u76 76) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1823,(R Z5495 u117 117),Z1823,Z1823⟩,⟨Z2738,Z6376,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3975 u76 76),Z7153,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1125,(R (R (R Z4872 u76 76) u107 107) u117 117),Z1125,Z1125⟩,⟨(R u7 Z1986 7),Z5615,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z6614,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4224 u109 109),Z7501,(R u65 Z428 65)⟩,⟨Z1378,Z5015,Z1378,Z1378⟩,⟨Z2210,(R Z5779 u117 117),Z2210,Z2210⟩,⟨Z3256,Z6761,Z3256,Z3256⟩⟩,⟨⟨Z686,Z4494,(R Z7688 u28 28),Z686⟩,⟨(R u80 Z1638 80),(R (R Z5277 u107 107) u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2507,Z6036,Z2507,Z2507⟩,⟨Z3525,Z6857,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R Z7032 u116 116),(R u1 Z36 1)⟩,⟨(R u20 Z980 20),(R Z4782 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1839,(R Z5522 u93 93),Z1839,Z1839⟩,⟨Z2825,Z6448,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4019 u76 76) u109 109),(R Z7205 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R Z4903 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R Z5643 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),Z6680,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R Z4340 u109 109),(R Z7544 u116 116),Z493⟩,⟨Z1458,Z5042,Z1458,Z1458⟩,⟨Z2266,(R Z5809 u107 107),Z2266,Z2266⟩,⟨Z3339,Z6794,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4592 u107 107) u109 109),(R Z7743 u28 28),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1694 65),Z5306,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2586 u58 58),Z6104,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3575,Z6875,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R Z7085 u28 28),(R u65 Z69 65)⟩,⟨Z1049,(R (R (R Z4818 u76 76) u93 93) u109 109),Z1049,Z1049⟩,⟨(R Z1869 u116 116),(R (R Z5553 u93 93) u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2877 u117 117),Z6516,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4071,Z7266,(R u71 Z332 71)⟩,⟨(R u120 Z1217 120),(R Z4957 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2095 57),(R Z5678 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6721 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z550,(R (R Z4391 u93 93) u109 109),(R Z7590 u28 28),Z550⟩,⟨Z1557,Z5216,Z1557,Z1557⟩,⟨Z2320,Z5855,Z2320,Z2320⟩,⟨Z3388,Z6813,Z3388,Z3388⟩⟩,⟨⟨Z811,(R (R Z4636 u109 109) u117 117),(R Z7792 u116 116),Z811⟩,⟨Z1746,(R Z5434 u107 107),Z1746,Z1746⟩,⟨Z2635,Z6184,Z2635,Z2635⟩,⟨Z3619,Z6895,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3868,Z7107,(R u20 Z160 20)⟩,⟨(R Z1102 u30 30),(R (R Z4841 u76 76) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u38 Z1927 38),(R (R Z5582 u93 93) u117 117),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u57 Z2944 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4108 u117 117),Z7331,(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z4979,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2162 u58 58),Z5707,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3205 126),Z6742,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4439 u109 109),Z7622,(R Z646 u93 93)⟩,⟨Z1589,(R Z5243 u117 117),Z1589,Z1589⟩,⟨(R Z2425 u48 48),(R Z5990 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3447,(R Z6837 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z859,Z4703,Z7824,Z859⟩,⟨Z1788,Z5467,Z1788,Z1788⟩,⟨Z2669,Z6252,Z2669,Z2669⟩,⟨Z3670,Z6920,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z6992 u28 28),(R u65 Z23 65)⟩,⟨Z958,(R (R Z4747 u76 76) u117 117),Z958,Z958⟩,⟨Z1827,Z5501,Z1827,Z1827⟩,⟨Z2744,Z6400,Z2744,Z2744⟩⟩,⟨⟨(R u38 Z262 38),(R Z3990 u76 76),Z7158,(R u38 Z262 38)⟩,⟨Z1129,(R (R (R Z4879 u76 76) u109 109) u117 117),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z5620 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6632,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z453,Z4235,Z7513,Z453⟩,⟨Z1389,Z5020,Z1389,Z1389⟩,⟨Z2242,(R Z5785 u117 117),Z2242,Z2242⟩,⟨(R Z3260 u128 128),Z6766,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z692 80),Z4506,Z7705,(R u80 Z692 80)⟩,⟨(R u80 Z1646 80),(R Z5283 u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2535 121),Z6052,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,(R Z6861 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,Z7041,(R u1 Z40 1)⟩,⟨(R u20 Z989 20),(R Z4803 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1848,(R Z5527 u93 93),Z1848,Z1848⟩,⟨Z2839,Z6464,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z319 71),(R Z4030 u76 76),Z7222,(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z4927,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u38 Z2031 38),Z5652,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u121 Z3048 121),(R Z6694 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z500,(R Z4354 u117 117),Z7552,Z500⟩,⟨(R Z1469 u30 30),(R Z5047 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2285 112),(R Z5816 u107 107),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3353,Z6799,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z746 71),(R Z4604 u107 107),(R Z7750 u28 28),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z5418 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2608 u116 116),Z6120,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3593,(R Z6881 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3837,Z7090,Z88⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4824 u76 76) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u38 Z1874 38),(R (R Z5560 u93 93) u109 109),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u120 Z2920 120),(R Z6534 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4082,(R Z7288 u116 116),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),(R Z4962 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2117 121),(R (R Z5683 u109 109) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6725,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4400 u93 93),(R Z7594 u28 28),(R Z570 u28 28)⟩,⟨Z1566,(R Z5223 u93 93),Z1566,Z1566⟩,⟨(R u62 (R u38 Z2356 38) 62),Z5862,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3417,Z6817,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z825 1),(R Z4646 u109 109),(R Z7801 u116 116),(R u1 Z825 1)⟩,⟨Z1758,(R Z5439 u117 117),Z1758,Z1758⟩,⟨Z2655,(R Z6196 u28 28),Z2655,Z2655⟩,⟨Z3644,(R Z6899 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3876,(R Z7126 u116 116),(R Z189 u76 76)⟩,⟨Z1106,(R Z4847 u76 76),Z1106,Z1106⟩,⟨(R u38 Z1933 38),(R Z5589 u107 107),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6572,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u1 Z389 1),Z4196,Z7372,(R u1 Z389 1)⟩,⟨Z1358,Z4989,Z1358,Z1358⟩,⟨Z2177,(R (R Z5757 u107 107) u117 117),Z2177,Z2177⟩,⟨(R u126 Z3209 126),(R Z6746 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z652,Z4451,Z7634,Z652⟩,⟨(R Z1601 u93 93),(R Z5250 u109 109),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6000,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3456,(R Z6842 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z4708,(R Z7830 u116 116),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1794,Z5472,Z1794,Z1794⟩,⟨(R u20 Z2676 20),Z6268,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3677,Z6947,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R Z6957 u116 116),(R u1 Z5 1)⟩,⟨Z897,Z4732,(R Z7849 u116 116),Z897⟩,⟨(R Z1816 u107 107),(R Z5479 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2687 u56 56),Z6292,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z194,Z3881,(R Z7134 u28 28),Z194⟩,⟨Z1114,(R Z4863 u76 76),Z1114,Z1114⟩,⟨(R u38 Z1946 38),Z5596,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u121 Z2954 121),Z6592,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4204,Z7489,(R u1 Z405 1)⟩,⟨(R Z1365 u28 28),Z4996,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2187,(R (R Z5764 u109 109) u117 117),Z2187,Z2187⟩,⟨Z3230,Z6753,Z3230,Z3230⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4474,(R Z7646 u28 28),(R (R Z676 u16 16) u30 30)⟩,⟨Z1606,Z5257,Z1606,Z1606⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6014,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3505,(R Z6847 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3753,(R (R Z6999 u28 28) u116 116),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R Z4772 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1832,(R Z5511 u93 93),Z1832,Z1832⟩,⟨(R u62 Z2781 62),Z6416,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z290,(R Z4004 u76 76),(R Z7178 u28 28),Z290⟩,⟨(R u7 Z1141 7),(R Z4892 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),(R (R Z5628 u109 109) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),(R Z6648 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,Z4252,(R Z7520 u116 116),Z484⟩,⟨Z1427,(R Z5027 u107 107),Z1427,Z1427⟩,⟨Z2251,(R (R Z5794 u107 107) u109 109),Z2251,Z2251⟩,⟨Z3322,Z6771,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),(R Z4560 u109 109),(R Z7734 u28 28),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5291 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u117 117),Z6068,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3564,(R Z6867 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,Z7047,(R u65 Z62 65)⟩,⟨Z1030,(R (R Z4809 u76 76) u117 117),Z1030,Z1030⟩,⟨Z1857,(R (R Z5543 u93 93) u109 109),Z1857,Z1857⟩,⟨(R u120 Z2856 120),Z6484,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4042 u76 76),Z7244,(R u71 Z325 71)⟩,⟨Z1177,(R Z4933 u117 117),Z1177,Z1177⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z5668 u117 117),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨Z3079,Z6713,Z3079,Z3079⟩⟩,⟨⟨Z531,(R Z4375 u93 93),Z7569,Z531⟩,⟨(R u126 Z1542 126),Z5056,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2306,(R (R Z5828 u109 109) u117 117),Z2306,Z2306⟩,⟨Z3376,Z6806,Z3376,Z3376⟩⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R Z4619 u107 107),(R (R Z7757 u28 28) u116 116),(R u112 (R u80 Z788 80) 112)⟩,⟨(R u38 Z1723 38),(R Z5425 u93 93),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2618,Z6136,Z2618,Z2618⟩,⟨Z3609,Z6888,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,(R Z7097 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1080,(R (R Z4830 u76 76) u109 109),Z1080,Z1080⟩,⟨Z1897,(R Z5572 u93 93),Z1897,Z1897⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z6548 u28 28),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4091 u109 109),Z7321,(R u71 Z361 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z4969 u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2143,Z5696,Z2143,Z2143⟩,⟨(R u62 Z3181 62),Z6734,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z606,(R (R Z4407 u93 93) u117 117),Z7605,Z606⟩,⟨Z1577,(R Z5233 u93 93),Z1577,Z1577⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5960,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3428,Z6823,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z845 65),(R Z4679 u117 117),(R Z7810 u116 116),(R u65 Z845 65)⟩,⟨(R Z1763 u102 102),Z5448,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2660 u116 116),Z6216,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3653,Z6906,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,Z6964,(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R Z4738 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,(R Z5486 u109 109),Z1820,Z1820⟩,⟨Z2731,(R Z6362 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3939 u107 107),Z7146,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R (R (R Z4868 u76 76) u107 107) u109 109),Z1121,Z1121⟩,⟨Z1977,Z5611,Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z6602,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4219 u107 107),Z7495,(R u65 Z422 65)⟩,⟨Z1373,Z5001,Z1373,Z1373⟩,⟨Z2198,(R Z5775 u117 117),Z2198,Z2198⟩,⟨(R Z3234 u64 64),Z6758,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4484 u109 109),(R Z7671 u116 116),(R u80 Z680 80)⟩,⟨Z1634,Z5272,Z1634,Z1634⟩,⟨(R u112 (R u80 Z2495 80) 112),Z6028,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3521,(R Z6854 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7023,(R u65 Z32 65)⟩,⟨(R u20 Z974 20),(R Z4778 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1836,(R (R Z5517 u93 93) u117 117),Z1836,Z1836⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6436,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4014 u76 76) u107 107),Z7202,(R Z297 u102 102)⟩,⟨(R u7 Z1148 7),(R Z4897 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z5639 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3030 57),Z6664,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4332,(R (R Z7529 u28 28) u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5032 u109 109) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2258,(R Z5805 u107 107),Z2258,Z2258⟩,⟨Z3328,Z6776,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z725 7),(R Z4575 u117 117),(R Z7740 u28 28),(R u7 Z725 7)⟩,⟨(R u1 Z1678 1),Z5302,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2582 u58 58),Z6092,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3570,Z6871,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3809,Z7082,(R u65 Z66 65)⟩,⟨Z1044,(R (R Z4814 u76 76) u93 93),Z1044,Z1044⟩,⟨Z1866,(R Z5549 u93 93),Z1866,Z1866⟩,⟨(R u120 Z2860 120),Z6500,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4064,(R (R Z7255 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R u20 Z1199 20),Z4953,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2083,(R Z5674 u107 107),Z2083,Z2083⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6718,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4387 u93 93) u107 107),(R Z7586 u116 116),(R (R Z544 u76 76) u107 107)⟩,⟨Z1554,Z5212,Z1554,Z1554⟩,⟨Z2316,(R (R Z5834 u109 109) u117 117),Z2316,Z2316⟩,⟨Z3384,Z6810,Z3384,Z3384⟩⟩,⟨⟨(R u112 (R u80 Z800 80) 112),(R Z4631 u109 109),(R (R Z7764 u28 28) u116 116),(R u112 (R u80 Z800 80) 112)⟩,⟨Z1736,(R Z5430 u93 93),Z1736,Z1736⟩,⟨Z2629,Z6168,Z2629,Z2629⟩,⟨Z3614,Z6892,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z7102,Z141⟩,⟨(R Z1098 u30 30),(R Z4837 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5577 u93 93) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2941 57),(R Z6556 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4103,Z7326,(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z4975 u93 93) u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2159 u58 58),Z5701,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3198 126),Z6739,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z621,(R Z4418 u93 93),Z7613,Z621⟩,⟨Z1585,(R Z5239 u109 109),Z1585,Z1585⟩,⟨Z2413,Z5980,Z2413,Z2413⟩,⟨Z3441,Z6832,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z853 65),Z4692,(R Z7821 u116 116),(R u65 Z853 65)⟩,⟨Z1779,Z5453,Z1779,Z1779⟩,⟨(R Z2664 u116 116),Z6240,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3665,Z6912,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,Z6978,(R u65 Z20 65)⟩,⟨Z917,(R (R Z4743 u76 76) u109 109),Z917,Z917⟩,⟨Z1824,Z5497,Z1824,Z1824⟩,⟨Z2740,Z6380,Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3976 u76 76),Z7154,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1126,(R (R Z4874 u76 76) u107 107),Z1126,Z1126⟩,⟨(R u7 Z1987 7),Z5616,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6620,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,Z4230,Z7506,Z436⟩,⟨Z1381,Z5016,Z1381,Z1381⟩,⟨Z2212,Z5781,Z2212,Z2212⟩,⟨Z3257,(R Z6762 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u80 Z689 80),Z4495,(R Z7693 u28 28),(R u80 Z689 80)⟩,⟨(R u80 Z1640 80),(R Z5279 u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2509 57),Z6040,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,Z6858,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,Z7037,(R u1 Z37 1)⟩,⟨(R u20 Z982 20),(R (R Z4799 u76 76) u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1842,(R (R Z5523 u93 93) u107 107),Z1842,Z1842⟩,⟨Z2836,Z6452,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4020 u76 76) u109 109),(R Z7217 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),Z4922,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z5645,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),(R Z6684 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z496,Z4347,Z7546,Z496⟩,⟨Z1459,(R Z5043 u117 117),Z1459,Z1459⟩,⟨(R u112 Z2279 112),(R Z5810 u107 107),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3341,Z6795,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4600 u107 107),(R (R Z7746 u28 28) u116 116),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1695 65),(R Z5308 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,Z6108,Z2596,Z2596⟩,⟨Z3579,(R Z6876 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,Z7086,(R u65 Z70 65)⟩,⟨Z1050,(R (R Z4820 u76 76) u93 93),Z1050,Z1050⟩,⟨(R Z1870 u116 116),(R (R (R Z5555 u93 93) u107 107) u117 117),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 Z2907 120),Z6524,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4072,Z7267,(R u71 Z333 71)⟩,⟨(R u120 Z1223 120),(R Z4958 u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2097 57),(R Z5679 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3120 u128 128),Z6722,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z555,(R (R Z4392 u93 93) u109 109),(R Z7591 u28 28),Z555⟩,⟨Z1560,Z5217,Z1560,Z1560⟩,⟨Z2321,Z5856,Z2321,Z2321⟩,⟨Z3390,Z6814,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),(R Z4643 u109 109),Z7798,(R u1 Z814 1)⟩,⟨Z1752,(R Z5435 u109 109),Z1752,Z1752⟩,⟨Z2637,Z6188,Z2637,Z2637⟩,⟨Z3620,Z6896,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3873,(R Z7118 u28 28),(R u20 Z161 20)⟩,⟨Z1103,(R Z4843 u76 76),Z1103,Z1103⟩,⟨(R u38 Z1928 38),(R (R Z5583 u93 93) u117 117),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z2945 57),(R (R Z6564 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4116,(R Z7333 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1341,(R Z4982 u107 107),Z1341,Z1341⟩,⟨Z2166,(R (R Z5753 u107 107) u109 109),Z2166,Z2166⟩,⟨(R u126 Z3206 126),Z6743,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4440 u109 109),Z7623,(R (R Z649 u93 93) u109 109)⟩,⟨Z1597,Z5245,Z1597,Z1597⟩,⟨Z2427,(R Z5992 u28 28),Z2427,Z2427⟩,⟨Z3449,(R Z6839 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z864,Z4704,(R Z7825 u116 116),Z864⟩,⟨Z1789,Z5468,Z1789,Z1789⟩,⟨(R u20 Z2670 20),(R Z6256 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3672,Z6921,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R Z6993 u28 28),(R u65 Z24 65)⟩,⟨Z961,(R Z4749 u76 76),Z961,Z961⟩,⟨Z1828,Z5502,Z1828,Z1828⟩,⟨Z2745,Z6404,Z2745,Z2745⟩⟩,⟨⟨(R u38 Z265 38),(R Z3992 u76 76),(R Z7165 u116 116),(R u38 Z265 38)⟩,⟨(R u7 Z1132 7),(R (R Z4881 u76 76) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6636,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4239 u117 117),Z7515,(R u26 Z456 26)⟩,⟨Z1390,(R (R Z5021 u107 107) u109 109),Z1390,Z1390⟩,⟨Z2244,Z5788,Z2244,Z2244⟩,⟨(R Z3261 u128 128),Z6767,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 Z693 80),Z4508,Z7708,(R u80 Z693 80)⟩,⟨(R u80 Z1649 80),(R Z5286 u109 109),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2541 121),Z6056,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3533,Z6863,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,Z7042,(R u1 Z41 1)⟩,⟨(R (R u20 Z991 20) u28 28),(R (R Z4804 u76 76) u107 107),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z1849,(R (R Z5528 u93 93) u117 117),Z1849,Z1849⟩,⟨Z2842,Z6468,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z320 71),(R Z4031 u76 76),Z7223,(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R Z4928 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5663 u107 107),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z3055 121),Z6700,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z503,(R Z4356 u117 117),(R Z7559 u116 116),Z503⟩,⟨(R Z1470 u30 30),Z5049,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5823 u109 109),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3355,Z6800,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4607 u107 107) u117 117),(R Z7751 u28 28),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R Z5419 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u116 116),Z6124,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3594,(R Z6883 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3839,Z7091,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4825 u76 76) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u38 Z1876 38),(R (R Z5561 u93 93) u109 109),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z6536 u28 28),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4083,Z7308,(R u7 Z338 7)⟩,⟨Z1235,Z4964,Z1235,Z1235⟩,⟨(R u121 Z2119 121),(R Z5685 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6726,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4402 u93 93),(R (R Z7595 u28 28) u116 116),(R (R Z572 u16 16) u28 28)⟩,⟨Z1568,(R (R Z5227 u93 93) u109 109),Z1568,Z1568⟩,⟨(R u62 Z2358 62),(R Z5864 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3422,Z6818,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z828 1),(R Z4647 u109 109),Z7803,(R u1 Z828 1)⟩,⟨(R Z1759 u102 102),Z5441,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2656,Z6200,Z2656,Z2656⟩,⟨Z3645,Z6900,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3877,(R Z7129 u28 28),(R Z190 u84 84)⟩,⟨Z1107,(R Z4848 u76 76),Z1107,Z1107⟩,⟨(R u38 Z1935 38),(R Z5590 u109 109),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u121 Z2949 121),Z6576,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4197 u93 93),(R Z7375 u116 116),(R u1 Z392 1)⟩,⟨Z1359,Z4990,Z1359,Z1359⟩,⟨Z2180,(R Z5759 u107 107),Z2180,Z2180⟩,⟨(R (R u126 Z3210 126) u128 128),Z6748,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z657,Z4452,Z7636,Z657⟩,⟨(R Z1602 u93 93),Z5252,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u112 Z2481 112),Z6002,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3458,(R Z6843 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u20 Z877 20),(R Z4715 u117 117),(R Z7832 u116 116),(R u20 Z877 20)⟩,⟨Z1797,(R (R Z5473 u107 107) u109 109),Z1797,Z1797⟩,⟨Z2680,Z6272,Z2680,Z2680⟩,⟨Z3689,Z6948,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,Z6959,(R u1 Z6 1)⟩,⟨Z909,(R Z4734 u76 76),Z909,Z909⟩,⟨(R Z1817 u107 107),(R Z5480 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2722,Z6352,Z2722,Z2722⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R (R Z7135 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,(R (R Z4864 u76 76) u117 117),Z1116,Z1116⟩,⟨(R u38 Z1948 38),Z5597,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u121 Z2955 121),(R Z6594 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4206,Z7490,(R u65 Z415 65)⟩,⟨Z1368,Z4997,Z1368,Z1368⟩,⟨Z2188,(R Z5766 u109 109),Z2188,Z2188⟩,⟨Z3231,(R Z6754 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z677 u30 30),Z4476,(R (R Z7650 u28 28) u116 116),(R Z677 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5268 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6016,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3509,Z6848,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,Z7010,(R u65 Z29 65)⟩,⟨Z969,(R Z4774 u76 76),Z969,Z969⟩,⟨Z1833,(R (R Z5512 u93 93) u107 107),Z1833,Z1833⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6424,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨Z294,(R Z4010 u76 76),Z7179,Z294⟩,⟨(R u7 Z1143 7),(R Z4893 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),(R Z5630 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),Z6652,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4316 u93 93),(R Z7522 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5028 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2252,(R (R Z5795 u107 107) u109 109),Z2252,Z2252⟩,⟨Z3323,Z6773,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),Z4567,(R Z7735 u28 28),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),Z5298,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,Z6076,Z2560,Z2560⟩,⟨Z3566,Z6868,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,Z7049,(R u65 Z63 65)⟩,⟨Z1032,(R Z4811 u76 76),Z1032,Z1032⟩,⟨Z1859,(R Z5545 u93 93),Z1859,Z1859⟩,⟨(R u120 Z2857 120),(R Z6488 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4046 u76 76),(R Z7250 u28 28),(R u71 Z326 71)⟩,⟨Z1182,Z4935,Z1182,Z1182⟩,⟨(R u112 Z2074 112),Z5670,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6714,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4376 u93 93),(R Z7578 u28 28),(R Z540 u76 76)⟩,⟨(R u126 Z1546 126),(R Z5208 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2308,(R Z5830 u109 109),Z2308,Z2308⟩,⟨Z3378,Z6807,Z3378,Z3378⟩⟩,⟨⟨(R u112 (R u80 Z794 80) 112),(R Z4627 u109 109),(R Z7759 u28 28),(R u112 (R u80 Z794 80) 112)⟩,⟨(R u38 Z1724 38),(R Z5426 u93 93),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2619,Z6144,Z2619,Z2619⟩,⟨Z3610,Z6889,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,Z7099,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z4832 u76 76),Z1082,Z1082⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5573 u93 93) u117 117),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z2938 57),(R Z6550 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4092 u109 109),(R Z7322 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1248 57),(R (R Z4970 u93 93) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2149,Z5697,Z2149,Z2149⟩,⟨(R u62 Z3191 62),Z6735,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z609,(R (R Z4408 u93 93) u117 117),Z7607,Z609⟩,⟨Z1578,(R Z5234 u93 93),Z1578,Z1578⟩,⟨(R u126 (R u112 Z2390 112) 126),Z5964,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3430,Z6826,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z847 65),Z4687,Z7812,(R u65 Z847 65)⟩,⟨(R Z1764 u102 102),Z5449,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2661 u116 116),Z6224,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3656,(R Z6907 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,Z6965,(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4739 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1821,(R Z5487 u109 109),Z1821,Z1821⟩,⟨Z2732,(R Z6364 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3955,Z7147,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1123,(R (R Z4870 u76 76) u107 107),Z1123,Z1123⟩,⟨(R u7 Z1981 7),Z5612,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),Z6604,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4220 u107 107),Z7497,(R u65 Z424 65)⟩,⟨Z1375,(R Z5012 u107 107),Z1375,Z1375⟩,⟨Z2207,Z5777,Z2207,Z2207⟩,⟨Z3254,Z6759,Z3254,Z3254⟩⟩,⟨⟨(R u80 Z681 80),Z4490,(R Z7676 u116 116),(R u80 Z681 80)⟩,⟨(R u80 Z1635 80),(R Z5273 u117 117),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6030,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3522,Z6855,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R Z7025 u116 116),(R u65 Z33 65)⟩,⟨(R u20 Z976 20),(R Z4779 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1837,(R Z5519 u93 93),Z1837,Z1837⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6440,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4016 u76 76) u107 107),Z7203,(R Z298 u102 102)⟩,⟨(R u7 Z1149 7),(R (R Z4899 u76 76) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z5641,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3031 57),(R Z6668 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4334 u107 107),(R Z7530 u28 28),(R Z491 u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5034 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2262,(R Z5806 u107 107),Z2262,Z2262⟩,⟨Z3333,(R Z6777 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4589 u107 107) u109 109),(R Z7741 u28 28),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1689 65),(R Z5303 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u58 58),(R Z6096 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3572,(R Z6872 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,Z7083,(R u65 Z67 65)⟩,⟨Z1046,(R (R Z4816 u76 76) u93 93),Z1046,Z1046⟩,⟨(R Z1867 u116 116),(R Z5550 u93 93),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2868,Z6508,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z330 71),(R Z4067 u93 93),(R Z7256 u28 28),(R u71 Z330 71)⟩,⟨(R Z1206 u56 56),Z4954,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2086 57),(R Z5675 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3107,Z6719,Z3107,Z3107⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4388 u93 93) u107 107),(R Z7588 u28 28),(R Z545 u107 107)⟩,⟨Z1555,(R Z5213 u107 107),Z1555,Z1555⟩,⟨Z2318,(R Z5837 u109 109),Z2318,Z2318⟩,⟨Z3385,Z6811,Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u80 Z804 80) 112),(R Z4632 u109 109),(R (R Z7768 u28 28) u116 116),(R u112 (R u80 Z804 80) 112)⟩,⟨Z1740,Z5431,Z1740,Z1740⟩,⟨Z2632,Z6172,Z2632,Z2632⟩,⟨Z3615,Z6893,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3864,Z7103,(R u20 Z155 20)⟩,⟨(R Z1100 u30 30),(R Z4839 u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u38 Z1925 38),(R Z5579 u93 93),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z2942 57),(R Z6558 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4104,Z7327,(R u71 Z366 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z4977 u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2160 u58 58),(R Z5703 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3199 126),Z6740,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z623,(R Z4420 u93 93),Z7614,Z623⟩,⟨Z1586,Z5241,Z1586,Z1586⟩,⟨Z2415,Z5984,Z2415,Z2415⟩,⟨Z3443,Z6833,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z854 65),(R Z4695 u117 117),Z7822,(R u65 Z854 65)⟩,⟨Z1782,(R Z5464 u107 107),Z1782,Z1782⟩,⟨Z2665,Z6244,Z2665,Z2665⟩,⟨Z3666,Z6918,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,Z6986,(R u65 Z21 65)⟩,⟨(R u20 Z926 20),(R Z4745 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1825,Z5498,Z1825,Z1825⟩,⟨Z2741,Z6384,Z2741,Z2741⟩⟩,⟨⟨Z247,(R Z3983 u76 76),Z7155,Z247⟩,⟨Z1127,(R (R Z4875 u76 76) u107 107),Z1127,Z1127⟩,⟨(R u7 Z1990 7),(R (R Z5617 u107 107) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z6622 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,Z4231,Z7508,Z440⟩,⟨Z1384,(R Z5017 u117 117),Z1384,Z1384⟩,⟨Z2214,Z5782,Z2214,Z2214⟩,⟨(R Z3258 u128 128),Z6763,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 Z690 80),(R Z4499 u117 117),(R (R Z7695 u28 28) u116 116),(R u80 Z690 80)⟩,⟨Z1643,(R Z5280 u107 107),Z1643,Z1643⟩,⟨(R u57 Z2512 57),Z6047,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,Z6859,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,Z7039,(R u1 Z38 1)⟩,⟨(R u20 Z983 20),(R Z4800 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1845,(R (R Z5524 u93 93) u109 109),Z1845,Z1845⟩,⟨Z2837,(R Z6456 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z317 7),(R Z4027 u76 76),Z7218,(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z4923 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2024,(R Z5648 u117 117),Z2024,Z2024⟩,⟨(R u121 Z3045 121),Z6688,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z497,Z4351,Z7548,Z497⟩,⟨Z1461,Z5045,Z1461,Z1461⟩,⟨(R u112 Z2280 112),(R (R Z5812 u107 107) u117 117),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3351,(R Z6796 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z742 71),(R Z4602 u107 107),(R Z7748 u28 28),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R Z5309 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z6114,Z2605,Z2605⟩,⟨Z3589,Z6878,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,Z7087,(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),(R (R Z4821 u76 76) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1871,(R (R Z5557 u93 93) u107 107),Z1871,Z1871⟩,⟨(R u120 Z2908 120),(R Z6528 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z334,Z4074,Z7278,Z334⟩,⟨(R u120 Z1224 120),Z4960,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2100 57),(R Z5681 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6723,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z561,(R Z4397 u93 93),(R Z7592 u28 28),Z561⟩,⟨Z1563,(R Z5218 u117 117),Z1563,Z1563⟩,⟨Z2348,(R Z5858 u117 117),Z2348,Z2348⟩,⟨Z3412,Z6815,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z817 1),(R Z4644 u109 109),Z7799,(R u1 Z817 1)⟩,⟨Z1753,Z5437,Z1753,Z1753⟩,⟨Z2651,Z6192,Z2651,Z2651⟩,⟨Z3633,Z6897,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z163,Z3874,Z7121,Z163⟩,⟨Z1104,(R Z4844 u76 76),Z1104,Z1104⟩,⟨(R u38 Z1929 38),(R Z5586 u93 93),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z2946 57),(R Z6568 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4119,(R Z7355 u28 28),(R u71 Z370 71)⟩,⟨Z1352,Z4985,Z1352,Z1352⟩,⟨Z2171,(R Z5755 u107 107),Z2171,Z2171⟩,⟨(R u126 Z3207 126),Z6744,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4447,(R Z7628 u116 116),(R (R Z650 u93 93) u109 109)⟩,⟨Z1598,Z5248,Z1598,Z1598⟩,⟨(R u112 Z2435 112),Z5996,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3451,(R Z6840 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z4706,Z7827,(R u26 (R u20 Z866 20) 26)⟩,⟨Z1790,(R Z5469 u117 117),Z1790,Z1790⟩,⟨Z2674,Z6260,Z2674,Z2674⟩,⟨Z3674,(R Z6922 u28 28),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R Z6994 u28 28),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R Z4750 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1829,(R Z5505 u117 117),Z1829,Z1829⟩,⟨Z2772,Z6408,Z2772,Z2772⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z3995 u76 76) u93 93),(R Z7168 u116 116),(R u38 Z267 38)⟩,⟨(R u7 Z1135 7),(R (R Z4882 u76 76) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z5623 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6638,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4240 u117 117),Z7516,(R u26 Z459 26)⟩,⟨Z1391,(R Z5023 u107 107),Z1391,Z1391⟩,⟨Z2245,(R (R Z5790 u107 107) u109 109),Z2245,Z2245⟩,⟨Z3263,Z6768,Z3263,Z3263⟩⟩,⟨⟨Z703,(R Z4554 u107 107),Z7714,Z703⟩,⟨(R Z1654 u128 128),(R Z5287 u109 109),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2542 121),Z6060,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,Z6864,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R Z7043 u28 28),(R u1 Z43 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z4805 u76 76) u109 109),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1851,(R Z5530 u93 93),Z1851,Z1851⟩,⟨(R Z2848 u56 56),Z6472,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4032 u76 76),(R Z7225 u116 116),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z4929 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u112 Z2061 112),(R Z5664 u109 109),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z3057 121),(R Z6704 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z514,Z4364,(R Z7562 u116 116),Z514⟩,⟨(R Z1471 u30 30),Z5050,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2297,(R (R Z5824 u109 109) u117 117),Z2297,Z2297⟩,⟨Z3359,Z6802,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z749 71),(R Z4614 u107 107),(R (R Z7752 u28 28) u116 116),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z5421 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,Z6128,Z2611,Z2611⟩,⟨Z3595,Z6884,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3841,(R Z7093 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z4826 u76 76),Z1076,Z1076⟩,⟨(R u38 Z1879 38),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6538 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4084,Z7309,(R u7 Z340 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z4965,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5686 u109 109),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6728,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z599,(R Z4403 u93 93),(R Z7596 u28 28),Z599⟩,⟨Z1569,(R Z5229 u93 93),Z1569,Z1569⟩,⟨(R u62 (R u38 Z2365 38) 62),Z5868,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3424,(R Z6819 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z830 1),(R Z4648 u109 109),(R Z7806 u116 116),(R u1 Z830 1)⟩,⟨(R Z1760 u102 102),Z5444,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2657,Z6204,Z2657,Z2657⟩,⟨Z3647,Z6903,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3878,(R Z7130 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1108,(R (R Z4859 u76 76) u107 107),Z1108,Z1108⟩,⟨(R u38 Z1937 38),Z5592,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2950 121),Z6580,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4199 u93 93),Z7379,(R u1 Z396 1)⟩,⟨Z1360,Z4992,Z1360,Z1360⟩,⟨Z2183,(R Z5760 u107 107),Z2183,Z2183⟩,⟨Z3211,Z6750,Z3211,Z3211⟩⟩,⟨⟨Z661,(R Z4455 u117 117),Z7637,Z661⟩,⟨(R Z1603 u93 93),Z5253,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u112 Z2482 112),Z6004,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3500,(R Z6844 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z4716 u117 117),(R Z7835 u116 116),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1813 u107 107),(R Z5475 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u20 Z2681 20),Z6276,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3691,(R Z6949 u28 28),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3712,(R Z6961 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4736 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,(R Z5482 u109 109),Z1818,Z1818⟩,⟨Z2723,Z6356,Z2723,Z2723⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,Z7141,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z4866 u76 76),Z1118,Z1118⟩,⟨(R u38 Z1949 38),(R Z5608 u107 107),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u121 Z2956 121),(R Z6596 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4208,(R Z7491 u28 28),(R u65 Z418 65)⟩,⟨Z1369,(R Z4998 u117 117),Z1369,Z1369⟩,⟨Z2194,(R Z5767 u109 109),Z2194,Z2194⟩,⟨(R Z3232 u64 64),Z6756,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4478 u107 107),Z7654,(R (R Z678 u16 16) u30 30)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5269 u109 109),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u112 Z2491 112),Z6020,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3512,Z6849,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7018,(R u65 Z30 65)⟩,⟨(R u20 Z971 20),(R (R Z4775 u76 76) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1834,(R (R Z5513 u93 93) u109 109),Z1834,Z1834⟩,⟨(R u62 Z2790 62),Z6428,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4011 u76 76),Z7185,(R Z295 u102 102)⟩,⟨(R u7 Z1145 7),(R (R Z4894 u76 76) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),(R Z5631 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),Z6656,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4322,(R Z7525 u28 28),(R Z488 u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5030 u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2256,(R Z5802 u107 107),Z2256,Z2256⟩,⟨Z3325,Z6774,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z722 7),Z4570,(R Z7736 u28 28),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z5299 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z6080,Z2576,Z2576⟩,⟨Z3568,Z6869,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,(R Z7051 u116 116),(R u65 Z64 65)⟩,⟨Z1038,(R Z4812 u76 76),Z1038,Z1038⟩,⟨Z1862,(R Z5546 u93 93),Z1862,Z1862⟩,⟨(R u120 Z2858 120),Z6492,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4055,(R Z7252 u28 28),(R u71 Z327 71)⟩,⟨(R u20 Z1193 20),Z4936,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u120 Z2075 120),Z5671,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6715,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4383 u93 93),Z7581,(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5209,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2310,(R Z5831 u109 109),Z2310,Z2310⟩,⟨Z3380,(R Z6808 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z798 80),(R Z4628 u109 109),(R Z7760 u28 28),(R u80 Z798 80)⟩,⟨Z1726,(R (R Z5427 u93 93) u117 117),Z1726,Z1726⟩,⟨Z2620,Z6148,Z2620,Z2620⟩,⟨Z3611,Z6890,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,Z7100,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1086,(R (R Z4834 u76 76) u117 117),Z1086,Z1086⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5575 u93 93),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2939 57),(R Z6552 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4099,Z7323,(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R (R Z4971 u93 93) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,(R Z5698 u117 117),Z2151,Z2151⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6737,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z615,(R Z4415 u93 93),Z7608,Z615⟩,⟨Z1579,Z5235,Z1579,Z1579⟩,⟨(R u126 Z2393 126),Z5968,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3433,(R Z6829 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z849 65),Z4688,(R Z7813 u116 116),(R u65 Z849 65)⟩,⟨Z1765,(R Z5450 u117 117),Z1765,Z1765⟩,⟨(R Z2662 u116 116),(R Z6228 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3658,Z6909,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,Z6971,(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R Z4741 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨Z2735,Z6368,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3974 u76 76),Z7148,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1124,(R (R Z4871 u76 76) u107 107),Z1124,Z1124⟩,⟨(R u7 Z1984 7),(R Z5613 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),Z6608,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4223 u109 109),(R Z7499 u116 116),(R u65 Z427 65)⟩,⟨Z1376,(R Z5013 u109 109),Z1376,Z1376⟩,⟨Z2209,Z5778,Z2209,Z2209⟩,⟨Z3255,Z6760,Z3255,Z3255⟩⟩,⟨⟨Z683,Z4492,(R Z7683 u116 116),Z683⟩,⟨Z1637,Z5275,Z1637,Z1637⟩,⟨(R (R u112 Z2501 112) u128 128),Z6032,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3524,Z6856,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,Z7026,(R u65 Z34 65)⟩,⟨(R u20 Z977 20),(R (R Z4780 u76 76) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1838,(R Z5520 u93 93),Z1838,Z1838⟩,⟨(R u126 Z2816 126),(R Z6444 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4017 u76 76) u109 109),Z7204,(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R (R Z4900 u76 76) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z5642,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),Z6672,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4336 u107 107),Z7540,(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5035 u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2264 u48 48),(R (R Z5807 u107 107) u117 117),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3337,Z6793,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4590 u107 107) u109 109),(R Z7742 u28 28),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1692 65),Z5305,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2585 u58 58),Z6100,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3574,Z6874,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,Z7084,(R u65 Z68 65)⟩,⟨Z1047,(R (R (R Z4817 u76 76) u93 93) u107 107),Z1047,Z1047⟩,⟨(R Z1868 u116 116),(R (R (R Z5551 u93 93) u107 107) u109 109),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2869,Z6512,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z331 71),(R Z4068 u93 93),Z7262,(R u71 Z331 71)⟩,⟨(R u120 Z1212 120),Z4956,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2089 57),(R (R Z5676 u107 107) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6720,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z548,(R (R Z4390 u93 93) u109 109),(R Z7589 u28 28),Z548⟩,⟨Z1556,(R Z5214 u109 109),Z1556,Z1556⟩,⟨Z2319,(R Z5853 u117 117),Z2319,Z2319⟩,⟨Z3386,Z6812,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4635 u109 109) u117 117),Z7770,(R u80 (R Z805 u76 76) 80)⟩,⟨Z1741,Z5433,Z1741,Z1741⟩,⟨Z2634,Z6180,Z2634,Z2634⟩,⟨Z3616,Z6894,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3866,(R Z7105 u116 116),(R u20 Z158 20)⟩,⟨(R Z1101 u30 30),(R (R Z4840 u76 76) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z1926 38),(R Z5580 u93 93),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u57 Z2943 57),(R Z6560 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4107 u117 117),Z7328,(R u71 Z367 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z4978 u93 93),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2161 u58 58),(R Z5704 u117 117),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3204 126),Z6741,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z625,Z4431,(R Z7616 u116 116),Z625⟩,⟨Z1588,Z5242,Z1588,Z1588⟩,⟨(R Z2423 u48 48),Z5988,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3446,Z6835,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z856 65),(R Z4696 u117 117),Z7823,(R u65 Z856 65)⟩,⟨Z1787,(R Z5465 u109 109),Z1787,Z1787⟩,⟨Z2668,Z6248,Z2668,Z2668⟩,⟨Z3668,Z6919,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z6988,(R u65 Z22 65)⟩,⟨Z943,(R Z4746 u76 76),Z943,Z943⟩,⟨Z1826,(R Z5499 u117 117),Z1826,Z1826⟩,⟨Z2743,Z6392,Z2743,Z2743⟩⟩,⟨⟨Z261,(R Z3984 u76 76),(R Z7156 u116 116),Z261⟩,⟨Z1128,(R (R Z4877 u76 76) u109 109),Z1128,Z1128⟩,⟨(R u7 Z1992 7),(R Z5619 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),Z6628,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u26 Z452 26),Z4232,(R Z7512 u28 28),(R u26 Z452 26)⟩,⟨Z1388,Z5019,Z1388,Z1388⟩,⟨Z2215,(R Z5784 u117 117),Z2215,Z2215⟩,⟨(R Z3259 u128 128),Z6765,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4500 u117 117),(R Z7696 u28 28),(R u80 Z691 80)⟩,⟨(R u80 Z1644 80),(R (R Z5281 u107 107) u117 117),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u57 Z2518 57),Z6048,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,Z6860,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,Z7040,(R u1 Z39 1)⟩,⟨(R u20 Z986 20),(R Z4801 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1846,(R Z5526 u93 93),Z1846,Z1846⟩,⟨Z2838,Z6460,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z318 71),(R Z4028 u76 76),Z7219,(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z4925,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R Z5649 u117 117),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6692,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z499,Z4352,(R Z7550 u116 116),Z499⟩,⟨Z1464,Z5046,Z1464,Z1464⟩,⟨Z2282,(R (R Z5813 u107 107) u117 117),Z2282,Z2282⟩,⟨Z3352,Z6797,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z745 71),(R Z4603 u107 107),(R Z7749 u28 28),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z5312,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u116 116),Z6116,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3591,(R Z6879 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z87,Z3835,Z7088,Z87⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z4822 u76 76) u93 93) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u38 Z1873 38),(R (R Z5558 u93 93) u107 107),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 Z2914 120),Z6532,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4076,(R Z7285 u116 116),(R u7 Z335 7)⟩,⟨(R u120 Z1228 120),Z4961,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2102 57),(R Z5682 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3124,Z6724,Z3124,Z3124⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R Z4399 u93 93),(R Z7593 u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z1564,Z5221,Z1564,Z1564⟩,⟨(R u62 Z2354 62),(R Z5859 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3413,(R Z6816 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z823 1),(R Z4645 u109 109),Z7800,(R u1 Z823 1)⟩,⟨Z1754,Z5438,Z1754,Z1754⟩,⟨Z2652,(R Z6194 u28 28),Z2652,Z2652⟩,⟨Z3642,Z6898,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3875,Z7124,(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,(R (R Z4845 u76 76) u117 117),Z1105,Z1105⟩,⟨(R u38 Z1931 38),Z5588,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z2947 57),Z6570,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,Z4120,Z7367,Z387⟩,⟨Z1353,(R Z4987 u117 117),Z1353,Z1353⟩,⟨Z2173,(R Z5756 u107 107),Z2173,Z2173⟩,⟨(R u126 Z3208 126),Z6745,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4448,(R Z7633 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1600 u93 93),(R Z5249 u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u112 Z2437 112),Z5998,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3454,(R Z6841 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u26 Z873 26),Z4707,(R Z7828 u116 116),(R u26 Z873 26)⟩,⟨Z1791,Z5471,Z1791,Z1791⟩,⟨(R u20 Z2675 20),Z6264,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3675,Z6926,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R Z6995 u28 28),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z4769 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1830,Z5508,Z1830,Z1830⟩,⟨(R u62 Z2777 62),(R Z6410 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z268,(R (R Z3996 u76 76) u93 93),(R Z7170 u116 116),Z268⟩,⟨(R u7 Z1137 7),(R Z4889 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5626 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z6644,Z3018,Z3018⟩⟩,⟨⟨Z462,Z4248,Z7517,Z462⟩,⟨Z1392,(R Z5024 u107 107),Z1392,Z1392⟩,⟨Z2246,(R (R Z5791 u107 107) u109 109),Z2246,Z2246⟩,⟨Z3319,(R Z6769 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z705,(R Z4555 u107 107),(R Z7716 u116 116),Z705⟩,⟨Z1659,(R (R Z5288 u109 109) u117 117),Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z6062 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,Z6865,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,Z7044,(R u1 Z44 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4807 u76 76),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1853,(R Z5531 u93 93),Z1853,Z1853⟩,⟨(R Z2850 u56 56),Z6476,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4035 u76 76) u117 117),Z7227,(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z4931,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2062 120),Z5666,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3059 121),Z6708,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z515,(R Z4372 u93 93),Z7567,Z515⟩,⟨(R Z1472 u30 30),(R Z5052 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2299,(R Z5826 u109 109),Z2299,Z2299⟩,⟨Z3372,Z6803,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z751 71),(R Z4615 u107 107),(R Z7753 u28 28),(R u71 Z751 71)⟩,⟨Z1712,(R (R Z5422 u93 93) u107 107),Z1712,Z1712⟩,⟨(R Z2612 u116 116),(R Z6130 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3596,Z6885,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,Z7095,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z4828 u76 76),Z1077,Z1077⟩,⟨Z1885,(R (R Z5564 u93 93) u109 109),Z1885,Z1885⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6542 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4087 u107 107),Z7314,(R u7 Z341 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z4966 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2136,Z5693,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6729 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z602,(R Z4404 u93 93),Z7598,Z602⟩,⟨Z1571,(R Z5230 u93 93),Z1571,Z1571⟩,⟨(R u62 Z2367 62),(R Z5871 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3425,Z6820,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),Z4675,Z7808,(R u65 Z840 65)⟩,⟨(R Z1761 u102 102),(R Z5445 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2658,Z6208,Z2658,Z2658⟩,⟨Z3649,Z6904,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3879,(R Z7132 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1112,(R (R Z4860 u76 76) u109 109),Z1112,Z1112⟩,⟨(R u38 Z1939 38),Z5593,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u121 Z2951 121),Z6584,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4200 u93 93),(R Z7390 u116 116),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R Z4993 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2185,(R Z5762 u109 109),Z2185,Z2185⟩,⟨Z3228,Z6751,Z3228,Z3228⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4456 u117 117),Z7639,(R (R Z673 u16 16) u30 30)⟩,⟨Z1604,(R Z5254 u117 117),Z1604,Z1604⟩,⟨(R u112 (R u80 Z2484 80) 112),Z6008,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3501,(R Z6845 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u26 Z881 26),(R Z4718 u117 117),(R Z7844 u116 116),(R u26 Z881 26)⟩,⟨Z1814,(R Z5476 u107 107),Z1814,Z1814⟩,⟨(R u20 Z2682 20),Z6284,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3696,Z6953,Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40569 ok40569)
