import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s34330 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473789) (lf 8781695105466144456742) (lf 155653)) (node (lf 94569476931722) (lf 8265123215508996046876) (lf 94569476931722) (lf 94569476931722)) (node (lf 130305886822541) (lf 9371972922318135263308) (lf 130305886822541) (lf 130305886822541)) (node (lf 13355938164705535475754) (lf 134703329247300) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 42334217805837) (lf 12214919222) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957911) (lf 116555346772008) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995624981) (lf 15435907174) (lf 51132995624981) (lf 51132995624981)) (node (lf 206716307161192) (lf 738672804676943880) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5704458261) (lf 7113867288) (lf 5704458261) (lf 5704458261)) (node (lf 1153027620231151800) (lf 11543707692) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14832853197) (lf 1103490770289606676) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 8560027917512914272268) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 139646433312792) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 9371927879724791709760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474425541) (lf 1103478676735262756) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178821) (lf 8560226081394077073430) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 109960491499544) (lf 1044939579503476798) (lf 1204363)) (node (lf 95119232770189) (lf 126454307012636) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 123159530176596) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833871) (lf 1130517868430622782) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7527046286980976582794) (lf 1035944471588290644) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076653868811560468630) (lf 15301640232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 137999715434504) (lf 1728711) (lf 1728711)) (node (lf 2007261) (lf 13959299080) (lf 2007261) (lf 2007261))) (node (node (lf 10256632915856673923078) (lf 1144014369366392856) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 14161600707) (lf 8412634131997808754742) (lf 14161600707) (lf 14161600707)) (node (lf 15101321435) (lf 138001058545686) (lf 15101321435) (lf 15101321435)) (node (lf 3391773) (lf 96766955749396) (lf 3391773) (lf 3391773))) (node (node (lf 12013887651) (lf 8043555121041219354652) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 8265060189303468556360) (lf 14027399367) (lf 14027399367)) (node (lf 57731273252903) (lf 1130534359360454692) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211601) (lf 127554489745446) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630814725) (lf 954848892238331932) (lf 8560199085085080240196) (lf 4630814725)) (node (lf 7449485359) (lf 94565113888808) (lf 7449485359) (lf 7449485359)) (node (lf 53331750363153) (lf 123159932829786) (lf 53331750363153) (lf 53331750363153)) (node (lf 203417570787410) (lf 1130525565549002822) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 1695879) (lf 15301959780) (lf 1695879) (lf 1695879)) (node (lf 4362592311) (lf 819749698234925100) (lf 4362592311) (lf 4362592311)) (node (lf 15034122440) (lf 134705744510984) (lf 15034122440) (lf 15034122440)) (node (lf 9445881521099733975230) (lf 101166881308680) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 711654513434574986) (lf 1144024264971190296) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840311491) (lf 9371954895824997842998) (lf 125907840311491) (lf 125907840311491)) (node (lf 9371954918371161129118) (lf 138001058578458) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391789) (lf 828759098391920660) (lf 3391789) (lf 3391789))) (node (node (lf 125355399856260) (lf 7822284264148849655836) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416455883) (lf 125357748158536) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941383) (lf 1130534359494672422) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490145) (lf 122058944790596) (lf 3490145) (lf 3490145)))) (node (node (node (lf 22541666230281) (lf 1105960) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879678096) (lf 105561169854504) (lf 11879678096) (lf 11879678096)) (node (lf 1008921229322158224) (lf 9371972933313251541088) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007269) (lf 1103512766159634536) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 774704900767711256) (lf 1812111379) (lf 1812111379)) (node (lf 139650863194270) (lf 116559775957036) (lf 139650863194270) (lf 139650863194270)) (node (lf 9224371956933029609626) (lf 1103490769752735756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 1044946171204288520) (lf 3514795) (lf 3514795))) (node (node (lf 846763051944411276) (lf 119854821228568) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670172895966150788) (lf 9371846814931498893376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023779) (lf 16443228222) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 8560289130689348747284) (lf 3359035) (lf 3359035))) (node (node (lf 22542605918217) (lf 8043699236229295472668) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140421) (lf 8265123241897275113548) (lf 51132727140421) (lf 51132727140421)) (node (lf 57731273269289) (lf 1130507971886301232) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391859) (lf 8560081973902582349860) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 1071957877793341482) (lf 286739)) (node (lf 26941055131661) (lf 981870488727535644) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 112158239965260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742821) (lf 134704134553680) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000834017453136398098442) (lf 12886040640) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101717107859607) (lf 1008926169741606952) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531274456545771540) (lf 983146) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2056411) (lf 891795194289242120) (lf 2056411) (lf 2056411))) (node (node (lf 117108525670533) (lf 1026915279751708696) (lf 117108525670533) (lf 117108525670533)) (node (lf 1597507) (lf 8265006136212335362102) (lf 1597507) (lf 1597507)) (node (lf 15101304989) (lf 1103509461987557396) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 8560081960708442816524) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 819740897712603164) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 9371954901322555981888) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307766132933) (lf 1103486373316771876) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211591) (lf 828753601236353050) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 119855827861528) (lf 1044942878038360132) (lf 1597587)) (node (lf 130304007577741) (lf 85769960898588) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 125358553464916) (lf 14966989007) (lf 14966989007)) (node (lf 13503584176538181550126) (lf 1130534361105285182) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647185) (lf 116557293224020) (lf 647185) (lf 647185)) (node (lf 1515702) (lf 15435874344) (lf 1515702) (lf 1515702)) (node (lf 1826967) (lf 138000118136840) (lf 1826967) (lf 1826967)) (node (lf 1810621) (lf 747687700647411720) (lf 1810621) (lf 1810621))) (node (node (lf 819742003734659206) (lf 1008911876090232856) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1613893) (lf 954863183674900534) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 1130512368188047382) (lf 15101321423) (lf 15101321423)) (node (lf 3178789) (lf 111060607123476) (lf 3178789) (lf 3178789))) (node (node (lf 2751766563) (lf 7084369465202851627036) (lf 2751766563) (lf 2751766563)) (node (lf 128107132035269) (lf 116561655005256) (lf 128107132035269) (lf 128107132035269)) (node (lf 61029808136231) (lf 138001058676774) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 107763951239216) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 10470121500) (lf 8560226107782356140102) (lf 11074183301)) (node (lf 4228243495) (lf 918834384642424872) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 1026940569861783642) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007219) (lf 1103496271471706186) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 1144040757645852683) (lf 1140957193) (lf 1140957193)) (node (lf 69823350956087) (lf 109962706092076) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909905947) (lf 1103464381473275916) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249067201) (lf 107764488110088) (lf 17249067201) (lf 17249067201))) (node (node (lf 981871590588432522) (lf 13690830872) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 112713432342661) (lf 1026920778652483638) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348688) (lf 1130514567479771162) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211569) (lf 891813891221798932) (lf 3211569) (lf 3211569))) (node (node (lf 56628540153895) (lf 8486367050803601473564) (lf 56628540153895) (lf 56628540153895)) (node (lf 927853687049044106) (lf 13422641224) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870068535266394310) (lf 1130507971483648042) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424613) (lf 127556637229126) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760533807327459983364) (lf 1026915282100977708) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100067571941522) (lf 109959216431144) (lf 100067571941522) (lf 100067571941522)) (node (lf 5704933395) (lf 15033253984) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 882782497342062600) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 918820090991050776) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028272) (lf 981879283881033772) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321755) (lf 1103509461450686476) (lf 6510321755) (lf 6510321755)) (node (lf 3211529) (lf 828743704692031500) (lf 3211529) (lf 3211529))) (node (node (lf 8117414155484147122316) (lf 15033171992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630151028807) (lf 8412634137495366893632) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 16845946950) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 91269531746326) (lf 3506491) (lf 3506491))) (node (node (lf 57727112241161) (lf 918820093004709916) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 119860458373196) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500509225) (lf 1130512369932877872) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408249) (lf 1044936279626416164) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1106053) (lf 112159246352395) (lf 882806693846089776) (lf 1106053)) (node (lf 26941055082509) (lf 123155772080156) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1144026463994839116) (lf 5436465227) (lf 5436465227)) (node (lf 7315693613) (lf 134705745166440) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552868493) (lf 13422911560) (lf 112711552868493) (lf 112711552868493)) (node (lf 100617327796375) (lf 119854821228584) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916693) (lf 134699569741832) (lf 14295916693) (lf 14295916693)) (node (lf 2056429) (lf 11006148616) (lf 2056429) (lf 2056429))) (node (node (lf 116558232961156) (lf 900819985864507416) (lf 116558232961156) (lf 116558232961156)) (node (lf 6644359235) (lf 9371810780636921724982) (lf 6644359235) (lf 6644359235)) (node (lf 8265136760400524181660) (lf 16442900502) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227927) (lf 936849886958714892) (lf 3227927) (lf 3227927))) (node (node (lf 6644097059) (lf 1008892084880736284) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874309) (lf 1035933474525855808) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041039229124) (lf 1130512369127571492) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342663) (lf 96768029491236) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 7113736203) (lf 936859785516154954) (lf 872488965)) (node (lf 8707709976289488486564) (lf 1144000075715772444) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 9371981933915436531796) (lf 16040714443) (lf 16040714443)) (node (lf 17047609574) (lf 1130517868833275972) (lf 17047609574) (lf 17047609574))) (node (node (lf 81605370723245044590002182) (lf 14630838362) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 21072691242) (lf 139646433312808) (lf 21072691242) (lf 21072691242)) (node (lf 14967005335) (lf 134703328296968) (lf 14967005335) (lf 14967005335)) (node (lf 69826438225983) (lf 1044925280483049480) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 105561169854488) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 8412697182392592056374) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202833862815) (lf 1130525562327777302) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211559) (lf 6125057704176870785044) (lf 3211559) (lf 3211559))) (node (node (lf 6778331173) (lf 8043600157037493141532) (lf 6778331173) (lf 6778331173)) (node (lf 1663051) (lf 119860189937736) (lf 1663051) (lf 1663051)) (node (lf 128108608643239) (lf 1103490771497566246) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359067) (lf 13289062470) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 1144000075715018763) (lf 8781695128555888640080) (lf 73735)) (node (lf 35737416605737) (lf 100062672109608) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556937) (lf 14630600794) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 1103512764146368586) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 139647037456490) (lf 5435957257) (lf 5435957257)) (node (lf 8523341855) (lf 8412634126500250615852) (lf 8523341855) (lf 8523341855)) (node (lf 12765570287955624935450) (lf 1103473177566429196) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3187075) (lf 130854232637448) (lf 3187075) (lf 3187075))) (node (node (lf 1279072873654468628) (lf 1026937269984591896) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125908377247941) (lf 12214681654) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248821471) (lf 16443015204) (lf 17248821471) (lf 17248821471)) (node (lf 3391797) (lf 1044936278552674324) (lf 3391797) (lf 3391797))) (node (node (lf 88859811120685952419553286) (lf 9371810766343270563868) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 139651399532616) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 1130517867088445482) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457383) (lf 6494001601647080685604) (lf 3457383) (lf 3457383)))) (node (node (node (lf 221195) (lf 900819990092513334) (lf 221195) (lf 221195)) (node (lf 20669825044) (lf 1026932871938015272) (lf 20669825044) (lf 20669825044)) (node (lf 14295916691) (lf 139653010145376) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 9932275720) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 1035913683047514136) (lf 12013723795) (lf 12013723795)) (node (lf 106115691421873) (lf 9371954890327439704108) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510321749) (lf 16845537300) (lf 6510321749) (lf 6510321749)) (node (lf 3178765) (lf 82472767504396) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 15301640216) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106405347334) (lf 8265096213702441074752) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 59930430971973) (lf 16443490398) (lf 59930430971973) (lf 59930430971973)) (node (lf 3309887) (lf 108861718052886) (lf 3309887) (lf 3309887))) (node (node (lf 57727649128457) (lf 8043735265026314502172) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871749) (lf 8486511192379956658252) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108541542600) (lf 1130517867491098672) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506553) (lf 828759099599880230) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 9060024344) (lf 8781695110963702595632) (lf 1597573)) (node (lf 11068532859376786243596) (lf 125354795368476) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302214727) (lf 981901275053113428) (lf 5302214727) (lf 5302214727)) (node (lf 15906480301) (lf 1103490773108179006) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552966797) (lf 1035940073541779532) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 15033172008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803989) (lf 137998775795720) (lf 14832803989) (lf 14832803989)) (node (lf 2105581) (lf 12751192072) (lf 2105581) (lf 2105581))) (node (node (lf 30238247673875) (lf 1026920777309929496) (lf 30238247673875) (lf 30238247673875)) (node (lf 13624713411) (lf 109963377180726) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756454942) (lf 1130494776001740822) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424537) (lf 84672327663636) (lf 3424537) (lf 3424537))) (node (node (lf 15235063971) (lf 85769960357916) (lf 15235063971) (lf 15235063971)) (node (lf 12101532530700077006856) (lf 1144019866924957760) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9003074085041038983332) (lf 1130517866685792292) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244363) (lf 96768163708966) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 139647037456408) (lf 1044957171689521246) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 954857684640038952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297862) (lf 1144030862041350228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139654017630414) (lf 1130534361507938372) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1695889) (lf 1144034161448697946) (lf 1695889) (lf 1695889)) (node (lf 12953559197) (lf 8264961094718503436332) (lf 12953559197) (lf 12953559197)) (node (lf 1843413) (lf 138002265882632) (lf 1843413) (lf 1843413)) (node (lf 140204310388927) (lf 999890383049900040) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 85232590831888008332066826) (lf 1026930672914726936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 8412724203990356328502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612367) (lf 1130493676758532122) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457321) (lf 6494001592850987663380) (lf 3457321) (lf 3457321))) (node (node (lf 125905692565637) (lf 819740902141902876) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 1008916274808094792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608413863) (lf 1130517866820010022) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 15570763880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 116557292929064) (lf 1237127) (lf 1237127)) (node (lf 11215908654132681310224) (lf 918839882200645672) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1008921229322191048) (lf 1144034160576233562) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859795) (lf 1103512764549021776) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 983051) (lf 14027202705) (lf 14027202705)) (node (lf 140200686117023) (lf 9371864818334892130348) (lf 140200686117023) (lf 140200686117023)) (node (lf 122610245001371) (lf 1130500272888872972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 1044942872669356040) (lf 3326211) (lf 3326211))) (node (node (lf 86322065875085) (lf 116556286296088) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167502018) (lf 1144014369366933558) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859683) (lf 16845717546) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 7674728321559367811092) (lf 3522869) (lf 3522869))) (node (node (lf 126455045701766) (lf 109961632350236) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388921869) (lf 954875278302806092) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731273498697) (lf 1130534359763107882) (lf 57731273498697) (lf 57731273498697)) (node (lf 3285391) (lf 8781397866791225835556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1269899) (lf 1008906381418037302) (lf 1269899) (lf 1269899)) (node (lf 1396180759832092710) (lf 1144026463994478632) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 14698569923) (lf 1144039658134257764) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 101165002031112) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 1144000075715018776) (lf 1220629) (lf 1220629)) (node (lf 106115557171377) (lf 9371972904725949218860) (lf 106115557171377) (lf 106115557171377)) (node (lf 6241820701) (lf 1130500273425743892) (lf 6241820701) (lf 6241820701)) (node (lf 3326221) (lf 828747003226963980) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 15435874328) (lf 6375858207) (lf 6375858207)) (node (lf 127007486189767) (lf 9371900858127027437632) (lf 127007486189767) (lf 127007486189767)) (node (lf 13134568226422340206628) (lf 16846274670) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3440961) (lf 1044936278686892054) (lf 3440961) (lf 3440961))) (node (node (lf 7181033515) (lf 954848890023739420) (lf 7181033515) (lf 7181033515)) (node (lf 114912724033677) (lf 9371954907919625748556) (lf 114912724033677) (lf 114912724033677)) (node (lf 59930564976683) (lf 1103512762401538096) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375485) (lf 936849888703545382) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 8560081977201117233194) (lf 286725)) (node (lf 11476942986) (lf 8412697168098940895260) (lf 11476942986) (lf 11476942986)) (node (lf 8707854109071898132676) (lf 126457528238156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13355929156955920744490) (lf 134703463465030) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 80999653353768227677749252) (lf 12214951990) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091751) (lf 14227767336) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734814781461) (lf 1144040757645885542) (lf 46734814781461) (lf 46734814781461)) (node (lf 25233924214) (lf 747680004065902600) (lf 25233924214) (lf 25233924214))) (node (node (lf 5704491029) (lf 327704) (lf 5704491029) (lf 5704491029)) (node (lf 1153027620231151792) (lf 139649520484396) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 14832853149) (lf 1130512368053829652) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 828755799320117260) (lf 3293455) (lf 3293455))) (node (node (lf 14966579351) (lf 983064) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 8412724209487914467392) (lf 1646665) (lf 1646665)) (node (lf 128108474425509) (lf 1130500274499485732) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195205) (lf 12349292570) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 112159246352408) (lf 891820490707484740) (lf 1335435)) (node (lf 103915728511141) (lf 1035913684256079900) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449862223) (lf 1008922872817385556) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324303) (lf 1130525565012131902) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7527046286980775231620) (lf 116557561544788) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12886417590) (lf 125352379449384) (lf 12886417590) (lf 12886417590)) (node (lf 1728663) (lf 134701314785288) (lf 1728663) (lf 1728663)) (node (lf 2007229) (lf 14898937864) (lf 2007229) (lf 2007229))) (node (node (lf 10256632915856606773254) (lf 918839882200645656) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235342531) (lf 112162400469046) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195727) (lf 1130507970141470742) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440925) (lf 12349243412) (lf 3440925) (lf 3440925))) (node (node (lf 15235113123) (lf 8412490002516081475612) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035271) (lf 112163608428616) (lf 128107132035271) (lf 128107132035271)) (node (lf 61029808365639) (lf 1130496976098770982) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244369) (lf 12349423658) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 981870490002604060) (lf 8560226106682844512324) (lf 10000375941)) (node (lf 3154468903) (lf 11543085096) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 1008926171352268890) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023669) (lf 1103509465343000646) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 126452897759334) (lf 1695903) (lf 1695903)) (node (lf 4362592303) (lf 8412580083304722071596) (lf 4362592303) (lf 4362592303)) (node (lf 1794139) (lf 138004279394312) (lf 1794139) (lf 1794139)) (node (lf 9445881521099197104318) (lf 1044931877552914440) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8043492070650799079562) (lf 1026932871938015256) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182403) (lf 8486529194683838267446) (lf 125908377182403) (lf 125908377182403)) (node (lf 1843297) (lf 1130507970409906202) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 7674638249566820237332) (lf 3457325) (lf 3457325))) (node (node (lf 1026915284114751620) (lf 8043645193033766928412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 1026930674257133640) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805726941351) (lf 1103478677137915946) (lf 135805726941351) (lf 135805726941351)) (node (lf 3514795) (lf 127556503011396) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 1138728) (lf 40134926016521) (lf 40134926016521)) (node (lf 12886352016) (lf 918844280247222312) (lf 12886352016) (lf 12886352016)) (node (lf 1008921229187940496) (lf 1035951066711900256) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007253) (lf 1130534363923857512) (lf 2007253) (lf 2007253))) (node (node (lf 1812127763) (lf 819740897712504856) (lf 1812127763) (lf 1812127763)) (node (lf 1144019871287656606) (lf 9371900847131911159852) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9224362949183415074970) (lf 1130512367516958732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 1044949469739221000) (lf 3547567) (lf 3547567))) (node (node (lf 990878240020267148) (lf 1144034160575987736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172896167501956) (lf 7822338327135587500096) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789635) (lf 16845881406) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 84672461881366) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241189) (lf 8265060165114212745244) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 8412697194487219961932) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500738633) (lf 1103489672657010736) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473779) (lf 8781442902787499622436) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 8560172049193664806954) (lf 548883)) (node (lf 24741897609229) (lf 8412724189696705167388) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1144026463994724428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742797) (lf 138002669437008) (lf 7315742797) (lf 7315742797))) (node (node (lf 86321394720901) (lf 918844284475113544) (lf 86321394720901) (lf 86321394720901)) (node (lf 135802102669479) (lf 1035947767908483112) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544200348022960848916) (lf 17046683754) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 893021) (lf 936831191234035720) (lf 893021) (lf 893021))) (node (node (lf 85771907383428) (lf 11543085080) (lf 85771907383428) (lf 85771907383428)) (node (lf 4765294659) (lf 8412580088802280210486) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 1130531059751780372) (lf 14832804045) (lf 14832804045)) (node (lf 3227925) (lf 882806691430170636) (lf 3227925) (lf 3227925))) (node (node (lf 2885984291) (lf 918820090991149084) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 125357211287616) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307766132901) (lf 1130507971080994852) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227975) (lf 828755800259641370) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 123154362794008) (lf 936857586492899398) (lf 1597603)) (node (lf 103915460010125) (lf 1144000075715657756) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 1026937271326900308) (lf 16040730831) (lf 16040730831)) (node (lf 110621361574202983892762670) (lf 1103490773510832196) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 253959) (lf 1144030862645379156) (lf 253959) (lf 253959)) (node (lf 12886417590) (lf 1144040757645852712) (lf 12886417590) (lf 12886417590)) (node (lf 2023623) (lf 134701985955848) (lf 2023623) (lf 2023623)) (node (lf 9445858999802391134396) (lf 792723697592205320) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 13745439023113) (lf 1026926274868150296) (lf 13745439023113) (lf 13745439023113)) (node (lf 42336097181763) (lf 116560447045686) (lf 42336097181763) (lf 42336097181763)) (node (lf 17114603743) (lf 1130514567211335702) (lf 17114603743) (lf 17114603743)) (node (lf 3195173) (lf 114359142055956) (lf 3195173) (lf 3195173))) (node (node (lf 6778298403) (lf 7379517370382741323804) (lf 6778298403) (lf 6778298403)) (node (lf 15638012101) (lf 954873080219074632) (lf 15638012101) (lf 15638012101)) (node (lf 65427854647335) (lf 1130507971215212582) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424597) (lf 108863462883376) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 85770967646236) (lf 8781695123058330501190) (lf 13221666949)) (node (lf 7449468967) (lf 954863182198259752) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 1035947768177016922) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056439) (lf 1130517869235929162) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 1106026) (lf 3288473613) (lf 3288473613)) (node (lf 4228309039) (lf 7822338316140471222316) (lf 4228309039) (lf 4228309039)) (node (lf 52232909840411) (lf 1130488178260787212) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248821441) (lf 108863999754248) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 112158239719448) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 9371972910223507357750) (lf 125908377215173) (lf 125908377215173)) (node (lf 193520556818512) (lf 1130517866014703642) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244337) (lf 909828289731313684) (lf 3244337) (lf 3244337))) (node (node (lf 56628540137507) (lf 864776897476165660) (lf 56628540137507) (lf 56628540137507)) (node (lf 981897982156300426) (lf 109959216709704) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9076870068535266394278) (lf 1130511270018580522) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457381) (lf 127556905664586) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760605864921497911300) (lf 11543830572) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2523172) (lf 954875276826345512) (lf 2523172) (lf 2523172)) (node (lf 1745107) (lf 123153356243040) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 909804095508938760) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 954848888546885656) (lf 12013707411) (lf 12013707411)) (node (lf 21475369022) (lf 119858310889516) (lf 21475369022) (lf 21475369022)) (node (lf 6241869909) (lf 1103512759985618956) (lf 6241869909) (lf 6241869909)) (node (lf 3227913) (lf 7231790286609372577804) (lf 3227913) (lf 3227913))) (node (node (lf 990895282651824268) (lf 123153356161048) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12027628456416746422278) (lf 112163071557696) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1035953273856082082) (lf 16845979722) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522875) (lf 96767089967126) (lf 3522875) (lf 3522875))) (node (node (lf 26940786647049) (lf 112160655638556) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323595) (lf 981896877006602316) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108608659657) (lf 1103492971191943216) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424633) (lf 8560226089090658467876) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 1105931) (lf 891813893100847152) (lf 1138821)) (node (lf 59926403915789) (lf 1008892086491807772) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 8265123246295321624660) (lf 5436465223) (lf 5436465223)) (node (lf 7315497005) (lf 134706147819630) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293049477) (lf 109960223457352) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015642742935) (lf 1144034160575987752) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330785989) (lf 137998104625160) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056413) (lf 11140382728) (lf 2056413) (lf 2056413))) (node (node (lf 954848892909928580) (lf 918834384642424856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5570650179) (lf 7527172402059630149686) (lf 5570650179) (lf 5570650179)) (node (lf 1826911) (lf 16845553686) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 1044936278015803404) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 1026906483658653724) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 126456722931776) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041039229092) (lf 1103492970386636836) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457353) (lf 12349374500) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 1105944) (lf 1044946176573243466) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 819749693805658152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972615) (lf 14227947604) (lf 14966972615) (lf 14966972615)) (node (lf 16040902862) (lf 1103503967650562116) (lf 16040902862) (lf 16040902862))) (node (node (lf 1187979) (lf 14630871130) (lf 1187979) (lf 1187979)) (node (lf 21072691226) (lf 983080) (lf 21072691226) (lf 21072691226)) (node (lf 14161600663) (lf 138001863180296) (lf 14161600663) (lf 14161600663)) (node (lf 1720444884563640414) (lf 1071946878649925640) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 50029725442067) (lf 1144019866924613656) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042054213) (lf 981884781439172662) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070927) (lf 1103509462121775126) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 6493992585651732906004) (lf 3227943) (lf 3227943))) (node (node (lf 6778363941) (lf 8264961085922410414108) (lf 6778363941) (lf 6778363941)) (node (lf 50033081294923) (lf 981894677983346760) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407277777095) (lf 1130512369261789222) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391835) (lf 13557497930) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 94567328481320) (lf 188423) (lf 188423)) (node (lf 91880723694654925561987088) (lf 12214255656) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912724066449) (lf 1144034160576118874) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056419) (lf 1130534361910591562) (lf 2056419) (lf 2056419))) (node (node (lf 5436219409) (lf 139646433312779) (lf 5436219409) (lf 5436219409)) (node (lf 96114251527134608588390430) (lf 918828889097732140) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12765561280206010400794) (lf 1130494775330652172) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195139) (lf 891820483057057800) (lf 3195139) (lf 3195139))) (node (node (lf 1279072873654468620) (lf 1035944469373550616) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111747289221) (lf 1144014369366818870) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305041) (lf 16845668388) (lf 15101305041) (lf 15101305041)) (node (lf 3424565) (lf 1071957876316946452) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120685952352403462) (lf 8043681221830785957916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 8043735291414593568844) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870067985174806694) (lf 1130525563669954602) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 828753601907441700) (lf 3391851) (lf 3391851)))) (node (node (node (lf 352267) (lf 954863185621057590) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 112157300195368) (lf 1499191) (lf 1499191)) (node (lf 1794259) (lf 1144037459111116896) (lf 1794259) (lf 1794259)) (node (lf 17114783975) (lf 738671705165299720) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 85769020735512) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389105) (lf 1026915280154820652) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321741) (lf 1130494775867523092) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 7231799293808627335180) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 125352379449368) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 8412670166292385923136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731139018789) (lf 16846143582) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 114359276273686) (lf 3350935) (lf 3350935))) (node (node (lf 10920940892388331913224) (lf 8265096193911231774748) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 112713566560397) (lf 1008918473831350348) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638249672) (lf 1130525564072607792) (lf 15638249672) (lf 15638249672)) (node (lf 3539321) (lf 8560081975002093977638) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204359) (lf 100064618266648) (lf 882809992917844030) (lf 1204359)) (node (lf 97318390292645) (lf 1026906485001322524) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 9371927890719907987540) (lf 6375989323) (lf 6375989323)) (node (lf 130307430383788) (lf 1130512370872401982) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 6346382602072256233604) (lf 112159515033676) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653869361651925142) (lf 123153356161064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295802005) (lf 2007048) (lf 14295802005) (lf 14295802005)) (node (lf 2105565) (lf 13153894408) (lf 2105565) (lf 2105565))) (node (node (lf 30238650343447) (lf 100062672109592) (lf 30238650343447) (lf 30238650343447)) (node (lf 14161584323) (lf 9371846809433940754486) (lf 14161584323) (lf 14161584323)) (node (lf 105785658228184424664121374) (lf 1130496975025029142) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490073) (lf 828747003763834900) (lf 3490073) (lf 3490073))) (node (node (lf 11476983971) (lf 6715389547731715719196) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 12885884992) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1130525563267301412) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 12349390886) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483134469) (lf 819740903416971292) (lf 1071984267011932264) (lf 2483134469)) (node (lf 3288719403) (lf 1008900880973791272) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 8412724223781565628506) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 1130514570432561222) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 15033491552) (lf 1302667) (lf 1302667)) (node (lf 12684992669) (lf 8412535047308448284716) (lf 12684992669) (lf 12684992669)) (node (lf 1745097) (lf 134704133701640) (lf 1745097) (lf 1745097)) (node (lf 140203773386943) (lf 1044926379994693640) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120407194837147) (lf 1035937872303685656) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111478853827) (lf 1008906379203444790) (lf 117111478853827) (lf 117111478853827)) (node (lf 140202699612319) (lf 1130494776270176282) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195179) (lf 7010510426915794632724) (lf 3195179) (lf 3195179))) (node (node (lf 94569074278532) (lf 9371765730346996776988) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 123158724870216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143526599) (lf 1130525563401519142) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342687) (lf 108864402407486) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 123154362794024) (lf 1368199) (lf 1368199)) (node (lf 106114751766673) (lf 954868679756480552) (lf 106114751766673) (lf 106114751766673)) (node (lf 8265082710607389065360) (lf 1026943867457142880) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 1130534362313244752) (lf 1859763) (lf 1859763))) (node (node (lf 114361021636748) (lf 1138808) (lf 114361021636748) (lf 114361021636748)) (node (lf 140200551833759) (lf 8043735273822407524396) (lf 140200551833759) (lf 140200551833759)) (node (lf 120410684874907) (lf 134702523580428) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 936857579513495560) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186389) (lf 1144030862041055256) (lf 103914386186389) (lf 103914386186389)) (node (lf 7822338331541218279556) (lf 8265042170506912530496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040483) (lf 16845766704) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 7674737328758622568468) (lf 3359031) (lf 3359031))) (node (node (lf 1035927981061849222) (lf 900805695434719260) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710789) (lf 116561923440716) (lf 59928551710789) (lf 59928551710789)) (node (lf 57731273498665) (lf 134702523875376) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309935) (lf 7674611236765148987428) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1400971) (lf 1026920779927552054) (lf 1400971) (lf 1400971)) (node (lf 1396180759832092694) (lf 981901273039798312) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 14698569875) (lf 15301804132) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 936830091722391560) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677893651) (lf 94560953106456) (lf 1677893651) (lf 1677893651)) (node (lf 141300197695665) (lf 126455380754476) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241755165) (lf 134702523645972) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 12349177868) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 1144040757645852696) (lf 10671579287) (lf 10671579287)) (node (lf 15503794375) (lf 8265123235300205346880) (lf 15503794375) (lf 15503794375)) (node (lf 13134568224772871192612) (lf 1103473179177041956) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3506497) (lf 7453367393773962166294) (lf 3506497) (lf 3506497))) (node (node (lf 90068884478223274941366282) (lf 116558702215196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 1026932872340865100) (lf 121510062301325) (lf 121510062301325)) (node (lf 61030076801067) (lf 1130534360165761072) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391869) (lf 1044936279760633894) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 891813892698193962) (lf 548869)) (node (lf 1417261) (lf 981870487788011548) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 9371981929517390020684) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13355938164155175485482) (lf 138001998348358) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81000833945388945089052676) (lf 100064618807350) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091735) (lf 116556286296104) (lf 105015777091735) (lf 105015777091735)) (node (lf 51132995510293) (lf 15436021862) (lf 51132995510293) (lf 51132995510293)) (node (lf 25233924200) (lf 792716001010696200) (lf 25233924200) (lf 25233924200))) (node (node (lf 83418980732527781374738436) (lf 139646432772120) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1153027620231119024) (lf 7822284278442500816950) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305045) (lf 1130514567077117972) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 8560054939110678544396) (lf 3326223) (lf 3326223))) (node (node (lf 14966841503) (lf 139646433427480) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 123158187999296) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497681093) (lf 134702523777060) (lf 130307497681093) (lf 130307497681093)) (node (lf 3227973) (lf 108861986488346) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 116557292929048) (lf 909834889216999492) (lf 1597579)) (node (lf 97318390243469) (lf 9371981903129110954012) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 9371954912317672259668) (lf 14027448523) (lf 14027448523)) (node (lf 69826438291535) (lf 1103509464806129726) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 253969) (lf 14228185172) (lf 253969) (lf 253969)) (node (lf 12886417590) (lf 1144039658134208552) (lf 12886417590) (lf 12886417590)) (node (lf 1827015) (lf 137999849668616) (lf 1827015) (lf 1827015)) (node (lf 1941725) (lf 15570108424) (lf 1941725) (lf 1941725))) (node (node (lf 12282159251) (lf 954868679756480536) (lf 12282159251) (lf 12282159251)) (node (lf 15235375299) (lf 8265096208204882935862) (lf 15235375299) (lf 15235375299)) (node (lf 140202833862875) (lf 1103489670912180246) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473693) (lf 107762072190996) (lf 3473693) (lf 3473693))) (node (node (lf 8338730055520019054755) (lf 774704904928591900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 918844283200045128) (lf 15638012103) (lf 15638012103)) (node (lf 56631493189671) (lf 1103478676869480486) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342673) (lf 108863060230186) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 85771235967004) (lf 8781695121958818873412) (lf 11074117765)) (node (lf 4228243499) (lf 94566053412904) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 9371954915616207143002) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007267) (lf 1103512763877933126) (lf 2007267) (lf 2007267))) (node (node (lf 927828394321723526) (lf 15436177510) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 4362592287) (lf 105564659515436) (lf 4362592287) (lf 4362592287)) (node (lf 52233044189211) (lf 134706147213320) (lf 52233044189211) (lf 52233044189211)) (node (lf 9408965512754617893054) (lf 1071953475719790600) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 981871590655615114) (lf 1035940071326973976) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111747322053) (lf 1026920777712959542) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348688) (lf 1130511268944838682) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522861) (lf 8560081965106489327636) (lf 3522861) (lf 3522861))) (node (node (lf 125355869642884) (lf 8265006121918684200988) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410416439491) (lf 9371972920119112007752) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407143297191) (lf 1130500274902138922) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375461) (lf 111063962566726) (lf 3375461) (lf 3375461)))) (node (node (node (lf 40134926082057) (lf 9060679720) (lf 40134926082057) (lf 40134926082057)) (node (lf 12282388643) (lf 954873077803057192) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 126458870415456) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 9395339272) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 864776894657298456) (lf 5570224147) (lf 5570224147)) (node (lf 139650796011678) (lf 8265123224305089069100) (lf 139650796011678) (lf 139650796011678)) (node (lf 9224371956382669815962) (lf 1130517865075179532) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 1071984262045827080) (lf 3383707) (lf 3383707))) (node (node (lf 990895282651873428) (lf 1026943867054456856) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 8043699256020504772672) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 16443277380) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 828747003898052630) (lf 3440955) (lf 3440955))) (node (node (lf 26940786663433) (lf 8412634117704157593628) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 8486484170782192386124) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500738601) (lf 1130511270421233712) (lf 66527500738601) (lf 66527500738601)) (node (lf 3252619) (lf 882806693040783396) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 8560181056392919564330) (lf 548899)) (node (lf 59926403964965) (lf 8486511165991677591580) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 13691191372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742765) (lf 134705074077790) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293082253) (lf 1035937874518523976) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015642841255) (lf 119853881704488) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531274456545656852) (lf 139646433427562) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 25502253148) (lf 1044917583901540360) (lf 25502253148) (lf 25502253148))) (node (node (lf 954848892909928580) (lf 1144008871808172056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033730115) (lf 105565330604086) (lf 5033730115) (lf 5033730115)) (node (lf 14832803997) (lf 1130534358286712852) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 891813890684928012) (lf 3162391) (lf 3162391))) (node (node (lf 6644080675) (lf 954848888546983964) (lf 6644080675) (lf 6644080675)) (node (lf 44535120453641) (lf 1026926276210622528) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474179749) (lf 1103489671851704356) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 1044936278955327514) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 125353386082328) (lf 1044943977549987910) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 10469965852) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 9371972926716181774420) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452495) (lf 1103492972534120516) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 385055) (lf 1008926172627337306) (lf 385055) (lf 385055)) (node (lf 1573049) (lf 868392) (lf 1573049) (lf 1573049)) (node (lf 1630359) (lf 16443179016) (lf 1630359) (lf 1630359)) (node (lf 2089087) (lf 101166075904008) (lf 2089087) (lf 2089087))) (node (node (lf 153933305790472) (lf 105560230330392) (lf 153933305790472) (lf 153933305790472)) (node (lf 46734143692867) (lf 9371900852629469298742) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101321375) (lf 1103496267982045206) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 122055723565076) (lf 3227941) (lf 3227941))) (node (node (lf 3020234789) (lf 7527091322972686172188) (lf 3020234789) (lf 3020234789)) (node (lf 15638077641) (lf 8265123239698251857992) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563847118798886) (lf 1103489671985922086) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490133) (lf 12752191550) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 85771236081692) (lf 8560226109981379395658) (lf 13221798021)) (node (lf 7449600047) (lf 1026920777309929512) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 126458467762266) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023651) (lf 1130525565817438282) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 1138794) (lf 5435957261) (lf 5435957261)) (node (lf 8523341879) (lf 8043699245025388494892) (lf 8523341879) (lf 8523341879)) (node (lf 12765570287955625001034) (lf 16845471756) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 141304291655872) (lf 114361557975048) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 15944730714125) (lf 1144026463994478616) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 126456051843126) (lf 117111478853765) (lf 117111478853765)) (node (lf 193520556802128) (lf 1130525562596212762) (lf 193520556802128) (lf 193520556802128)) (node (lf 3309873) (lf 936849887495585812) (lf 3309873) (lf 3309873))) (node (node (lf 88858040197222780681601030) (lf 105563585773596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981896882577490058) (lf 1144024264971468872) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8781695141208057757862) (lf 1130512369530224682) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506533) (lf 127557308317776) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79791760605869319544422404) (lf 11543863340) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2523156) (lf 981896874993221672) (lf 2523156) (lf 2523156)) (node (lf 14698586323) (lf 1144037459111002208) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 936825693675814920) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 981870486713761816) (lf 14161191059) (lf 14161191059)) (node (lf 21475369008) (lf 8412724198492798189612) (lf 21475369008) (lf 21475369008)) (node (lf 6241869901) (lf 1130534357749841932) (lf 6241869901) (lf 6241869901)) (node (lf 3293449) (lf 7453151215494289850380) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 1144037459110920216) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 918839885153534016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 16443375696) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 12349259798) (lf 3244351) (lf 3244351))) (node (node (lf 57727649128485) (lf 918820093944234012) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082829) (lf 9371927886321861476428) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108541542600) (lf 1130514568956166192) (lf 128108541542600) (lf 128108541542600)) (node (lf 3449251) (lf 8781695104366632828964) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 85770966892568) (lf 936849889374634032) (lf 1204357)) (node (lf 11068532859376786292772) (lf 9371954881531346681884) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6376005711) (lf 8412697198885266473044) (lf 6376005711) (lf 6376005711)) (node (lf 15906676941) (lf 1103489673596534846) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479093893) (lf 981896878281670732) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802505322647) (lf 1026943867054456872) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112149942421) (lf 134700106678280) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056381) (lf 11811553288) (lf 2056381) (lf 2056381))) (node (node (lf 116558702747780) (lf 954863182198259736) (lf 116558702747780) (lf 116558702747780)) (node (lf 6644392003) (lf 8043681236124437119030) (lf 6644392003) (lf 6644392003)) (node (lf 69825498701915) (lf 1103472078725873686) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 82473304375316) (lf 3293463) (lf 3293463))) (node (node (lf 11476967587) (lf 85769020833820) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 12885770304) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003056068993060733092) (lf 1130514568150859812) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162443) (lf 108862657576996) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483101701) (lf 1138712) (lf 1044949475108126800) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 864785690750451752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714439) (lf 14228062292) (lf 16040714439) (lf 16040714439)) (node (lf 17047609550) (lf 1103509465208782916) (lf 17047609550) (lf 17047609550))) (node (node (lf 1187975) (lf 119855828107354) (lf 1187975) (lf 1187975)) (node (lf 21072527386) (lf 17046683688) (lf 21072527386) (lf 21072527386)) (node (lf 14966907031) (lf 134703462531080) (lf 14966907031) (lf 14966907031)) (node (lf 1720444884563640382) (lf 792724797103849480) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6107144219) (lf 918844280247222296) (lf 6107144219) (lf 6107144219)) (node (lf 55531042086981) (lf 119858981978166) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587355) (lf 1130534358420930582) (lf 17114587355) (lf 17114587355)) (node (lf 3260711) (lf 7674584206371291693076) (lf 3260711) (lf 3260711))) (node (node (lf 88255274378863047984037892) (lf 8412535038512355262492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50032947060803) (lf 9371927884122838220872) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407277777063) (lf 1130514568285077542) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 13960151120) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 109960223064104) (lf 319495) (lf 319495)) (node (lf 11215841098488869093392) (lf 1144014369366392872) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556881) (lf 14630715482) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056403) (lf 1130525566220091472) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 139647305891946) (lf 11879456909) (lf 11879456909)) (node (lf 106115691372703) (lf 112161729380396) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610379350171) (lf 1130496974353940492) (lf 122610379350171) (lf 122610379350171)) (node (lf 3252619) (lf 909834881834975240) (lf 3252619) (lf 3252619))) (node (node (lf 10478164980977407000588) (lf 116555346771992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840311429) (lf 12214796342) (lf 125907840311429) (lf 125907840311429)) (node (lf 17248821457) (lf 16443031590) (lf 17248821457) (lf 17248821457)) (node (lf 3473717) (lf 7305766418486741418004) (lf 3473717) (lf 3473717))) (node (node (lf 127005875298467) (lf 8265042150715703230492) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140427) (lf 8265096220299510841420) (lf 51132727140427) (lf 51132727140427)) (node (lf 1908841) (lf 1103509463463952426) (lf 1908841) (lf 1908841)) (node (lf 3457387) (lf 8191102056431446442020) (lf 3457387) (lf 3457387)))) (node (node (node (lf 614411) (lf 954863185889493046) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 13690830888) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728707) (lf 126459138850916) (lf 1728707) (lf 1728707)) (node (lf 2089207) (lf 747678904554258440) (lf 2089207) (lf 2089207))) (node (node (lf 14161240211) (lf 10469212184) (lf 14161240211) (lf 14161240211)) (node (lf 141300197744825) (lf 125355869110316) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321693) (lf 1130496974890811412) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 7453160222693544607756) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 1144039658134208536) (lf 4228112407) (lf 4228112407)) (node (lf 13490512067) (lf 116561118134336) (lf 13490512067) (lf 13490512067)) (node (lf 59930162274341) (lf 16443572328) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375425) (lf 122055857782806) (lf 3375425) (lf 3375425))) (node (node (lf 1400875) (lf 8412670146501176623132) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 123158993305676) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638233288) (lf 1103509463866605616) (lf 15638233288) (lf 15638233288)) (node (lf 3187075) (lf 882806693175001126) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 100064886702104) (lf 891817192172601406) (lf 1335431)) (node (lf 97318390292621) (lf 9371972895929856196636) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 8412724220483030745172) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 1130514569895690302) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 13691314252) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076626847213796245654) (lf 1144037459110920232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 2056200) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105533) (lf 13288128520) (lf 2105533) (lf 2105533))) (node (node (lf 84022336846697872777953286) (lf 12214255640) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235326147) (lf 8043699250522946633782) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357932668928030) (lf 1103478675795738646) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195163) (lf 90169885884436) (lf 3195163) (lf 3195163))) (node (node (lf 12013854883) (lf 7527046286976412385308) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 139650862661696) (lf 13490512069) (lf 13490512069)) (node (lf 61029942616135) (lf 1103509463061299236) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457357) (lf 107763280150566) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 900805696441352220) (lf 7674737355146901635140) (lf 4630618117)) (node (lf 3288719399) (lf 1026915279751708712) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412361) (lf 8486511200076538052698) (lf 53331750412361) (lf 53331750412361)) (node (lf 974931) (lf 1103496271203270726) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 15033524320) (lf 1695883) (lf 1695883)) (node (lf 105565801250972) (lf 819749697295401004) (lf 105565801250972) (lf 105565801250972)) (node (lf 1843401) (lf 138002668584968) (lf 1843401) (lf 1843401)) (node (lf 9445881521099734106334) (lf 1071947978161569800) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 120407060603027) (lf 109958276907032) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907571876035) (lf 123157516910646) (lf 125907571876035) (lf 125907571876035)) (node (lf 17114587343) (lf 1130496975293464602) (lf 17114587343) (lf 17114587343)) (node (lf 3260715) (lf 7674593213570546450452) (lf 3260715) (lf 3260715))) (node (node (lf 125355869642914) (lf 7379562406379015110684) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385855918090) (lf 9371954905720602493000) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407143526567) (lf 1103509463195516966) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408225) (lf 108864805060676) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1630343) (lf 126450682626059) (lf 1630343) (lf 1630343)) (node (lf 105564995944592) (lf 1026926274868150312) (lf 105564995944592) (lf 105564995944592)) (node (lf 941365585509941392) (lf 125359358771296) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1728691) (lf 1103509466953613406) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 139647037456504) (lf 1204243) (lf 1204243)) (node (lf 105565935550622) (lf 8412670155297269645356) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224371956933029675210) (lf 1103486371706159116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 1044943972181000200) (lf 3416479) (lf 3416479))) (node (node (lf 121506572230797) (lf 119853881704472) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412634141899923931268) (lf 8412616123096857378880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181475939) (lf 2007224) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 7674755343157132083220) (lf 3408183) (lf 3408183))) (node (node (lf 126456052375686) (lf 9371846795140289593372) (lf 126456052375686) (lf 126456052375686)) (node (lf 42336231399437) (lf 954875279242330188) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500755017) (lf 138001058758704) (lf 66527500755017) (lf 66527500755017)) (node (lf 3482023) (lf 8560054952304818077732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1663115) (lf 100064618692662) (lf 1663115) (lf 1663115)) (node (lf 105015777091763) (lf 1008922871206674472) (lf 105015777091763) (lf 105015777091763)) (node (lf 1744981) (lf 139653278580836) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 1044916484389896200) (lf 2023607) (lf 2023607))) (node (node (lf 1946361877) (lf 112155286634520) (lf 1946361877) (lf 1946361877)) (node (lf 869299194305118384) (lf 11543593004) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305051) (lf 138001058529300) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 108861046964236) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 868376) (lf 12819095707) (lf 12819095707)) (node (lf 15503777987) (lf 119859653066816) (lf 15503777987) (lf 15503777987)) (node (lf 13134568226422339960868) (lf 1130494776941264932) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3522881) (lf 7674728322658879438870) (lf 3522881) (lf 3522881))) (node (node (lf 94569476931722) (lf 954848890963263516) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323533) (lf 125358016593996) (lf 130306155323533) (lf 130306155323533)) (node (lf 61030076604459) (lf 134702926594110) (lf 61030076604459) (lf 61030076604459)) (node (lf 3416479) (lf 1071957877524906022) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286731) (lf 3359103) (lf 1044936280029069354) (lf 286731)) (node (lf 26941055131685) (lf 119857237147676) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 13691076684) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 138002266783818) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 12886007872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505339063) (lf 1144030862041055272) (lf 135802505339063) (lf 135802505339063)) (node (lf 1531274456545771588) (lf 139653412798566) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2089211) (lf 882787994900283400) (lf 2089211) (lf 2089211))) (node (node (lf 117108525670547) (lf 954857684640038936) (lf 117108525670547) (lf 117108525670547)) (node (lf 1153027620096901296) (lf 8043645207327418089526) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101305037) (lf 1130517865612050452) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 828759097855049740) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 774704900767809564) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 1008911877701107776) (lf 57729259987013) (lf 57729259987013)) (node (lf 125909316706469) (lf 138001058660388) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162439) (lf 114359544709146) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 119852807421959) (lf 936856486981271620) (lf 1335443)) (node (lf 130304007577765) (lf 10469851164) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 1026937270387376212) (lf 14027448519) (lf 14027448519)) (node (lf 13503516619794991923246) (lf 1130531062570352702) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 385041) (lf 14228217940) (lf 385041) (lf 385041)) (node (lf 12886417590) (lf 126450951569448) (lf 12886417590) (lf 12886417590)) (node (lf 2023647) (lf 134701583253512) (lf 2023647) (lf 2023647)) (node (lf 1941693) (lf 15972810760) (lf 1941693) (lf 1941693))) (node (node (lf 12282224791) (lf 981890277923356696) (lf 12282224791) (lf 12282224791)) (node (lf 8338874188302428700867) (lf 8412670160794827784246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195679) (lf 1103490770423824406) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 108861583835156) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 94568469331996) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 9371864833728054919240) (lf 14027399365) (lf 14027399365)) (node (lf 65428391780423) (lf 1130500274633703462) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375445) (lf 12349472816) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 8560199086184591867974) (lf 13221601413)) (node (lf 7449468971) (lf 1144008871808172072) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 125358956118106) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007251) (lf 1130534361642156102) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 126452897874022) (lf 1187857) (lf 1187857)) (node (lf 8523358271) (lf 864785694508711980) (lf 8523358271) (lf 8523358271)) (node (lf 52232909905995) (lf 138004682096648) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249067233) (lf 104465953177608) (lf 17249067233) (lf 17249067233))) (node (node (lf 981870491076804746) (lf 112157300195352) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125907840344261) (lf 125356540198966) (lf 125907840344261) (lf 125907840344261)) (node (lf 193520556818524) (lf 1130512368456482842) (lf 193520556818524) (lf 193520556818524)) (node (lf 3178801) (lf 855785094202769428) (lf 3178801) (lf 3178801))) (node (node (lf 1368103) (lf 8412580074508629049372) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 126457259802696) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805189808295) (lf 138001058709546) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391845) (lf 114362497499206) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79790579942186610048679940) (lf 9329115176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12282388627) (lf 13422362664) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 9371981940512506298464) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 101164465094664) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 900805692213133336) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 8486484153190006341676) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 1130525561656688652) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 81373255860236) (lf 3178761) (lf 3178761))) (node (node (lf 990895282651873420) (lf 123152416636952) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 56629748359235) (lf 8265060184905422045248) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007363) (lf 16443293766) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 90170020102166) (lf 3473723) (lf 3473723))) (node (node (lf 57727649128487) (lf 8486421093999130017820) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114897932) (lf 981896876067078220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 57731139051561) (lf 1103490772168654896) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375481) (lf 936849888569327652) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9059893259) (lf 8560226092389193351210) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 1008892085552283676) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 139651667968076) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 138003608961118) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479126669) (lf 13422878792) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015642841239) (lf 14630469672) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916741) (lf 17046683768) (lf 14295916741) (lf 14295916741)) (node (lf 2105595) (lf 10334978056) (lf 2105595) (lf 2105595))) (node (node (lf 116558702747794) (lf 864791188308672536) (lf 116558702747794) (lf 116558702747794)) (node (lf 5033746499) (lf 864791192066850870) (lf 5033746499) (lf 5033746499)) (node (lf 14832738461) (lf 1130488178931875862) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 909828289194442764) (lf 3211543) (lf 3211543))) (node (node (lf 2886000675) (lf 981870486713860124) (lf 2886000675) (lf 2886000675)) (node (lf 57729259986953) (lf 9371972915721065496640) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307497435301) (lf 1103490771363348516) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293511) (lf 91270471270436) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 126452897726488) (lf 1071965575314260038) (lf 1089541)) (node (lf 6936768500368374268044) (lf 139648446742556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 126458065109076) (lf 14966972619) (lf 14966972619)) (node (lf 139654017630414) (lf 1103496271069052996) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 647199) (lf 119856096428122) (lf 647199) (lf 647199)) (node (lf 4228210715) (lf 8053932072) (lf 4228210715) (lf 4228210715)) (node (lf 2023575) (lf 16845832200) (lf 2023575) (lf 2023575)) (node (lf 69826975227999) (lf 999889283538255880) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 153933305774088) (lf 12885426200) (lf 153933305774088) (lf 153933305774088)) (node (lf 46734412161093) (lf 8265123229802647207990) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202833862863) (lf 1130517865746268182) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162407) (lf 127553281785876) (lf 3162407) (lf 3162407))) (node (node (lf 55528357437477) (lf 7822239228152575868956) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044949476249747652) (lf 981894677043822664) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108608643271) (lf 1130511269750145062) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539285) (lf 13154844740) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1105927) (lf 1144000075715018759) (lf 8560289163674697580624) (lf 1105927)) (node (lf 1450033) (lf 1035927976698888232) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 9371981937213971415130) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023635) (lf 1103509465611436106) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 9329115242) (lf 3288473609) (lf 3288473609)) (node (lf 8523341871) (lf 8265060173910305767468) (lf 8523341871) (lf 8523341871)) (node (lf 12765570287955625000986) (lf 1130493675819008012) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162371) (lf 127555697704968) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069845) (lf 981901273039798296) (lf 51129237069845) (lf 51129237069845)) (node (lf 125907571875973) (lf 9371981917422762115126) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101321425) (lf 1130534358689366042) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 999900282278887444) (lf 3375413) (lf 3375413))) (node (node (lf 88859811084653856798556166) (lf 864776898415689756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 13422755912) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9076843046387410583718) (lf 1130514568553513002) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539301) (lf 127558247841886) (lf 3539301) (lf 3539301)))) (node (node (node (lf 106507) (lf 94567329103916) (lf 106507) (lf 106507)) (node (lf 20669825044) (lf 1008918473160097832) (lf 20669825044) (lf 20669825044)) (node (lf 14295916739) (lf 15033368672) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 1071933684510195720) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 1026906483658555416) (lf 10403111059) (lf 10403111059)) (node (lf 106115691421881) (lf 123156845821996) (lf 106115691421881) (lf 106115691421881)) (node (lf 6241869853) (lf 1103464382010146836) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 7674512144379207122956) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 125351439925272) (lf 2080595991) (lf 2080595991)) (node (lf 12027736542807803314182) (lf 8043735284817523802176) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59930162520133) (lf 16846028880) (lf 59930162520133) (lf 59930162520133)) (node (lf 3277119) (lf 107762206408726) (lf 3277119) (lf 3277119))) (node (node (lf 57727112224777) (lf 9371864809538799108124) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793849541) (lf 8412724216084984234060) (lf 121509793849541) (lf 121509793849541)) (node (lf 15638249700) (lf 1103496269726875696) (lf 15638249700) (lf 15638249700)) (node (lf 3473785) (lf 828755801064947750) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 85771235328024) (lf 1044936280431722544) (lf 1335429)) (node (lf 11068532857727317475340) (lf 1026906484061798428) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449747535) (lf 119860995244116) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 1130511271360757822) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835717) (lf 1008918476045942860) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 123152416636968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804037) (lf 137998641561608) (lf 14832804037) (lf 14832804037)) (node (lf 2105589) (lf 1507336) (lf 2105589) (lf 2105589))) (node (node (lf 1237015) (lf 981884780365135896) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 8265042165009354391606) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701855) (lf 1130493676490096662) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 7674521155976508391444) (lf 3326231) (lf 3326231))) (node (node (lf 12013838499) (lf 10469310492) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 105561170198592) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074083391570215076) (lf 1103496268921569316) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195211) (lf 127554355527716) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 9060679704) (lf 1071971072872398928) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 918828887084204072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845519) (lf 139652204838996) (lf 16040845519) (lf 16040845519)) (node (lf 139654017630414) (lf 1103512763743715396) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1302673) (lf 1144034161180262490) (lf 1302673) (lf 1302673)) (node (lf 12953559213) (lf 139646433427496) (lf 12953559213) (lf 12953559213)) (node (lf 1108007568218308758) (lf 138001997414408) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1720444884563509310) (lf 101166210138120) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6107160603) (lf 954873077803057176) (lf 6107160603) (lf 6107160603)) (node (lf 97926090784102505085681668) (lf 9371927874227233570870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070879) (lf 16845586458) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 8560027921910960783380) (lf 3309863) (lf 3309863))) (node (node (lf 125905692565667) (lf 100066027552796) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 8412724213885960978504) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805324288199) (lf 1103496269055787046) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277151) (lf 14899675230) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 112159246352424) (lf 581639) (lf 581639)) (node (lf 11215908654132681342992) (lf 900825483422728232) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085524113) (lf 139652607492186) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056371) (lf 1103509466014089296) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 1106040) (lf 14026940557) (lf 14026940557)) (node (lf 140200686117047) (lf 918828890037256236) (lf 140200686117047) (lf 140200686117047)) (node (lf 122610245066907) (lf 1103478675124649996) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 936856480001851400) (lf 3318163) (lf 3318163))) (node (node (lf 1279072873654419468) (lf 14227767320) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125908377182341) (lf 139650191573046) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564942032) (lf 16845684774) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506485) (lf 7453367392674450538516) (lf 3506485) (lf 3506485))) (node (node (lf 100066766635142) (lf 8486403079600620503068) (lf 100066766635142) (lf 100066766635142)) (node (lf 59928820162635) (lf 8412670172889455689804) (lf 59928820162635) (lf 59928820162635)) (node (lf 66527500755045) (lf 1130531061228175402) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211631) (lf 8560036937906308562980) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1155211) (lf 981884783653765174) (lf 1155211) (lf 1155211)) (node (lf 65425170161703) (lf 112158239719464) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728659) (lf 15301689444) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 792714901499052040) (lf 17114783927) (lf 17114783927))) (node (node (lf 7748434236364146507923) (lf 85769960259608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 141300197744817) (lf 1026915281094344748) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241820749) (lf 1103478675661520916) (lf 6241820749) (lf 6241820749)) (node (lf 3293453) (lf 7674521151578461880332) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 126450951569432) (lf 6375596055) (lf 6375596055)) (node (lf 13893181639) (lf 954868682172563520) (lf 13893181639) (lf 13893181639)) (node (lf 13134568226422340206660) (lf 16443621486) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3408193) (lf 127553416003606) (lf 3408193) (lf 3408193))) (node (node (lf 7181017131) (lf 8486457122796149047324) (lf 7181017131) (lf 7181017131)) (node (lf 130306155323589) (lf 1008918474770874444) (lf 130306155323589) (lf 130306155323589)) (node (lf 61030211084331) (lf 1130531061630828592) (lf 61030211084331) (lf 61030211084331)) (node (lf 3219847) (lf 909828290939273254) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 109960223064088) (lf 936853188446388286) (lf 1597575)) (node (lf 103915460059301) (lf 1035913683316555804) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 8486511196778003169364) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 1103496270666399806) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7527046280383705464964) (lf 13691347020) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651826838) (lf 1035953265466703912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 134701180551176) (lf 1827027) (lf 1827027)) (node (lf 2007277) (lf 13556596744) (lf 2007277) (lf 2007277))) (node (node (lf 10256524826167014998022) (lf 100063611633688) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13624729795) (lf 8265060179407863906358) (lf 13624729795) (lf 13624729795)) (node (lf 12913288357382577569822) (lf 1130500273559961622) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277083) (lf 91269397528596) (lf 3277083) (lf 3277083))) (node (node (lf 15235080355) (lf 7822194192156302082076) (lf 15235080355) (lf 15235080355)) (node (lf 128106595147973) (lf 1144019866925072448) (lf 128106595147973) (lf 128106595147973)) (node (lf 61029942616103) (lf 1103512761596231716) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 108862791794726) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 954848891969896476) (lf 8560181070686570725444) (lf 2483200005)) (node (lf 4228259887) (lf 1035922479140667432) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 1008926170412744794) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 1130517868967493702) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 15301927012) (lf 1302663) (lf 1302663)) (node (lf 1564735) (lf 100067101294636) (lf 1564735) (lf 1564735)) (node (lf 15101239497) (lf 138003608223752) (lf 15101239497) (lf 15101239497)) (node (lf 9445881521099734106302) (lf 1044928579017981960) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 120407194820755) (lf 13422362648) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111747289283) (lf 1008906380142968886) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114587295) (lf 1130500273828397082) (lf 17114587295) (lf 17114587295)) (node (lf 3309867) (lf 828755799856988180) (lf 3309867) (lf 3309867))) (node (node (lf 1026915284114751620) (lf 7527136358968959959068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 8486529204579442917448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 127008828350631) (lf 1103512761730449446) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440993) (lf 114362363281476) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40133852209157) (lf 9329000488) (lf 40133852209157) (lf 40133852209157)) (node (lf 12886352044) (lf 12885426216) (lf 12886352044) (lf 12886352044)) (node (lf 1008921229322190992) (lf 1026943868396666976) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9224480056518695862450) (lf 1130534363252768862) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 85764591550488) (lf 1543675923) (lf 1543675923)) (node (lf 139650863194294) (lf 954857686116761644) (lf 139650863194294) (lf 139650863194294)) (node (lf 9224371956933029675162) (lf 1130507969470382092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 936859778536783880) (lf 3449251) (lf 3449251))) (node (node (lf 121506572181645) (lf 14630469656) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670170696942895236) (lf 109964048269376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181492323) (lf 2056376) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 8560226080294565445652) (lf 3522871) (lf 3522871))) (node (node (lf 26940786663461) (lf 7822338307344378200092) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710733) (lf 9371900864724097204300) (lf 59928551710733) (lf 59928551710733)) (node (lf 66527500754985) (lf 1103486374122078256) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359091) (lf 828759099465662500) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1155085) (lf 100064887128118) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 1026937269984591912) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995625029) (lf 1144039658134372452) (lf 51132995625029) (lf 51132995625029)) (node (lf 206716307161192) (lf 10066509832) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46731190542357) (lf 125351036780568) (lf 46731190542357) (lf 46731190542357)) (node (lf 9445602264933595545776) (lf 1144008871808679980) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14832853205) (lf 1130507970007253012) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 114358605185036) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 8053932056) (lf 14966579355) (lf 14966579355)) (node (lf 15503843527) (lf 981890279936835648) (lf 15503843527) (lf 15503843527)) (node (lf 130307766132963) (lf 1130496975964553252) (lf 130307766132963) (lf 130307766132963)) (node (lf 3547567) (lf 7674755344256643710998) (lf 3547567) (lf 3547567))) (node (node (lf 11544125578) (lf 9371900838335818137628) (lf 11544125578) (lf 11544125578)) (node (lf 121509793800333) (lf 1026932873280389196) (lf 121509793800333) (lf 121509793800333)) (node (lf 13355938164705535475786) (lf 138001461477438) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3441021) (lf 8560226090190170095654) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p34330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16a471d46f38fee1bca870d0e104a9459613990e6a2c71a2469d8d490b5242646a350738c821a3483987de8dcb1b9435b51619c7e12d472a50f98af2190487c87c4a2bf011404d515d830212d46e9817300ea01548ad80b1019e32a28adc0550d0e1bfc36a873303a209cc172515980e601540c7914503f61cc4895c7f70e75425e8958732997336d465c9145019e425a8abc6fb0fea1bc28aac689189a04d4510515380621b5c03581cf0dce0034368878706d943d621290f4a24310742108e3a8db71e4405886db0e091b5e39787370da21b5c373878f2241454636a914f8dfe02c286fd0df04821a2488b8d3d1b9a32a42108c4d026e453605886fb0dfe1b4436a86e70f164486890806aa29702c41b686ff22931f943c55147830e080a8a2c18f039d450e2d49140a1eb01dc34490f4a2830c3c1b9513f804e080a89ec055039a439c0c382031b8944ee6f690991bd1071603c81c4a273426472051378e2204723aec0dd01c6440469e46dd9af21b743ae8d5ea26b019c000811ca267020c12986f30e931fdc3a44d1780fa1094062475da22243dc02d86890d0e0a0c17281d70176030c0c2817d0056064c1e78d5b1ab235ac68b82070412333a36ec05b0dba064c3ae8d5ea26344b40585129a25202c2897c7e50e2144b6388912b8fca1bfa894c701224f423c08e512581621bfc36a871102451d3636b874ca24705bc0b98d30a24300141b6511780e201cc69e50df81a6033c65e46dd8d2a1a3c34386dd222d377669f816f1a3d294669e816f1a351c7e3fa870c8dbb1b7402d8d530e3e075c1418a508e3f1c7c6ad4d21a1be1b9a38fcd7900ee447c36e871f02fa06040c2816d01861a54348823100b6081c3ae8d2100ee1a240698d171ade43d46b54d21848e01cc6ee87470da21bec6908e0f00a6108c0584ddd848e0952558c05b0ebb0a0c0eb471f80b6075c1418dc68dbb1a543488077223e08c46bc8689002e00ac36e8ab1016e030c0b68185013e026c1e783d10296356401391010d2a1a4488f823100e61d746a98ddd1a7e37cc6f680e30846132c2fe83bd0e3e04e26eec1eb040e32e468bc6890bfa2ba469b84cb1ae52ac634382e50506361c528cddd03d632ba3aec6950d22447c11886870eba0b9414182931a411d76013910100561a24061818503020f3c68f8d171a1e34ac69882070bfa132c57446dd8d2a1a4403b911f046235e436e828303aa1d7455681f71b8d1d763438a41148e187c51f46dd805601dc88f81c70d121a1c15f82e5018606141e786950d2208c46ac8d6b0bfa294434486870bfa29045468ab10cde09e43ae86dd0ec60acc2658d9b040e37ca88fc19b0405447634382f305060b7a88dc27305ce425288cc23d00aa1a1c05890e30dfe0b9c36a82df0e6609cc0e6511785ca0b841418306a1f743ec397509584a642540e651158fea1cba889c7f70e39444634a8691221b08d411c907f80f606541014e3987a21a24343909907e60fb47238e391cb6015c209830b070a443472f842f0a82150c83f510f8fea1e1a886c41300ae05cc885c0b10dfe1b543c5836a8f371fdc37e471f8e3e1f643cd51098d12441e03c8144a1b3195c325805900b60a7486c51058162440e37f86d50e22047a880c17d219943fe0738128a1fb0474033870d21f71fd437347098fee1c2287cc8090fbd43de03d81fea1eb0fb41e5508580fa4212879c6d70e6d43c684c84b6a1df202c3e9c7fd0fa543b61428128a1d7035413050e58e6e02c436b8702838b1a2487241bd837a005c0e250e980f24392055c0ad0156439e0c781cca1cb03bc0a450e384a64386058874721bf1fd437d50dd8d12107c20d90db9c8e426472950d98d0e02fc17250d7816e0b9286ac19303ad434e24d8110a1a3016c0c981d8a19f006401581ba8dcb201c37287f98ff21a32866c68920c701e40a4475f8cce418a371c6e30ebd42d685a8760a19706740cf865ea14b0ae428790a4a1931224370c7ad0d061b843f850c789ea151a862c08f0819430e33485dd0cfd430609a8150a17f199c35b50ada15a1d8285ec7e9216f1ff43a846df8fd61b7c3bc82e88a931a342a490b70ff542ee843802ca17319bc35b47758dca1dd4175475b90121d6a85bc7fd0f791d4e3a982eb0dbe1de285ac8090e9d42ce13690898d1a42243a950b1839209e2391c7230f571fb43d5471b8dc21c6a857c7a70f6320243d850ad90121f9a855c50902cd42a639190a78fda1d4a852c08f02cd428e15c86aaa143142c30a83510805427e2a284638fd61fb43df445988b202e4231509d802a00a41ad509b81d6042a84cc07d085a0c7c1e7509784aa425639787f50e8d424e34386c921230adc355508f8fb21c4a846c3810b6f16bc2db865ea11702f4060802ca1131fb43ff5087832e066432f5085885e0f3a841c50708114206283840ca0ff0dac22187870fea1e7a83dc07d063241ea83ec42700ba0e6c18b8380a0f70fa421283c6a0f31a3417487fb0ffa1dda83bc6190caa191c83ac50f05761aaa839c8090ff107f60cd81fca0e31a042bc906f8fd21f1e3fe87c6a0db1954323861920d7141c355506989da0edc269506781da419607a816488af113c22b80c4a0c71a04830c6b520bf1f9c82ec809100d416e2f48684a0b319ac341505788de11c401650558c1a2ab2829c2c10561) (ReplayFast.packedGroup 6 0x1bdc87ed1711ab51bde0e386f703ca356a37bd19b02fe07140b680c30176014434491a1049229543b18cf11ae646d40748ccd028e01bc0a590970e6e1ee437b50978176439c0e68b37a28e356252ac05114aa1ee439b81cd0012000c87e41c782fe071c6b94a5580a21bb438a91348e6b108c86e41c78e6a46848cd81c502fa195c32581c705421a1c59b8a549aff425c0e84b3781861a1c8df4735816e1cd4131476d8d121a1c1638b368e7335ac84c8d688e6b078439c919b02fe05b406180bb00a21a1c17391a104921cd48e58d7f1b36331c1018ccf030e18d4037876d1b420b4e35882d2a39705fc10d8dd3043605b406180b70d0e098431a82251bb2335421186b100de02c416987010edf1f643b751c99ab2086c6a94739816e03246a9873919991cd6124919b026201840bf816d0186014434387350fb21dbc1698d73237f1ac48d8c6351af146860be8d62a33732fc0be82751ac51cd6121818f00e61a1c38087350162074c2cd86210c72437472f4d838d0e46ea3cdc00f01621e6c36947719b0641fc6e2476d8d0e1db43b887e50f721ccc38181d30162166c211863721b9086e0ca821aa3330abc6ec47858fca1e128b9c1950469457e07390eca1ab0c0c1564d878ee61e42690c2f304c5331e03b821d03fd32968ab80b09563011411081950375259e37e80b091a701ec88f483191a20bb210dc07b043608023b1c12b1a251d8617982a08ea3064c558473d80924662167c68719410b2e074816a828b094417640a780f21a543498689002a0124022816b028d018669b81c500f20b2c1398aad0cae192c3438ca505ce029c061816d02fa05fc150911f028a018416788d300a2071403c86891a26358c6b98d590256091467882d301d21dc40a387b902961bde38186f70162105420d841f22e635aa167c1c502fa05fc061864b0d0e19546b18d730d6235e40d4d1a10c71051669b80a702fe05f4344895d0d0e26046b18d730a2a1ac44b391d31af1029e1658ca50ec2014469b81c500f209cc55686890cae192c3438145219a052c06e80e919522604418895d12fe331c6788751023a1c4c16787d9014e45c439e8d5b05e647241508d53035206b488f81fb1ab11d460bb8175217e0acc386c80b0e0f1ff43b142cf8066014438687130fea1f6437387070e7a01a408285e909d647343f487fd0ff61d443b1868d04d60acc15a820d03520b3c0fd4cc79a6e32fe0e28d129953433407481c519511d866528d37038a0b2c34a86570c961a3c183829b233605f48e48761195346c468947618cae192c69b81c505960a6c55682bf0d0e2604159876110121f9c4bf91cd03de361a652cd37038a0b2c32b864b0d0e0ab414d8ca182fa0b82649c7770ffa1d8c1594bcd816e098a4aac7a512371dcc37c473f8e7e1ee437b48d580ee0354112915e91a31fac3bc487d90fa03f408089f890fb255408188f28faf0e246a24739844a0982340c6810c571a343f487fd0ff50ece3aa87dd0e710b2e46891cb10fa2ab434a86930d121a1c48d82cb059a314c46a88d31a6e071468982751aae077488f90d503ae166c6ac8d53004e00ac0c381ad028e052457f81fb02d6030c04c873b079e18d460587f71ad635e41d987d70c552cce0588d2100d1246e4688d3719e207146898c9d0256246a468d1cb10fa2ab434486871a6e01e40e291b501d243340bf91d51a26324c0328d73179a2d4c59986b10a2a23446bc4bcd90fa192c3438655059a09d45e68d57096e0dec0ee4c938d2a1a446498cbf04ea329486a911f194232a411b820b237d32fe65f86890d0e2d4c59986b10a2a331c468d1d3167521f634388d1059a21f28eac68712360b344c051d38d261a1c34791ad0aad47461bd84b6a193119c27590c8a39f118c2a351cd8cce1a028e5c6871ac60b946b1817d1a6d472603c86890292051434a8693004e005407481bb044a05aa3d9c7fd0f651dd63ba87608fd71fb43f551c78e0602c28e2cd43038a348a8e1c1c51a811ea63fe87a8a37f1a1c8df51c185e635028dfcaff059a2af2317d1450b3618ba8dec07903fd46ee0be82e4a373061c10041c582f607128dac0790d1246d28dbc0790d1200c40198cdf19fe46d60748159028d46ce16682b2a36304ac67851af8d0e46b62158634900f202440390bea35734f42fe8d48a3531a1c8d3c4370c69469621580c4a34708ec11e8da28ebb014c6e9875d02ee048a8d0c5c5096d467e0f58d7ca33b1a1c31a519b81d244028ccc193037543b602c818121d9465e3438630a32b030c31a516ba2d6344a893c5d3213232e2312d12700aa1c0439a80b10c4a074a36ac6891b9e42646e646d180aa090405886ff0daa1ccc37d86d10e8e465288cc07b03fe080c10281872231465634390e704e60b7c1738258a2e71a241e5917307a200c40425193831e16a40e9519180aa439c0e885a91b99463e84b90e6a31b1f94399518b81c644928c4cd1b19ea32a48c3c12b0239461634391848dd71f94375516980aa07948b4518583020a1417251838dba355a8c0c053023d45fe2fe8db4a2fb1a2420e84211b6a42646d9512580a644928bdc26b22f342d4159517790121d828bac0c305c945ce344807d21320f2c67183ed1c7d45c60678c9ca2df09ac8b6d0bd0d0145ae0b78d368e931cec3a48254a2d300cc03351679b6a)) (q (ReplayFast.packedGroup 6 0x5cc15f871500a202c437f87e50f161bec3fa86f10d1247e403e91ef1b4616a409a91ff1ba205b4212803123d20212676c07d00e2029c3448dd903fe080c102802b032a0f346d083d11c7200d40438ceca41f02c438187b90fb618a2906c0b904c51b460f286d09c0f014487381e51c0e0bcc6f65209882201441879208a4170144904c38d06d9481e87392050dad383e1798e0ea40b166c3184cd9819e032466c4de580a21e2c399836d071236bc6f2818f03ca073a091c1230161480e3cf8444a3c301ec101801d0d2a1a4403d81ff040603140ca91e0a40310548ffc051071a0dc28fdd1fb1ae547f600f80c4a3f747dc8fcc4cb1ad547de218919ca3c3035c11c514180f6080c015868908620f3a091c6ff0dd601aa053c6870186029c09180c901a245046658d4b21ea18d48f050f19c46388466f84cb21e105b66e98cd51ba2132c87a8dce8247048c05380c30d1205b48a08d47213247248f0519ba23a371a8a0c1232336234c3b191411ab147d638280b09c5347d412282471c36472471451f591a637246e691c9237d47ce6e682af1c351ce639c8d78a3db46fc8f650db8d12436a8f8c6891c36388c84c84cb1c3947be36a84cb1ba547b66e482471c51479e6bc82471ab147561e786f70632385a0b6c16d2336048c3b1d11d1abd05b60b68d628a3f1ac428f416d82461d8c05388d3222e47540b68051237e02c48f391d50ec6048c05380c3017e02ec34491e1079e1bdc18c8d44a3d7126c26051e987a20f2a86ec8d321b9479e157812311a635628f2c12b023d478e05b8260a3c3048c46980a723bf01848d58d4ea3bb17f41df51bf848a46fa8edc51323b30d943258655096d1bde37f87e50f160c24015805107121bdc1b651d784e6075a8eac763084235e28e9d11d1c1d472634391d2a337030c3438635233546d60f8838f229b01448a651a18db60dc28cdc0a702461b74469919b1ac51f5e18483190fae0daa8cdd0dd1a6d44e68c58d1aa26f426472651358fca44da890d1211c8e106472951318df602c2878d0f51c392cde0d4823f1b91048e06186870c6a048a0c1d1171a7a063c0c24123824606040c187158e2a092c1268daa8e2b37041248e28830735e489881230302060c05387151b76388c6a68b371b370abc6e94d53a272393259bc0a71a9a01c40b680c3017e02ec0288689040600ac0c38195079e366c72681e1006a10740c280b10b3616a437d8e410fea354a38ad131024605b40288423226a4684878807101621bfc3f2878b2336355c59b871503ca07843b84b3781762cda38ac42302da014403880b10dfe1f9439986fb0fea1d1c347869503020c0c0e68273236a1ac438a8d6b09961db28dac0bb1b9237840ff8b81840a095238ac07108461a243438b810e2a132c6f651a1814e468469b5135884644c4053816d018602ec0288689236a018469d91c9222e34f48d580b10bfa42641e786ff22c6351c18483190fca35143c59134a393029c0b680c3017e02ec0288203198e086c0158187199634e4037803103c202c40c286fb0b3616a43fa8d471aa71b9c6a951b5884644c4091818102da014403880b10dfe1c043f287d90f161edc8d0919b1ac635ac35884cb0a3d46c634486871b92373c35884cb189d466e06180bb00a21a241d883cf00560c2418c82031b96368c8cd86d4a343048c0c09140a33716a489a5141855e358a898c1230302029c06780c91a6e358c872cd5b199a331c86ec2af1ab1061687281ce8247048c68941838246060c68941239aae048c0c247398d12107421087388247092413a90dd024643c60538d36a1bb029c69b81e103ca356c84bc2af239106160c28d629a4317f46e447158496014406780b10df61fd43a38258830b06146b98d57014e34dc6908715014e34dc038816d01861a1c6af82f31ab6033c8d88d5b084644643688d589a4302dc0f28d5f1a42356a0c2c1851ac5354e1c0838300d51f863fe87e10c811c566ab80c30d0e0b7c1398123049646c2091c05101c605b484b87370f721c54091476d85821db2583c6890d0e2c1c1668b8099e301240854cbf80a2078401a80668ec7030c8ce41c7894a386a090cdd904363682053c1c71aae05fc0e280c30d0e234c8ea812121ba029a090c6890c961954039807521e2373a053c8d31ab205f40e2816d017601443448d5302421d8c6b191b519e2091401880e90162051c37d814b0fea1bc405380828243354c8cd8cbf02fa05b40288121000246dc08e8245226104866a9919b197e05f40b680c3017e02ec02886890242051c013802901ba0f3c08e87130fb21c043c680b1048a091c0ec8e1d1c52166c2e291411c35354e06491a08353091411d8de0824305fc0be81c502da030c028864b0d0e19546a991a1024202c41228247035238a2090d19b197e05b402881210dfd46d666691b519e14686098806101861a1c0688d6f199a43d48d08d6a9aa7052c8eb80a7840a082c6a98193014e06ea8ebc0c9233632fc0b6805101061bd4090c7e50e2204828eac17f1ae5474e2e28638a337071c8cd8d56a39700c40198cd3236a33ca86ec4230c6a43728cdc8d3233635628dfc24d1bb1466e098806101861a1c8cd91a18bfa46c28cdc273018602fc05d868903ae00ac1e78d6aa2e317f46ac513587120db237bc59b03b1071e0e28d13038e) (ReplayFast.packedGroup 6 0x388417082f31c1504de09b80b0999f0e340288cce826702242178d6b081e01c404484371af204cc1238051026e335605886ff0fca1e2c1c68ccf861e0daa099c089086e36bc0998ccf11a61b746e44ccf811210dc2148133071a35e42178433081e02f409886530c96174c66a81ff040a04dc86f807100a2333c6f68db503ca438286fc2410496369a66ac0511b8a368c0f285a921bd04ce6d7813311a6466c6e441339b5e103c03880a70d0e04dc09a915121ca04cc6638dc905c20bcc6e34133811210dc6bc842f081e33540998cd2a2a3022421b8d79085e103c6e78db50267092c09950e580620c3c1ec80850dea1f943c591509b5f36bc06780c921c9486621484331c7d485e02d80c4a42b35646638ccc99cb33946638dd0a42701f434483cf0632007c1e5869102da031406a9080a40337942548d28a2c345846974de582e201c46f251fd886610dc7234daf855e36ba8fdc38d23f3153c72551ef817209828d4c54f1cb5455621484371cb5454602891549b5f05c404480710d1236bc03e842f079e00ac8a8820307621b5421091f71bb14546344842f00fa0f3c01582030d1210bc03e83cf06120ec402886d523de1e2c3f286ff016247dc8df4daf811246a46d784a5224136be8a8824d02e20224038805101621bfc3f2878b1b5e234c6e791d323e312946e651d391a6014418791d323df029c02886890d0e15041b5838d1c1d474e2148dd122ab0e341b54dafa2a209340b8808921e204cc6d7808902e201c48aa9185894a36ca8aac24d00a202c403d81ff040a129437d87f50e8e09346f4825583ca09526d7c24d00e205c402880b10dfe1f94399878b06ca333c6da91671bda07940e7800d06e5333e038805101620c3c1da80e11b4d168e2a78db881c301ec37e87f70da61bec3fa86e700e201441018017004e061c0ca8d7d006a07ac007806b01c20e2467990d31b5d0ed6187805101621bfc3f2878b0b4504ce03d807100a202c4044821b198e07fc1018205030e04cc2528e3b0dfa1fdc36986fb0fea1bc403880511b22338c01a83b4826701c402880b10dfa1fdc36986fb0fea1bc46678035228636d4669830f0265450e02885a903c20612667c6fd0fee1b4c37d87f50de201c40288d95199e0c3c01881338266020a878c24d00e205c402880b10dfe1f943c58dcf1b46450c6e684b521e1450e0289142a2a302248d48d7882431bfc3f287331bb201ec88f8dc1057e1c540538051024207840c48203039a0074013827304ea04a469a511d847e09246d350f19bca346a71cc0511b6637346f4807b040607940c381ce9c1f153c6e84de581c6336613a91248da3397c66c8247084201c4028818f0da216a40c281e51be533666dd91d30db902260448d728da3029c3438e0f05c1168e2d48372876b484404183b5026704cc0074089a3f6029c8fc80890b460abc66c80c901a243c436886dc99b302248fd91f90b460abc6bc824700fa1cd40b9807100a21a2405886fb0dfe1fd43f286f10f3e1e2c6f286dd1bc247c46d08e2119b243c23f1c2090fc537968fd873500e205cc04491f90b460abc6bc824700a202c437f87e50f161bec3fa879f014e05b46f28689213235a46d0c07d00a236826f2ce21223a382a6e5c0b10df61fd43cf86ff0fca1e2c03e8da18d120e3422283d106d60c241e64cd9841210943f1d1e92421168e8fc80a70b46169e06780d10b4e1b460b68d6e8b4702248fd87e31af2091c34491f9213201f439a817300e2014405886ff0fca1ccc2d186d11b42336483d8425079e0c246768de49b431cd403881731af2091c02880b10dfe1f943c58da10b5248026d0d1831b551b466bc8e1b1b661b446f445a3a3f61cd4038817301121f8c6bc824700a202c437f87e50e661a248fc9099014e05b42d18da099db16a46ab45a380e205cc1238051016233b42d14da99c360b841798e049b43336471f4ced99da35a22d1c0a70d0e36ac2d182e099db1bfc3f2878b0b5247fa0b6c07d0d1205b266cc247014e01443438db91c42063c2d482e504e6074a3f1c2af01111d7618c80d5081905b621280d923fa0f3a044c68923f24264053864b0d0e1954044816d11a63724223c2e5052612da0b6c75d23f635e48fc80a70d0e05b422387150482092c1708da70b470bcc6d444478d1201f4101802b079a0f441e78425032a07fc102864b2132194c2e9873502e601c402880b10df61fd4378879f242238e41f980990b4614548aa84471b7216a471f475d811247e48fd873502e601c40288dd91b463724125816d22a21bde38880a70d0e0b94139875d1a3646146e345a799b243d46f845a38d261a442068099026a1a1c5174089a3f201f48fd873502e601c4028868902da022402d88d323de46fc05885a320f610946e586f7079d168e26484cb11a637441c6873500e205cc02891bf01621bfc3f2878b0df61fd43cf8dd90d621a1c8ff85a30b4e19043f187dd0faa322c222860b0c0505b603e80a7018e033c06480d102da080c00e80c5084a37c46638ce4811347ec15f87150d1247e484c807d0e6a05cc038805101621bec3fa86f119da1ac46d081ff040600ac0ca83cf079a109409a8088a42300c4043408987a2081402880b10df61fd43788687011238e404c8a2e9c7333946698ce3199e0e342d481e1229936868fd873500e2))) (q (q (ReplayFast.packedGroup 6 0xabc16686b11ba6451c0e9424b82e201c40288daf0161047e0b8800500e20144218842b086a392c6dc8e3f061e092405886ff0fca1e2c1b986872409001638280051b56047c05386890d0e333c2a0919d0a86071c1c68da90495333e0448071086610dc2178e1b1af238742d4830f2412459c666c78912371fdc3cb4005800a1c162078413082e10448ce90da800b047c002919d0e2a129438248d580f60312382d19d00e205c402880b10dfe1f943c5824b240236ca28dc07d0795092e028838d0e0900160b8811f00e201442198437085e1c5405886ff0fca1e2c0028db3199e36d2002c07102e2014405886fd0fee1e5c37d87f50de210bc21980bd0112092c1c691fd1c7633341de83b90bfa0014671424b80e205c402880b10dfa1fdc3cb86fb0fea1b9c21b8433085e02241258e3b199a246c1dc424b855e01c40b8805101621bfc3f2878b024243c42d4821b229a48240f08d94823f10ec044807100a21a241258ced12c6146c7118dab1c3605cc02e90991c3a467438a8d7901621bec37e86ff0fea1fdc3f286e70e3a1e5c38891670612002c00688d507060e042cd84ad030a348c032811e92c71a2420a84111aa5146e676824b0112467438a919b1aae1a2484c807102e201440588ce712c60abc38087d90f6e1bf43fb879702e20224038851b0241258e1c1805d00e205c402880b10dfe1f9439980890d121a1c184800d0702166c0e98185059a01944b14ce7a12e0abc34490990dfa1fdc3cb808900e21a1c090918b19cd425e37d87f50dce0144002806b03c2425a8cdc6890d0e3904723918b8d62315a001c05101621bec3fa86e700d6000c0c24ced8496022403880510d121a1c05e840f19da388c70d8173213210d470e87151af202c437d86fd0fea1fdc378873b0f2e459c002800d06260c548c58dc90bfa314c0fd83bd0d5e184c1ea9072a317331c0ff8cdf040a0f640435167a3ba0ee46e483d9198e337a46ac68921323874044807100a21a4c3488309000a002c186806b0272385c0f481e10296389c6c5839f0b1a013446a840906b9146e21d86930d121a1c3488ce70d62146c21f83b917da1b54663840899cf39346e983b9198e0f646734ced849601440448ced081e01c40b88715016236bc6c887010fb21edc8b38171081e379428f84ad1a61459e0b8840f21b336ec28f8dc09b5f0abc0904d9181121a243438e411b66391c35882af1b9a086c6c881e1152533b60b8840f017a01c421884351c7636cc12480b10df61bf43fa87f70de21e5c66683b9000a0abc671cdcd198e07fc6718205010d33361ec8ce3198e0abc6e6491b80a20014157806b1b9a078410d8d90849701c40288413071a092c8ce8715199a388c0b9891a999b092c8ce8715071a104c038805102e2246e05886ff0fca1e2c382c36506d60dc4184830f2442459c729424b871a104c03880510496388c6d581730e0a35e438a85a923411c16209808900e2014434384311c3a0c3c3828791a40a4822382c7890f161fdc3f287970dfe0ee405883d90486337c6638dc88497104c038805102e2092c38a80b10dfe1f943c5838d082601441b882af19da0482125c43102e202f41c6841300e2014409b80b1048a09246b58da3061e331c0ff836b19a608143c883d91236484209bc0510dfe1f943c5836b02670c3c6b54089814e1a1c0448daf0266031c06780c901a2358c6ad8ccd05c201dc6b782f308524362099c24b026e1a240448687014e04cc2a0854f094a38fa1ddd19d1af1092e6d7813301121a1c0538137077646746bc841711a601c412582e504e60a4c91284a51b9a34a4123918a877704dc04480a70e0a35e412583bb094a4546329864b0d0e36cc8a88de887771a1c32b864b05c20b9417984a90539092e09b80891b5e071a09bc0890d121a1c05381330a8236bc12581372336467436e83baa33704dc1258133011201c402887051af210842d190df24451c1634381330c690eee2a78e20826f092c34480890d0e029c09985410a8636bc038805108260e3490e88d3233a35e436e8dc9048e11243d287730e0a04da125c3650d12022434380a7026615046d7807100a2092c909919b233a35e48908e0f048e489405891f90bfa0eea912c1310d0e45ac6b18e3185260b921ddc30f00b6029c02886fd0dfe1fdc3f287970f160eec1b5837307a20e0c1c4859b03b2005c011802b242e036471884b906b5383e46986890d0e383c2a0519b814e1a24044868702661504909919b1ad5486e2cd921a849704cc8ce8d79084201c4053921d0496014404485a324471e2c3f286ff026d168e21083650d121a1c053854100a2168c184830f2442459c8fd8370a4431a2490fc07d079d092e343824704961c541708da31b720bcc03d80d921b3436406245a388421a2434380a70a8201441b985a90b454876099919d1af233b4028813301121a2434380a70a82150c8ce8d79071a108490dcda906e1466e1c68133233a35e4210868901121a1c05385410a860144187836b1b531e1c3fa879f089104ce6d780890ca6192c3438433086e35e40998e1b1b5237a436e8db322a3174c0f290e595522ab430f8ab49b53029c3438daf011210cc6d481339b5e022421b8d79086610a4329864b026638848728df10dba36e42e985a903ca2aa2872c0a70d0e36bc04484290266) (ReplayFast.packedGroup 6 0x4da090c3650112194c32581211173174c6bc88af8d121a1c62b8c510c3e31323c8c2af1bc1188e86f8d7882430e3400280a700a21a1c21b8121015a05cc6af8dbb1be60b8417281e505ce09cc09192071ba5048e05e820303fe061c10290948243001409181f50242071e8d182431b4d048609180a70d0e0484172827305c210c4038805101621bfc3f28733038e381c6da41c780e2014466a41238d0e048421880bd071a001403880510246080c0ca81c70c4608f46da8d7d006a07ac03586e70fea1e1c3c84623800a01446d38ded0ee20c3c01a81e100d60c4e37387f50f0e0daa0e3c0bd071a029c34382e105ce048c0ff82050862014405886ff0fca1e2c39981c7232e438c2cd81e5241236d20e3c0a70d0e0b9413980bd1b4e1dc40f0913c82471a1c6e28da3047a07949028002824310c405e838d000a01c40288313038e080c0ca81211b5637846c5823d03ca00d40914121871a00140388051223a0482189c431000a01c402881338d0e06a409980b0838f10c409bc00500e201446e28dc9047e048609b80b0800b022405386890d0e001402d8121081e071c8ce87351af2107418980d9018a22e431188ae86271a243438e551c96484c2a041c7881e1a243438413082e10444b190db0a8247249098e3a824300140538313038e0014469805b0112029c344812118a646746bc8d591ade03640b680c5115e341e2fe8d6a98a735bc2138d68923738846bc80d902da341a3b1ce21084e386a1eac3d51cb6109c72343d79ba2109c6e643d5885610d471f4121838e00144698071014e1a1c09082e504e60a4c1ea919d1af2246c07191db07ae383c123912487ab048400280a70d0e0b9414981c711a60224038805107aa35e48ed83d7085210bc6e88e4b048e1d8a48dc121000a029c34382e50526071c469808900e201446978d1b02da091c695876381621abc48d86fc87ab0d94325865507a904860e3800511a6022403880a700a21d8c8ce91ed01621bf43fb879718a636540388051000a234c3b1919d23da04823b1c1c7000a234c03880510ec6355c8f680b11afe38842148e229aff1bf43fb8797038e0014469808900e236a46cd8429085e45543578e4a9aaf10dc2158e548ec7071c00288d3011201c405380510ec647b405886fd0fee1e5c6c88c539b9238846bc816d0d5e38723b1c42b1c420abc6e841c7800a029c0e3831382e248920e3c1c70ec600120e3c0051afe0c4c62981c71c45314e46983159b360abc8f8431380e2014418a80051afe38a405886fd0fee1e5c46980890d121a1c6298d571b9235e470d9099062638726cac00511a6029c34486871b36150490982af1b3135fe18a800511a6016c044807100a21a2462991ed01621bf43fb87971aae37246bc86af1c3a01f48ea4d57a1ba0012629d19d062b00143b183148da310d470246af861e47721ebc6d11ba50f5621b84b6862b35fc18a81711abe10cc70d43159afe00144698d5723da022403880510d121a1c05886fd0fee1e5c6ca8dc91c3635e484c84331c3a388c189c5fd22ce314c1de8313062a1abc1ea83d720e5365600288d31aae47b4038805101621c043ec87b71afe02246d7851f055e374c2198dcc9aff355c002808900e201441c68d9502e205bc6af8d791a4610bc70e830f22ce1e643f2878b1afd365600288d31aae47b4044807100a202c46ca86fd0fee1e5c84b8e231af210bc70e830f22cd425e00288d31aae47b40388051016236541578da991a6374c2178d998dfe1f943c588d323a6373a6cac38d1aae0014038805101621bfc3f2878b1b22476c6bfcd7f1bfd36460388051024302c415787010fb21edc044851f024135fe02d828903ba166c1b84d57800a234c21b84351abe355c8f94d5f82e205cc7114d5788620014469807100a2355c0588d63048a35626abc6870267481437f87e50f1604cc9054d21814e1a1c6904005814e1a1c0028d2185c20bcc6af4ce39afe02c2125c1731ae5047e12190e6800b001408f8e2101b20224053868919c646746bc824b1c36017484c8d079c3a0314673c68900f63484457424b9af236ac34486530c960d941254ce3800a047c7108dab01121a24329864b084e10ac70d85d319c5047e0028089023e103c673919d1a0e1294344840f0d0e029c2a0854f1c7d341e344840f0d0e029c2a084212351339e34488b70e6a397c210841d226e466a45bc40f2339047e0b8800500e2014408f88b7233a1c5405886ff0fca1e2c67385a3230a047c00288b702e201c402880a7233a1c5405886ff0fca1e2c67385a30d121a1c2a085131bca153c8b04ce78d121a1c05391a90a8122de04486890ca6192c2148433086e455490c8db90497174c667411f800a022405386890d0e047c8ce824b1b7636e46e086b101b222dc45c80c4849705c40388051000a047c8ce871501621c043ec87b719ce092c157805d014e341c72a8dd301b22352683c17119db022428f4ce781121a24329864b0ba6466c671cd79199f16a4626411f82e200140388051017a047c38a80b10df61fd437886e7199e36442138db9055e3744672821b040607fc0188d99002e009c1028cbf010603f40a5810b1a0d333e0b8807100a202c438087d90f6e0224329864b06ca174c86c817100e2014405886ff0fca1ccc05e80890d121a1c12585a9189e)) (q (ReplayFast.packedGroup 6 0x5c400280e30dba188c03880510852038412580b081c3029c343800b05ca09cc17082e7024204dc0b884270852001407186dd0c461bfc3f286f7024603846d9412380a2079409140e38d0e002c09080a705ca04dc12c823b062a46b413980711b720a4c69780e302de449218ac13704b208ec053868700160b94139812100e201440f290e70e6e1ee438180b102e6355c31a4259826e048400591af02e3029c34382e504e60b8417380511ba201ec88f90f7040636e4102818703ca08f484a400b826e0484002808900e20144344817104b2234c59b80b10dfa1fdc38e873b0f2e0c5431c86d1055e38846bc8e1b2132387467385fd23ba0ef4005800d07a204e40fd814b040a082466f80d701411b4631c8315024205c40388051026e001412c88d3166e02c437e87f70f2e1bec3fa86f101121a243688e211af21abc70e807d21ea10943f18cde8da30abc31cc25911a6371c12c88d31b9205c409b8005166e022434a868f0c721db41818b068c73234c0388273051244e218ac12102e201c409b800504b2234c59b8687062a0abc710842b0c7247242cd85b51c3646d4713431591a61a1c6e8842b0c7247242cd85b51b9a46d46eb4259824205c409b808900e2014434486d10e2a02c437e86ff0fee1f943cb8733062a09641578e211c3636ac6bc909903ca38748a291dd0b360c3483e8e168a3f45fc6e04259862a048400280a704b238843b191e11b91096618a817100e20144368871501621c043ec87b7011209646e091850a3d09660b8807100a21b4438a80b10df61fd43a3813701121a2434381e515260b1c12c431582e201c402886d10e2a02c437f87e50e6604dc18a82af1b5635e40f285a922890c56368871502e204dc0388051062a36ac6e48d7903ca01ec2d48d7c8b47061c100820521c10c5604481210da21c140b8807100a21c5405887010fb21edc37f87e50f1604dc18a8dc11b4603842d1851f8a3e36ea070c42501c20c3c6da43158112001409086d10e0a192c32983650ba605c403880510e2a02c437f87e50e6604dc05381e5062a47841b286890d0e37648c885a9059a313a18ac08902421b44382864b0ca60d942e981710e2a04dc05e8429084a1dc4101831503fd1dc66ec8d9b0b5246c2382c64b0ca60d942e986891b72333c72d46d18da205c60b88d628da31b443828005035204dc038805101621dc41578daa8ee31bfc3f287330856014434381e50c5d1c1609082af1c411b4634391ad026e04846dc8dd11c42092403d820303fe05c418ac187040a33b209bc121000a022405386891be204dc18a8dfb0dba369c3688de90266109c8f08dc50bfa2a340f48df707462ebc032895c8da31b746d38dfb0d2a1a24329864b0d220d942d485d318962a2c0f0877103ea17f40fb8ded15ce43d411a4137800a01c40288de102e20c546fd824d01621c043ec87b7026e37a46f08dfb02e20224252851f1be504de0028de102e201c402883151bf6093405886ff0fca1e2c0908089026e234c3c88dc4826f37ec6f881370852168a18ac005024246bc6f841218e0a0482099c6892275048600280890d1204cc18a8121151e111e0f29182824304840028133062a1b746bc91510c4601c409880511b4e111c05881731bba12d46f94447814e014434386ff0fca1ccc2238dc500f6080c1728771030e09cc0f081cc888f1a2484c8ded0112111a18ac1330242022436888d312c622bc6298314915f04cc36888d3011204848cc89628da304cc090808911721b440b8816f1a46357a368c1330e2a1b44090808900e201446b48d791b56258c45781e500f6166c6bed0e1030a08148dc4d6982661c54038805101621bec3fa87470da2048404486890d0e35a46298c57058e09640f291851b7535a609987150112048445c8dc1095a379469a49638d1235e470d8dc92132258a676c07100a202c437f87e50e6602240f290e3039a09cc3b64c538d121a1c8c548b98ca6192c6298e468da3001409981211bc237a46fd84a51be605c40388051049a02c438087d90f6e33b2099c121014e1a1c45c82e50266467414186d082670014099919d014e1a1c172827300e2014421b84351b6639040f2823d02e64464058918f1b9922e609088b911a6467421a91f29a4712d469148b98d0e048445c8635000a01c40288687086e10d46af8db31c3609240f280b10dfe1f9439992051b6601448a28e3891730014099cde9086a4672090c0050112194c32583650266048436e88b898a7174c4574121826604841c68089014e0144344868718a6357c6bc8541115e150c90d4c538266314c46991ed011204841c6807100a21a2405886fb0dfa1fd43fb879f0f2e35a46bc8dc90d5e22cc22291e91c3935a60998c5311a647b4038805101621bec3fa879f011204841c680a7055e1a243438dd918ae112435885430a82374a629c13306ca0224329864b117104de1b2864b0ca6174c34486871bc2369c6fd8df30d6216a46274133a33a048600280890d12048446981330dba04dc0b88d5f1af2372421789639c3a111e2fe8c50826f0224002812111a604cc36e91ed071a01c402886890d0e02c437f87e50f1635e462b8c510c3e0dc2099c121014e1a1c21b81331abe38c48914133886e04841b280a70c961a1c32a8447086200140388051026610c409088d3071a) (q (ReplayFast.packedGroup 6 0x5be05480a701121c540b6816e84b31a1c48882cd128105be1b29121000a01446a78d3b1a9203842d4830f04360dcc69c878f031207843dc8737039d05b634a86930d12111a070c00523bd02a6044800501c205bc07180a911a646fc060808911a607fc0e28689017a029c0a4802701ba103c0eb8273049605b41de8d2f1ba201cc892424b800a01841258d5883ff001403080a71a96353c0b691aa81530014070816f01c602f40448061014e1a2438a80a907aa07fc0e28149004e0374074820307ae17f412c909902da38fa12cc137077a109c71d41ff9a96109c6a3416f817a001403080a70d1210a48aa842f1a96392c0a485fd004e080c6e840a98c960d940708005014e19540b7816d015105be00280e301121c5405e8061014e1a2432b864b02de07140a482a1004e080c0ff824b9a0e35e20ffc64b0ca60d942e98dd3062609620b7c40f017a00140308d4f1a7635248d580750436331c1018d391996061c064914281c3103c06080bd0112001405380510d120344125816f01c60c5446991bf03fe07140a4802701ba03a40ec80e10762426436a8d291a0601cc09580b106f3075c37f8273226903862cd88d3237e001407180d10876103c0308051087216e41bc86d100e602c437d87030fea1ee437387db0db617f407086b10c511b6e06880511a6a3434731803302560e5c03446d18d0e37646e98dd70d620e5c5e84315800a092c0b780e301121c5418a416f817a001403091fd094a10bc0b785fd1c750c56068840f017a029c028868903fe07140a4802701ba03a410181370762426436a8db31a52340c0398275025644a209bc40f000a0184028813700e602c437f87e50e220c542fe8db51a5618e4682431580a234d468686391b8104de20780bd00a204dc6d18d1b00ea09d4058912d231107fe068840f017a001403080510d12351c6a790992356352410d8cc703fe01d469c8ccb040a02c401a83d922ae021a125c0c1017a02240028061014e1a2412581c50292009c0748203237e0c540ec859b0da210bc357838d01a2103c05e8051001604dc6958d0500e600cc0958b328da30224312824a862b02f434480a70292009c10180e901ba071400280610cae192c1508625085e0c54357c1751a6a34ac28fc5fd1a350c568df80d1081e00140308051062a0c4c03980b10dfe1f94388851f00a216a469a8d0d0c7309d48c3431586ca192c32985d301a2103c05e80510d0e002c7298db5026e34ac682818f00e60c52312c1c523b10c5613a812b0c4a2d3a189cdd90b52368a12cc6871bb2368c68d86b104ea2d3a125c0d1081e001403080511a9e093412588d3222e46ac21780e31b95092e0028d4f049a0e34068840f00c234ec2d4824b235610bc122424b800a014410d8cc71a72332c0f09152848b00146a78d3b0b520d9432586530ba60934068840f00a21a1c0718d4d0d62232405886ff0fca1e2c8ff4089800a029c34a86930d1246bc1de80891a86388403c91090292006c0748259000a47146a1868900f2029c0a480e919fe04ac8db8051081e10c421a8e1d1c360c3c12540898d0e18d48d780050c96195421b8435048a0224054c0a91a950916002843701c610d420780c1017a46bc1de80a700a21a240b78d4700e609140e28149016234a406e80e90dfe340c3f2812b0e22047418a82751b6502260028437086a10c4325865501123524054c1c5096d022604488d3000a10dc071840f018202f48d783bd014e014434480a9038a052401380dd01d207642cd920900161e3412287d91a3633d438991e4815302244698005086e038c20791af077a34f412280a88113001421b80e30862103c05e91af077a029c34480891b6a04dc6a4824900e60c4a044c005086e038c20780bd014e1a240448149004e080c31c82450492368a31cc30f00ea0e348d783bd00a2442a044c005086e038c20791af077a1a1c69d82490111111e03c91090292006c074825984b203121dec0d11add0c5600280a700a21a246a381c5029234a401380dd01d2340c09591d702390c4e0e281491a56037466c425981aa05aa125c38d062601a20b8d10f0dcd048600280a70d12350c6e48079024105be00280a70d12351c0908dcc826f001405386891a92373c090d13f0291038e0ba81791a6207146a640a98d0e0226902800b80a201d436d9208800b00140678d5b1a4200140678d5b0242029c0448005019e032406880e300161a240b681371af238742fe8a8d00e2022400280a90242038c09b8d7901a2029c0b7805b12361d8c06780c9001605b470e86af0f321f943c5830f00a2018c1b5416f8242022400280cf01920344071800b0d1204dc66f8d791b5643d470e85fd02de2a3409080e31af2022400280cf019203440058cdf21ea38742fe868900c607a45d783a31c4d05be6d58d790d12194c32585d31c3616a46254137855e048600280cf1ab60014064921481c746bc00280d10192033c005cdf11c420abc6724005800a002c39c40e18d12354a005c8b7000b001404481370016038c6bc86dd0c46038422380510d12194c325868715262a3430f81f70bfa449c54540e1800a002c07186dd0c4635e409b8121011201c409880a700a21a24329864b0d0e05c407091e11b4607945498a8d0c3e2a2c2e983650daa4574528915b0161038609081370016) (ReplayFast.packedGroup 6 0x140308d071ab1037634391a7015707140038d1302ee35ca054c089000e02940568003000a029c02886871a7634fc0f280a900f643dc101820505c20b940c3911a815307940028d49000e000c053868701c234f4172827301561cdc31a86310f7210ac21a859b0f1e352c9048d46800f000c05480e301ba001c099d1f70db9001e05480e301ba029c4698133000e05b421891e68267029c054800301c604cc06e40e3814e169a06ec0a900fa029c344808901ba052401483cf081e10c431180e281bb02a404486892132000c00280510ca6192c69d8d471a7e079411e81371af2174c21085a90306217488c40a9800a018405488d301ba0ef46b591af1ab217f46bc40dd8152234c06e800500c207e46ac416f8d0e038431a864b0caa10dc09040dd800602a4053868705ca0a0c17086950d1e05bc18380078d1201e4053814901ba009c001868705ca0a4c469805b00a205b46548d59081e01cc05880071a2505be00180a9014e04ce34382e5050600146a040a98006195c32580a90266071487e82cf1b060bcc14e4133800a34da054c003014e1a2432b864b0d0e02a417082e5026601e40e28149053a009c1798203038e3562099c003014e1a1c17080051a7608f48e08d3e8153029c34480a900f20524013820302660224002806100a205bc6bc8259084210748be86210daa07940fb8cb882df22dc099c0a901c71a2403c80a70292037401381c50006014434382e5040609cc6548d5900e602c437f87e50e22047468940a98112001469f8d491a7602a4207841d077502a60f280051a9201d400180a700a21a1c05891190dfe34f43f2873322ca0b92044c003000a029c32b864b0d0e0b8417282f323860a72003c05106f1000e6b18089000a02a400188d302de47dc0718689213201f400280a70c96195400382211a8d001e344909900fa029c32586550352001c0028051026506a60028051038a04ce69f91171a9e033c21080b10df61bfc3fa87e50f3e1e2c09987d7244104ce0028d4f084234fc06784251b42352a001c0050006038e07184a90351000e044911d0d1202a484c807d0762001405380030266351c6d980cf038a05240f280e903fd000e04480a90d12426403e80a70c9619540018221838a001e0a48029079e10bc25b4003a23a04dc1d8800500a2353c69f8d3b22c6108406781e50442488418c8d450712000c36b8007039d08860028425085e09146a541378d12426400280a700a21a1c2189141244200a418c90cd1a8a34fc6a38d3b1a7a00dc1c480cf03ca01ac37387f50e5e18ba054c00500c202a411088d301c2071435780a90442234c070868900f2029c0a480e901ba022487e81c5237e04dc028823f1c7634ac6828dcf025601cc12a80b10e6a1294726425580a2440a11fc0a90442234c070868900f2029c0a480e901ba022487e81c5237e014403a823f0162448420d841d094a397a11fc00500c2234c16880510dfe1f94388823f0bfa0c5211fc6ff0fca1c4402883ca844304dc0548089000a1c5413b81c5044205d407184a51a51088604480a9026e1c5413b868900f2029c0a480e921fa0714110823f026508860548715011204dc13b8313044210746bc4221a37a081403a868900f2029c0a480e901ba44240a590fd038a014405886fb0dfe1fd43f286f10dce1c441b282552396346467980830256334c0338221233d095603a805101621bec3fa8747040a09521b2c0511a3e33e431c8da686270c4c6bc4277800a353c0708d3f1a92351c69d8075083a09dc0ba80e3096a343a13bc1e5019e01ec002805101621bfc3f28733095a343c13a85a3039904de0548089000a018409b88d301c2071487e86af237e03843448079014e052407480dd038a0d94890800500c2014413b807501621bfc3f2871105a20ed42fe83cba3ca34321dac051062b479467a42d18a3e34d213bc0511b9e34ac68280730256441212ccded1b8a17f46fd41378152022438a8277038a06a404480a90e2a09dc3448079014e052407480dd004e195c32581c5054243f41b291210d0e04dc1688541097a153c6548259071a47ec72d8db900ea0ed2168c0a901121c543128276826f080c09b427786ca192c32985d3224200143438d4f1a9234ec2d4827705a2321a13bc075000a34fc06783b483ff34a40ff8d02847f36d46958d0503ca07fe13a812b14a906a60ba8d12815302a48ce416f83522cdc6e240a9811210dc05481c50c961954090c435096d02a6002843701c610ac1de8435081e014469f8d491a96351c11f807519a902260028061014e014434480890152350c8e28d7900f205248db802901d233fc095812100e6091c2fe8e1d21320f3c70d840f084a10bc1de8e211c460e340bb8b3282430484054c089014e1a4c3448691015205bc469816d03fe038421d807d07960f3c3ae921682df02a400280a70d1205bc13b807d21320f3c6a38029029109de0b780890152029c0b68276862700148b8806084ef00143438d471a9e34ec070821b094a34e46a681e10d622ad20b7c0890e2a02a400280a700a21a240b783b100fa0f2c1e783d1005600a41848319219a35146a78d3b22c600dc1c4842106e61e1c3c4878f0fea1fdc3dc87810da61cdc19c83370406001403086090aba014488b8d3d031e45148c9800f03d2078413b846921f1))))) (q (q (q (ReplayFast.packedGroup 6 0x41bc33f457b8aba15ea59bc3d907a63baa599c62b20b12c1e21a83048f17104c1c6878b06e10c8e2528323060a16ec12a4ae789960ee2549c04902212a362cb83d695170ff44014a5581e6418a528c77705d528fe029910492c71b1c182495d8ace19ec32f494184b60adc30c809104690d8e2168362923713c42a287bd0f7e1ea43f5848d09120e1c31e867e8e4b13ec04083e70e4a0552464c4b9097a0d6a45cc229116f035404f48afa14e1de235bc2cd20b2417c35b485d8a1e202604c816a900b156c2bc411581d20502087c115002a043a1b1c31f04a90d661ac801906c5200e06b809e9003011c1f9831906b51ffe2c983d68ffb145427485468c7f1ea43e385770c7e121a3fdc46d04051fde1a882028feb19f425b47ed8cfa0a6a18dc659076a092c026831b06b51f961a882208fc71d94853826c8fbf144c16847dd8f561d923edc56500591f6633386828f43111419c84690f411f5e3f486828fab1fac244863d0d051f4608482028f9715942b1802c82a713d40a947c988da09623e1c47305a11e76275879c8f83234417547bb8cea0bf23dcc51f079d1ede3fc917705691ed60ca82008f5b18ac341415380e201bc0a947a58fd61a0a3cfc55d0c051e7623384d28e4b138c3924799802a06ea3cbc50f214a0ae4062807702cd1e5628082768f27011c04e4791809207023c5c17100d51e1e33081c08f0700dc06781f1072a01aa3bfc50902d501a601b838906da05c4034477d885618ca3b9c5330ee311cc12c476d82f603bc0a0476b8c32102a3b1c0b90c6904760ba827502391d7623984fd0a4209623acc0cd007a0f9404347498282441c07a82588e8f036413045c18b76170432f47458ad6197a3a1c50d0d550c8619183210cbd1d0617987348e7f0c741ad473b884e095239cc1110a1a059a39bd18d03991cd606c82628d7f1afc399c02702150be617c86aa8e5f19d4363852b05f91cb636483128e57142c355472786160daa390c4370e090a5614a828f0cbd00ee105803a8e3b0b9c37b471980b206040624715a10e0702389c42708b508ae116822b0d551c4617a82ac8e170bd435547058d7618da381c02b06b91c0631292028dff153c23046fd803a06ea37dd0fb023d1bde13982a28daf0c2c1b642338cea0c120b1c18102c508be11986a7045d08ee11d86d68dbb009c0e146db8b1a0d7a36cc31706bd00ee01d818b01061cfc0fd46d78e9207ea36ac40f0da71884175431d863a0c6c32f46d18d8e19d429583048d9f032c01d82110d9d0a7e0738cf0852f0a5c328829e8d9f01bc899400780de001a0c2c05503091b1602a8ce28d870174846400b8832002a360c24322b11afe02481ba80d70144035406780a2019a036c05100d901a60288068839b01540e6408780de021a0fdc07303f504e6038813886df015c1b7436d80ae0db2041c06f01050dae02b836a86e7015c1b9437180ae0dc20e9c05503a5073e02a81ce83a301540e8411d80a604721dcc075077102160378084877f01d41df46bd8fda1c62357c7ed0f910f563fe83d48d1b1ff43a046418ffa1c8231cc7e50e5918be3f2870a8c4b1fd489843c78fea0f1a311c7f50f2918863bf877c8b4f1dfc3b545a38efe1d622ccc77f0e89165e3e187c08b2b1f0c3da45938f861eb22c8c7c30e4d147e3ee87d489cb1f743e844e38fba1e72270c7dd0f25137e3ee87ca879720241e544dd8ee61eea25ac7730f4912763dc87da87931fdc1e444698fee1e0a223c7f70e55103e402868c87af200c34643d58ff61a321e7c8010d190f363ff868c87971f7c320400f8db2003a1e4c6d3001d0f1e367800e823f015408f43bd8092426a1ddc07d078d028e03b80a2813f01dc04f43b58cc2164a0ebc05b03ad0e0603e83c886f301f41e641db80b6076a0ecc05b03b1077602d81dc83fb01ec0fe420180f608021b2c6870d890c5634386c286271a1c35f43058d0e1af217ec6870d810b4634484de859f1a2427042778d12138a12cc68909b9095602e838082530164094409d80ee027204dc0770135028603b80a0849719842c842458cc2166211fc6610b29088633085968407198c24e414380f2050a0a0c0790281051e03c814683ff1a2427241f980f6080a001c0031979071e0018cb6838b000c65941a9800632620c3c003192d060e0018cc282df1b1c355416d8c2a1aaa0b1c05921fd05861fc845c82931d5409bc7dd0e8504ce06791688247058c354816081c7150423984e281c31a6c35482fe81bb0c1434e82fc8163035413140af80520d82056c07902fe0182055c003195d02a60d89070814f064c0e040898e0202c2030c0d908520312003cca5010d001664e80038d0e029c0018007000a0b941498061011245ac055842f02d9022603080050266000a030c003000a029c34382e505060b8434a868f060e018400280a711a605b407080ab086e35e2030c003000a029c34382e50526234c0b74005814e1a24054807d000a052401483cf085e02aa002c0a900fa022400380a5015a000c00280a70d121a1c69d8d3f00c234f417082e504060b9c139802b02460f3a030c089000a34fc69d81e50d1202a484c8d470762001c05780a5015a018402886530c9647dc6bc85d322c607dc51f914522221b5c87a838d1a9502a60538689015201e40a48027040602a406e824a81c3) (ReplayFast.packedGroup 6 0x32f2107c6051ab61cbc368861d057e14ac36386690cd60f1c1078b4d1106220459a8abf0c5a2e4c59185070e320b640be8b0d10da26dc04c82bb02cd21b609a87758eea0aca38cc5071a3d083e3028d5b0da2187410785050a0e142438c8888841f1b4429586c7041e10ac2ab420f89721cbc16d82bf1ab60f1c30286d10c3a14ac36386870c7a357c1078013004a01dc43688b3114e2e4c44f85570ed61864228832906be1984355848705761e9c42491771a81083e363872f0a561b4430282db09720afc6ad83c70c3a083c4af85570da218746b484b91112294438c4d69913a2e4c4584a51818a035c435495f95d62e4c56a4889982e2e4c5ed486b8576059c3bf884781d2418a38cc6d10c3a21ac39782bf0cd219ac31e884701fe1c6424487dd111121ae4af8b9312911c6638c8a50908f281c5c989ea8e3318f43d483d50912182c07f89ea841f19942ab8455018a1c64008801b00ba229443588b120c612dc83b810d108e20cc09a820e9abf01f490f851b003e347e062876788aa155a302cd5b0e5e1b4430e82bf0a561b1c335863b09fa334c3e1875d026205f41d8843105661d9c2d3851f081e357c1e386050c1607d468f82dd11022afc59189410189357e295866b1abe2e546658b509abf1cbc27e852b0f8605f436382e71a3e0b726adc6d10e5e0afc29586c70cd219ac31d868b09ce12e46af84c30f8604c415987670a3e356c68fc5570cca347c239852b0f861b443ae84310e5e05f425c8d69096e017418f80c508aa0e026b4c6d108621cbc343866501de1db4147871908aa035c6b1865f0d461dfc08880190701358e21883250701357e3638d5f09da13ac2778bdb1656229c4528c2f13f60b6c3168cd908aa03126afc6c7166a31344588c1711660b6c31684f909ee03145038d5f17d12e4e31d83b70c160f3c28f85fe91131cbc29582bf1112358c6658b931669358e39782bf0a562df45c9c4fd0f8604c415948898e5e1b4415f8d69110e2e4c4448b0d0c5a0b6c0628b9505620acc0fb8131026a2b146b189cc9ad31cbc36882bf0a56332c16c8b4d1106220431682b1056603145a881f7026204d455f89b71ac70aec04690aa9abf115466c4d5b8da2187459a875d16a20ec42ff4d599ab223bc08089f49ab303f408189509aaf205408188249aa703f4080883e9a9f1fa43e385769a9b19cc1824d4b88d6352633e865e90ef183c43b4d478d9642426a2cd1904d9350e3d78d2b8b4609ba68dc3331a1b15742bb4cf98c7a343266cc5090aad332e33b82d719f132be239825906c612da43bc3310bc615da271c56110ed0f9e1e784e307cd231615d8619013208d2460c33d069e00b2057c015015d22f616482ea9147011c05148638046075c15480bd00fa01ec319888310c6231446681c91fde3fdc2fe8ffc913715841bd85ce90ff13d43d648778bd6092a089c11311b521d603e80790a060b3a3dbc7b71dee0f4c77947b787b20f747be4213951a151a107c0ff1e31044e4418ccb055221b408982130f6e2124695807700f6008c03c84ef026a3e2c77c8f65041e103c2d382b304ea075c7c447b790da044c1548213109221d445381f70c1a01dc010801300f613e43db8f03029a043479f48759146044c109884909f219ac67187ac908b164c24347d580ee00840098079022205a2109c81d1179044e43681130faa084c6818875108613a482c87e907aa1834422487580ee01e415c850d02d203e4420cd3d20b1084e68d82129077143c204421385521f54335807700f6210427886830fd242dc1ea826b0426083478147d58a8620ec15c87d482270aa4089887f10ea340c43b813519b121fe436811309ea21fc3088b3290ff19ac27a87ad00fa01dc30386130c1a226c46088a30a160d44205411390da0aa427a887f0b2611f40a580770042004c0818113091218f43418ee9195e1fa243fc7f107ae416443f4d41826a0aca69fc4fd1a3d34f63f48d3ba16e09b269bcd3704d934e603b801300f6008c0e082369a6f168c3f986829a6b01dc03d8235045e185c6734d1989be1d5243cc0fd04d9207615c807700f242aa3eac87f10f2207468c826d0faa168c43a840f1a0613a443b4d31859a1d7a697d08904d534ae68188b29a531fa4691d0b704d534862ae85789a3f01f403c8525059d1f5627883d7079a164c3ea489b8c1a226a68dc2b90e71346603b807901f204040b4850d10e9340e03e807909fe340a689c4670911343e27983cc9a1b1224683c26d1a0b168c3d7473980ee008400980790e72048a681c46d04ed33fe0098023037509ee08b827a99f31b2417e4cf584c608ba679c2b700ee004c03d802321261e1c11b4cf1846a02cc1314ced8ac2197a673c013004607023dcc1f70f721802672c07d00f211cc29a81fe99c72334306886c99bf230430488cc99b301e47c146e38dc61fca43fc60d10fd335628a84ce99a701f403c8ccf88e609da665c021017604a2661c0b304c132f63ff848699731aa41834cb783360762659c047013d32be85b83d5042609c21e3c60d03ee1fe48bb82b0834306840d1865e877f10641878373199a0efa02ac05503120f1a20ec41d061e16a41b94ca981963992652c66d0d69327683d82d1092e154c2604c999e2600e47a84c978bc62f1a629c5dd0bae2f02403c8070fcd312e23384ce975f)) (q (ReplayFast.packedGroup 6 0x1af602c8e87070a3a2a248c38b0d7906fe34c86a510ca155a02fc1bf072a017c0c68513070601747938fc900ba016400d8011022212442f9895f8cf212da432c0c1016a37a20e5c211010d06fe02e800700be3ef20c3c7ef0d09017e1c480071e4a37b41c68389000e0e0c6eb40098a26379402e80590cf212dc2488d82800f00441c1801f000e389c1ad848f031a144c02e8059096e19f41544007803600448698ddd000e39c41c78f2e800f38c419485d5000e0e6427087ef0d0a235a003ce27031a3774718800700be05dc283841f0706383c02d8187037e3b9c1fc83f31e7a3d0c7ae8075061e00220dfc3831c1e0f44283805f030e0324018806f02ee107c1c1805b009e17d42c68f21037e019478f8e1b1e3906fe02d804f00023cc40f58818830f061c072c1851ae5017e02c8f14800f38c40c3818d1bba107c71383831c1e016c02c8dd9071e21944af8f171e7a05dc0038eef07fe0fcc2008f5d061e35cc7a18075001308f40f280cf071e013c000914f00be452407283730012072c8924007830e0e0c707895f07a2001c7a18185037e35ce6b982f985f60be20dfc4970981001e064803100b63cf40278011003a079411e8e1b000e3cd4102858d037d219606080b510c9376606080b51bb138c66ee838d1ce138a602e80590cb237c632684b69bbb37c46ee4e279c4e38a46c14e279c4e0e0c00f80111c520d6c1f4818d018202d47a584611b221d746e4882909963c6a714ce270706030405a84b908c1389e02e8e27093639e47a4838d1e99389e7138df11e99389e714838d1c4d38a602e8df11e91389e6c18e789c47197432884b68003033c0f2823d0c4a28fc373800100cd381e06080b51c0d388640391cc9c3b141c1ad4e1b847a06241088007010e0da437a918d039d385e8b6826c9c1f007c00886630cc20d7a703c3f708b9381605a82609a273b7c1ee8e6c8dff13ac689418d8dfe37b40c64dfb803e00441af861506b537de7da838d1f6137ce7de838d1f7d37c624d8d829bdb12e46c14de988ba18542fa4de5870617ca0c6c18d117537861c185f48dff1bfc6eec05d1e4d1bfe1c180c1016a39c41c6838f1bba3d7c37f8f609bbb39c40c683831bba257c1c4838d1eb237846e88f349bc3016c79e81e110b53776738838d1e5a153c7954dd988c239ea0c8c19107951efe33f83cb0fcd06362a1818c8d7b0e1c76b45d18aba18242bc418d8ba206342a587bf0fd61af40978d7f9032416c41b48598ac20ed22d5cd7f1d7516962fa85f30ac208820c2c0b50bea185c13040e5847a013c4b391c7030a0f2487985ab0b4a03940e683cb02321f9c33f88368ba306341c185d110b20e248f58dd7818202d42308fbe90b3030405a805d08c23f1a2e8c18d0706030405a88590ba20e3c432c4611ebd09c685b82708ba306341c180c1016a017443245cd8ba219342e64859831a0e0c06080b500ba2164432c4611eb521660c683830712257c7ac88590bea016c79e85d506a2163479a81e110ca215c34284f3213d21661c1838912be3d6402d8f3d0db63cd40f088589ba740ac6adc389204d1b6e00f80110db5246e6a08d5a90b3219448d88589ba31634528489d9f0a053477e418d913a0e4c0c6838300ba37448f58fbc9ba320cc44e818d1b9f017402c8f7102563c9a6dcc55d1197353c34247f788d6142c3fb48bf8cf2347a44ec05d031a3a72409c619013210320c6c38b11ae1a143f88597031a36e4452418d91960e2c21f889d070a0e3421e8383031a01644098e86831b235c34287f10b2e1fa485b87c7031a09b2409c3510be90636235850b1026013c07c80df0406151c1a8868b0bda22fc2be85770b360632465c8d707161a143f885970fd21f1c21f889d070a0e3476c8dcd06a222fc2a3868b0aee15744654dcd870613026e5c2c7217d0ee618783b89b9302fc00d906285c702fc17782e29b8f06c41354d3d9a7a1a126e2ce65029a3a3a188c1b30c2215f20c6c18d062200fc0078d8706e537066d48eca9b771d4c1364db989e2151a6dac05d00b23a341c58e889b670e347e44daf80ba3a941c58e9c9b570ce423486e88f3704446c84119823604643cd4da9871a0e4c8114da78c2e424a6d1c1c11b43185c3554d9b82021232034c30b00d1366668c826a9b2b040442c4d79903235e440d4d9180b2362e74b8f2302563db26c1c01b00220442406c621101935fe0ef8ec290bb0aec42e4d7da14e1efa6bcc1c9105d35ce05a82629aaf354c6ab4d6f83e239ca434c1ad036221a26b5c5030d5535a602d8f2f1e3e07a47384d5f80ca3a5a6adc05b1d6e3fc40f58fd29a8307940f08fde9a3f017402d8b938ac2173a528c011003a07024afc0c1016a1182444c05b00b20b5c14b4185847a0612441c50302d52206845825490db10d412a47698cee0c4a26bc4d720c51c6686581d6848711d4192865e83a7090c0e946058096126c1b0459582b204521edc50107821dca1e3c7c10d09056e0ad8114841f19a41078c810e5e19ac368820f16a20b6c3028d5b057e18f43168c51078e289c09a82b30eca1da42d387ab0b2a103c26987190a0a141c61983db180d1c6646588cd018a14ac363863d097230cc1ed8767180d0f6e1ed8486878f1b4431688cb119a031429586c70c7a142425c8557186612f422a8a511792301c57e832f0c26) (ReplayFast.packedGroup 6 0x30405a800108c1007e28582028003001c004812b101e04141c78389001e0e0c2a7805b009e3f047ce8fc302ee107c0c280011f510026007800701be018c0828383000a007c00485550a9e154c7518c9b1d36111c71483871d2a3a940df80390bea37741104039993600e2004c00f001100e67328ca900a9007e07c8383018202d4260846b0406142c22d8008801f018c00f800f020a001c01c883280eb13ac233848680730e0c70780df018202d402d804f02563a4c7508e07026606147328e95007232a402a84c108b60f441a8811b0231015602d8e93047a01bc002804f0a861b3c2a78ea302ee107c6c1912509ba09cc13a851d1d321ab4171401f801e04140038055070604ac00f80c1016a12e42308ea0803f007c008835f117e016c75280750b423a4a03ac10111410156407800f07060ca400380df020a007c008883702720d7c1ad84c1104a01d46f286830fd21fbc3f387a909c2015441c81b51a3e20bc1b383690bba0e64019819102ee05d471041918a86016c02791810e1e1c5c26e83c91f9a0fa42a78fa11f9e3f2c0c884c70a3106d641b801f00220e0c09c835f00ea37ec34187e9216e19340c483b48273003c00380df00ba016424784b9105635fc3f487f10e0e165c2a5854d0a2605dc1fd84f509d212dc387867d0cea444c40d8839027246ca0c4c1a704d50586275846707fd01d633286691a3e20ba02ac05d00b219d42958d1f096e32bc232882909d6121a01fc6b320be1a0a007c105071a0e0c707800700c603e402a800f000a36bc73283f501ca130474a80d3007e1fdc03a411994a23a4203ac373020900fe02d8e93047a02d400f801106ba027c2b6858d040a3a4401f818903be06d43948639222a1d2c0e6871d04a5003e02a810500c6001c00f801111920e346d7800f007e1bb2007c38d1cca0fcc74f830f00ea016c7498383000a383c6d78de501ca3a5411e80d3082610ec06f804f0bea42842c68e910312077c00783c902321cc40e64055820a001c06f8063007205840e78497071a0e0c00f8011000a36bc1f7835d0b1201521f7c43b21420dca0e7c007020a018c0b081cf06a20dce1c68de11b5d073e1c18373003e03049108007020a018c0b084970072037c008835d00ab15b4037838d0706383c02d8e931b5e16340e58e911d2a062411e81df042206d4394911500aa0d9c0e743738182007c1f8838083970be4156411b831208f40ef81cb1c361bd408d873682c3033401c807f071a10ec1c18e0f0182016c027801f00220d6c1e8837324420fbc6e6841d0db63a4c74881610aa203947518e9502ee077c70d416187de03e42ab85211b92048c6a98160883b0e346d74373870637ec00f801106b610ec84184c0801f0e0c6fd84131c1e037c060804f1d3e39946d78075061e0fd436d8d731d223a5401f818901a608f40078a3f1b0e05dc0ba841d06e63a8c74c8ea70b361c1237bca8d0a991bb66e88e908dd7191c32184b68d9f154c70e4185800a030405a8735030a11842fa82610aa619846a34447800a0e0c06080b519363a6c1c38ea50e6a0614230855305f10ffe3d4848682c303e46e281231029018e00380f91b22018c74b4133818202d40b040638266018c40c43f5803e00441ff8e30826704141c7838d00ba016c22381331ba63fe481a8cbf1ba23f9a099c007088e04141c480ab0706030405a805b07ea38047fa8cbf02663f9480882610e6a089c23085531a8d0fd60038033088e019c05583830d9e0fd46e8891a87eb381c70780c1016a1cd422e846104c20fd46a346cf820a0e3c7dc4447888e04141c68fb48c5f037c8c044478706030405a846100b2153c7b680070dce1c7c06f8fb707f705dc8c0432d831208f4367808305ce1bd48c686f70399020e108808280bf143402f432b86560e4c1ca9048865740f41cb903e823b0e5471541059bda001c02e805b1f623e7c1968fab020a3814114811d044a3e540f080b50022027402e8d67038e0e0c0608d7310ae142422d885b087e3f1a08ece05045201746b381c71ae60fec1ff8446820b017402c8f7101be016c7cf80f91b9e00cc1c1804f003e004477e806f0192389c08e86f50106021410283d10dfa3e5465f81890dd20f24384832b020a3ef423e835a823b389c02e8efd019201647b880df00b63e7c07c8dcf00660e0c375862f225e019c65f8105023a07a47ca847d1f763f2436d8741088f3ef41c98fc6865b001c02e8ded017e006c196814b113a001c6f6805d065a052c07c8dcf00b63e7c09986ed0e9a08f40f280cf016a00445c0809a865b017402c8f7101be03e46e7805b1f3e04cc37386e9088e1c2437980cf00660e0c027810508fa38e47e38e3b1f7a0cbc19680851bd23bf47d28ab11f2a015403a881107da3f1271dc05d003e00441ad83d107f2021477e4e3980b601747cf81e50706007c008801d08760e4c1cb8df31f921b6c1af8f950ada06240da8205040e08047d24e31892e0d6a37ec0110df9389e05f805d0036052c44ec141113938762aa86aa9bdb017474e4de980e6063c1e44de5803e00442828e1c9bbb004400e822b0375376632c82029baf13040c6c50b00bf11ac101400980ba3a6c75083851d39001e02f8007031a017474e8e9b1ce20e1c0048ea4837f144c0df4d8380de08f406591f490cb017402d86790b9d))) (q (q (ReplayFast.packedGroup 6 0x2d3e333866b0cd22d3a546d0990a362a3425b4b1d89e613a458e4c97992e102a778c31907013bae3338d369dd3322c3068b029dbf18f42694e8d9d1a182c3068ad49d8732243068b009d773a343058be89d4f183455f4e9f88ca3a7a751c631206d22062b285611101204630a88109d3f268c1014b2f965e13b458f4e9b834e45ba74cd08703753a3e0d6826a9d1b301c3098afc9d1713d427989e89d130c641bc4b538cce19ac5a94e8798ee184457e4e859a52473239bc7370d093a0e27984e917cd3a0627987ac82a313d40a84e6d835a39b273fc1b3036228ea164c0fd059139ee33d85690cbd31160d981b11489310e6228c4309de284a622c4e909ea28225fcc15904052fb65fc84e909e62fb2598cb3909d22cc25fccbf909da31125b3c43f0a892d965b28b6709da2dea5b2c4e909e62d9273cc9c309d22712736c667197d3996025835c9cc713d44254e5f8d06069c39b4c058cce19a46024bf7835a2a524f6cbf713da13cc5094bf789f613d45fb4bef97de13cc27a89e49cb713cc27a89be9cab13ec4c84bef97de13ec5054e539ca62fe427d8a149ca713cc27a89ee9c9b13fc2368e4b809a01241014e479c8e13a427789f29c8f304c27a89f08dbf1b7c33f4e418c161aca71fc609175e34325fdcbfb21de19b2422c61107a91f3642287cc946b06cc0d88a349c4f13e47134e3b8a1e431271cc4eb09ee2f8a718c1010911389e27584f114011ace33487ac8cdb187c33686b29c3b119c65e47d78fc21f5a70dc3350c7d383e27584f709e22f82703c1011b69381627c8dce9bf706b453f4df39a0e12323edc245076a0d543ed4ced8cfa33b26f6cd2920b137a603f815687df178c1f74d7f8cd235fa6f2c045014537860d9826a9a5734ac2074ddd879e147c5fd4dd38c12374a5fdc55f0c3e17fa579c43101892b4e57986110c1e2b4a579caf30c262fea6e9c60d0c162b426e8c64f05a1373e0818db49b9b37346e789df09e627ca6e7c4f509f62f526e6c4f709e213e44f14dc9808a02725b1cb6309f627026e2c24f046136d667c8d369b5f11cc3fa42c9859236ea6cac3250ad520160d888049b0710941c04d7f8bae19fa6b9c67705f91ffe3ff848c9aa70c7c21683809a9f18241ea4d4b8ac2347e33c865e8fa31a1c3e84d1b884a118254fc5e90bba2a7a65fc7370d0532a62f189d8992f487c212840c80e701f4016810b00e51f4633a865e8f4b142c1a987d08ecb1d9433387a498a70b0431c48938002224a5dfc2c90c712e062d28244951b030c09448138186204a528c131056928fe01480190221268e07c826c930f114c0624967820209b248dc667117d20c64188682917f0404864479f8c121e7a44ec43b06e51ad633782c90d6921ae192921e90b71b2418248578cf2174a3dfc55f0cd21efa41ec67706c920ae16391cd215a0ac240cc26d217a47320d1c1a3032a0ed2409c1f90056487a408c34709c5050e0bd80ef0285203e6948684900f1fa434247af8c3e31923c5c61f185d1da6081810111f11d0609484b68e6f09c43f4473188ee197a396c477024a1fd2394c61f0ebd1c96092847701ed1c7e45782ec8e03034c38047178aba02a62f280a88e1f00640e047098c861aaa382c01d03f11bf612d82388ddb118c34246db856a42d413546d3900e1a0a35ec6d30f5d1ade1a3822086930d2420646398f824162312c3550af706e411045539e8e3d4c3588f4e8aa328b40818c348a3b0f543f491cc8a331fa433f44dd82061372270c001107913766a1848c89af02dc0fc80270281131e33387ac892318ac34244878eda12da223c50910d50c8e2558322883b19bc35b40078bae001a1ffc6130e490fee068878a801703440054173887605ca1fac38f09210fbe3048d1a8793198c6a543998bae325a041c17f01050dce287881286df18242bd4369859242e2196c6c90659046e0bf811a80ab16c402a43678a360e0423680738632080a038c07100e60ad210bc1b3042d0cb616b876885c719d439642758326076a129c65b0b9d074e32e829c839f0c2c1b740a181ae02820dfc4310c65063e0c781d2836b14d43e141a98d8e0bf20c2c4eb030906460c88c770c1e301a0c8c60b0c122ff20c2c4f909ee27820b9c38d065504e633d85610b9104ce5e18c53177d046e07a84d6823311b4168410582fe0452072c4ef2181037e32f831d014b15a40164083885e13642a0406f81de43b2033c067035a06c44d14067930e06cc4c940638cf2172202ac64d0c8a194c32c804fa196076201cc047013500ce18584130eb21bd48a4836a801f183c2bb40078cd2156c6a7867e800301640008105000e39fc1c180c1016a118400740098a1e05aa003c00100c60414003800900720e3c1c480330a9e0e0c02780a500b202fc02d801b1ede3da47bb8f75026606146e881731de23dac7b38f6303ca05040a5832c809f0e3c1c480330a9e01641c1805b009e3dbc7b48f771eea04cc0c2841f1de23dac03780c903ca08f44b386250de61b9c0338dd11ece03f4041403980b2000473f4009800200e402c8e8b1b6a041400480551ba23a0202ac059000200e4745838300c606a408280091c1e37946da800701ca3a1402d8e8303be206425c8d9480730414000800f80b20e347b9400980b21af41c4838d1ef90006082805d001e00241c48df30706) (ReplayFast.packedGroup 6 0x46160bf81408387013401683430385460e014835ca0fb00ac014907ca303185c125419b8336075a02ac05521a208828bfc3191e6945f627e852505a145c627f81b49b3345bc31d8d98a2db13e46da41c3809a070a8b5c4f5042545a607784b6a2cf19641688277064a3cd21ddc42f0775459627783d4a2c7013487c51618a6a42aa2d4c5a90b3e40b28aecaad22b7182c53a485380f601dc117885286d71064187836a823313fc08c4e0f9c1e151a821c2d705513d5615f8e0e9e77033c035436f83620dba78ec221105932961a5861709c523762788db4918f0b0415948b189e60f52455c131236522a61c49042911f1434851487390e6000425d888e910b473c86148738cea19e433e8873118e22a400d8011106e0444080888511ba02fc02e805b05ca09b4166874f1e763d5482e85a9194921ce45d867d115621cc2788e07103522ae33286830fd21c1c85b915b115622c43f487a9114a3c7441948ab894e19d428187c3026209b48d988ab020220e28adcd5704d9456633a805d00b211cc29a84b6a2af04ac752515580b601648a9c65b0c9a0a7274fd0b707960f542738e9ea2a319ec88e865b0541453e30b8dd90441446e0d081f8a0d302648344fcb8c123f2a723c6cb19b1389e7138e468c4b18643124d0d8c1234323f2c6150fc9444e27e9112a06f140c81b4c9d8c2e446a203c3a71939101620386a508091c7e38f826ca29b096c06251478d8e14ac2ab514589da0f3289bc6c709fa44da8a1c77d06294506081826ca1530394854826c8f831f0433f513f81fa34da89ec3c104b144ee277846701fe1c8e244872301c944e616c80c4a26f14942ab4987930e43c289acc890c163032899c1f9046d44c628a90b88dfb023437e512f80ee01f4205512d80f201f413b512986c61cec2015127824a0a7286dd0c521b5448e2b183430495448612283b50ac60d6a70ec4eb1c390a6e32d864d0535445e28191168b87170c32f511f85721dfa0b0c7e902c22b2a88ec67b0b9d11c6236847120c5446e2b281b70769068e0d181f8a23305ac0b380e91525445e66990e7005943d687a8b9e9ec719f47b1421583ee0852889c5210f8522be0d688aea223081c174510b868611bc10147318cf21cc2884c69d02d543e603e90f8a20b13c454350fd8d1243f2881c2c7056543fe1568298a1fb43146a45037827a40da6a4c4731a91038e07182ce81df05ec0778128a1f705f483146db83ee1b6a3ccc0270f3143e618c802c83f717f40fd47538ea609aa264c7070fc213241594a6194c206b456344338866095287ac2c116b143c616382ea915f3bcc457826a9bef37dc74b50e78a0611ec09e90e721df3cd413b50e78a0641841688381027a422a86fc13b05a121560008d4110a90fee01a83faa17b19ec862865ea11b0b1c85e4f4b89e63d2a6a0d08d1d5a35047e950dd87160e5c76550db8cfa1cc286ccb4f0f59431613290c485c3016c17050d38502197a864c4af0946197a855c47320c14236855908ca18b099c0164f6d8cce3db201fc667007d4226278826b0c164222860c2ad015542fe27990aea17b0b3458750af887e15321f3c43f07cd42ae0f581df1d6d427e767901703ca3fea84dc8c1212f19f423b82670cbd20ee04c883aa12b19f432e8298a1230b1c158508d9fe23504760507d84d20c7283dc04b022141ce09387f4a0e303ac076865ea047408c7f881e91d8141be0bf8166a0d3143c3b550618a06096279ec475064d3cb679e84f11e590b8602c80bf05c20a5a81fc08d02cd40f6062808d088d40de23d82d0a047079c0f88eb69ff311e41c04ff78cf2172a58dc5e3163521de2ae88769feb199c3358b569fdf06cc7424fe583ea0ec43014fcf855a0a5a7e5c55d0bfd17662ec8c849f93178c2f28a669f8b199c62b4fc18cf6172a7dfcc1709da2f6a7dec3351f7930662758aea97d72fac27584ed17b92fae60c84f717d53ef61998ba488ab115422680c49f772ccc2638b4a951b3d945464fab89da2fca6cccd990af13ea633c865f014b159c0524fa5867e080a369c6670da5061e0c3857886df36641b74d058c1234127d0c4750ace347a378c0d30889188e31186f0830f137c0c34d2181a6090487047d78cd61f5a682c67f20de3482245cd0509153d867b0874e951329bc2768a888f5f1ebc6384f9f8262059236ec0490db93e7608090b29d0f3a1c306860915e93e560d88dd29e8713c47a14f8ba15e1bfa7c4c1b114853df619980749eeb3a7c3f04f738366374e6cc8d20930f22bc13645ad839216b2225c44b130d2b4e6e98ad29ee305940b38f6f808604427b6d0610d053da623a87d09ecf00044474f65885e146a7b1c4750cbd3d863d884ce9eb710fc5d44f4f808e05a27a6c1011a0f341c37f4f4b887e1bda7a4c8c104953d1e19480749e8713a460b4f3f869e08fa79ecc2109ee2fd279ac42f07013cb62798bda9e4b15840314f1d82021bfa78dc561047d018e1bd80629e33133c707c51305f9304e7078c128dc319ac37080749e2f427c3414acb9596184c3058ade95972f643068aca9e2b119c8344ebb802e00ac1ad4c13982613cc2748bd298272f542768c1282c3058475d4ced8cc233b266ac46719a93bf6619860d15c13be654c85e917753bde2878615003202541aa8c9684f319ac13c4ef384a20ba240fc001103d)) (q (ReplayFast.packedGroup 6 0x13c47ce522f826247123eec7dd056548b635d91a6a45703f408089c0a453198431290fca44f19cc29783058c5a0c12912c3472351488e36483009daf05040a3817f04b13b5676b83d91da93dee3db8f7aa37b012c51f835e93ef27dc4a9c10301fa254a26ec4f909b940062068501243e10127ecc67305f93f5616e82fc96c301ac3739115023e0b041668b6095cf106c5734f9982ce010c0b24f918496158c64b4f8fa37a333a2ecd08d16b104ce09985d9153f178c54f45d98bb231ea749c5271eb93a467488e931d2a07847cc4e9383d6077c7494e919f223a440f28f8e9d7b1f2c11f4325864a0de275ac1b122dd3abe75790011fda07847724eaf9d6a3af40f78fd886df3f540f48eae86a70cd41b7401f86a6007a79fc5610bd63cfa7e2c2bb02c93c267848fc4a043408480382af1f193c261078c409e0b00a400c810a9e03040407e89fa86c70e942dc836295e701f402d8af28a3710941f6851a841308247848f01040e3c12910c0fd14590bfe34c86a705fd42062289080a43b05fc831521b944e44fc64452198d960ae418042178c1206cc8e281f7042e053413752158c2e08828f8c1f72355398e73188baa00747c427c84f518453f8606b809a9077186441d4fdd8cb6193414c4921821e362a487c90f059a2482108c2b906050826104900304163f82104c21104123f72884c69b22110e660be8122826704cc1cc8bcea427117490884610c32351a36bc413070a1b5a869c5b30c6512be09484a3095e434a908c45d0a0e11828d2c0d92349171e90f83810a020b422e1c5bf0b8e197a2dec5bd0b85482e0628263086e332a0fdc24703f5481e1c28726a40b1414101437188420dc28fec7e30565474e15d808d02d5464e308860f15b145b61638b8c971f2d2c1608b8e96170b1c1668b0a894312ac250865e9243243c1608932921f243c49050f5a11a43d286fd0591695427e5bb8103139d256e3b4895a920f43143f648e191c203f4080899e91c3241c08188e09ebb140c86f4f598a1e100a777d1931e452cde59b8f589ddb3bb47ae83dd1ddd3bb61f283d31dd9029e33080a6a047011c33086630632474a7fdc1b111bd36fe0d88a9a8b3b16742cf85a11c8916766df859d1b613f4e4aa84449d6f0ab46564ead9d5a3fa47fd81e11d9d3ab675b81e903c63ab275bcfd303de3ada4fbc8f1020227da7e8d023213d243e163890e9d6b078c0f48eb29d57150407180c49d5303cc0a045ab8b563ad47e88ea90b563ad47e88eaa9db32cb41608b789d6b16ac0f681ef03c63ad2754c1e71d51347e1c683851db1338e2358d1e87370e6c125484982064702244c615109103fe23380ff091122ce82c90ad20a5229e03b80790a1a462a44bc0fd216521262858351225d20d644b88db106a2124453489780ee01e407c8123112d212668188b300ee01e427384ef09da212444f91b10246126c89748a791b620d413687570b22229c8fe8ce32165229e68188b301ca212241ac83500ee008400980790222229c091810122da2122456c50902dd225e41a80fd10912256456889709d22252456c4ed09e622b2406c80d06d1038e34480bd017601f403c80e2a4070b5c39750758c3241d2900c4f50da947fe15b8112865717541c7832a9fa307a40f881ef1fa147f615d8738a3f702ec08982dc84a71944129485fa2ee0aca429c85f03ee214a0ffc47303fd1f6e30a87daa3f300ac0148268a3ef18541254dd98a160d446ec87e4a30b182c27d83d49f2b18247ca4d459a8a343246ac2370e0a23523cac02908f21e548c28258a3e72dc427a89c0975f178c5d751f193fa13c450951d98d1646de2f291b69f570aec8ec416f8d0e05ba73cce7909ea13bc5bd4e838782148c12c4c3f9d063eac61f457b8c2e0d5c2bd51ed846e47ae06a809ca3d315940db87e4846714d41194c93858e324c87851e7866a34328efccc123be395a8eac38d072647528f2c9150206238a8f0c43104b147568ea8e42a3bf0e34721412182420c128eec60f1b3139fe06880cf1bdd2fde73f8bf715d9476e33085f4a3b3453418151d787da035c212845ca37318448dc51d59c6a013436c4781a21e1e028e9c3f306c11f0633587c08db3198433186d8a39f04044c151cb86f6472633085d6a38f19ec15051c583ee0ad28e1c1b11d0916b633885ac9b8b0b0482982e903ea37128e0c4f921651d0e33182bb0e85121e24381fea37f03e469e51bd820a09628dcc1b31b3118fe31f85188e07005c38151b7836236628dac617219d436e30b83b49fe7436c0164fd78cea14fc17e46e3859a19ac2ef90b10dc647322d5cfd70b563ac27ebcfd703ca07847f04fd79fae07ac7f951b18d4a1a9c0b3479183261e428d7c04510052ebe5d783eea3570b341585193a3263bea8d4c6150489468e07480ed05a1468628682029b5700dc18683dd1b56467e064806aa33b18c4319843705f93fc67f88fe9202e077c7fd4ff1a33a07b40f18ff0a33b3f7c0f38fd2a3371b2489c82fc901b203445e519789f20f528c9c14d1f05175e2eb91931565175e8cb85d7154146660d881ad1575175e2eb8aa8a32f177c2f28c74a32731ec2ed8c848bcf179c63d428b83ba076414590caa32313b4503518fa0e2042a8c5c2b902cd0db60d08200861f0c3c20c836ca31302dc061845ca30f05048c1c0152305) (q (ReplayFast.packedGroup 6 0xab414d47658eca440a3efc2bb01961f7a3f1c68b12923c045ed8db518191f7e345926f0ef718249418c88894f0a8c15d86a90f860a9415b8ca0854b11cc35486a30d3a14d411981b524f60964218876d054a1fd2151c2b70d521a74151853511fa06d2151c0cb05760adc253877b05820b1c4dd8ed90206043c1518f228ef70aec06584a70d1611cc35482eb0eee1dec85b87070b2e09b4159813122260b4428985470fbe040c50a880d13651f7e612880d164919be33782cd0d521b4c34185130fd21f0c38388aa894f0adc15d80cb0d1611cc35487df094e26a46e78b048fbf0adc58782bb0196043c15b82df05461f7c1668fac8fbf2de43b48f22894f19ac3418d370fd21f9c927870720ba0b348d987df21710b863f191b2854b16ec31942759916182463e421f968e18245a840cb843e0f6c15d86a9097611cc351869d054a032c29a917124f61db419187f481970adc152894705c21a5435186a90576087c3ca827508e644b4065801f22da00b48628907194203da065c0f9019510ce2e1829c81970adc15d84bb0196243c2538432928f0adc15644a78c12129c5c5923f18f9243e4878609127a25fc4c085e31031243e4b98eeb12e9129e50d8c7e854b0adc15282b70d3a243c16f80cb0576129c7d68b0b0c12251c5a98d3701fa28ac8738994928f423464644a7856e1a7448784a692471db46c584a6921f14d48b888fd8cea0bf42bac17d1fa9129e16f890f1f5910ce6448c8b0cce486a13ac67d08e60994865916d0539087e25d82750196259423982bb056e1aa45b38433040603e410f84a71dd62e9c2f18fc30aea1cda253cb69247e3002219c2b701961aa415d896522da2d9c24d82ad1b16250c4a6894b21ce23f213ac0cb044712ec2fa421f96da261c60840cb92ca032c1a886a905762d9c1a184730d461a548b6849b043e14dc25382230cbe3aa479a8cce8447144c1a885610446251c4a6894b128a00fe30f803e84470adc1568d8a843f1aa43e482bb22da032c1a8847316ba1aa415b82bb0196126c8b6835116ce259433e82a71b16248c489894d177e252a065c47305761aa410180cb0c9a129c94240cb8d5212ec15d8473040645b4065821f05761a8c34a857b231d087e2b085f281970aec78282b708e61aa435186950d3a1a9c122824b0456088c10f83bd0c9a15841568caf248a10cc29a82df04ea3f447d78efb1f4e3e8c7d88e971f5a3e6c01e838901962d824b2c47305761aa435383d112ca4a0494391232516080c125916d1f1e354c79a8df0a517259494083570d4e4a1c89186a905760f445b382b70d461a5424d916d25160ab433e8473225a0b8487e90c50ac24912943c6a90576259494083d116ce11cc89682b70d464a1c101910b22da0d5c2c0928b21fa0ab4170528b85be4a261538fad1b16243a943c6a905764a041e884bb08e60adc7c784b922da126c7828d5325120a9c22c9286a51311cc79a87f4a50f3ebc1f18fb4a50b15ec8d1810aa5034a0430582bb250730cc7028a26a5030f4489a527f858e1b4a93ec4b7074a0e74125527b88e614d40da867505fa1f4493cc17d1d5149de8b68caea4eb46240a052738a42155a4b2c9650c1e1a2c938c2bb24df28646148dcf18f545b625490af8eda1f0a5c7cdcb185a381450e4b0b96162e3a6beca19171631f46148bc5858e040c6dd4b4998fe2e344068b4892cb0aec15b86a912c91f7e09887de92cb183c1e884b9097625945b38a1d178a25d407e826d18c235f485f4b6788e614d48b886750f921db45aecd53096d259625d84b90c1e286c333896516ce144c3e181310fb21fa43f887070b2e440c307868b215e2d724b2ca0b227e259250dca1b12e603f48b64b678c1e1a2c36987d90fe2165c5b382c716b945b65c6916d1b7549ae328864924d532a66548a18960f14f4583526d8ca249ae32b865d223549a676b8276a4cf03cc0a35265859a42e270dc60f1c350b4e0bc82d281ff13ac07f4d1f8716347a671c66319c51e561e18794842b183410a50e78bca470a378c4170de11bf601390e688330ae437e43b988320ee2931c0d924a1481e2099206a44f150c784425d81b209727d2c50b1f493a0e27e8e82a33f00c48cf47678a0e1d9a874c6c7244d1f2627f87c882f705ec87452618d0e192c32986310b9e10d431a4033870a00ca92fc2b72265374e3048dd29a43105c69050e7802a439a7b9c60d1ee535263448d489103158c4404cd589d6335273dc2651cf51d9e3658766a177012485d43f3808e0c641f9835c85a7093416942f185e20bdc35541d38c9e074a907c1790d62483a6e0cdc120551bb61a384028c7f13cc19a863e8a8b1bb486344cd8a8a133421d83b11eb142c62b685ee8ce319c4858525d83b243442b283b4a34f15848d385c8a4b707540d2416f8a0e05ba7cfc0f91f3d49662b087e49c3713dc70d4da18cc236826bfc007065235fc3f48e9f0fcd495e62b8135145d4956642861f1911494e280861507860d04205525188561182927cb7902062742926c5371eb9492e2b481f8a49303c413451bd893646f2923d1f906414916027829ca48719ac340444588261112920c1b31a45014e0298051025948fe3ec923ba4761fca91ec2c724721b4a91dc62121e148e628987c30262324a91bc3d50eee43c291acd290fb148ce27887aca463) (ReplayFast.packedGroup 6 0x41608289d1162213d45994105a40218e44dd4073854a01cc5188c73173e2d6427a83be80e701cc5098b87167e0b244b54073a11a1aa403989cf09ea42cc07e893080e7480491c8104807f001c33e86790cca0adc15d80cb00e60a9401f86a90a3e152c8019237139d152e2a584f121b1152e91e89c08a3f0a9435484f50ff245dc28f86e50a261f0c09890d90bb1147e86c908c80e7001c33e82b70576032c15286650cf200fc039884914260fa650689b30dc62642039c0070cfa0adc15d80cb054a199433c803f1846307c59286e314f900fe28f8965007e48cc4ff403f89ea4362003c2b705760a9406584730d52001c1688513007e01cc4b282a50d4e0fa428fca15109230921f4d16b13a227fc278923307aa34bc24886b30c7a202c0d385d5144a32f442c89bc855f03f44ad4073807e1aa4239800705a2144c66782b705760a94065820500e6129425d83e9076245ac5c4896d177a03f489f826d0c761d543ab85a3216e147c38d87f30eee31b4301812f0d0a0bac157838f1f090fa61d88473142a213c42889d113ba3d2c4f78a2b07d203e410187f7065228742f18db887d309b438f8d371b761d543ab85a30c760b1428f85970fe617fc2a5905b1a410efe16086d480e7144c1528972807f1aa4239800705a20adc15d80cb007e01cc1df4105901a26e2039c1050d520aec06586a30d2a11cc1688513199e44b48b683e91cc627b43ca8073142625ac246c0fd130d01ce16383b109ea28a44068dbb17f626e407c8a23003e39ec03990c501ed0fa61098a13112e25aa1dfc513170e45ac4e74105856e0aec1528906807f0adc15d80cb0d4e041401f83e9079a429c3d5851d0baa2dd44e68103091a09bc19481a70ae609145c5403f877e04143548473000e333c15b82bb054a032c77580f9040645b425d83190e1a131c72d84e1003e00fa386c667019621fa01fc6a908e60b44289912d0d4619bc4d490c521fa00fc07b80a4877f0adc0828b84827f0ab47c141058d5211cc00382d10a2649fa003c007124604fc28980cb057604c408284c70cce0adc15d82a50d520efc27a870d227e24a21dfc3bf138a1c366e5870d22050efe333847309e648f44df83e90976080c3fb88fd0652271c2f18e3f1395001e49186a30d2a11cc15d813f0a6e3aa432f855909b2041415b82a501961aa44e48e53000e285427889ff0976080c3fb89dd065228742f188ca800f394c23984c309ea13e461284bb04061fdc252896d177a0ca463080fd000e178c6a28f27077e3ca24e4c2bb027e144c15b82a50196084c4b68897142926f62b98b8e92470aec09f8513056e0a94065892312e728c48b58c7292470aec09882b70196324c5c389cf09ea248a490d09f04d904fe15d8131056e0a94065813f09762484801892312cb28c44248c3892430aec3b6813f09760adc15280cb12ca0ab4087892112b63c8a4b2c4c7247e0fa2491c7f922ee248c88189ce92471fe48bb90b301fa440c49846c3a442260a216c4f309f6284209fc6a905761db4657813f08e612dc15b842d055a10ca216c47305761db425b86a904b2354c09f86a30d2a32bc73d831f00ba44b475480f3218a49b405b80970d8611cc25b86a904b210b423046c3856e1aa435386c288671a8c34a84328d8710341319163045d04fe23986a904b20aec3b684b71aa60adc15d82a505be1db409f84bb021e4a2209fc2bb08e6248c09f86a904b21db425b831f085a04c4351869512ca1b0c13489db056e0aec15280cb12e626f44e48c7e93b747a426049c999262e324b2c6a905761db465782b7054a11cc491813f04b212dc18f805d0262032c89686a712ca25cc4de8c7f169248e45c649bd939226f47dd49c997061d946304973854a25cc4e489db17122d0446390ad20b1276e3b2866f161127265c38c9318e525ce15286a912e613d44de89b9139e28c491c880c937b13d44de866b0d061fa438391b3118e27424dec9bb0eca26a24b9c7f9079a45dc3f585d9098e1a145998b1a8bb325cc2ec82b292e746cc4638b9e92cb1f6c2b08c9d22c6092a4a3c4f50921248e15b82bb054e0a9408a8922921f0b1c16089ba854b1aa434e8535036a19d417e82a50ae922ae45589ff21e22702455c0fd12b643c449247e381fa47023bdcf2f22ae3dda253c65b24890fa68f984f909e227121b1cc3709e231c2151c65b04ce3d22065c2a30196259415d87e285470aec35488ab05460a9433e80cb08e60adc35186950d4e251c1f485ef068e0d8c110865b22da129a1b1c8ab068e1a5435186a905761e541b185330d3a1a9c11583ad20010fa635182b70576032c15182a506c614dc45589470d5211cc34a86a712e6243c66783e90ef6092c8b6865b0cfa129e15684a6921f19f4156890e92e70adc15d80cb05460a94455877b0d521a8c34a869d0d4e0d1c912822b0819251e408877a921f1db47549244920f28b45cd8c8f178a30d23bdc77b1af923f64ee89bd247e276a455c3630a42032c260403f93a2272c01f89c88fbf27bc7028bde894f33b492243638fbe129c23986a904b20a8c15d87c30eda1fd418f805d0cfa44b414d83630542196c9148d52853711cc354825905761f0c3b687f5063e017489686950d4e0a6c67688590372431214dc4730d52096415d87c30eda1fd4216831f0cfa0adc353825524fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c15d82b7020a2d6c5bd89c5097601cc5b8410580a6001c0828155026a3c2469b415580a600fc00382bb13aa12ec7138db513e50416029826d0e9e45dc3d8803f000e0aec34e82b3118e440c15f8155020a27544d98a15097619f417e8e2713e6144c6254155807e001c620410580a609b43a7917705660afc88182b50eae16443d8823b007e1a7427790b302aa01fc1d184bb058a0f7c3ce84d1020a30921d1cbbd0cea0bf428984d10bf22ee2162c05304da1d3c8bb82b3057e440c3d8803f000e0aec34e84bb058a2f543ef84670cea3c62162c6a90d4e0d1c7c8876b0baa0ec476f8e168477014c01f800705760adc34e823b1706282c5db8c3b09de04d4136874f0f6245dc15988c722060afc59c8c610cfa0bf428984cf08ce12ec60e423b8476182401f8c688477014c01f8007057642cc71384bb13aa13bc5d64053856e0aec02983e882a717ac42c405382a603f4081823b00a50b0e16383a2847712ec4ab41ab9866182c5ed41538576014c25d89fb007e054c15d8a10825b1ef43bb812d05d5054e0298433000e0aec23e84f1020223b440b88e31aae237c11d89f703561fa434285d50bca054c47741ab88fa42dc3d4826b00ea06c419481aa8477119c2ef843c83571a9c271927082a71a8c34a86a7193a138c2b0909a825b3d542a340fb8bd22642029c433000e0aec102848d02a606ac07d823b140e13a40298ca9078d014e0298ca90d09014e16282c30fd21fc43f990b70e0e1c6c2cb862104d601c4029854d0a8e04b4176423b835603ec2468153086603e401f80070576081411d86690d0620c43f487f3216e1c1c310826b00e20bac16182c5080e389c27484f30fee2782203c6690d061fc438d80530b2e15342a3812d81a61054870912503d604b211dc2bb09c210cc07c803f000e1aa434a84c108d6080c88587f706ae101c2b0823b19c6210c86289b0880f275c4f38f4b0c16287a11dc6a908d6080c1ab910b0576138415b80070d461a542b082ad19c6362c93384a9095a3e0c7db84cb1f6601f420390bd1bee26aa0d5c2bb02a61384246843301f2001c354869511da238c47384e9035623bc11d88eb088227dc2b088df20b617a43f4880f0f52069c03a83292429110623385dd087b1efc479423b902e11ac101910b0fee0d5c47490c519da23c472088f283570aec47385e31ff6203a0a9c48d000e081407e815312e203e4219848d09ea040c07e8205000e054c0d5881f056e00fc15d86a90d461a5434e823b087a158415684c108d6442c671857b24ce3e0c777813500ee42f448b443d89ea03e44a987f7128a10fc37b860b12ed08ee91f80f90bba430c44283c70fe21fcc28982bf0b2e188485f823b0fee24546b988aa8477244c6b9894c8357207c3548695104224e449b891122161fdc2358203126a0d5c8628ced1276390449e4153927e13d42f18685101e12441e387e90fe21fcc0d581b10c120b0c16286410e0e165c31081530a9a0bb421e84410476438415a8135104d123601f8969007e0aec07e8a1088670adc15d8c5307d3273407e892e87470bac46891cc87371da44ad80fd13fd0b2664e8f48855f0e8c1cd429b826a3d84136403f800e0aec25c803f05360abc91f8a090aa2341c4fe42af853600fc25c800705761234157855102061d9409a894e855f0abc7758958855f13e46da89610dfe04d43d3917722050a6e01f84b9097a001c15d869d05360abc27c81031b6a0b2433a852b05fa0afc1f489610dfe04d43ee43e9820613e46da800707d22ecc13687570e3604bc0328a9087d3040c35e86fe8593261489d8c58855f0b2415f872f055e42a460d42c992ae03f46dd429b857612e4003829b13fe27f41648f0111d50b261078d368537150c14d8a0911da3c24152c1011a6d0a6e683855109d6032e6da810111e900fe25c800705760adc01f80cb138627044e788e509d6381a065c4b90d3a032c7028b6f124a2de407e86750a560bf409a826d057e45e2082c5130f75032e25c869d16fe2ddc2a88b9f0dfe19d429582fd026a1e9c15f885e807f0adc15d803f01962dfc5bb913b1261032e01f8667227e249c492807389d6119c0818722807f270c4e089cf12362392003c2bb056e032c1528007097200fc03989d1139e23949158eea80e712e41528073020a13e44928b7701fa3baa082c3cd214e131c490407396f21f8c499403f800e12e48898131056e0aec152803f00e6041407e876512b5041608281010eca27fa039c2bb056e0a940039113026200fc06584b9097a01cc2908eeb13fe277469b826d0cd61d543a785a31376137c8bb87f314560acc34283ef057e175414d8a1c820b1d9447c4073897242cc27c923f186d00fe15d86a9000e12e425e91130eda148415b82a5019611cc4b280730cfa1fd465782ad021e1db42198ea902fa0a5c2e285531b1600fa039c2df054e42347d6403f92b2040c47b4007856e0aec06580070cfa01cc01f923f020a00fc15b82bb0196001c33e80730cca19bc43f89a8820b00fc15b82bb0196001c33e80730cf219945c283e90f5a261c0a78c92807f0adc15d80cb000e19f401f80730cf20a940828b8918ce2d0416084bb177a17743e04105856e0aec152810505922742082c2b70576032c15280070cfa01cc082890f0593001c33e82b70576032c332887f00e5) (ReplayFast.packedGroup 6 0x18ec31e87cd001d10ce70d851887c722742a6433789d6119c0808d431c610bd630c8099046d074e000922305b24534183410d9c36201a051c0a31146010c10140c197563ef45e140bf8a4a258a05acfd9057e0ac2041c283033501760ea8fc080b73b54734401d86160cda00dc1a71bd90006000886080231b2c15c830680033d9c41980010552004425d801d09ce22940808db51a0e22d2008c4bb003a12f405a850307c5000600d8011000212ec3cd4001897a007427386a90d36000425d8825106e373c40a850f0a06208c414846706020afc02d881b20b21f5c3f487e70ab21ea43ad807504f20cd46bc882d0bd6219202dc001018202fc444854103a5007625d801c80b3077c651401d810610cc00e801b002204341548d571e45007600d8011021a000402e805b00b219f40e987f50cba355c15082f505e6007435a4433810612f41f1c01b002204346ab85131176016c1f1884b218e3c7c73887bd03c209c21f1cd5711ba006c008810d107e15142ea8d68845b0aa406e40b580ba01646d7408380020ae425e88bb017e006c00880831ee204441548d91106e209440d80b510724564831401d8022007437281ba816b41643f487b300020ae402e805902ca04c466a882908e61b8c20e882f0a26257a041c4bd003600440888083075a030405a805b0022007422f885d04c215ba041c0010572004400d811102d612f443988bb0182017400e808310ba1b840d38787038208b4849863508660f8c46b85df0cd245ba370c001057205ac02d87011d220004002805b00b208a435586490ec21b82380c00100b6016438082fb05ee0a5a380c6990e0a08c2041c0010572004400d811102d63dc443980b500ba016c02c801d04c206ec04f85ab0e020c0c15086990d9219743fa808307563d62380c131000202fc02e805900360afc16b906308e645ec3fa886901061bb630a86ec8d6b016c35a87011cea077c73b470183c207ac79c46e580020adc0028011003a1e1c6d146e180b60164324864305391ad602d8f311ce60794799463f89fe1fea2b7c1bb0b5500061568000899b185c3a1447d8a4232ba232c2c12222414a1f1c8a11132422446143698576026430c823885d7183c31f40018d6a0004175882480031ad400088870dca12f443988bb08fa017402d8059106e355c232851306d2199c33586691072206c417829722aa1aec42b436989e23c5c34187e90fce1fc43d487b320ba165c1b4883922b220a423380750f5a0ca41f18607099a208a232c4f100ba01640e984b71c52206c23284730cd637b482c8829034e1fa437083d50fc20ca42b786071e390da602d80590da60da415f829710351b9600086b5097a20dc46e88ba8d6b006c008879b05d712ec00041d380ba016c02c81d30fe90006443889300020bac35a887085d7016c02c829722aa0afc000805d00b60bac1e387790baa1fac88e86830cd2223235ad0590fe618846f682ed034e093c35a46bd893641ea35ac05b10a916660258f4e842f1f143e791770b32168c10b46b3a272488a0b9c1731dc622a4824466f8cd219ac52746658cb6194432b865d0e32173a0b9c1731a3e3b7231cc34723ed18a62b281930769053677f814d1e55180e34b86a3060d179e2f385ff9f922f042fcc5e91541179e5e785e71565176616e885b05c9154e58182511739110e20b82410c5110461288b00810f10441ec844312aa021a2a5d0570405151e18580568a3f3d8c7f9405780ae10848a544e196aa0b045cd44df8f6e3dec77a83e51efd134e513860b13d5112620b844889a301140e044cf89e63952246c49b021d11062a78458887b1ebc634442d885a27ac27a8bf4886717ac09c441588620e02203c0b7018611821efc6630e550ee682c905f0d690ece822900b0bfa41021d1cff70cf2432a1b5cf01020623d20c0c4170e0104a60c08128847708ec09142c5824605ac28190fa8477220c0bd41f3a4aa323a0aac3b9199a0daa09fc3b303e500e6204803908050416308860f15a900fe7828366800f00fc15d8a2d007e001c62a8105025a04d401f82bb000e0adc34e877519260afc4c28fd7220e04fa096c0fd2151041601f82b7173503960a39107028603d401480c304aa12da029c17f220d00fe01f80e500a634f42f482b714bd03ee3358e16807f014c01f800705761a74136874f0f6245dc07d8105025a206470b863d0cca3c24277813521660acc15a84cf09a60afc28985f905fa31b2096c69d0576001c02980e501f6041401f85e91531041613690b70eee168c3f987570b2e16443ec815105d634dc86382bf0cca144c17e925681f7014c13685a30fe6039401f8007057603ec713905b1b6a263207dc05304da168c3f980e5007e0aec08280fb0d090416235805304da168c3f990b701ca00044208383000e0aec34e905b0fb234dc34290c30cca04140aa812d1449055641a85d5057632a415d86a30d2a1a9c89188590ac206e485e8988820b13a450340e580a6001c15d869d020a0554420823b01ca12ec13690b70eee274c4d584e905d619f413687570b2e0afc1638e0f13b9039613690b70eee1d5c2cb85910d3a13d417590f101ca0afc25d8b15176a19f4707423b80a6001c01f82bb1c4e36d413687570b2227ec0728c1682ab014c01f800705760adc73c8db516be12ec5ba4105807e)) (q (ReplayFast.packedGroup 6 0xdec25e9097172607543aa8f1b09c60ebc0d388e70c0e1a946c1877108bd23f6640860b180523ce27984e917d123c629a84ff195d23be08381090f9523ae3b88d6304651c2e2ee805d0cee1a1c41c8661106a158484b88eb08d639ec38582af86860aba385c5610baa3c6c12591b50e1523b61a891f691d7017447688eb0202237477c820f054923b654185e9175123ae48185e9127d1dc629a87708f2b19846a485650f29230e28486cb21451cb630b8d46827325f4306890a80bb017425c8138889f13dc5f441399186177c09c8c2f190e199c2ef82a512f104e64618839089e185c2f4805d107204e45d4893f17a22b240808e6c889f20e42ea8561118617a402e88eb027317541bd872d0272113c31a48eb975224fc5e881010cce397c1da48d1820232fa461c8c30bba12f402e48c391a2069c46140ed81da41ea474ca6b09f62632471c4f71315234641c85d510b218543038a75156a2a0c27b84c6918300ac47342c98c2e0b2202ec05d0bba12ec46048c3a46a2ad2460c05d106e017455685dd1072230c1a3915b1182017446b81a71a5d230e02e88e900ba23040d388c311ae20e441a85d511c6092c32d864d054223440dc81250f5d23a615f88ea91831754461805d11820ab447482bf05e616ac47548e99072175402e85dd1186235c41a88e3076a091432d864d0aca0a84092875491c7181c47488e291d72ad48728f6c9183230c02e85dd1072235c2ea8ead11d60d3c91288ed0c2e327486d88c1024a22c2476ce8d11c523ae41c85d500ba091430388e29187017486888c291cf00a400c90cf0c2e2302461c8e7065220e42ea805d0bba489446b88c3193a0762461ce8d118523a62ef84c7190d230e26388c291cf017441c85d511ae091430384c70f5a23963348c8691c7131c3d686691555235e46f85df185e13c463248d191ae234241bc5df12f230bc41b8c6491bf2a642788a8291af177c91a8c8691a334bc465d0551485212e640860d15f517762ee8a670bbe2f1a2eec5e90bba2aa20e1cc8b0c16303a02ec83900ba070c396c67b106a17541bd8b9303aa0ebc3aa91a70e59070e0e18839098219842ea856121b606e441a8617224611ac00287b0908712948d341c39072158433d8661106a17544658799219e1304235870b0b1e01340e187b10c52210a385c661106a175412586910d4a212a177c2ef0e15232e41c8561106a17541da8f1b0d2213041a18ce304ca0aba22fcc131a5d0abe2b0835710d1017641c85610baa232c02e861711a22044157845f0ec604e2468c5d50ac2185c125845906a2130202ec5d51072232c02e881108be1d8c1bd81389197109c215813880bb175422c861510b215848fb804d037601743b192508a4f149c2ab48c7820e4682461c7ad0c7a19a465e8c30918320d42ea87550f5e092a45dc1250541123e247865e916b1da41e448b18cb6193492e829c91571da4002851e915319dc16d853105f9229630583b71bb922860d08230913b183c458489989fa1aaa44bc4fb17ad224e00a809e911f11ac25b488d823210bc43f48898572140c09d88879f32027c8c5488588e64932441c63f230e046243fc46d09fe3e3a29bc4730a6e41ca439c2b9110521c6331868908da197a434c6630e461ec2302c605075d219632e8291096d2186003823690bf08c4268823490ab46148a289f08b7f19642df84b690a3199c27485151e2d213e27b8e0690971f341014839907212f42f34843a4c2017241cc8390bca179c54c84bb150620dc481483f999610dc19648398bce12f441c429b89de0a6a291c4f909d6280a1e2c52304b23a0c72383c51b0520e662e85e712e220dc25d8c28906f13c47034833858e3db2417c2d5018911d623a87c4905b024c1ae448b89d6119c245826c90530aec413c0990a1e059a412c2cd20ba45dc85c8513056604c408c4823962613cc58b48218d960842360c6c104f100fe01f8f34903f13b45d0481b8cc6223a2adc55b0cd235fa40bd19d062520562859092901b179c5e08bcf0d0a1fa485b8dc714cd1c3629a870c899714f40624155899605521e9c80d102a0f641e98f0a902b40941f28f0e80b7016c68983d307ca39aa406cf1120620f74813480b85ae47ec3cb4807a1f6418c29881a8860b19d429e83048ff7084482183068fc743ec7eb90628fbf43ec10847dda0c6462a3edc0f910b91f5e83e835c85eb0aec17a4399a2123f541cc82fc8f9f03bc0b246e199b2031406b877e8a9705f43708cd907fa46c2000c0010a951ace00086b28a3f000428f47cd800242ea164c00105910a8e00082a28f97000475e40a5800202923e2c0011f511f060008d168f7b00048d247bb8002482a3dbc0011f551ec600090bc8f5f00043e547a780023aaa3cec0012335070e00081c28f3700048a64797800244e23cac001222d1dd600090f88ed7000487e4455800211523b4c00121891d96000903c88970004225476180021f6a06fc00101bd1d5600088c08e5700043cb40ad800202b2030c00100c1031600080c488af000422b402d800200b2391c00120ad1c7e292917d1ff20b3a386c67524ed1c16239872f1d260b72380c749059d1b960008e47234a0042370d18919b11ad630c909285d30ba40fa824f118915be65e863d0f59153629a8cca85d7000433990e92335003e27b833505d6) (ReplayFast.packedGroup 6 0x3cc13683b912ce12044ee43b9986e0ee461749fd9dfa259c09c49f9854a24ba4f9c60d158924ae3058b6a8797182482c87e70cd60f2c3d6453f81e619ac33f87e9216e259c49544cb8a7e132a4f7c3891d9d279630489e493db184c27b832f0add279e3058b2293cb34142ae8e3f034e0ca44e249e189e6490a4eec7bf12f125de4bb89e093b725e44e48a2093af25f44e48a2686472754191452789fa149a2dfc64d0b7d21963288864938f0adc81f444981a61122492c383138d1d86487876089bb194449244958bd61372076c49501d9275633a8b068dfb00a437e48a98d8e22a2487c563121d11be2378fa48d2b1a54348913293a713c434049cb886a434a0c0c24103012726335913e938f0e5c8ea49c585ea3f948344919923203f44da49918a022644260488d8032025c0258c9690ff21fc1c080c3022a22324e1c0f318261242492c65d124a45f2441c0c311051ace31686b293832254248447f865234321e5c55d1c7e11fc1e549bf967a13c459549178d12334c48b49bd985a13c463049b389d213d450149b1964e13c459c499b933613d455c49918ce60dec2398990935726ac50284ed13d126ae27784fb17cd1ee674587b909f62fca4c9c0f309212566171853d0f2d253e284911f01d2462a4a6c6a50d22197c8389064911313c454a469d816e2222227c6990d3a08c21fac4eb089d03ce07984bb07e90ee630f83b88d0714943638cd88c7704f488943f587ea201c4b189150d050fd602e80f30baa253c40889591e5a25344c987ad01e601742ea863b0cd62d4455f83f51e4922de11288b6929f241c4a78915135526b62778b349063181c1ef81908d07240c2f289708c831a0c41887e9049e19046f48238900f30a42f28a828bff201c27d85fe935725e42ef890293532fa43058c50932720444a68e8c932314d48b487c2931703e431f498789de2f4a4bbc4e913c524ee49d89f909ee27a249dc4f909f62f6248dc91b127525ce8d68f2492db264c27d8a70929f01744a78a5292cb13ec50c496380ba2d1c2f28a5292bf10a421585d892b7256c4fd84f51841256e27884f91421256625e80f292ab18cc36849539c0a26da4a7c5df16990c3e0b8830e929b32744a2c1d709b924ee5ed84fb13f524d6335866916851996324866492470e7425b489b9c722f5c2768c14912f226c44b48c78cb2231c3d74897912e27d201cc431007123ce56c84f315e123a659d84f116511d064428473206e1d0240fc81f09ea13ec58f48e391c627fc27b89ee91c713e427d8bde91672d8c27c84f7137d133e2678a6f09ea262a44dc4f909ee2792421c423241d208e3068c78903f26b427989b28f733a2c50745e991d213e447144dd8cf2226a079c0f30bb90fd630e87b8874713b42798c3c81e703cc1fa85d511662032079c93b07ea017449185d509ba20342f48935074611b4344880d0bd2208c2b086630cf2338c8fc86fd04d2432c843825310b2354c353916101e50e8e479881f175903ce406846b0cf219ac28685e90ac2198c69b8ded01f2069c42c816510861a440778ce3111e03cc1348d53074642ac8ca8a5492672e8c27d89d892470fd426e89351266175440685e91246276249ac93307ea24d4599493387ea24ca49ec61907bd24ee25c84dc927324e48c889ea927313ec2778be8924b149449243f589ba12e41fa49299a6e1a0c07c87e902ca1c1c9174925a4f206a2491c66b09f617e689f89488bd3158447643f58bd2137402e85d507ea15844768a53155a3be453a866b22b63a021fac5e30bf10cae19583f51da60e4476d4921a1ba3b341c7902a900f280c27689e48bff13bc5f144dd8bfe158426e85d5100e22ce02e856121b6069c49448078baa436c0d3805d0bd237b452944dd89ba2ea426e85e9150505be330861502dd18f6403813b0a4a3f5226ec5ff09ba22cc02e8b19159218f40d68dec916713742f485ff0c7b01742ea89210c7a13c427b88b3041e1a0c3f487f30e0e18845298ded034e216430a8b6b08ca2b52459cc69170a2cf44598aee8c7b248c3358b51157e183431e8d2e924301742ea8ff512461a2c4928ded1a6e069c24288590c2a2482492c05d14a5248e34187e9216e1eb4303818910b1137626e8ac900ba2c646f688d1835a299a31ec1a70ade0ca478d454b808e447a26ec9230bfe158402e85d509ba069c6f6892516a22afc30688d10c7a083c65e84f11679137626e82b912461b2433985ff106a175478d88590652181c30a8e1d098243a4107856f09ee2fa469b852501f20bf42a586e089bb17fc02e85d509b924de397852b0ece1e5a26ec56109ba069c42c8607126d137649284dc926f216430a891b1c0e2ccc48e493597921834564493380ba2c62494cded1631248e02e8ff51246069c468c8d1124f37b448e492586520cbc8fb8ded1645248e2ff85d500ba216430a86071e360ca4490cff50ade1a0c27b87e91646303c56a8c070e0e47c226ecded09ba26da48dc4f909ee27aa48bc4730f8922ce0fb88b2922b19ac1524913a15a47c2247c6610b0e123a488c2bb1b41243e1a091f6920f2a0c2ef8c2e91cf1e6c15b830291af0114024816a906f00b43d78f628e1719dc40b405d8e1612ec38584bd00ba235c41b8a831073381c481445f9dee06ea02ec70b00ba19dc34388390cc220d42ea85611022))) (q (q (ReplayFast.packedGroup 6 0x24ec0c287e90fd614fa4d6ce8d092125ee6e684908f57464c55441b599ca06d207fc51d079a1a043d58669189e25ec61880ff144920ce61b878b1065267e4cf84f909de2b6a4d0c9ad136d1c3627f84bb0e19267e4cf84eb13412aae7a18c4109d63082554cc010c262be2511cbcb174a0edc5d944df9d26031202dca2300b604ac26f48839a36102a1b3ce8922fe220c1b34a8d951a05aa52dce9714b63eba546c09f016e418a21ec78b09e210f23c5cc370f1630ca193c65d064d29f63448d6a94df31ec3078c0c94cf47b41184331866230ac197833317fd0cc6198833317b929760fb886e91331a2444c4a5b87123ec252cc4f517c1277e4ef8e9694af16fc23a4a4f8ca2197451a4a418ca219748e84a35874a12da518d11b045d12ce259829c911701f403b83d3111528ae2fa8a2a887310e40624a0b8bea282a515c5e703051f262528d530f9127e6546802906f116be4fc8aae894316bc2504a299b663f32398c6d10856255223ac73108ea00b2511ceed166e3d5a1bfc37f0871286e3048aa0942b00a41af42c5a2120b141814a0f8f2e450a4b4c459072110fe21f8968941b01341ae443f887e2522505c3911019282622c81728193032477d49df93be3ed24ffd01320220e2476045fd8a3a2a1a195c6cf08aa186a0b9c32b02e50e567708ebf0bfa3b920e3d04b208e17f480641c5800607141c281c687230e544ff839707223b224ffcecf072640a2490c92113fd278e6e089e31ab63b32500c35108b10f7e30a83de93ff3b3c81a838d20590c9e32d832693fb07dc57d49f994ee0edc548471f89fa1c7a4fac43f1819278e6d483851d91277e1c98fae93bb40bc7fe85a12075276e0ec829c872b40d47668395204d2676183830123c60b924c7c6890a0636821fac3f51f7d26363d788b4930f0d5c084863e918f12241a888c6800300046ec43a387462f942748bf092cf13cc27684fb1401000624483510a1618548858c97008a00048f4809b0172035c90f90a08a7f14fc4c389de92af255c27d84ed1341255e4ce84ef159902fe454867709fa149405f870108620e0438f894580520502496c98f09d62632291c523182a13bc4fa492b89de13b44f14927a2360bd20dac771036a0f0c09e802c88c742fc231905a920326dc7028b2a915b2cb427c89ba912b279c2484855963a2cba3d6c6090c162c823d0c99502062a0238dc07b00ee33c2357c07b00ee08da31ecd310bee46aa2d6c5eb128916962af861f0b5914fe305885488671abc8f343e989e61a021f1c6c70c790ee6681889484f330ec2778a0a83bf0d4431f41878c2a16948d4414588da43bc08c40a98c16451201cc03916a200e4054892d120203cc335867f0fce1d6c3f490b703bd02a6054803913ad02a60a280a901e619ac33f87f30c421f9c3ad87e90e0e42dc01c826b01e6061c0efc2c103bd061e2328a40828b03cc335867f0fd242dc01c8967186603cc335867f0fd242dc15589fc81532e5401cc039123a02a401c80f3161a294c55f8685025f1fcc3108144815303cc0c380a900721a143f986210fe21c6c4db8a5305da03f439b81eb025d02a601c80f3077202a401c82790152185c15d818700721984456923f16ad09e607986850fe2165c13c868b0c162cf4591835107c509e607986850fd242dc1ea827916460d4459e84e904da262c59a427989e62cf2054c0f30072294c0548b46830f00e458640a98aba18240d88186807300e449580a901e619ac33f87e9216e23d48c2894904f245044ab4279924e09b40d380f91bb100e649580f30cd619fc3f490b7086612e429f8279125602a407982ab1f720fa426085eb00711b7e2b08ce287d319ac33f87e9216e0fa229fc92b01e614fa13cc92b015203cc335867f0fd242dc13c84b908670dac1364279855619ac33f87e9216e09e426083e993fe10ca13ccfb90cd619fc3f490b707d215b43f98621070609e41d583ad074a182c7d78fb51d2e3ec417680370616034c20987a0886719ac33f87e9216e19ac43c87ad142213cc4ee42798cd619fc3f490b704da0dac652834b13b6157c33587ad09ce10ca0efc66b04d61b7c0ef8278925724ac629866b13f22dd24fec26d01f227f2495cc53125527f628682bb0f9e362a495c4b914be143405480f30cd619fc3f490b71d1e2b144fe892b04da09ac1a880f9034e453a4fecb85015203cc335867f0fd242dc599826d04d613cc07c81a71bb22daa4b8c0f312e219ac33f87e9216e21e450c4223875a17d2054c2ab0152088c4f2c10f125f0dac791422381e60aac1118fb88a7f19ac33f87e9216e0fa2054cc5301e60aac4f2892f015220342fa80651d9d02a625d80f30cd619fc3f487c7216e27f43e980a90a7e2dca4f2c66b0cfe1fa43e390b713fa1f4c52e80a993ca02a2502c109020e1eba501cdd90fca042408384890f5d21de1b98775107510ce85b8f7481531574304866b10ee12ec0548a5b0866296243bc55d0c1202a452c887714ad27f64fe8a5d1d1e2b0a4feca350ba10ee648e8b2b020234f201cc0f30cd619fc3f490b7140627f492183b909ce256c48d86d112aa185405c842b0071280e0798a030cd619fc3f490b7097209b407c87f70859280e335867f0fd242dc34089ff8c1627721b5c36b1e02255a4eec26d01f21fdc4f580fd12910fa61f4826c8773) (ReplayFast.packedGroup 6 0xb432e837d096d0ee608780f306523aec45185890ade080410488e11e6e3d140f58e7c850b1b2c05085611d1a03cc1108329213a14fc23188e31325028623e82b90142185c14240a18152214405043a3987e2fb439483a2814311f405480a10bf20ae4746850d01e61a142f987e90fd60f541dc885506ae22c41da8a3d0dfa30fc5f6827b0cce24a2458c69106860d5c2c288b48bf30ae428686cb00222074410827d050e0a0c87b85f30da617e442ac23f0cb223bc8d045f98d2219841ab8585034911f623e85f890a31b2416b870a8bf303cc2fc87dd9d1a10b2369c661076a194c35545f9897202822a5c5f31702011c890447d8c2e0adc142c2310be632740fc415d91620ed2050c4c101520574050801110420a1c1428b810c0e11f407983f509210c6e284894f0fb903fe092847c814302a40ae831b0d4e043c2a5823f0c9a198434886170cb20db42f986a50c0e1b2c079920301fe02842ab83030a2612a43bd8307057e0a0c36985ab120903fe079820901fd152e0ae823f0c9a0c6c35291670eda11f207fc95701fd11f627e847c863705742f9824482bb02a4330909d02ba0ae4284801110423dc413e828720f644042a5873e82bb3aec0ae8617056e07e4118415d9146427475d86cb01e60c6c352858902ba08041048957135914fe27e815c863702a4901909d0be60ed418d9121003214fc4518ebb065203cc100846304122c0a29fc4fd14ed118e33391cd0fd21ea429f429985e20be414c415da22649d493940a98152118c079815d0bf2215424845f990a21d042fc485181e602a4231815d10a12476364881a90a32c8c59e8b57109f13cc28e415d89720572231c9e716a105760548b2b1646213c48e40a982ba03cc33580a903864574340427b84f613cc2748acc83872a642798a7482bb17e4284866102ba185c01c80051a8d05762fc803901e619ac33f87e9216e02a455689a305721c1c28481650262471452140a99276118c2fc803902ba1434079866110a2185c84980f30cd619fc3f3905d0fd6143405481c317d2275c6074acf8a1a4854502914e815331a462080a917e924ee0ae85f908c600e428680f30cc2214430b90930cd619fc3f3850d14f6070c4128c0e838719ac33f87e90e0e13cc0e148518cd619fc3f585fd0f673a345778d0f15a9118e25c815c84f72b948a28ace82bf19d440b415d8bf200e43d986170cc22bf4079866b0cfe1f9c3ad800511861fa43d4846321261b244288329242a196432d864d0aca158492f886302ba057c58480f704f6205a428c9a91385118e079866b0cfe1fa430b8463065248542ac856110a21f82231c0f30cd619fc3f487a908c624ea428c0f30cd619fc3f784e5162a119c61b885117b52c5662b8c510b4a313249dc93b17d1118e079866b0cfe1fa43d48b150fde13944288075188231442d28c4d02a6118c5d8485181e619ac33f87ef09ca30cc6108c170b4a214461781531eb526a60d5807513512c5662b8075186d2c2630b85650f5e024c92f4afd8bf21ecc2818afd0cc2185c01c90931e5a03cc335867f0fd21c1c0e1c66b1c2e2ccc07c8fc5026246cc0e14afd8bf2140c34486170cc2351c01c47b395fa1ecc3358b088f672bf42fc87b300712bf607985fd15fa3a3433580f313a72b844e98aee95fb17e401c8b1515d300e44cec6cb05720aa44ce47b38a120ae433580f30cfe17f43f487a90f662bf456a8ae115d22baa58ad1370e8e2c4e154801095d33c547cf86fe93af0b3489849018206225667c8e168bf317e448085f9123603cc44a81ab2485225633580f3112a19fc3f490b72282134a44ac5f912362cca40fcae12282269a2fcc4b901e617e440f889516a117e633589d70bf210b6216849093d717ac78d427b857e09ea43fcf0510fd17e630585f913d529ee59e882518e123d677788f4921709a4562456f94f615ba2fec1ad101d15be2f4856f0bf921e64d3887912152b2e0fc8a66906720cc5ba4a3d906a1eba4d9d0af146914fe29f89b3159601d4566860b15d108fe2f9823e91331b2c44c436f9d4e2d42082c10506dd211633391cd0d021fa41b788450c1e28da1b7ca3d0c2629c20f1c36f03de078c75c473582e60ebc40644db8e6a136c41d4b1195de13c4570441188222aca247c48f0c7d286e50d8aac961f27540b94ac38cee425456182a0834b069432f472380f601dc0598cf4834b06943914b0d9d0e124253bd16724d20504061838092c325841db894a933310ac21483148103266453b8081148910462088b9a96170d040c34a89a14a03123a2d0870e891d0633a91610a6a1d0245bc045116d29b65368a8896133a340798c130d01077e0ef8aa0960f0bcc40b44878cea11cc29a82330c6627542188486960b03e40004afb8c1e2f6a0efc60f14e900060ef800094f7290c3098a7494db13a42798a6c925b24b427784f914f52bc616c814095b7030c0a049b39596184c306807517cd09e64d9827895b311548414ac588e61f424f7cc890c1231ea198d02d13de40a2060c3310181048626581208e83354c3a0431d8e060c742b54aa9955224c2561c477096243b417e4ab9a20e05f40bf82fc95530b0448f4a258a763d7249dc07517b521ae7908e9502563daa21fcc5d0c1e2fd2201c43f127d026e64b80431fc2026c20180b910d514fe340867f030b)) (q (ReplayFast.packedGroup 6 0x2a4330825f055a26b41fa82091e363cb46a4875d0a42354c0d288570ec610c422e89e31a82298c27b8a64841303cc0b080a9135a19842b083f5098235243ae85210412354c432825284131d742908d5306320e040d2843110ad06962dc886482c3069410482bb0c2e00440b092150aca07e411b8299846202341314161802208240548161069e1c8c33082ff05321eba17fc16108c6082214cc64d053108260b084bb041108fe0d68fde84130ea407984ae82c3069400880a90746058415d82090e722b3c1ab86770cc217cc86d82990f5d08260b08617170206940b08ebb0576185c2a5913282c317cc0b083a9034a3a3405483a30cee03cc34282ff0fd21fac42a90b706ae0d0c3b4827b0dfa1ebc438416182c20ea474683a3170208fc34c86a511d6270a0b0c01104be17cc1d481a51d76080419483a301e61a140b087eb0f6608244009160885b0494922427b892209ec7478a6c82c31a140b089c287470ea40d280110d9a10b421c8011075203cc4d6849307462d941638bec892703cc0d283a9015210b437e82ff0d121a143f490b702ba120e4d1863e8873143430b82bb0be61b4a216c3a9002203cc0d286cd095e0aec4c78c130d0a1fa43d48617092226a41948b808753069428483a90e62451a1d4c4b9097a0ea2043c0cd010d0ea60d2801101e60ea430b8b810c2e0aec284909d20f6152c0b543a990663a3424884f7180a1f72021c0431595069607981a5075212e421643a9834a12ec07986850fe2165c3458607034a12e40088e8d11fa0ea4003866909a62dac4a480fd0c810ea63058bc9217e31a214cc125055a124a0d5c6530441069607980a10349061614784b681431a2c14c40558d0a06144c940118152004405080550ac227ac2f58f3f02a6436c0d542f78faa0a1619e86610ed225343aa41ab8d4a1a4419e834b0cf6158415c86610faa1ec43b480ed129a059448b8a8c80ab004425d80548347196450291a080ab02843ca80550022068c14282b905ee263c07981aa850b185c33088c30ca6118a0d1c0a10f2a185c15c801104620a141d581a280ab02a402a839f8d921c2a02ac01101520e7c3ca861701e602842e983a900aa06ac28180e3094d0ea615c82fb131e06ae34287e90f523cb424881ab11fa1ca44d48e0709061efc4be439f81420ae41cf86c906050e7e00880a10f2a185c15c82311a6a08e40498cb7015218c430b84190cc219f443f9215076a0cf42538e89073e0ea43b482a1024e001432f84b1087121fe33e865b11762c223eec4f7054a25223cac01101e612f4257cf2d1359129e1a7833d095d0a1630b82b7050a08c2249c6590ca6129a065c67f239a2392050c0110976124c07980a11b9a06ac70280ca892712f40084463a42a0eac86d429983561ca408184d2850b48542b281f882bb0d5c1a1898c80230a1415c8011015203cc249850d08c6185c5c0835706860a6403b821d0ed21e54092815d000a1b7a0aec6610be6060c17c815c8f2b2c2401690db08fa17ca14cc617046e0a642f981a288c70a14249801108c602a23c9c50d021205aa231c4630f260354659809f0212017a3c9d1e30e8f143415c918b02d61a76083906288c7330c4c3874706862e0445c8cc30d3a1d1c23683430dfa261c3d7850d0f923cf411f867b17021a6434490f705721984231918b09b20c0414a84b68e8f261c257c7690f29118e37e89870f5e11b4344850d0cc20be48c588b1047e19ec23e87b1095e1f2423184d91e791cfe449831a8927124c14285f909811ca644a81aa8bf3185c2e9c6610a5b001446144939d1a03cc2498f2d0921124e00882850e8e391c290852d21d60c6a162c5090572221a142c01101520b142b0828504b648543c985d30533185c15b823700f6158490a867b0cc215ec1a1876924be234c00281a109260a622e9c2850c2e0adc1628561242a004412d87930b1208da142ce8d01e610b425c828488e3139c24842c5802211c430b82b704b62e042f98793058911c623880f30fb911c625c82850c2e0adc2a585f3058b068c11b40558442091402a8fdc850b3a340d2c0f30143246c2484011815202842b082850572004430b82310472485469a80930b120d0c3b480050791004614282b9034a00445c08699060d004605480a1050a0b1400880f305fe0aba0d2c28501520284162801101e60bfc1578b810d221a6487b850d057219ec2b08661060609f416a828303490bfe746853e855f158400282af21ee11f2008c50d057219ec2b0866100222074410827d05aa0a0c87b82ff0d2206960d28ced08e23e62162c285015202841628b8109821a9434882b90ac21984008882104fa0b5467690671ee2352483142c5850a198405480a10cf6130484e82b90a1200444108f7104fa41ec88082c5008e1cfa142c0a9014215841428617056e08c411c92151a6a011c2c483430ed2001467145899d7607e229fcd0313810a1607982850fb90ee643f863e850b12e414242ff8d96198414bc0050d550a1605480a107720a1416b832d19960bfc42c85b509520a5a142ce8d01e625ec1dc86cb050a12863538306877302a41dc920309810ee674683b91b9a264a1dcc0a901421b2c14286910d4a1a9c1dc8f1b060609f414180a919da1b2c33d85610cc214fc8d684a10ba514fe24f855688fb099492d446388ea) (q (ReplayFast.packedGroup 6 0xa64267805d08fe1a2c13d447fa39a1fa485b851d0c122f648a089e88533183c267805d0a4e13ec26f84ed0532259c3dc86851a7a1fa407c87c708fd0a6602e80bf244e26ac33f8e3f0aba0a6227dc527099e137c27d84ed09ee373405f89f089bf137c2674527899e0174007853f09be149c2a28e3f0cce12e4729454589721ee229fc05d0a7e137c16188e28a7f183c459851d13a22de45cc91e71a324502293c3290972394c4b3898b1031137e30784d380ba1242267c00f007111fe23f863e895f259c4bb414589fe0512249c687123911f62b4847c87d313a449543358d96149a01fc42f007d0c6e2f5897285ef02cc47342a3849a210a0e9c67511e1023613282a280bf25146c1400f8022017c34386c901e60cd415c800f199602340e9831b0a1a1d0c114906f0022017c0798335001e02340e986c90d0e0c6c3a1822904b60cb415c8ccb05ee1d1a18dc05f001e023400880f3066a074c12d82b91996132c01180770faa1a9489942f78a0614ec17b87ba83a703cc34382610c36478c06a891d0a9a0c6c6098432811b017c364800f05ae03cc1088334801f017c0798335001e0fa4249808d04b6074c316853e83a7017c34386c9002203cc19a82b9001e0fa4046849303a6137c17986bb05b2218c37284d283a70bcc12d86bb057221d435985ef1f71023602f8493001e03cc19a82b90d9234d4046862d0552074a046c01100be03cc19a82b9001e34d41f484930d761ae42f781dd099e02343ce842b0322391c15484ae899f18cc21891608927017c0798335001e0fa4249808d099e14fe16c82b90f2e01e403b91b111a9137e2868743045212fc0b344d38322270a267c6750a7a216a257cff1095d023615c8419011a1a948d884bf82d603a487d43e980be03cc21c8334820b0aa490c400f8022017c07983350d0e2b4c00781050c36247421c82d90d76270c18d83e91c8d10e615c83198552488a082c05f01e61d0419a400f8022017c07983350d0e124c30d891d0872304c00781050d0e186c48e8c1315a603cc18c44af94da19bc34044a78cea216a1f4c0d710060b1400a90fa85ef340c3ea400f98262b4c17b83e91ee6003a249c05f0d9208ca21fcdd110b50cd6008843f03be0cd4241c4cf092110fe008843f032246da19ac05f24060cd221fc05f066a00449018bef092210fc66585130a8a286219ac011066a120c26781df0921120e19a84830362203a241c01117de10ce0c88490866b004424181df066a12e42f49243079a2d44524843314950cd60ef896d0669120e02f8483041e3ad2241c0110972225c231c191248626d44248b2688731b4402f43e9a48628ca1d4c7d30c010e8e0d68af4820b041419ad24314990c6692191991a5d017e079805e85cb38fc14cc7e90fce0ca474f405f8532017c17291b715690b963078c0e8533017c0088c7c80bf004402f819106320a6442782e48633064462e884f17f90a668738a9880bf0a648e687e90e0e42dc02f80110632142436582b704da03e488f816502620acc15f882104521d0c25f8a2a863347343f48319066a0abc1724335a1ce2a0a18cc01103222ff428e84f718510c4640e8509078a137a157c4f7055d0b968738a74853300440c8829905ca46dc53a42ff8cce265c38b8a2685cb46dc28e84fb132d0a665fe896505310abe30783d48533199c0c8868084f746dc2f4851c801f2a5c539800f1501017e008827b055e017c3d5805d237246dc523405f855e09ec02e82ff1fde017c8738a3680bf004425c805d1fde017c14c8a3a80bf00441728ad300ba47343f487c7036209c42be80f90652017a172c4b900ba439c17242ff84f601748e687e9055e00447f782f7020a10e217bcad3236d0abe0088c7d04f6017400891cd0fd242dc57a82f71d1e0aba17bc011097201748e687e9216e3a3c1d4427b81e609ec00882ff0622041417b8fef147628dc4f08a328623004413d82ff06221eac0d891b911e634ba188c01104f6470c17fc2ff055e0bda17fc3a3239a1fa485b82ff1d1e2b4217fd1cd0fd242dc33382ff0c260fa45fb826a85ff2bb427982fe84f70c6400884b908c62a1c5238aa514f20cd413d8d190621118e08291cd0fd20ea47f78439946e28e427b83d4875329c453f84f710890e8e2fe8af886330c640088c7d23722c0a18cc4b900220c641ced1cd0fd242dc7474319a39a1fa485b8dc715ba2b4427b82ff95a6147217bca4723722a92172c4cf10890abe54a8a71053313cc422428583ba3ab213dca471bc22a92104c07900fa0b3a0d2c88505c906160d88aa681530ae453e4011815200440b08185034a15842bd921506861c8c3b490c10dbd06960b08561030a485430b81530022001c75d9133008e162414c8a66830b06140798e8d0412069211bc9e311150826104818501e61a143f490b7090508260b0818501e602a474682af097214fa0d2c6850fd242dc3f584b904f5061600882ad01e605840c285eb015219ec0a986a721ee401c2b0847d04be405c7f489eb1e7e26b476781eb10a60a142f44185834a05841048f1b01e626b42608161015219ec2b086610a561b4439789cb07ea35242398184834b05840d281531e7e17ac4f58011015203cc12f82ad1fd2405c15686a70d4a0ca42f5867b0ac20e74767911d03d6075417b856e834b00440b080f30ac2) (ReplayFast.packedGroup 6 0x2f3c4488011101e228c15d87a102de2ea45dd87db11b9228e4688ac8906f198441b42a5901a2f3c8e687e9216e06245e786670022206407c8dd917520a9449f489f979e052c44f8055034e24cc697889f1746182c5e4489f979e227c5d484f912022f3c44f805d11462c6244fcbcf01e6052c44f8bc1179e46fc00048a589f22402451cba9020621045e7489f8ada203244bd20d0c65225685b91408ce3069c0074251859a19c20a4c251029108560d38d22829306b410a81491d1d20064008b8a91272bac1288a8e911743a445480c4854f09f41534887837206dc016466594523a922dec65f0517065c924427f851616f42da827f0cc91e161f286f5870a1bd43c2914906161b5c19c859b2161220e6fd8adc90ff0134023913290f301dc03e84088abb14942ae46b78c2a1ada42ac66110a90b7605b82dc888b0e1422240b1a26602c411848658486360a42bc0151429215630a906a90a717b40998fb8909f036471d416182c221161a891a8908737640b048338d3632e23afc05d0ebd201e52e88ce9007227c30588cc90032a841288af48f731ee43aa47dd8f561f720a6c14d1f0d1f7630b91328f9f198432c86530ac610b2137d0b504dd1efe64e802d03721d823ddc617002e06e404b925e885b19f43b4842d00591ee60ec866e8f67185c0dc835717011eae30b8565036e0882337c67d0cdd1e861a88ace8e4b099c3924795990a323c62a8c0d114a322213dc1031f1609ea3c0c46d0f011e4e1a881868f031a243318e4d1d311d0e2c081a28e7f27cc5ca451f84960ed4026851e82db143c0b6472986820d543b44723842a2e5a38bcc6f0e1f13c461a4709970a13c45ba46fd83663e22372c88308b11b060d986c08da7128c14a46c1836223ea337c267224d19a6782846e8c97090c1bc44a18d3212822ccc53b19950c0628681090b32468216ac2b905aa0c02320cc6f09e6303210bc1b3042d180622c85e5026617b482745e598de27d45e744af8342299a1f4c967095e0fa452c45e3a20a2a72193c37d064d00763c0801c8b131864113805480f701ec03b82348afb492c469911c8a9722a422a454581261e4a1afc013004a0d7c8974453a16e1c1c293434981320aec287885d0a96059a04ac50f012a0d22200c06100710f162298e3a80c30f1403085e30ada12f440643c580c217942f1856d101a240c25d85e50ada258c82c87e90f5242dc40388df0202366c2b9826e85ff193c1e241218cea11ac09042e58a7244f2030c545029e01840e9c68502c71fa442e80f91a7501860b180610ada3a1c0e9868506521fa43e38d0d0afa490417f81b105ca2af20e9c0610a8a46fc0c64163829e10e40a780610a8a1b2415c850f0ada0b640b184bb101a074c182880b0e561a1404787e900121f4c07c81070fc6458411983b10c3a3f2c70b92410cd62af20e9c46b0976124c16c82b903a617b4200811121f6041c00444018d92143c15c81670e5610041fe8b0e8223143c2008bf880c3053c2a2858902220ae428786c90c3233cc35a80990c1e096c42e918b01d218043cb80608c1f231483f83688c0314f41ed89d502f61baa088c14f0572162436481110bd70aa418345e98a7218b46a64111829e151415c811104c2023c85280d91c7600242a5c0e920f504462f4858905b2152c0a78545057215b434f8261011e429406c800901d2418c088907b002e10144c88d951215058e0b187ce8bd3053c15c83190b1101862b782fd02fe018483184d90811174e29f87cc8b13053c2a2850f0b12026430c885d231603a415c91190222005c89945d187560eb41b945898a9615b47438ff52372274a2b7c64b0e11152e2a2854b029e14ac2aec81d0d96391c3b382eb089a283a2a5c14f0a8a143c2b6854b0132462c2ae817f088e143c04c918b02fe186440e84d915b115763658e4708a217d45159075055238422a5c99d029d151634287e9216e0624007453f80561c3a293c26d1f3e0aca172d1cd0fce1d6c3f487070cce0b34172855b0d820ac2276c22b223101be8af806f02c90b16162873f20c50f2e0de800e84f704d466a414f807203cc0a7827b09da18241e586630a16149c2a28619212614fc3358b41128e26ea2a2c52709da18248dc853f0cd6266c248453f89da0f2c172c55d0c120b9433f452789720f2e27685270a7e0f2c7ca8a828a7f182442491b71495149e2768527079627ea293cdd303622622276c14f09be13b4331827b0c32142c849880f03622ad2276cb510cd6203c70b81b10f41137e8dc8f89101d0bfe8dc8afe829f0bfc33385271c7e0ca426f91cd04f618243f48707216e1f9c356851d232e13d40a7853f14f613b229fc663056e1864365906d240a226407c88411341053e59591b3029e09b217fc5270c120bfa293d1cd0fd242dc6e38aac89f706c44ca44df9fde473426f87e889db13b427484ef142113b662084f5140d137e85b8878899f19ac74d805484f7120c2f2827b14e9120e02a8299834e203a10bc2170ba109ee0798055034e477202ac29904f612e402a801117de264a23fc0fd12e90a6602a8011112e49ba021c0432265015602a84cf04f601748db848284f700440c84055897201546e6829880ab133c02e827b05321a2c47180bf00a90a66267829900ba004423f8191236e42cc0818a6a88ff27a4304849084f7))))) (q (q (q (ReplayFast.packedGroup 6 0x13c330838304e619bc0558f9b106a03dc006805d118232142d0819d0316054c7818e671e1a047c0469115005a1b9c017804900da12ec77381011509062e00680ed1f36125402e8c850b42167c0f4818a833b03b4337804f106a003446088870f69054e0768495001a01747cd8c850b42167c0a9818b9d96062c7684153801a03b47cd849500ba32142d0859f04e60e0c0a99009200a062e1bb8632811b19f40cb84b3210d003607b80ed1f3609cc1c18ecf011a00347898153200d03de05580ed009e20d4337867d0cc201143d782c9219e1da4864829c801b023476780ed092a013c41a8f9b04e615b41c1819515621ee478990290062467c10d8dab0dce1ba480b9033222a11a411e81d1039a003419c83d11aa606fc0c5408d811a02ac027866101ee06640cb90c881ef20d4076866f092a013c07b81b90f9e0b2207bc0ed011a3f4402781bb04be011402484bb1ea20dac15c823a811b03b402788350cde19f48a9829d0592099404681bb0d4a1a9c02488cd097603da0a9c6fb233d03b641a866102a6158402781930b5a02ac84b881106f61d5416484e3075e03b4867873d09761a94353831b235e360c3b88d8b2232051c47a4153a1a2013a076c2912191013e91280111566013c24a81530d223cfc3308561244a004441a867913d60cf4076865d08ea075423b84a30d7a0aa46c5898281db1ec438c404f85f64894008804f01da12ec5f5404f8cc21a24239819d046618c475781dd0cfa013a119c4730d1219d429a823304be0ba41d4885a8467013c2d5419d8c3a07cc1198699076a0da42b281d90b5503b617d9225002203b430e81f3033a097c14282e2833b489400880ed03e619d430e82fb0b56067418981dd05060b5c2088ec1202e07bc7ef419da44a00440f988350d321b241228629055a0d22076c2fb244a004441a866107b216ac1ce81dd03b218c433e8633002e009c01585650c52067434383a9086e1f2c4c687d10d321a94353841105fa1f8c14180ed1ee215447a043d9a44a004417d825f23de18cc75781dd065a1e521cec39d07b23b940f58fec87b307c40f68eb287531b240ee82d723390e7680c8ec503de3f8a142c25f065a0bcc142436984be497417182f31d590bee9128011106a327400390db0c2e19342b081d906d20e7411880d515663ab4174861d03e607ec15642e99d5a3abc174863105f62c1a1cec21d11690da630b8c9d000e44ca1b1c26109410d263dc81da83f72564253418b8b52277207bc36b1ea102ee05d817f01ee00b201ec18b03f50076903803d07ca00720aac3d902a9052667385d2819b01941524085819a3f4c042413d9a16342435540e381c6174438486510292237a071cf2d01c61c5c1b1805d027a174410283490bc646e4742888911050d26071871706c6017409e83a9239a1fa485b839c81c70d8c1b4856109ce256c5558661027a038c15c85d1040a0d2486788d70ed50d2655583690ac2204430a84e70cc20d8c09e80e30e2e088444f834886c71c5c07985d106c623a46f681ad0e1d0d8e09e85d10e2e0d8c4df8913239905b6330816c827b0da44ad8aab0ba2081438b84e711221b242f480f3027a044c03089b10eee19ac0fb85190d9217a438380b5056a14ec0988a88827b1b2415c859905ae0cb466587d5018a42940478211027a136443987bd20f610121b4c36911bd0ea68ec89bc873b3a3c2e84369873a1c5c8ec8368873b256c44883630e2e17441d48c650bbe0e721d4c95b11220d8c21e85d10e2e1a2c2788907185e473432887e903ee157c1d4477798b613c4613470f952e13c45404651986613c463445d18ba23cb2312c16903ea29422e8c6510e1e2c4431285d10ca231ac6df8dd289b7069c26d46519622256c2e881d28c4b256c03e83688ba303cc38b44db8fb609b43a7917705760bd40fa82b50262209a1b4cc2909e231721a4c3550ed50d0616c8fd685d33abc44b85aa80fb198403e8243800a41d203ec85d0576209c074807900fa026417483490d1e217415d882701d201e404c866106d2221c1a0925320d2090c4098a5486d3217415d882701d201f41b485d106d20aec41383490d1e01f433084db22350d26347885d0576209c07480790cc2193c328864d0c4a0d243b09215068e1f142f945d1979a418a1a4c34910ba0aec41380e900f20264443834124a641a440990628693217415d882701d201e403e809905d30bd44628887179a494c831407d86920ba42c6837320d2109403e866101320aec42e882701d2221c92985d120c602dc0029212869301f43d082bb01320d243ee42e98eee01f603e80b3017a20741744777921e0aec3df885d01d2209a174c83b20d20d1c23042b190ba03e4136874f216e45dc3bb82e90561025630c844b012a21da399c5ef0bae40ea276c00509da06f2332cd5908021542043d035193240cc0438f128c47149428386c70c8e190c16882fd07bb05f422a9136877713641dd430d861a0f745738623010903de32c865b01ed0e5e00b8732871719941cb838f07163a821cbcfc7072e3a72468cb5500c22d1a467c1bd11463672466c8d7037522d62d58ab29167278c15248a3988a228a458d1e30605228e55181ad15ed208e4118af8913f2c2c00848918572198434386c902d90a9615280f3179d0a965e78299054a2f44406889f13b2) (ReplayFast.packedGroup 6 0x4e677e8e0702710cf60718d2e851b038c7618d2e84bf15842b281b9055a1f3a0dfc29b037e12ec12f854d034e09ac2d187f3051a0cde02e8684851b069c4c18c35066e315212fc1b904be012402281a7055a00342ea83a5075a203c20890111e82404c80a8f0713060076080801c837f0cf48678617037e0a3486841bf867a0a6c1ba8f3d0cee12541ef83e3037e0d921f5c5511e450f8e2548fce87bf06fc19643cf907e1b24473434f8f360c0a19ec6870cc2425c33b8769005a197c0c990ff054212c4665429b85360eac027413788220f3c83c81370e462b1a14dc34f067a1da4343867d0cc2163c2c685870a3e197c0c9800d055a1b2416b829a87bb27bc89a807d1d850f6667d8cfd0d550ea63c28758873b064c2684399a3ca03f408089ae87170fdc22c421791f224344ba821713010e161c09268810f2484043409b8cd2026a1bbc46d0c7e0fcc13b43698b56006a1a4c38b05490cd655d806115810c6e0d8801a85d7182426342a7856e00141ef41df8a1224420e1c1a701f2376400841a5908a496425d85f28037006c07c81a514a609b42d187f3054d0696559801b01f20c6a00dcab3003606940e182eb00ba294c5998ded03be069c00842eb89221a140ef82158fd20854008401b866a006c559805d0d0a1fa485b870704d6069c6ec8aa10dfa03dc175401b9566294c19a84011542006c6ec43359566069454180e3107100761c2801c86570aec2a24311857640fa17fc0c312bd02de36580b685cb140417242f78d12123a14dc65d1585039602980e4836b14040da40b7816e0bda107c10308ce04d414d8f5523f9069655981a514be083c55a82ff14a60b0e02e82c2841f017c5478ab3041e12e454188bf120506961888ab305d6069455682b90d9613dc2758a75151e157425e8689156a0a9442a8667175e2a820d2c2eb01e60cac28e8903156a06949018a5285d70bac481432f865e0a92195ca1b065600140ce88ca8657141c8ae42eb932e2acc07e82eb0637017469e415181fa0542175c9971392294a0d2c273057214240d2816501de0aa46c541a584e603e425c8a8305d60aa42c992190dfe2a3c02f81a4862312e454142ff917a1de43f587d915650bae3f882a7a0b22aca146c33d09c509763308da68467293c2f9415b8aa62ad209fc1ad027e3a3a05fcc8f058e2e6a02fc05f046614943638fd91a7e11cc1ee917c80bf08cc87485250d8e1c7c7ec867302b602fc02f857482b708cc29286c71fb219cc02f8d3f09fa40dc341815b0cba09648be8e9307c6115414782539aa6388a0adc15b046619cc69f868300be14943ae82530a960fb41cc42538eba08cc341815b0a4a1b1c7ec90e90ce634fc344871f10ca05f435186e082b71d7411982eb0ac2198427e852523461b1c7ec90e90ce6017c69f86890d7a0bfc341891104ba0c442a588a90e3e360c4328d5308ae056c51f82a7051a094c355858b05f6350420889ff14d10c4618882ff84660bac2b0867309ba21c408742eb85d60c6c087846d05fd0c6e175831180be1c1217fc2330a4a1b1c7ec867300be15d48be42eb9a7e22a489b845505d628fc6c1875c85d7149411988a91a7e44dc22a90e90e3e056c44580d705d613f48d186730d12198c236832b029228c2175c0d9226d0b8e1da806c84671cc489b41a99982390c1c48e3482770ab44ed405f835244dc119852509fa04ec05b876700be1c7a0e8cb01181a28b436183fe827708cc09d82e2835344dc29282eb104206a406c81d085d744dc119813b0a4a332c40580d9162508ce09d852519961b1c27e80b9018644dc212844d133210ac11987008277149436384fd063604ec1a4825905d6109489b42eb827634fc19a82ea8277149469f8e47063604ec1888ccb05fe1e6c58942ff89fa0bfc4af433589fa188c35a42eb89fa1494363831b069209641c08029028202dc19a82eb141d0d26327847b15e20bf218dc2b70a4a1b1c27e917d059e10fc23c906d08290c46363882113321e6a17dc7e50021017e02f874885eb0aa413e90d485d325844bf42e390161cba164c0490d7d0b16166891e8523267c2fe892c850b19f487f426f8cc2352a122c8a31b090236360808c847f228c7f4423b86f619e425b86eb1482195432c8474846b23b41a88489034508ce2ec82c503a3193c18841cd9fae1eda0e4c2a903150676330872c831707247cd41538cb2161c10140f78a1e0aec04c862505e903b609a91b281b717dc054c2c70ebd023648481ad11fd01b60de806d15ea0ab4046406d8152137c03640ad8a0e142402a40a981e601b2046c25f100208fc550406d84be10440de88a3055a3f7a004c6c90012143c897806d011a02a415c80ad0c06410c18140ad909e0982004c4731122186434f80f7214a04c415c808f001203e407681bd01b6054c852808f0d920b5c665821109b202b4202415382a6291455788a304de47120a9c0f3080203ec526411f948a2abc45186da81db1a242a681dd0ce61c6206dc0f7214a023c28782e501b6036420284d91996224407682f31d5a17bc2fa867301de28d2076c6c91fb203b206dc0f7011e143c06d83eb0ee103de287912d144a0b9406240ed8d9218cc18a408d8d9218648348373083241dc51287c080db224415c86c9037a026430c906920ee0f04512879b20fe08d2006c0ed092a)) (q (ReplayFast.packedGroup 6 0x49c1e49153000e198c24c87110d5500ae02581270792010c00386630056159c24c86ab028e454c33e804b02a5051e093804b0792159c01581d8824f01ec5154043893601ec05e8043095a194c0558183051244740994043824e049433e800708d6198c021850b22da03940854043828e010a09dc4590275049e05e84b900f612b4254812702ba41a40bd419986620a920bdc4590e690576256804b0cfa198c0ae80990a36192c0e282a482bb1434003817b02cd049e084850d024e049403d804b0cfa11ac331868910e2245c12c81191b2a16540d0886081cb142c44640bd8bea01ee00284bb00f6185c00386af017a04940ae8b80817b001c0258005079202f42b2846b04de19f407284971b42054e0ec814d8e220a82072c4bb00f6185c5c0407b809600141e485870972160c0dc84bb017a158c2b2846b04de001c03d814d0fee18fc072888721162204059845b026d039633e80e50e4901ee2c386170cc614340d181cb00f5053605e82ad00960014235826f0c2e19f4331829f09320bbc86882a0817b12ec02580050792158c2b2846b04de19f40038663248a04940a685050a1602f43d9842c817b185c00980b3017a1abc440845b0b0e08da0a6c6630cfa012c235800504de491409283c90c2e001c0a6820302a61abc0ae414d8cc619f4025846b000a09bc9228125079215942b180070f6602c20a4c56b0e8a051e00b84ae809712ec32d804b0292185c125857b033212e41338657000e11642f98147055a1c6c4c6837d1165051e0a4804b0cb6185c110824b0baa069c0cc84b908d6051c8d080f90e6e44d432090b2828f0524025865b0c2e088425d824b0af617540d381990972099c003846b0772042c0a38203029a06fe34d82f5106505368f5880f08b205320a4c4bb0332012c25c82670cae19f42358663037e46840a4826504be003c146425f84ca066425c825f0502388c220829484cb06640df80070e720994133846b00964684084802d0cc6195c33e8149097212941be85f10266085c7dc82ad199611642f281f30c62414210bc00f055a3ee20ccc04b04ce099410b8198837f06fc25c829a85ef179c08f428f8bea25a210bc50b0c3244bc04b818d005a042c18f90688333012c13382650cb611ac2858619225e025c0c6802d02163cf441483c30331012e13382650cae012c10b8077005a057419f833b09720a3c29f800f0537116414ac5f50bca179c7e6428f80960994133821700ee00b432b815d09720cec18b833f051b0ab412fc4590bea24844064233854a317c7a58bfe842f12e4132826700961dd4003846b0976126c24b816b1dae085c11987f708de339c3b4423384ca099c0258775000e126c24b816b097611ac76b823284a7200c697423388b206fc0a64217a26618641c580550299012e13382650cb6001c235857b0972025c025804d069a011c43f86a5071605ac1b380551dae05362f2814d1459025e003846b0c32025c00f8049226507fe2fa83908277179c09d41d18d4a070435740dd81ba1b320dfc05d09050666133921d20e6418a09dc5e5206904de0b982a4823f003c2f284591fd63b8c7ff81e1003502c601687390215025625d811f0cc602c4156809514b60a9208fc029002a008401380070cc6047c455924b0161013e246872502fe02bc2a084d5009e099c09287ed0cfa0a8424680050792198c010813705f21e6c2c287810bce1dec09d4137809e123439288d3000a099c1e48131024a19f409b878103320d442f3877b13060234742821683330ca400785e503a104de00a8007023e0d4417b858514cd047e01391830c32217a057c48d0e4a05fc299910680a72484152404f897612341d5804f055a3ee402e83ea809f0eac09b804f0cfa11dc092892309760eac1d38137091a0ca405780530e4a136429984d50a9a12f40bf87a70e4a04c4092819901c6047c2048607132615443ff8c34823f038c06a81bf0ef621ac02e8551023e228c6b741bf811a09ac2d18e87081d066601380070c32024489940538cfa11dc0928923091a014c3924137802a009c0e08029002a00840138661026d04ee0468f96826f161c45540b1824a099c013867d0275025623b82670cde02ac2e1400d906a025416b86c9053600344f5870a812b0a6c00689eb012a19dc05882210d32205a058c29b001a27ac15680950aca07647ee40958536003415f80950c2e1eac0fc80b0812b013c2ea84bb01c6025424883c70e7d02c600380b0812b3b0c208813720f22982006c1bf001a19840cc86870da600340c981bf05ae099433b82ad0539003625d80e3037e0b5c16d82bf034e0a6c343866104be425c0ff8233012a00343438661212e19dc41b83650059025604a845e846719dc343866108e614d45629161052a388c51a86391aa507fe3438661053612ec0df82d7051a097c84b82db028208cc19e84730a6a2b140ff829504a508ce16b86770d0e198440886150c7208cc864813a84670b5c15682db08961a1c84b8141051e08cc29e84cb06ea0064022900086eb06ec0488d8b11e90cf60df86870cc20a6c25d82d704be425c15f8677067a20dc45583658cba0a3c1ba8f3d1eca12da19ec0e3034e00360dc82ad1d1a003409b85d509210a3625d81bf05ae1a1c330825f212e2a4a0dfc4bb037e15841cf825f834e097c071828d067a) (q (ReplayFast.packedGroup 6 0xd0c537816b00fe362c152894b12d613cc1f340258d0e00ac003802500721b2449e804316ce0094015804300721a1c00386c9127a01540d384b907d2094c015846b0cea1a1c003802500721b2449e804313f2015407984b90976013c0dc82a924462ae416c8459060e096c8f5879b03f61acc26584350be640e481690352066248478981551f19013e015802500721a1c00386c9127a010c02a86630cea11ac84381c1097620340128687000e00ac01c86c9127a010c02a84b9009a0aa414740438d0e001c015802500721b2449e800f0056009401c86c90d0e001c49e87410926089c4538042804b19d4343802b08d6198c012804f0e821e9449390870369013e012804f097212ec203845910ba1a74414404f804a013c25c84bb0056014c2f282ab1f69014e42e849b06e5013e012850d097212ec015866304ba1ad422c85e50bce0112021c6c90a1a001c108830700de010a022c5f5055240d2021c6630a1a1ad412e86c90cea1a1c25d802b08d6084419587d72342041c3ef89c702421e5a012c02b05521a1c00380250d9224f425c84bb00a5009625c84bb00560aac029802b0556009402180790cea1a1c25d846b0cc6142c30c8669008a042c0168ed70fee063484381a107e62182022c2ab01d2013a021c4b90976005c04b8052804b00ac1559171004a010c25c84bb00a618640724043804a12e401582ab097611ac00f8052804b00ac15586750d0e001c33180250086196c8c78007097200ac1558025008645c46218f23008a024407e8aa9126200ac7d682dd013a1fdc4f786d481230aac47b89b9139e362c16080f102523eb2022ceef1372273c1608753077e069c303926b10c100960128077008a3bbc42640438cc611ac3e8917100560aac33a84bb012a010c33488530a16186425c8675097600043d7835101ce325c894888f0122421429e84612141010e15589f900863ecc5118d5f0b5d025625d86870dbe203425c802b055627bc0298619012a10ec02791bd13bd025634386631f421b7c25c917118860aac7da809507f246f477786f7142502562858c4307ae164464b818d00fe03e437b81571425014e22c85e51f69013e3618f22809707cc31882a90e65011e8b98238808b008c01080b080870aac01c82e91f6500ae25d866308d619f4025807b0056010c02281330be2060a022c53f0e89010e015807b009619f4003846b0cc600141e48043008e00bc25c804d009239347258045003e468432586a5009e11642fa82a5072205cc25682a105e64432027c2ad22a612a40a18eef0bea179c0279028808f11ac331800500f619f438a802a808711ac0258663000a2574015807b008e142c506846b0cfa01ec002804b0cc60f242d880470a1614140618042809f3b3c789903920663e34064830c808f0014331867d005611ac843807b1c960702015c4bb00f6012c235802b0972049c05e8047009e46840c682030d260f2402a813b00aa0bdc14485e70bca014a027c047017a049c01584b900f6012c04a804f001e28ac1e485e70bca014c22c82892069014e2df84411ebe3b8c7c0812b1305013e093809503aa02f40238007009600ac25c807b08d6198c2858619003e11bc35a86af005a0494057805305060264002804f14ad02be30c850b0096001c33180ab0fda24f417881f9089d025609380bd008e01ec003804b005612e433e846b0cc60bdc2858619003e1abc04a80ab0cde037a04ac0070c321abc33e8a2b05de22ec06f4053847228ac17c4047817a01ec01584b908d6011c352861904060e2c15685e71ea240d4767840302563de42568052808f02f403d802b097211ac02391a1031a01545378233055a3ebc7dc85731f25011e24b80070d5e049c025807b0cfa11ac33180af0472011c05d868f012a037a05dd0c10d5502be00386af0cc6051c14b8127043a11f403d83f3008e035405e804b005619f423586630d1e0f244ae80df06ba04941fc8099029a02bc0a480bb094a485c2e6414980961a3c1e485bf029102be057837e829b16ec1a4414788d602f409384b900f619f43318861028e446a0a4c67d0b9a12b40a69152828f218432986890d2a234c2be8ff70e0642649318408826f20b48d0412780f617c403d880d024e1864003846b0cc619f409b802b08de01ec02583c90ad60684118819f0a16051c25681cb22a5051e0a3813780f604da0a3c1270c3200ac0c6846f000e11ac285804b00f619f433183c90ad60684430823107f2072c49041378266060a093c4b900f604cc22c8183101a00ac03d804b0cfa001c235866307920c748d0820302e61a9419081488087116409b402b808600ac30c869100f6012c2358663024e257473284b908b202f409b412780f600ac30c80430bda0a9425c91bd1411010e331846b0cfa012c03d802b0d220f2406186070c3212e434c83230f92049c25280431172051c2db8368828f18642f681330b56085c5488a9b156e145430040c38642432c2e1856a808711ac33e804b0056181c3488619079212e433183210f92049c00380430ad206841cb8255045e02e4061874704c5010e05881070085049e084804380aa0fa42f286f718dd00ae021800700f6012c33e846b0cc6126c09383c90056051c865856b0b62170c24c85e702a61fb40fc81cb0461054e1418198828f010c33e804b0542) (ReplayFast.packedGroup 6 0x9c34386c9056e24f4046832d00c202d409980af9432229461440278012023419680610d0e1b2403382b7015e02d40998055034e009a046c0b500ce0adc2fa86c9011a18cc41f84350bd61b24406892105e6057a046c0b50ef9019e05a880d153e02dc03080b5101e24d4033913f0119044e030897111a102de196883f0c6602d609b920301e602dc74381370d92044c0a080b501e6490c5a840b5881e169c0fb852b0169050692183348227044c004806121d224dc2ff40b7826e43a40a082b705ae22a405b80c50046004c0e88d350b1233ca0a0c2b700121b243438061028202be05785fe82830184079814110f6337c9214141856e04dc87486730d9217ac08ac79b04b6045209bc009026e018413c8140828703cc586414181e61a143f490b704da1244332860703223a1c3318814826f332c25286c9001217d409b8ccb065a0b5c8a8805d0ce61a1c55c857d0982127c331827f204104de2548cca804f009c24841158a621e72048c2b90d921fea004c5350011009e6f68114801300240138ccb00c204dc02f8141026204640a188750121050e07180f308c5050633a8009004e1b2417e885b023e140c0a188750281050e21887728283140c15f879723a603e48fe411f81e6120a08ac7ad1689009e36485010d6a0824323864305ca0b4417e879704b6250430784d6801304dc665805f0d921a1c08980270572140c048813100122b4c30d881b0ade038c17e82bf081e169c1594009804e332c23982e5206e140c15c81130d921a1c08a881b0ade1e74047887320f6002208ac02708e641841f880088123140c36482d1087e0b3c327847908620bf41c090a50f2d009e09b811f094e140423986c901220b6438083c10c66140416c86b905a21db475481150282009c00a8ccb00be044c34384b70476170436c8dd681233f6417e86330c9e024209fc60d103d04ee6f6836e826f04fc09d81370cc2017c36484c10a9a14d4239814524f61a940a141458d9215842434143828619d433086870496197c1458922828719d433086870b0616f451a413b802204dc02f813b068e130209dc0110a02185409b88912352088432c864d00be130429a89b2826f04dc008889124b21c3209bc6c90d0e04ec31f858f103604da09dc13b027f22442a687408277393427f825d0d7d01c627f846d219e1e640388adb028904de1a88b66825305843a182fa819306cc0644127934a229456f41218a0e00140ce411f837a015207ed09d1d7609a2025c04b0a8d015e025805681ef012c15140f180960602077c04b23e90226025808881cf012c36240e58096438a06fcc0903ee2b5a06ec5550d9e08ac54540c98c2234ba061c89316f902f67028c168177305c7028a06816302e43b240af927a148a052c0111dee231c17d409d820234ea04bc6dd152502562a8805d0cc9024629c91e1062901c68678799070901be35b801080cb12e461a91cf1c8e0ae428486cb11b612e425e8983186a0a946838c55215622143e191d7084a04c488c806f23fa0afc108824f01b21e6c90b8ab3160201940f1813e80df144c365806f199609b48fe8c8f0e9e0afc358917704220ad455989831c8e0ae428488db097212f461a82a51a0e019462a90ab110a475c212879b0f7a44647378b0104163aca037cb550972260c61a8f4d18aa017c1708c8e80a7176c402404f81f203da025c04b11b203cc342404b8fd21c1c0384045821e198c8c740438ada010c102806c8087018402e91b8805b00b4021850d1f8900b624d84bb000a00940158663008a0b7c86b9175005a484c30b804a808b126c25c84bb0056011401686190c2e1164025c80d055207fa016c005008614344e3849b0972001c25d846b0602041c0158663009e1164016804b19c6014c13482f90f56282a025c0a50ac234e2016c4bb0972143424d8043138e013c22c800708d60c04083802b10c617cc01687af101a0aa41c8402d8056218c24d84bb005a203425d84b9000a143424d8043138e013c22c846b020e00940158663005a17cc0b984ab248e1f34007804a805b0014083846b000e010c18084bb0056198c3d5824b005a09a47d085f280a700ac003846b0cc619e46718269032e2282027c0990dca0dca022c49b097212ec286804308d60014012802b0cc60aac01c90f520363b1c15283930712407c80e83110e26109c25584a5248e171c834404380860564083810900f212ec015846b0cc601140278679014a02ac6718269032e068449388610c2e20343eb805303fd013e0278053097601bc1524053897201140218159020e143401284bb0056001c203845900a6433449e91bb01b901be25d804f0be601141c8405381b2116430c86e4809f126c021404580560aa2021c46b2342010c18b834308de006401484bb005603bc33180450cf2223c0bf90cd0fad011625d84b9008611bc23591a1068600ac07785ed026611643bd84030089010e021802b01de009442e804f237608b2027c46b2342143425c8025097600ac0038663009e0d7438185f50bce392c0eb811e809f0aa405584590c2e0bc40b58d8b044a100c008901f058a2612021c02b0976001c021802b007214341558025000e0b7c87a8dff00a6202402740538972009436684cc809f143423584bb000e04dc0b540438a1a00e415584b908d6468419480ef08de)))) (q (q (ReplayFast.packedGroup 6 0x16e40428d5d05e6326c6b38d771a223584126817523b60e0c1d583ad1aca35b4068804a810b018c33085f500a60a4c01882890046018c2dc8e030b6a384c6fe827305ce166c1c183710f1a1dbc16984a91c19018e6ba8053010a01744c182890046198432286630bce30d41bd8063097a04043758437016e06f401d40b78cc6038c01180530cc2179c1bd805d186a20d4018879b0a6e42cc6838df30ae23122042c02300a600c435086610c8a1a8c34b86630d3e384441a805d010a096c2f38c3506f6018c4c1810107b2043c51f82d515e61ef441d8604810b19840de824480a70aa46ae403b91463542018c2ad1ab9008e33085ef0cc2175c0298e1105e600c434b80231fae00ea011c0530062021470882f3106a190c34b879b004600ea042c661119d014e33085d7055a384201dc63103e63982018c6630042198407986311cc200c410d8d9d0076014c0d890e480a731dc30f8c7c8077198463a80f3043636740fa8663004218c4730878b0d421a7c20083370fd21f1c3e981851a1a479c3cf832918060ec4663840a8063198c01080f30c6239843c588351baa00c4640866118ea198c010878b01e6100419b87e90f8e479c601803b0bee03cc2fd8401066e1fa43e38579034e343419487d3138a27f201dc895144100c60798dd50cc6008433080310c3e17dc63e8401066e1fa43e38053003500c60798dd50cc231dc20083370fd20abc44a803b0062301c1ed80b68063031401880d519d100ee3308c7708020cdc3f48895144e221405b4031848e031406380d9198200ec72b80311b3a249420b8084816f198463b8c5109d6198c01086610802134c13a80b3a1ce006a058c80f038603ea056c2c70a4d02860718b32804300040108099821e0ab449740218042004a021cae1008630a2043ce8f00350086010808700f3038c03c40878042038c043802780ba01f40134087866e1fa402e83d503a60642010c4bd0042021c00986870a121b1c488880d0042021c1c186870a121b1c48880990576215c1ac907b101102661c1868700421424363808712220aec04c805f115202c444585ed12aa1cc458740998a121f52043c013066e017c0008079010e0264046c08d16f9026619b84eb16ea0236097801a810f30645704079866e1fa409c83d480cf0174013c299002100860008021023e0af40b7806c8043017c00983370fd61fa402e86c70d0e001c0108055034e019c6d084e7004d019e0c883d51b32226a010c0070a5622a436385070c3205bc01084550aad009e05083cc8043141c1af845110f1004e0008038801306f411f40018012004c000825d004e1a1c2b090e900ce02b40dc81b70242198407980210a5611d4059880324220232010c0010026097401380ad001243a43398079036e0adc1348021022a06fa03cd203004d002603380010026097401380ad0372141434386c903be04842a18205001217cc2ee807905ae02648c08563064a1b44398895510da02e4154810f1b92021a04cc6610b0e0d6c07e8f6880f31cbc0134067897a009e03b8067004e000400986c90022224415382f313c9009e01386c900020adc2f54067804e004c000825d00ce0aa407040678002096c33a86c905fa20d426540278d92004c000802705ae0974004807b1fae14441e780790042019a013c6c90026003400082a7098100060098009004e224404c92030002038c079809b8272124204cc0090026009c448809b000300041648098813703cc14880f30d0a1fa485b809b0922232c09f81ad024d026e079813b0921026630a925905f6142c42183510135024e57088a5134d023636484710aad019e00980111526024445b8122804f004c03b801080271b241a0801307960024013808d0026143c15c809300ce059483180f50132044424940678012009c15c850f012602dc07c806700c20234013800901e60ae436486871ede20c42488841166102de013808d0026041c04cc0e30285024e0b3884702d5004e00980670872009a011c2fd086e0c4a009c2bf00ce018401382b90d92004c049802301e60c1449a867f08a61fa2011c0270046026427380f3086502be112800e8047009c00480230a1e003c03bc1a701e6203a011c2b9097e462a009c2b900f2008c009807703a2059a049c79b0122009a046c067004e002440e808d015e024c723852f0ec9024e0138067011a02bc40e80090d92153c058809305fa0bfc3ce409380ce009c04680af0012111c04980990a120ae4343864301ba003a057c2d9020902360138067079602bc04686d0815f1b2416c91e30421023615c881d08aa391c35d831880cf019c01382d7107e0ae436487390399019e665802705ae20fc00486c90796084428782b923c60984395808f05964872013c02701e6019c0578061126a12ec04640af80ce2142046c6651c2d019e01384bd00ce0b5c03080f30d921a1c04682b7016e20c405740b780c2002413c8490811b019c16b8061001209e40a140678d923f5c33986c9062618b403382b7069e34d467385890d5d019e03386a90d4e3a1c01383cb016e47fc8978879066e0d14228808c816f0f2c74386730d920c4c31680f3016d019e74386730d920c4c31680f300ce0f2c05bc027126e12ec07180b72486234205bc3370fd202d61b58d3a811b038c31540678d92330c181402780ce) (ReplayFast.packedGroup 6 0x17d425a8cb507061bc42d98cc4806f002c00d8033806600dc64f81e51af500de0f580588067008c6558d8103c2369200ec00b004619842f785d7198237d46de81e50035002e01186610d461a7c00585ef0bae32dc6608df5003a00cc6ce823103d6290a019c0230cc21a8c34f8193018d00763308205037a008c6fa8d9d040e3752005c661003a002c0de8033193e00d600d86fd074500ce01d801d006e002c01e8031006a00ca01bc0310cc20e0c2fa91de806b19840de859b006a16d472b8e431b3a07ac1fd4035854a191432183ab0b9100ce330801d001601b417381bd007a00ec2cd8031006a16d42fa80330706020c71e4035a3be0ebc15240338082008c0188e7f0b36198432286430b9217d41c180331c8a38dc6cf86d702e20252019c241003607ac6c78d8d0dae012c3c791490e9a12743d1825708861bc422486130065007601e803b006219842dc85c51982395c7308051003607ac7088d9d124a018c1ce8751019e38d46748e25003a34ca005c03d0076166c0188661001633042da85f5198a0eac65d8241070632d420980d319621b5c025878f229212743d184430c4e1bc4224860b00670f8428b8212801700f401d80310cc201440058e3d1c8616d42fa8e450706006c0f58e031b1e018c1ce8751019e38ac6708e191a4e00761f2817501e1002e01e803b0b3600c401186a30d3e002c2da8e5723be0a941d78063047236748118035012a01ac727400b840a00f42cd80310cc2191432185c90bea0e0c0238083001638dc01b86d70f12361c37986ef0eb20254675839d1b3d002e2098023006239fc01e859b0d42198435186970d3e006c0f5800b1b0a38041ce805300d2336c00e83d88017081415484130cc20a0c144800b1a2a34941ce805300d2332400e8cee801719840058d891c2a0e74019400b848201440ba80f701e2015c025800b1c660f441848f351c59020e0118e7f1cb238bc120804b1c120aa414182891c3e05d4696404780461a8c34f8063047208c481180471b2e392401a830f0129011e0238d9f1ca200d404a806b82e24822023c19b0482006c0f58d931b0a002c04182891b1205d468a403d8076166c01880230d461a7c6fa8def195616e42da80d11bce37e41c68047012e335c01e82310336376c04182891bbe347412681750096002c0428de2807b008c018859b007632ac6fa85b91bce16d46fc8def012e335c0238d810cc201b4451800f07a201ac0538de3204637ac90481fd0f12370c895803c814f034436b91490f461112035c023195600d40188def1bce0e3415280d10b360eac6f1830b0dae1e246c384690dde0ce40d7806a812f008c6fa8def008e36041c682a50d421984351869f00fe08e403688a3001e0eac20640478046198403180a7073a06f46f1802f19ae08141d4403b8062008c35086610d461a7c0238def012e064c031839d037a378c2068cd70076217a04bc023008e32ac6c081ef003502168118dea80c701340534047816e00c465d80230d421984351869f003607b464f8193014e0e740de804d081a324442f8cb10077066c1f2805d181900c603186610bce20d402380230d461a7c1d08031010a025c215803b047208c406b80c50c8e41cc0cd403b812e10ac31a80470cc2198c010803a812f0e8403185d50cc219143218096810b0e8403185d50cc219143218085012f17242eb403180c6175433086450c8600c2042d22d08521a5c0428fd72329021601186a30d2e0c0c03188350baa011c322869f018a035c11c82e280c7011c0118063010a0e0c1d083a7075a010471a8cc11bea367472180950dce443c0e787270b36107c2108e5d0e42398204ac1eb1e75021633085f51ae9018e03183ad1ae9018e8ed8e1100461a8c34b90d4808302146588041193d011e02380628113008c0f481e71955018e04485d501721984322864301b2025403180970b9e1e440678cee812f472404440638172022406c809500c617541c186610c8a190c04b80dd192902562ea80230cc2191432186970cc6175c04a85cf0ea2084415640978046025c05b8de281bb1e442e791c8812f0aa408b866300ba260c09580dd012e043a06ec0230cc2340467b87830dce443c0e7859b0bad025e02e88350baa1a8433086450c86192433187911526025c2e782a101d20c44642859d085618dc16d80c481b302248e58062811302246ba40cf80461984351869f03260a240cd80c790be06f2044c3ad00c70a948ed80630172476c01186610d461a7c21380c7198237d402880cf037a14fc10282550b3612942568e5d1a6605dc04485c51b7a079406c841b1c9e475c88640d9847a039c38e80e4811305dc0118df5019e014435086450c861a8c34b869f1cc2172c120842300a6022409e908f025618ba063c6610bcd011e02680230cc21a8c331869f037a14fc3c3836107f2011a05cc661195a02e41118e108173008c6ed80b783e2006a042c037006a3632031c1a900c6047465a4063870e0e3c65840538092029a018c5cf0bad008e011859b0cc2018c02980311936021425684a90bea0e0c1d583ad00a235546b38d611ae235b46b2824902f2107c06881cf1b0e03ba019c03319b90216031864300a6008c32284ad0b9d00c601882f31ab9014e03180530062008c3218649053a0bcc8e340638062008c2cd80630b6a)) (q (ReplayFast.packedGroup 6 0x31f2010c06d004202f401c40218002007c63e819100720cdc3f5802100ee008c00f914517f901de15d8039066e1fa438390b70a0602b2010c01f1715004e06d9090800300840098001004a01b2009c021002601dc02ac1a500a9004e009802100bb0174052801124b2340c094405d834e00f2017c26b034e00bc00840338c7e008a00fc0c3080202e4019805d0182007c1618b6a81830cdc15787e880bb007c010805d017203040868c0a8183007c02e83370fd21f1c05c856d032242dc68683d5090a09b2019c01f0ada064419b87e9216e00cc0c483370fd2015400780e307a902e600f8bdb066e1fa485b8707017200cc010889d1842003c5ba801f15f60f548db82bb09ce02b454340b9803e01540d3805d23b901866a987f4803f007c20083370fd2031c019805d0f8e34341948061054a0fbc8ec80c50d1242dc13680f90c7e0084071808516ea48ec543401f818e100419b87e923b21c1c85b8033009e030420083370fd242dc13680f9006601743e38707018e1a2c02780c50d121f9c82e855b003e19dc33d8a1f190613d405c8c63010a2e42063c401066e1fa438390b70066013c06780c708020cdc3f490b709f609aa067c0c708020cdc3f480330056225461940c788020cdc6a787e8818b030c20083370fd242dc13581b10f52018415280231efa00845438401066e1fa438390b7018a09ac0d88033009e0bac06040c588020cdc3f490b704d606c43838033009e24b4061c03300561002060ca81112a2652030c03300c2100405ec163066d018625d836b08020cdc3f4831b04e100ce0198061066e1fa485b86fd04d502ee12c80228173440c6e581310a261314058c1190045007e2368d030c7e11bc00f83290ed202c42bb40b789d6134a050c109234101360108c7c801f17e425e802d009a0ae428486cb0142003c1ac85e70bea03047e140b389b634ba058c55910e102be08191fc814f00ac61440858c32141c042404f84d609b40d3804e80bf017c011400b801614b2050c00b09d9027600588c28137002c1b6409780161ad204ac00b0f61024e0058d48811b002c3b54089801639ea042c00b1a8d020e00590ca80d7002c843406980161aaa031c00b0cbd0166152824b07220cc42b185610e75014e0058cff037617cc0cb87c4808f011c0798013034e3fd48b7404780760044023805305f62114244874280a700ec008804700fa03cc02980e30135015e77e83d480a7002c01c80110c2a14b2023c03b00221e4c023404b8026229451389b7144228bc30f8d30808f011c4a9803b008e03cc941804b00261a143f487070142229431e8a2e8097004407986850fd242dc01c812100363a3c049404780362cac01d80f300260044941866b0cfe1fa438390b7007230dc7478ae1024218f405040438a02008a01dc401003b2d1c00e82a5008e012c030800100762d2c4ba8915185900ee030800100a61fa485b80510572010c4a8890913da250c28780f3007625ba021c00100c2014c3f4809d0085012e25c88d100c2011c02580230002014c3f885970fd2015c3fe8c7c80af42dc135870718c22bb48d591b3083a083426283d48097018400080530fd242dc136800100c2014c02587e880a71f6486f404b808e018407c800109fe1c1c02582b901e61a143f3805315f231e48e2813106ee05a2029c82511a1012e02580530fce1f62029c919104a012a028cc2922822862023c0470225012e5a58a1d139225d2023c047005a1302023c04701e6012c02685090d960adc000805101f21dfc8e980af10420afc8ba8e210a2611742ab405181e62064025404d80161b2c121404b80c2000463e404780c20004079804716962874335847f1c2d011e00580f3056e011c08f86191132008c02591cd0fd21c1c076404b8016011c15b811f0c32226401184ef043e131a023c0f300c226d450b91cd0fd21f9c82e84cf00161c1c33382b70c3222640118d3124ca0b348d585fb09910106002816c806322bc00d402398a2010462a8023008e01f40188039066e1fa45f4860b07aa00b41fa404798aa00c401c833716fa1fcc31080c305d901060208c550802311a020c041188e008c023802718a9011e5758c55066e00c404640418636315401ecd29066d00c60188c55000202cc62b4031988e00f462a800118ae03cc01891cc807b3154011807d0022069c000923518ad00ee8e687e90e0e20647cf91c4806f0ccc15240338ada01b2017c0f3237e3762011c02f18aa008c19b80318fd242dc0438aea805f008c01580bb18a9008e0118c55029e311a011cc55166a281c07980b10179007613980388017006c017801d001600c40198023006e32ec6518cad194e08f40698661037a08142cd8eb705520b9c139818f231a1d2c12b403783ca3552011c02f00461984005801d006237bc6e18da51bb602246fa85f5006e0eac6f140378b36008c1bd8de70dae1e3c87982a904e6063a017c00b0062008c3308037037a065455882050f0e00bc026801b007637bc6558da519ae378c044875907ca0e4c6fa86f5054a0e946f3403b803600dc0ca8787009a00bc33081bd040a2ac40058031007607c40f28db719a236b46de875907ca17d437a83a51b6100ee01880371562006c0ca8787009a00bc33081bd040a00740058cbb1946324465880890eb20f9466086f90dea) (q (ReplayFast.packedGroup 6 0x5425c835106860d2c06880710006003c2b0808921ee21a40dd804700ee012c0d68fda801f01c403c85f3018a003c7714015803212e400b80350cfa00ac235805b00c201ac35286150976080c0858045024a03a42b0803f0136005405f406b806a11ac015867d002e006402d84bb1701018634881aa80b71e640dd810b00d61a4c1014019897200ac010846b234203e400b867d0032069c0dd806b015234ac274803c803312e425d8035004211ac8d080f9030e023200bc03508d60d5c05084bb002e0294015805d01f242ca00bc02b002e080425c803506ae0064040846b0fee080c22c86a50d2602d406180150ac21b7c11080511bca0f4c140805a802b17cc0698014807f11ac01f8060811b01ec8594035897602040158035037a179c2fa801b019a3ac2045d1c5003d018e03884591e2100a61978e1c802b007c0388459201e41341db808c80130aa4004400f819a006a005c4b906d603e4014800f0d96142415c8165014e447c2ab80d7097a475c005809d07fa027c00a80c080171a44005402985721b2c07c911f0196035418382a9001e03e428482b902ca1b2c88f80cb01aa0844183809121ee001404e808f01162074143827d0236018c3b180db00520eec25e84a51192031a06dc7af0c35032e07c911f0196207415c85090d96001406e80da818f036406340dd855214a441740cb801e1b2c15c82610605031e30d801f0afe071c1ca80c70765030606080ca81b70c1c03480d504520d8a06cc0c50bce158403c40d3818a25e40968a20817702d405d40d186962802062c0c50035033e0988022819702b405d40c787120a92062c5e10549030e26183788183130c831402385a2008a05fc277004502f61e180228173148401140b78a06008a05ac4ff004502b6239802281531a2401140a782fa22c2052c0a709720292053c02f09f20132052c03d09ea0132041c6870106076a049c535004500e60d6818b007100060008c7a80130004004408d8002037a032c00100c90206000898280ff000405f407b8002190203cc001190901de000880680eb0004040407180021792037c00109c101b600086c280cf00040f9405d80023b0a02bc00113dd01560008b9a80a30004606404d800228b2025c00110cd011e000886e807b0004637403b8002323a01cc001158100be0008c34804f000489a402180020f7200fc001191100760008b5480270004580401188da008a000c011003a000402e8011066e1fa485b8001003a062402a4011809a000600e80130002011c2b0806f0b5a064c24a40018022038c0798001003e212c248401f804e004c00f801c8003009c00080130022007400d802f003f01f4010801e805f03cc06587e70eb600bc55f8251160500be5a780e301e600bc3408ee90dc62d42017c0e3005d009e0008027003900be3068490804f03cc10a80ca804303cc025401f81e6000406587ef09ca18c43c58013000203cc00d810f05523d4c4fb887d073616941cc4013866e1fa405a8011003a009c03c4011805e007c0008ae9003a008430a8013068e420403f8507225e00bc1e284510dda007c008800100360cdc3f4868d0072093c0ad88211c8e10bc41740399dd22c0c0d682188027008400e802f0c2a004c77b83550d12061c04e81a7007a00e2009c021003a00bc25c80010022007c283801b008e0cdc3f490b70f5200ec0c3889f0652004c01180751d1e2b8a009ccd30c76004a01dc3370fe61884010801d005e12e40008011003e3ba430a801b19fe433c3cc81bb0f5e1da40c9808d0046002c14280b7057e2b8c7798b74805f12e40008011003e3ba44c980f3005e1fa419b867f0cd622b2017cee9145e465c61b401f8042007400f8001002201f40798a2f114a30da010c02100ce0072010c4bd008d004e3b487af01250046009805101e647343f490b7003a006c0088e8f005e206402b8103134d0046028801301e647343f490b7003a006c0088021004600ec27c8e8f04da2c1457040218d1603cc8e687e9216e13ac8b2807680231a2c00e8011123601c40364013803a004c090802080db00440d389391a5d004e028806d00f600e407991cd0fd21c1c85b9141144e004c4e6407b803a03cc8e687f30c421fa485b807a80db007402880f3239a1fcc31087e9216e01b403dc02f21e22dd203bc02f13f501b633380f30d0200e48e687e9232e289c4e68819015220ac24085fb0fc10146028801d004300840084051897a00740a5807d0076008c25c80f3239a1fa43d490b7003a006c7428e8f034e2b847a38186809b12ec023403b803a1a2407991cd0fd242dc00d8615007600e404e8e8f134d00ee25e84fd003a008444f818706aa00ec2c08cd3011900ee00e861509fa0ed442c86590c9a44b407f87608043069c91a401f897601ec023401d803a008400f8a18803b01dc036804d003a000425d8051007501de00e80f300da3a1c28e406d89ea013400f84b918b9014619b87eb003e208c1e6404d81e6007c028806d00ee147402640778042007c27c8a1880db007c61440519d0e0076028801d003e013200ec01f005612ec00e40518042007c50c8e050042007c053801f003a03cc8e687e9003e42dc25d8050804301dc010806d01e647343f48707216e3a14027867080ef006c03680f3239a1fa485b801f1d1e2bd2036c001003e) (ReplayFast.packedGroup 5 0x600bc000804d000a2122000c00701c60034002840f0b46169c02780070012000407180050dfa34ba004c005001a001c071807d0021001e00680070d96002400582b90081002e003804d0242004c283800b04da1d3c8bb800f015a02e400f922f0045003e8bb8135011500260008007001600bc00480650172122c25e8036801b00bc02884f7000a003a003c00700130dac05280052165001e002802f001200ec00680070166002401d802f000e0014008400980aa1ab4017800500fe002402884f7001f3e740404009856200c4009400781c613ac02f4005804e015c010804d005e01cc02e8007000a002401080431b4202b4026802f002a01fc36680af0172033a004c05d0042013401780090cea003c364820e801300ec0028085007a0084026802f106a007c00b87bb228209ec3a78757008602b482e8591001201e43368513004604c40a88080801302b42b08009012a1ca405e8326802f001404280171022130200bc079003a006c0ee81c8802b0054040802f0202341c02f40158102038c0178015020200848594015810200bc08080e3001a341c7ce805d001e0262006c01f000600bc0288015001a1b24343801b06a6000430b808102023d3404980171996043c1548f22802b00542a1800301c6009c008c3cd214e021c009400d802a009c006802f24620202006c0150a8601ec013800d0a2612ec0388548801b003400a854300f6009c85980f9006600443fc9177016202ec0988ef1056610c415f883d00dd003600a854300f6009c20786210ff245dc02a8d2f00a2000c0178029001a0c6c000400d8032004c0038027002a150c03d8d2f034e185c0068dc50039006601380150a8601ec69780c908ca0004006801c802b014401e805f000600bc25e8015065e122a00bc2b9016e01a200ac1010101003e0218096801302b41374003801e12ec2f38003005a0294007806d00ae42ca001c00f0976000c2fa8008801f000c154800f097612e43fb807108b23ed2007c4bb0006005430a8351001e005c1548058802f00540078351097603648fb400f801e005c1de84bb000611ac15480ab04de17ca00bc015001e012425d800308d600b40838235055202ac029401581f2005474684b90119005600784bb000611ac30b802d077a0aa4055826f00f217cc062849b00b1003e25d8793097212ec00b8499000611ac22c8071001e382c7f3801904de01e400a80250cea020c051803900ea018a00cc017072e000c0758268802f008425c8a0301f2023200ac0671d45003e1548003806a00ac2358081002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34330 : (runProg 6 (evenMask 217) (s34330,get4 s34330 0) p34330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h30 h56 h64 h68 h76 h80 h84 h87 h90 h93 h107 h108 h117 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s34330 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,Z7632,(R u1 Z5 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5029,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1969,Z5742,Z1969,Z1969⟩,⟨(R Z2741 u61 61),(R Z6538 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z267,(R (R Z4358 u56 56) u120 120),Z267,Z267⟩,⟨Z1370,(R (R Z5153 u84 84) u117 117),Z1370,Z1370⟩,⟨Z2143,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2143,Z2143⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6750 u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1655 u80 80),(R (R (R Z5310 u56 56) u120 120) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u126 Z2382 126),Z6142,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,Z6957,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4900 u76 76) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,Z5631,Z1814,Z1814⟩,⟨Z2589,Z6358,Z2589,Z2589⟩,⟨Z3632,Z7285,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4004 u76 76),(R Z7739 u28 28),(R u65 Z28 65)⟩,⟨Z1108,(R (R Z5048 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R (R Z5771 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2837,Z6584,Z2837,Z2837⟩⟩,⟨⟨Z297,Z4570,Z297,Z297⟩,⟨Z1393,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5976 u68 68),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3205 126),(R (R (R Z6788 u16 16) u68 68) u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4812 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1700 65),Z5458,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2428 107),(R Z6196 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3452,(R (R Z7071 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z854 65),Z4929,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1849 108),Z5656,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2623,Z6400,Z2623,Z2623⟩,⟨Z3690,(R (R Z7421 u16 16) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4084,Z7806,(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R (R Z5069 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2048,(R (R Z5820 u56 56) u120 120),Z2048,Z2048⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6644,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4684 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u29 Z1554 29),(R Z5220 u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R Z6022 u68 68),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3260,(R (R Z6829 u28 28) u68 68),Z3260,Z3260⟩⟩,⟨⟨(R Z646 u93 93),(R Z4848 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1744,Z5493,Z1744,Z1744⟩,⟨Z2451,(R Z6256 u28 28),Z2451,Z2451⟩,⟨Z3528,(R Z7118 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4981,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1899,(R (R Z5695 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2656,Z6448,Z2656,Z2656⟩,⟨Z3762,(R (R Z7465 u16 16) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z4178 u56 56) u84 84) u120 120),Z158,Z158⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5125 u84 84) u124 124),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2081 u120 120),Z5842,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6710,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4734 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1603 u87 87) u93 93),(R (R Z5274 u56 56) u120 120),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2345,Z6074,Z2345,Z2345⟩,⟨Z3337,(R Z6872 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4881 u76 76) u124 124),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1763,Z5597,Z1763,Z1763⟩,⟨(R u121 Z2535 121),(R (R Z6314 u16 16) u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7170,Z3589,Z3589⟩⟩,⟨⟨Z973,Z5004,Z973,Z973⟩,⟨Z1935,Z5725,Z1935,Z1935⟩,⟨Z2676,Z6500,Z2676,Z2676⟩,⟨Z3835,Z7520,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R Z7651 u28 28),(R u1 Z15 1)⟩,⟨Z1079,(R Z5034 u124 124),Z1079,Z1079⟩,⟨Z1974,(R (R Z5748 u117 117) u124 124),Z1974,Z1974⟩,⟨(R u62 Z2777 62),(R Z6550 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z271,(R (R Z4460 u56 56) u120 120),Z271,Z271⟩,⟨Z1375,(R Z5165 u84 84),Z1375,Z1375⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R (R (R Z5869 u56 56) u117 117) u120 120) u124 124),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6757 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z484,(R Z4778 u76 76),Z484,Z484⟩,⟨Z1659,Z5436,Z1659,Z1659⟩,⟨(R u126 Z2390 126),Z6162,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,Z6990,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),(R Z4906 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z5637,Z1822,Z1822⟩,⟨Z2598,Z6366,Z2598,Z2598⟩,⟨Z3644,(R Z7322 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4018 u76 76),(R Z7746 u28 28),(R u65 Z32 65)⟩,⟨Z1118,(R (R Z5052 u117 117) u124 124),Z1118,Z1118⟩,⟨(R u71 Z2012 71),(R (R Z5776 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2850 u56 56),Z6600,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4582 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5984 u68 68),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3209 126),(R Z6793 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4831 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1712,(R Z5469 u117 117),Z1712,Z1712⟩,⟨(R u107 Z2432 107),Z6208,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3488,(R (R Z7076 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u26 Z866 26),Z4953,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1856,(R (R Z5669 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2632,(R Z6412 u28 28),Z2632,Z2632⟩,⟨Z3708,(R (R Z7436 u16 16) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4112 u56 56) u120 120),Z7825,(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),(R Z5091 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u56 56),(R Z5826 u124 124),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2953 121),Z6654,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4707,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1560,(R (R Z5255 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2308,Z6034,Z2308,Z2308⟩,⟨(R u126 Z3294 126),(R (R Z6840 u28 28) u68 68),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1751,(R Z5497 u124 124),Z1751,Z1751⟩,⟨(R (R Z2478 u16 16) u64 64),Z6272,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3546,(R Z7130 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z926,Z4986,Z926,Z926⟩,⟨(R Z1920 u117 117),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2660,Z6460,Z2660,Z2660⟩,⟨Z3778,(R (R Z7472 u16 16) u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z163,Z4230,Z163,Z163⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5136 u84 84) u124 124),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2093 57),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3020 57),(R Z6723 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4740 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5288 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2351 62),Z6094,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3352,(R Z6891 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z703,(R (R (R Z4886 u56 56) u76 76) u120 120),Z703,Z703⟩,⟨Z1771,Z5602,Z1771,Z1771⟩,⟨(R u121 Z2548 121),(R (R Z6324 u16 16) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,(R (R Z7189 u16 16) u80 80),Z3595,Z3595⟩⟩,⟨⟨Z980,(R Z5008 u117 117),Z980,Z980⟩,⟨Z1951,(R (R Z5729 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2686,Z6508,Z2686,Z2686⟩,⟨Z3859,(R Z7529 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3931,(R Z7689 u28 28),(R u65 Z19 65)⟩,⟨Z1088,(R (R Z5039 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R Z5752 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2790 62),(R Z6562 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z289,(R (R Z4504 u56 56) u120 120),Z289,Z289⟩,⟨Z1381,(R (R Z5170 u84 84) u124 124),Z1381,Z1381⟩,⟨(R u108 Z2166 108),(R Z5954 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3197 126),(R (R (R Z6779 u16 16) u68 68) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4801 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1675 1),Z5442,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2396,(R (R Z6174 u16 16) u80 80),Z2396,Z2396⟩,⟨Z3425,(R Z6996 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z827 1),(R Z4914 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1830,(R Z5643 u117 117),Z1830,Z1830⟩,⟨Z2607,Z6376,Z2607,Z2607⟩,⟨Z3651,(R (R Z7400 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4035 u76 76) u117 117),(R Z7754 u28 28),(R u1 Z36 1)⟩,⟨Z1124,(R Z5056 u124 124),Z1124,Z1124⟩,⟨(R u71 Z2019 71),Z5782,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),Z6612,(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4638 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R Z5189 u84 84) u117 117),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u107 Z2228 107),(R Z5998 u68 68),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3231,(R Z6804 u68 68),Z3231,Z3231⟩⟩,⟨⟨Z599,(R (R Z4836 u76 76) u124 124),Z599,Z599⟩,⟨Z1724,Z5482,Z1724,Z1724⟩,⟨Z2437,Z6224,Z2437,Z2437⟩,⟨Z3500,Z7082,Z3500,Z3500⟩⟩,⟨⟨(R u26 Z879 26),Z4958,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1871,(R (R Z5684 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2643,Z6422,Z2643,Z2643⟩,⟨Z3733,(R (R (R Z7446 u16 16) u28 28) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4119,Z7848,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1193,(R (R Z5098 u84 84) u117 117),Z1193,Z1193⟩,⟨Z2067,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2067,Z2067⟩,⟨(R u121 Z2957 121),Z6670,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4718 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u29 Z1569 29),Z5262,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2319 u61 61),Z6050,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3318,(R (R Z6847 u28 28) u68 68),Z3318,Z3318⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4862 u76 76),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1755,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1755,Z1755⟩,⟨(R u108 Z2486 108),(R (R Z6294 u16 16) u80 80),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3564,(R Z7135 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z942,Z4990,Z942,Z942⟩,⟨Z1924,(R (R Z5706 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2664,Z6476,Z2664,Z2664⟩,⟨Z3789,Z7490,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4322,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5142 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R (R Z5851 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R (R (R Z6733 u16 16) u68 68) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4746 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1634,Z5297,Z1634,Z1634⟩,⟨(R u62 Z2360 62),(R (R Z6112 u16 16) u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3372,(R (R Z6902 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u43 43),Z5610,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2572,(R (R Z6338 u16 16) u80 80),Z2572,Z2572⟩,⟨Z3611,(R (R Z7195 u16 16) u80 80),Z3611,Z3611⟩⟩,⟨⟨Z989,Z5013,Z989,Z989⟩,⟨Z1956,Z5733,Z1956,Z1956⟩,⟨(R (R Z2716 u84 84) u124 124),Z6516,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z3863,(R Z7578 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3978 u76 76) u84 84),Z7732,(R u65 Z23 65)⟩,⟨(R Z1102 u30 30),(R (R Z5044 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5766 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2818 126),Z6574,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z293,Z4534,Z293,Z293⟩,⟨Z1389,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1389,Z1389⟩,⟨(R u108 Z2175 108),(R Z5964 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3201 126),(R (R (R Z6784 u16 16) u68 68) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z496,(R Z4807 u76 76),Z496,Z496⟩,⟨(R u65 Z1692 65),(R (R Z5451 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2423 u43 43),Z6184,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3434,(R (R Z7053 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4919 u84 84) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1844 u44 44),(R Z5649 u117 117),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2612,Z6384,Z2612,Z2612⟩,⟨Z3665,(R (R Z7412 u16 16) u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4046 u76 76),(R Z7766 u28 28),(R u1 Z40 1)⟩,⟨Z1128,(R Z5063 u84 84),Z1128,Z1128⟩,⟨Z2024,(R Z5788 u124 124),Z2024,Z2024⟩,⟨(R (R Z2877 u87 87) u117 117),Z6628,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4648,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1542 126),Z5215,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6008 u68 68),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3255,(R Z6815 u68 68),Z3255,Z3255⟩⟩,⟨⟨Z621,(R Z4843 u76 76),Z621,Z621⟩,⟨Z1735,Z5488,Z1735,Z1735⟩,⟨Z2441,Z6240,Z2441,Z2441⟩,⟨Z3512,Z7096,Z3512,Z3512⟩⟩,⟨⟨Z909,(R Z4964 u124 124),Z909,Z909⟩,⟨Z1893,(R Z5689 u117 117),Z1893,Z1893⟩,⟨Z2649,Z6432,Z2649,Z2649⟩,⟨Z3756,(R (R (R Z7451 u16 16) u28 28) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1207 u56 56),(R Z5116 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2077 u120 120),(R Z5837 u124 124),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2961 121),Z6686,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4723 u56 56) u120 120) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1589,Z5267,Z1589,Z1589⟩,⟨Z2336,Z6060,Z2336,Z2336⟩,⟨Z3327,(R Z6861 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z683,(R (R Z4866 u76 76) u124 124),Z683,Z683⟩,⟨Z1759,(R Z5508 u124 124),Z1759,Z1759⟩,⟨Z2507,(R (R Z6304 u16 16) u80 80),Z2507,Z2507⟩,⟨Z3570,Z7147,Z3570,Z3570⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z4999 u56 56) u120 120),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1928,(R Z5713 u117 117),Z1928,Z1928⟩,⟨Z2669,Z6492,Z2669,Z2669⟩,⟨Z3823,Z7500,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4344,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5147 u84 84),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u121 Z2126 121),(R Z5859 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6738 u28 28) u68 68),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z440,(R Z4750 u76 76),Z440,Z440⟩,⟨Z1643,Z5302,Z1643,Z1643⟩,⟨(R u62 Z2367 62),Z6128,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3380,(R Z6922 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1797,Z5616,Z1797,Z1797⟩,⟨(R Z2582 u58 58),(R (R Z6348 u16 16) u80 80),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3616,(R Z7255 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u29 Z1038 29),(R Z5017 u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1963,Z5737,Z1963,Z1963⟩,⟨Z2729,Z6530,Z2729,Z2729⟩,⟨Z3873,(R Z7592 u28 28),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,Z7641,(R u1 Z6 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5030,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1971,(R (R Z5744 u56 56) u120 120),Z1971,Z1971⟩,⟨(R Z2744 u61 61),(R Z6542 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z268,(R (R Z4360 u56 56) u120 120),Z268,Z268⟩,⟨Z1372,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1372,Z1372⟩,⟨Z2145,(R Z5865 u117 117),Z2145,Z2145⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6751 u68 68),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1656 u80 80),(R (R Z5311 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u126 Z2384 126),Z6144,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,(R Z6972 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z4901 u56 56) u76 76) u120 120) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z5632,Z1818,Z1818⟩,⟨Z2590,Z6360,Z2590,Z2590⟩,⟨Z3633,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4006 u76 76),(R Z7741 u28 28),(R u65 Z29 65)⟩,⟨Z1113,(R Z5049 u124 124),Z1113,Z1113⟩,⟨(R u7 Z1997 7),(R Z5772 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2839,Z6592,Z2839,Z2839⟩⟩,⟨⟨Z298,(R Z4576 u117 117),Z298,Z298⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5181 u84 84) u124 124),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5978 u68 68),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3206 126),(R (R (R Z6790 u16 16) u68 68) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4827 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1701 65),(R (R Z5461 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2429,Z6200,Z2429,Z2429⟩,⟨Z3454,(R (R (R Z7072 u16 16) u28 28) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z856 65),Z4931,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1850,(R (R Z5660 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2625,Z6404,Z2625,Z2625⟩,⟨Z3691,(R (R (R Z7424 u16 16) u28 28) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4092,Z7810,(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R Z5821 u124 124),Z2052,Z2052⟩,⟨(R u121 Z2949 121),Z6646,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4694 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u29 Z1555 29),Z5241,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2295,(R Z6024 u68 68),Z2295,Z2295⟩,⟨Z3261,(R Z6837 u68 68),Z3261,Z3261⟩⟩,⟨⟨Z647,(R Z4853 u76 76),Z647,Z647⟩,⟨Z1746,Z5494,Z1746,Z1746⟩,⟨Z2454,Z6260,Z2454,Z2454⟩,⟨Z3531,Z7123,Z3531,Z3531⟩⟩,⟨⟨(R Z915 u90 90),Z4983,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1902,(R Z5696 u124 124),Z1902,Z1902⟩,⟨Z2657,Z6450,Z2657,Z2657⟩,⟨Z3763,(R (R Z7466 u16 16) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z4180 u56 56) u84 84) u120 120),Z160,Z160⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5127 u84 84),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2082 u120 120),(R Z5843 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6712,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4736 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1604 u87 87),Z5276,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2346,Z6076,Z2346,Z2346⟩,⟨Z3339,(R Z6876 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R Z700 u80 80),(R Z4882 u76 76),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1764,Z5598,Z1764,Z1764⟩,⟨(R u121 Z2541 121),(R (R Z6316 u16 16) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R (R Z7173 u16 16) u80 80),Z3591,Z3591⟩⟩,⟨⟨Z974,Z5005,Z974,Z974⟩,⟨Z1936,Z5726,Z1936,Z1936⟩,⟨Z2680,Z6502,Z2680,Z2680⟩,⟨Z3839,Z7521,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,Z7665,(R u1 Z16 1)⟩,⟨Z1082,Z5036,Z1082,Z1082⟩,⟨Z1975,(R Z5749 u117 117),Z1975,Z1975⟩,⟨(R u62 Z2780 62),(R Z6552 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z284,Z4472,Z284,Z284⟩,⟨Z1376,(R Z5167 u84 84),Z1376,Z1376⟩,⟨(R Z2161 u58 58),(R (R (R Z5870 u56 56) u117 117) u120 120),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 Z3191 62),(R Z6759 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4781 u56 56) u76 76) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),Z5437,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2391 126),Z6164,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3415,(R Z6993 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z817 1),(R Z4910 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,(R (R Z5640 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2599,Z6368,Z2599,Z2599⟩,⟨Z3645,(R Z7333 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4022 u76 76),(R Z7749 u28 28),(R u65 Z33 65)⟩,⟨Z1119,(R Z5053 u117 117),Z1119,Z1119⟩,⟨(R u71 Z2013 71),(R Z5777 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2851,Z6602,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z311 7),Z4586,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5186 u84 84),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5986 u68 68),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3210 126),(R Z6795 u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z548,(R Z4832 u76 76),Z548,Z548⟩,⟨Z1713,(R (R Z5470 u56 56) u120 120),Z1713,Z1713⟩,⟨(R u107 Z2433 107),Z6212,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3489,(R (R Z7077 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u26 Z873 26),Z4954,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u108 Z1858 108),(R Z5670 u124 124),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2633,Z6416,Z2633,Z2633⟩,⟨Z3710,(R (R Z7437 u16 16) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4114 u124 124),Z7832,(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),(R Z5092 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,(R Z5828 u117 117),Z2057,Z2057⟩,⟨(R u121 Z2954 121),Z6656,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u29 Z1564 29),Z5258,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2310,Z6040,Z2310,Z2310⟩,⟨(R u126 Z3306 126),(R (R Z6841 u28 28) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z652,(R (R Z4857 u76 76) u124 124),Z652,Z652⟩,⟨Z1752,Z5498,Z1752,Z1752⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6276,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3547,(R Z7131 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z932,(R Z4987 u117 117),Z932,Z932⟩,⟨(R Z1921 u117 117),(R (R Z5703 u117 117) u124 124),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2661,Z6464,Z2661,Z2661⟩,⟨Z3780,(R (R Z7477 u16 16) u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4242 u56 56) u120 120),Z164,Z164⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5138 u84 84),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5848 u117 117) u124 124),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3022 57),(R Z6725 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4741 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5289 u56 56) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2354 62),Z6098,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3353,Z6893,Z3353,Z3353⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4887 u76 76) u124 124),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1787 u43 43),(R (R Z5605 u56 56) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2556 u117 117),(R (R Z6328 u16 16) u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3596,(R (R Z7191 u16 16) u80 80),Z3596,Z3596⟩⟩,⟨⟨Z982,(R (R Z5009 u56 56) u120 120),Z982,Z982⟩,⟨Z1953,(R Z5730 u124 124),Z1953,Z1953⟩,⟨Z2695,Z6510,Z2695,Z2695⟩,⟨Z3860,Z7559,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3963 u56 56) u120 120),(R Z7690 u28 28),(R u65 Z20 65)⟩,⟨Z1095,(R Z5040 u124 124),Z1095,Z1095⟩,⟨(R u7 Z1984 7),Z5761,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2792 62),(R Z6566 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z290,(R Z4506 u124 124),Z290,Z290⟩,⟨Z1384,(R Z5171 u84 84),Z1384,Z1384⟩,⟨Z2167,(R Z5956 u68 68),Z2167,Z2167⟩,⟨(R u126 Z3198 126),(R (R (R Z6780 u16 16) u68 68) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4802 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1677 1),Z5443,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2401,(R (R Z6176 u16 16) u80 80),Z2401,Z2401⟩,⟨Z3427,(R Z6999 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),(R Z4915 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,(R (R Z5644 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2608,Z6378,Z2608,Z2608⟩,⟨Z3656,(R (R (R Z7401 u16 16) u28 28) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7757 u28 28),(R u1 Z37 1)⟩,⟨Z1125,(R Z5058 u84 84),Z1125,Z1125⟩,⟨(R u71 Z2021 71),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6618,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4640 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u107 Z2230 107),(R Z6000 u68 68),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6805 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z606,(R Z4837 u76 76),Z606,Z606⟩,⟨Z1726,(R Z5484 u117 117),Z1726,Z1726⟩,⟨(R u107 Z2438 107),Z6226,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3501,Z7084,Z3501,Z3501⟩⟩,⟨⟨(R u26 Z882 26),Z4959,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1873,(R Z5685 u124 124),Z1873,Z1873⟩,⟨Z2645,Z6424,Z2645,Z2645⟩,⟨Z3735,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4124 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1203,(R (R (R Z5099 u56 56) u84 84) u120 120),Z1203,Z1203⟩,⟨Z2069,(R Z5834 u117 117),Z2069,Z2069⟩,⟨(R u121 Z2958 121),Z6672,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4719 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1578,(R Z5264 u117 117),Z1578,Z1578⟩,⟨(R Z2320 u61 61),Z6052,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3319,(R Z6856 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4863 u76 76),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1756,(R Z5505 u117 117),Z1756,Z1756⟩,⟨(R u108 Z2491 108),(R (R Z6296 u16 16) u80 80),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3566,(R Z7136 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z943,Z4994,Z943,Z943⟩,⟨Z1925,Z5709,Z1925,Z1925⟩,⟨Z2665,Z6484,Z2665,Z2665⟩,⟨Z3803,(R Z7491 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4330,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,(R (R Z5144 u84 84) u117 117),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5852 u124 124),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3055 121),(R Z6734 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4747 u76 76) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1637,(R Z5299 u117 117),Z1637,Z1637⟩,⟨(R u62 Z2362 62),Z6120,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3373,Z6909,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4892 u76 76) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u43 43),Z5611,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2576,(R (R Z6340 u16 16) u80 80),Z2576,Z2576⟩,⟨Z3613,(R (R Z7197 u16 16) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R Z996 u28 28),Z5014,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1957,(R Z5734 u117 117),Z1957,Z1957⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z6524,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩,⟨Z3864,Z7586,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3990 u76 76),(R Z7733 u28 28),(R u65 Z25 65)⟩,⟨Z1103,(R Z5045 u124 124),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5767,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6576,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z294,(R Z4540 u117 117),Z294,Z294⟩,⟨Z1390,(R (R Z5176 u84 84) u124 124),Z1390,Z1390⟩,⟨(R u108 Z2177 108),(R (R (R Z5970 u16 16) u68 68) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3202 126),(R (R (R Z6785 u16 16) u68 68) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z499,(R (R Z4809 u76 76) u117 117),Z499,Z499⟩,⟨(R u65 Z1694 65),Z5453,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2425,Z6188,Z2425,Z2425⟩,⟨Z3437,(R Z7058 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z849 65),Z4922,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,(R (R (R Z5650 u56 56) u120 120) u124 124),Z1845,Z1845⟩,⟨Z2613,Z6392,Z2613,Z2613⟩,⟨Z3666,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4064,(R Z7768 u28 28),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z5066 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z5817,Z2030,Z2030⟩,⟨(R u57 Z2939 57),Z6632,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4662 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 Z1546 126),Z5216,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6010 u68 68),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3257,(R Z6816 u68 68),Z3257,Z3257⟩⟩,⟨⟨Z629,(R Z4844 u76 76),Z629,Z629⟩,⟨Z1740,(R Z5490 u117 117),Z1740,Z1740⟩,⟨Z2443,Z6244,Z2443,Z2443⟩,⟨Z3519,Z7098,Z3519,Z3519⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4965,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1894,(R (R Z5690 u56 56) u120 120),Z1894,Z1894⟩,⟨Z2651,Z6440,Z2651,Z2651⟩,⟨Z3757,(R (R Z7454 u16 16) u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1222,(R Z5117 u84 84),Z1222,Z1222⟩,⟨Z2078,(R Z5839 u117 117),Z2078,Z2078⟩,⟨(R u121 Z2962 121),Z6688,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R (R Z4724 u56 56) u120 120) u124 124),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1598,Z5269,Z1598,Z1598⟩,⟨Z2339,(R Z6062 u28 28),Z2339,Z2339⟩,⟨Z3328,(R Z6864 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z684,(R Z4867 u76 76),Z684,Z684⟩,⟨Z1760,Z5591,Z1760,Z1760⟩,⟨(R u57 Z2509 57),(R (R Z6308 u16 16) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z7153,Z3572,Z3572⟩⟩,⟨⟨(R Z967 u84 84),(R Z5000 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1930,(R (R Z5714 u56 56) u120 120),Z1930,Z1930⟩,⟨Z2670,(R Z6494 u28 28),Z2670,Z2670⟩,⟨Z3824,Z7507,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4348,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5149 u84 84),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u121 Z2128 121),(R (R (R Z5860 u56 56) u120 120) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R Z6743 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4751 u76 76) u84 84),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1650,(R (R Z5304 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u62 Z2368 62),(R Z6130 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3382,(R (R (R Z6936 u16 16) u28 28) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),(R Z4897 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1799 107),Z5625,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2585 u58 58),Z6350,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3618,Z7266,Z3618,Z3618⟩⟩,⟨⟨Z1046,(R (R Z5018 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1965,(R Z5739 u117 117),Z1965,Z1965⟩,⟨Z2732,Z6532,Z2732,Z2732⟩,⟨Z3874,(R Z7595 u28 28),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R Z7645 u28 28),(R u1 Z7 1)⟩,⟨Z1076,(R Z5032 u117 117),Z1076,Z1076⟩,⟨Z1972,Z5746,Z1972,Z1972⟩,⟨(R Z2745 u61 61),(R Z6544 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z269,(R Z4362 u124 124),Z269,Z269⟩,⟨Z1373,(R (R Z5155 u84 84) u124 124),Z1373,Z1373⟩,⟨Z2154,(R (R (R Z5866 u56 56) u120 120) u124 124),Z2154,Z2154⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6753 u68 68),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z462,(R (R Z4767 u76 76) u84 84),Z462,Z462⟩,⟨(R Z1657 u80 80),Z5433,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u126 Z2386 126),Z6148,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,Z6980,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4903 u76 76) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,(R (R Z5635 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2592,(R Z6362 u28 28),Z2592,Z2592⟩,⟨Z3635,(R (R Z7300 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4010 u76 76),(R Z7742 u28 28),(R u65 Z30 65)⟩,⟨Z1114,Z5050,Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z5773,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2842,Z6594,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4578 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5182 u84 84),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5980 u68 68),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3207 126),(R (R (R Z6791 u16 16) u68 68) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4828 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1704 65),Z5466,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2430,Z6202,Z2430,Z2430⟩,⟨Z3455,(R (R Z7074 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z859,(R Z4933 u117 117),Z859,Z859⟩,⟨(R u108 Z1852 108),(R Z5661 u124 124),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2629,Z6406,Z2629,Z2629⟩,⟨Z3696,(R (R Z7427 u16 16) u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4108 u117 117),Z7817,(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R (R Z5071 u84 84) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u56 56),Z5822,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2951 121),Z6650,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4700 u56 56) u120 120),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u29 Z1556 29),(R (R Z5244 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2299,(R Z6026 u68 68),Z2299,Z2299⟩,⟨Z3263,(R Z6838 u68 68),Z3263,Z3263⟩⟩,⟨⟨(R Z649 u93 93),(R Z4854 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1749,(R Z5495 u117 117),Z1749,Z1749⟩,⟨(R (R Z2475 u44 44) u64 64),Z6264,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3534,Z7126,Z3534,Z3534⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4984,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1908,Z5697,Z1908,Z1908⟩,⟨Z2658,Z6452,Z2658,Z2658⟩,⟨Z3775,(R (R Z7468 u16 16) u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4182 u84 84) u124 124),Z161,Z161⟩,⟨(R u121 Z1276 121),(R Z5128 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R (R Z5844 u56 56) u120 120),Z2083,Z2083⟩,⟨Z3018,(R (R (R Z6716 u16 16) u68 68) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z402 1),(R Z4738 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1605 u87 87) u93 93),Z5285,(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨Z2347,Z6084,Z2347,Z2347⟩,⟨Z3341,(R Z6883 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R Z701 u80 80),(R Z4883 u76 76),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1765,Z5600,Z1765,Z1765⟩,⟨(R u121 Z2542 121),(R (R Z6318 u16 16) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,(R Z7178 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z976,Z5006,Z976,Z976⟩,⟨Z1937,Z5727,Z1937,Z1937⟩,⟨Z2681,Z6504,Z2681,Z2681⟩,⟨Z3854,(R Z7523 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,Z7671,(R u1 Z17 1)⟩,⟨Z1083,Z5037,Z1083,Z1083⟩,⟨Z1976,(R (R (R Z5750 u56 56) u120 120) u124 124),Z1976,Z1976⟩,⟨(R u62 Z2781 62),(R Z6558 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z287,Z4494,Z287,Z287⟩,⟨Z1378,(R (R Z5168 u84 84) u117 117),Z1378,Z1378⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R Z5871 u117 117) u124 124),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z6762 u68 68),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4783 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1666 1),(R (R Z5440 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2393 126),Z6168,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3422,(R Z6994 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z821 1),(R Z4911 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1825,(R Z5641 u124 124),Z1825,Z1825⟩,⟨Z2602,Z6370,Z2602,Z2602⟩,⟨Z3647,(R Z7360 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4026 u76 76),(R Z7752 u28 28),(R u65 Z34 65)⟩,⟨Z1121,(R (R (R Z5054 u56 56) u120 120) u124 124),Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z5778,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2868,Z6606,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z314 7),Z4624,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z5990 u28 28) u68 68),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3211,(R (R Z6796 u28 28) u68 68),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z4834 u76 76) u117 117),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1714,Z5472,Z1714,Z1714⟩,⟨(R u107 Z2434 107),Z6214,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3491,(R (R Z7079 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u26 Z875 26),Z4955,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u108 Z1861 108),Z5680,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2635,Z6418,Z2635,Z2635⟩,⟨Z3713,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4116 u124 124),Z7835,(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),(R Z5096 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R (R Z5829 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u121 Z2955 121),Z6664,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u29 Z1566 29),Z5260,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2316 u61 61),(R (R Z6044 u16 16) u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R Z6843 u28 28) u68 68),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨Z657,(R Z4858 u76 76),Z657,Z657⟩,⟨Z1753,(R (R Z5500 u56 56) u120 120),Z1753,Z1753⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z6284,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3550,(R Z7132 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z938,(R (R Z4988 u56 56) u120 120),Z938,Z938⟩,⟨(R Z1922 u117 117),(R Z5704 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2662,Z6468,Z2662,Z2662⟩,⟨Z3782,(R (R Z7481 u16 16) u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4244 u56 56) u120 120),Z165,Z165⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5140 u84 84),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),(R Z5849 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),(R Z6726 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4743 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5292,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2356 62),Z6100,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3357,Z6895,Z3357,Z3357⟩⟩,⟨⟨Z705,(R Z4888 u76 76),Z705,Z705⟩,⟨Z1788,(R Z5606 u124 124),Z1788,Z1788⟩,⟨Z2560,(R (R Z6330 u16 16) u80 80),Z2560,Z2560⟩,⟨Z3609,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3609,Z3609⟩⟩,⟨⟨Z983,(R Z5010 u124 124),Z983,Z983⟩,⟨Z1954,Z5731,Z1954,Z1954⟩,⟨(R (R Z2713 u120 120) u124 124),Z6512,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3861,Z7566,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3974 u76 76),(R Z7692 u28 28),(R u65 Z21 65)⟩,⟨(R Z1098 u30 30),Z5041,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1986 7),Z5762,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2815 126),Z6570,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z291,Z4524,Z291,Z291⟩,⟨Z1386,(R Z5172 u84 84),Z1386,Z1386⟩,⟨Z2171,(R Z5958 u68 68),Z2171,Z2171⟩,⟨(R u126 Z3199 126),(R (R (R Z6782 u16 16) u68 68) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4803 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1678 1),Z5446,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2404,Z6178,Z2404,Z2404⟩,⟨Z3428,(R (R Z7038 u16 16) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4917 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1834,Z1834⟩,⟨Z2610,Z6380,Z2610,Z2610⟩,⟨Z3661,(R (R Z7404 u16 16) u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4040 u56 56) u76 76) u120 120),(R Z7761 u28 28),(R u1 Z38 1)⟩,⟨Z1126,(R Z5060 u84 84),Z1126,Z1126⟩,⟨(R u71 Z2022 71),(R (R (R Z5786 u56 56) u120 120) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),Z6622,(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4642 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R Z5191 u56 56) u84 84) u120 120),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u107 Z2233 107),(R Z6002 u68 68),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6807 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u29 Z609 29),(R Z4838 u76 76),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1729,(R (R Z5485 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u107 Z2439 107),Z6232,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3503,Z7090,Z3503,Z3503⟩⟩,⟨⟨Z887,Z4960,Z887,Z887⟩,⟨Z1876,Z5686,Z1876,Z1876⟩,⟨Z2646,Z6428,Z2646,Z2646⟩,⟨Z3739,(R (R (R Z7448 u16 16) u28 28) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u56 56),(R Z5101 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2071,(R (R (R Z5835 u56 56) u120 120) u124 124),Z2071,Z2071⟩,⟨(R u121 Z2959 121),Z6680,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4720 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1585,(R (R Z5265 u56 56) u120 120),Z1585,Z1585⟩,⟨Z2325,Z6056,Z2325,Z2325⟩,⟨Z3322,(R Z6857 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4864 u76 76) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1757,(R (R (R Z5506 u56 56) u120 120) u124 124),Z1757,Z1757⟩,⟨(R u108 Z2497 108),(R (R Z6298 u16 16) u80 80),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3568,Z7138,Z3568,Z3568⟩⟩,⟨⟨Z958,Z4995,Z958,Z958⟩,⟨Z1926,Z5710,Z1926,Z1926⟩,⟨Z2666,Z6486,Z2666,Z2666⟩,⟨Z3806,Z7498,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4332,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5854 u56 56) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6735 u68 68),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1639,(R (R Z5300 u56 56) u120 120),Z1639,Z1639⟩,⟨(R u62 Z2364 62),Z6124,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,Z6911,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R Z4893 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1793 107),(R (R Z5614 u56 56) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2579,(R (R Z6342 u16 16) u80 80),Z2579,Z2579⟩,⟨Z3614,(R (R Z7199 u16 16) u80 80),Z3614,Z3614⟩⟩,⟨⟨Z1023,Z5015,Z1023,Z1023⟩,⟨Z1961,(R (R Z5735 u56 56) u120 120),Z1961,Z1961⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),Z6526,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩,⟨Z3866,(R Z7589 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3992 u76 76),(R Z7734 u28 28),(R u65 Z26 65)⟩,⟨Z1105,Z5046,Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5768,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z6580,Z2825,Z2825⟩⟩,⟨⟨Z295,(R (R Z4542 u56 56) u120 120),Z295,Z295⟩,⟨Z1391,(R Z5177 u84 84),Z1391,Z1391⟩,⟨Z2187,(R (R (R Z5972 u16 16) u68 68) u80 80),Z2187,Z2187⟩,⟨(R u126 Z3203 126),(R (R (R Z6786 u16 16) u68 68) u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z514,(R (R (R Z4810 u56 56) u76 76) u120 120),Z514,Z514⟩,⟨(R u65 Z1695 65),Z5456,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2426 u43 43),Z6190,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3443,(R (R Z7068 u16 16) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z851 65),Z4926,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1846 108),(R (R Z5651 u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2619,Z6394,Z2619,Z2619⟩,⟨Z3675,(R (R Z7415 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4074,Z7798,(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z5067 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2035,Z5818,Z2035,Z2035⟩,⟨(R u57 Z2940 57),Z6634,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4664 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5218 u117 117),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6012 u68 68),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3258,(R Z6817 u68 68),Z3258,Z3258⟩⟩,⟨⟨Z632,(R (R Z4845 u76 76) u117 117),Z632,Z632⟩,⟨Z1741,(R (R Z5491 u56 56) u120 120),Z1741,Z1741⟩,⟨(R u107 Z2444 107),Z6248,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3522,Z7102,Z3522,Z3522⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4979,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1895,Z5692,Z1895,Z1895⟩,⟨Z2652,Z6442,Z2652,Z2652⟩,⟨Z3759,(R (R Z7461 u16 16) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4171 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5121 u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2079 u120 120),(R (R Z5840 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2963 121),Z6702,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R Z4730 u124 124),Z387,Z387⟩,⟨(R (R Z1600 u87 87) u93 93),Z5271,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2342,Z6066,Z2342,Z2342⟩,⟨Z3331,(R Z6867 u68 68),Z3331,Z3331⟩⟩,⟨⟨Z687,(R (R Z4879 u76 76) u117 117),Z687,Z687⟩,⟨Z1761,Z5592,Z1761,Z1761⟩,⟨(R u57 Z2512 57),(R (R (R Z6310 u16 16) u28 28) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,Z7158,Z3574,Z3574⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5001,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1931,(R Z5715 u124 124),Z1931,Z1931⟩,⟨Z2674,(R Z6496 u28 28),Z2674,Z2674⟩,⟨Z3830,Z7510,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4354 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1368,(R Z5150 u84 84),Z1368,Z1368⟩,⟨Z2136,(R (R Z5861 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6746 u68 68),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4757 u76 76) u84 84),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1653 u80 80),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u126 Z2377 126),(R Z6132 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,(R (R Z6939 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1805 107),(R (R Z5629 u56 56) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2586 u58 58),Z6352,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3619,Z7267,Z3619,Z3619⟩⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R Z5019 u124 124),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z1966,(R (R Z5740 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2735,(R Z6534 u28 28),Z2735,Z2735⟩,⟨Z3875,(R Z7596 u28 28),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R Z7650 u28 28),(R u1 Z13 1)⟩,⟨Z1077,(R (R Z5033 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1973,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1973,Z1973⟩,⟨Z2772,(R Z6548 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z270,(R (R Z4458 u56 56) u120 120),Z270,Z270⟩,⟨Z1374,(R Z5156 u84 84),Z1374,Z1374⟩,⟨(R (R Z2157 u44 44) u58 58),(R (R Z5867 u56 56) u120 120),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6756 u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z473,(R Z4774 u76 76),Z473,Z473⟩,⟨(R Z1658 u80 80),Z5435,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u126 Z2388 126),Z6152,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3412,(R Z6982 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z811,(R Z4904 u84 84),Z811,Z811⟩,⟨Z1821,(R Z5636 u124 124),Z1821,Z1821⟩,⟨Z2596,(R Z6364 u28 28),Z2596,Z2596⟩,⟨Z3642,(R (R Z7302 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4017 u76 76),(R Z7743 u28 28),(R u65 Z31 65)⟩,⟨Z1115,(R (R (R Z5051 u56 56) u117 117) u120 120),Z1115,Z1115⟩,⟨(R u71 Z2010 71),(R Z5775 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2848 u56 56),Z6596,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4580 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5183 u84 84) u117 117),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5982 u68 68),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3208 126),(R (R (R Z6792 u16 16) u68 68) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4830 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1706,Z5467,Z1706,Z1706⟩,⟨Z2431,Z6206,Z2431,Z2431⟩,⟨Z3456,(R (R Z7075 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z864,(R (R Z4934 u56 56) u120 120),Z864,Z864⟩,⟨(R u108 Z1855 108),Z5662,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2630,Z6408,Z2630,Z2630⟩,⟨Z3707,(R (R (R Z7434 u16 16) u28 28) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4110 u56 56) u120 120),Z7821,(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R Z5072 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2054 u56 56),(R (R Z5825 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2952 121),Z6652,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,(R Z4702 u124 124),Z334,Z334⟩,⟨(R u29 Z1557 29),(R Z5245 u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2306,(R Z6028 u68 68),Z2306,Z2306⟩,⟨(R u126 Z3293 126),(R (R Z6839 u28 28) u68 68),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4855 u76 76) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1750,(R (R Z5496 u56 56) u120 120),Z1750,Z1750⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z6268,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3545,(R Z7128 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z917,Z4985,Z917,Z917⟩,⟨Z1919,(R (R Z5699 u56 56) u120 120),Z1919,Z1919⟩,⟨Z2659,(R Z6456 u28 28),Z2659,Z2659⟩,⟨Z3776,(R (R Z7469 u16 16) u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4184 u84 84) u124 124),Z162,Z162⟩,⟨(R u121 Z1277 121),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z5846,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),(R (R Z6721 u28 28) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4739 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1606,Z5287,Z1606,Z1606⟩,⟨Z2348,Z6092,Z2348,Z2348⟩,⟨Z3351,(R (R Z6886 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4885 u76 76) u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1768,Z5601,Z1768,Z1768⟩,⟨(R u121 Z2547 121),(R (R Z6322 u16 16) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,(R (R Z7188 u16 16) u80 80),Z3594,Z3594⟩⟩,⟨⟨Z977,Z5007,Z977,Z977⟩,⟨Z1950,(R Z5728 u117 117),Z1950,Z1950⟩,⟨Z2682,Z6506,Z2682,Z2682⟩,⟨Z3858,(R Z7526 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3895 u76 76),Z7680,(R u1 Z18 1)⟩,⟨Z1086,(R Z5038 u117 117),Z1086,Z1086⟩,⟨Z1977,(R (R Z5751 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u62 Z2789 62),(R Z6560 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z288,(R (R Z4502 u56 56) u120 120),Z288,Z288⟩,⟨Z1379,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1379,Z1379⟩,⟨(R u108 Z2164 108),(R (R (R Z5872 u56 56) u120 120) u124 124),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3195 126),(R (R (R Z6764 u16 16) u68 68) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4800 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),(R Z5441 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2394 126),Z6172,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3424,(R Z6995 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z823 1),(R Z4913 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1828,Z5642,Z1828,Z1828⟩,⟨Z2605,Z6374,Z2605,Z2605⟩,⟨Z3649,(R (R Z7398 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,(R Z4030 u76 76),(R Z7753 u28 28),Z35⟩,⟨Z1123,(R (R Z5055 u56 56) u120 120),Z1123,Z1123⟩,⟨(R u71 Z2018 71),(R (R Z5780 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2872 u117 117) u120 120),Z6610,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4636 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u29 Z1461 29),(R (R (R Z5188 u84 84) u117 117) u124 124),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z5992 u28 28) u68 68),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3228,(R Z6803 u68 68),Z3228,Z3228⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z4835 u56 56) u76 76) u120 120),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1723,Z5481,Z1723,Z1723⟩,⟨Z2435,Z6216,Z2435,Z2435⟩,⟨Z3498,(R (R Z7080 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z877,Z4956,Z877,Z877⟩,⟨(R Z1867 u68 68),(R Z5683 u117 117),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2642,Z6420,Z2642,Z2642⟩,⟨Z3715,(R (R (R Z7445 u16 16) u28 28) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z88,Z4117,Z7846,Z88⟩,⟨Z1182,(R Z5097 u84 84),Z1182,Z1182⟩,⟨Z2061,Z5831,Z2061,Z2061⟩,⟨(R u121 Z2956 121),Z6666,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4716 u117 117) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u29 Z1568 29),Z5261,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2318 u61 61),Z6048,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3317,(R (R Z6846 u28 28) u68 68),Z3317,Z3317⟩⟩,⟨⟨Z659,(R Z4860 u76 76),Z659,Z659⟩,⟨Z1754,Z5502,Z1754,Z1754⟩,⟨(R u108 Z2485 108),Z6292,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3563,(R Z7134 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z940,(R Z4989 u124 124),Z940,Z940⟩,⟨(R Z1923 u117 117),(R (R (R Z5705 u56 56) u120 120) u124 124),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2663,Z6472,Z2663,Z2663⟩,⟨Z3783,(R (R Z7486 u16 16) u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4248 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5141 u84 84),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u121 Z2117 121),(R (R (R Z5850 u56 56) u120 120) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),(R Z6730 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4745 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1633,(R (R Z5295 u56 56) u120 120),Z1633,Z1633⟩,⟨(R u62 Z2358 62),Z6102,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3359,Z6896,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4890 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1789 u43 43),Z5609,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2566,(R (R Z6332 u16 16) u80 80),Z2566,Z2566⟩,⟨Z3610,(R (R Z7194 u16 16) u80 80),Z3610,Z3610⟩⟩,⟨⟨Z986,Z5011,Z986,Z986⟩,⟨Z1955,Z5732,Z1955,Z1955⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6514,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,⟨Z3862,(R Z7568 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3976 u76 76),(R Z7695 u28 28),(R u65 Z22 65)⟩,⟨(R Z1101 u30 30),(R Z5043 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1987 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),Z6572,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z292,Z4528,Z292,Z292⟩,⟨Z1388,(R (R Z5174 u84 84) u117 117),Z1388,Z1388⟩,⟨(R u108 Z2173 108),(R Z5960 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3200 126),(R (R (R (R Z6783 u16 16) u28 28) u68 68) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z493,(R Z4805 u76 76),Z493,Z493⟩,⟨(R u65 Z1689 65),Z5447,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2411,Z6180,Z2411,Z2411⟩,⟨Z3430,Z7048,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,(R (R Z5648 u117 117) u124 124),Z1837,Z1837⟩,⟨Z2611,Z6382,Z2611,Z2611⟩,⟨Z3663,(R (R Z7409 u16 16) u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4042 u76 76) u124 124),(R Z7762 u28 28),(R u1 Z39 1)⟩,⟨Z1127,(R Z5062 u84 84),Z1127,Z1127⟩,⟨(R u71 Z2023 71),(R (R Z5787 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2876 u87 87) u120 120),Z6626,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4646,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 Z1541 126),(R (R Z5192 u84 84) u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2241 107),(R Z6004 u68 68),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6808 u28 28) u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u29 Z615 29),(R Z4839 u76 76),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1734,Z5487,Z1734,Z1734⟩,⟨(R u107 Z2440 107),(R (R Z6236 u16 16) u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3505,Z7093,Z3505,Z3505⟩⟩,⟨⟨Z897,(R (R Z4963 u56 56) u120 120),Z897,Z897⟩,⟨Z1879,Z5687,Z1879,Z1879⟩,⟨Z2647,Z6430,Z2647,Z2647⟩,⟨Z3754,(R (R (R Z7450 u16 16) u28 28) u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4146 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5115 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2074,(R (R Z5836 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u121 Z2960 121),Z6682,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4722 u56 56) u120 120) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1586,(R Z5266 u124 124),Z1586,Z1586⟩,⟨Z2334,Z6058,Z2334,Z2334⟩,⟨Z3326,(R Z6858 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R (R Z4865 u56 56) u76 76) u120 120),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1758,(R (R Z5507 u56 56) u120 120),Z1758,Z1758⟩,⟨(R Z2504 u80 80),(R (R Z6300 u16 16) u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3569,Z7146,Z3569,Z3569⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z4997,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1927,Z5711,Z1927,Z1927⟩,⟨Z2668,Z6488,Z2668,Z2668⟩,⟨Z3820,Z7499,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4340,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1359,(R (R Z5146 u84 84) u124 124),Z1359,Z1359⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3057 121),(R Z6737 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z436,(R (R Z4749 u76 76) u124 124),Z436,Z436⟩,⟨Z1641,(R Z5301 u124 124),Z1641,Z1641⟩,⟨(R u62 Z2365 62),Z6126,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3378,Z6912,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4894 u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1796 107),(R Z5615 u124 124),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2581 u58 58),(R (R Z6346 u16 16) u80 80),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3615,(R (R Z7200 u16 16) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u29 Z1032 29),Z5016,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1962,(R Z5736 u124 124),Z1962,Z1962⟩,⟨Z2723,Z6528,Z2723,Z2723⟩,⟨Z3868,(R Z7591 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4002 u76 76),(R Z7736 u28 28),(R u65 Z27 65)⟩,⟨Z1107,(R Z5047 u117 117),Z1107,Z1107⟩,⟨(R u7 Z1995 7),Z5769,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2836,Z6582,Z2836,Z2836⟩⟩,⟨⟨Z296,(R (R Z4544 u56 56) u120 120),Z296,Z296⟩,⟨Z1392,(R Z5178 u84 84),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5974 u68 68),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3204 126),(R (R (R Z6787 u16 16) u68 68) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4811 u76 76) u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1698 65),Z5457,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2427 u43 43),Z6192,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3446,(R (R Z7069 u16 16) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z853 65),Z4927,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1847,(R Z5652 u124 124),Z1847,Z1847⟩,⟨Z2620,Z6398,Z2620,Z2620⟩,⟨Z3689,(R (R Z7416 u16 16) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4082,Z7801,(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),(R Z5068 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,(R Z5819 u117 117),Z2041,Z2041⟩,⟨(R u57 Z2945 57),Z6636,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4682 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1553,(R (R Z5219 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u108 Z2279 108),(R Z6020 u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3259,(R Z6827 u68 68),Z3259,Z3259⟩⟩,⟨⟨Z638,(R (R (R Z4846 u56 56) u76 76) u120 120),Z638,Z638⟩,⟨Z1743,(R Z5492 u124 124),Z1743,Z1743⟩,⟨(R u107 Z2446 107),Z6252,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3524,(R Z7108 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z913 u84 84),Z4980,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,Z5693,Z1897,Z1897⟩,⟨Z2655,Z6446,Z2655,Z2655⟩,⟨Z3760,(R (R Z7463 u16 16) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4176 u84 84) u117 117),Z156,Z156⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2080 u120 120),(R Z5841 u124 124),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2964 121),Z6708,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4733 u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5273 u117 117),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2344,Z6068,Z2344,Z2344⟩,⟨Z3333,(R Z6869 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z696,(R (R (R Z4880 u56 56) u76 76) u120 120),Z696,Z696⟩,⟨Z1762,(R (R Z5595 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u57 Z2518 57),(R (R (R Z6312 u16 16) u28 28) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z7165,Z3579,Z3579⟩⟩,⟨⟨Z971,Z5002,Z971,Z971⟩,⟨Z1934,Z5716,Z1934,Z1934⟩,⟨Z2675,Z6498,Z2675,Z2675⟩,⟨Z3833,(R Z7512 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z247,(R Z4356 u117 117),Z247,Z247⟩,⟨Z1369,(R Z5151 u84 84),Z1369,Z1369⟩,⟨Z2141,(R Z5862 u124 124),Z2141,Z2141⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z6749 u16 16) u68 68) u80 80),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4762 u76 76) u84 84),Z453,Z453⟩,⟨Z1654,(R Z5309 u117 117),Z1654,Z1654⟩,⟨(R u126 Z2380 126),Z6136,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3385,(R (R Z6941 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4899 u76 76) u117 117) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1808 107),(R Z5630 u124 124),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2587,Z6356,Z2587,Z2587⟩,⟨Z3620,Z7278,Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5020,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1968,(R Z5741 u124 124),Z1968,Z1968⟩,⟨(R Z2740 u61 61),(R Z6536 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3876,Z7625,Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34330 ok34330)
