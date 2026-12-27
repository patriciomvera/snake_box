import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s36415 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1835019) (lf 8781505944386189901844) (lf 90117)) (node (lf 1035927981061849222) (lf 16643981398) (lf 999913472794427462) (lf 1035927981061849222)) (node (lf 1062963875027648652) (lf 8634103157169387765832) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16712130791) (lf 1130514569895690302) (lf 16712130791) (lf 16712130791))) (node (node (lf 900799099506311300) (lf 105558888153099) (lf 882787995034877974) (lf 900799099506311300)) (node (lf 11437512780695877238806) (lf 1053936877918928940) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272265) (lf 1117021358905032810) (lf 15101272265) (lf 15101272265)) (node (lf 3244301) (lf 7010429355525432049672) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 1116987276057837612) (lf 972885277557686304) (lf 14161207443)) (node (lf 105015911309487) (lf 837769592020877366) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307497435301) (lf 1130514567077117972) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162431) (lf 909828288926007304) (lf 3162431) (lf 3162431))) (node (node (lf 103364630315148) (lf 11543756844) (lf 936859778536783914) (lf 103364630315148)) (node (lf 48933703852103) (lf 1026932877709574202) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726061) (lf 134701180829732) (lf 15906726061) (lf 15906726061)) (node (lf 3449251) (lf 1071933684510359564) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597573) (lf 819749693805658123) (lf 8781587009179482718228) (lf 1597573)) (node (lf 103365704188044) (lf 15301853284) (lf 8560289168072744091736) (lf 103365704188044)) (node (lf 16040714443) (lf 136354073247864) (lf 16040714443) (lf 16040714443)) (node (lf 9187586568371679461560) (lf 138002265882694) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 112711552868493) (lf 13691347030) (lf 8191327228716233981974) (lf 112711552868493)) (node (lf 9076653868811560468630) (lf 100061329932340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913288357382309134366) (lf 134702523547656) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3326231) (lf 7453160220494521352200) (lf 3326231) (lf 3326231))) (node (node (lf 10256777044238822162438) (lf 1053942378832674870) (lf 1071975465952673824) (lf 10256777044238822162438)) (node (lf 140750441922744) (lf 900819986804178998) (lf 140750441922744) (lf 140750441922744)) (node (lf 128108608643239) (lf 1130507970141470742) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342663) (lf 8560172030501967134728) (lf 3342663) (lf 3342663))) (node (node (lf 14966579351) (lf 14631223350) (lf 972885284000301124) (lf 14966579351)) (node (lf 99135754527523827993837576) (lf 8412616123096857378880) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 61030076833871) (lf 1130511269750145062) (lf 61030076833871) (lf 61030076833871)) (node (lf 13691314187) (lf 936849886958714892) (lf 13691314187) (lf 13691314187)))) (node (node (node (lf 4630585349) (lf 94566456066059) (lf 882787994900365334) (lf 4630585349)) (node (lf 7449600047) (lf 7379517379178834346028) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229187940496) (lf 125359358771286) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1720444884563640414) (lf 1130534361910591562) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187979) (lf 128657491050507) (lf 7674728324857902694426) (lf 1187979)) (node (lf 1126004373065261234) (lf 1026926274868150324) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140752589668560) (lf 1103509461182251016) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162407) (lf 882780298318970888) (lf 3162407) (lf 3162407))) (node (node (lf 14564139145) (lf 109961632464968) (lf 855785095410728998) (lf 14564139145)) (node (lf 4899512387) (lf 1026920777310191670) (lf 4899512387) (lf 4899512387)) (node (lf 7047274569) (lf 1130507970409906202) (lf 7047274569) (lf 7047274569)) (node (lf 3490135) (lf 8781695088973470040072) (lf 3490135) (lf 3490135))) (node (node (lf 11208532131) (lf 12483280954) (lf 1044957171689521246) (lf 11208532131)) (node (lf 1044953874766045320) (lf 1117012567241195584) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 974899) (lf 134703328297002) (lf 974899) (lf 974899)) (node (lf 13691486343) (lf 8191327223218675843084) (lf 13691486343) (lf 13691486343)))) (node (node (node (lf 13221798021) (lf 1026920777309929483) (lf 8191102048734865047574) (lf 13221798021)) (node (lf 12550856883) (lf 8486367059599694495788) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 128657491214442) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 630578716770140168) (lf 3318163) (lf 3318163))) (node (node (lf 14026940557) (lf 1278038) (lf 1044926379994693664) (lf 14026940557)) (node (lf 35738356211743) (lf 14630436916) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442819) (lf 1103492968776024076) (lf 15772442819) (lf 15772442819)) (node (lf 3244337) (lf 7010510420318724866056) (lf 3244337) (lf 3244337))) (node (node (lf 120409073885339) (lf 1053967667600113764) (lf 7969930279830390702118) (lf 120409073885339)) (node (lf 1026932878649892996) (lf 1116992771602710582) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 61030076604459) (lf 134703730999328) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 8781316788803793485836) (lf 3457387) (lf 3457387))) (node (node (lf 125355399856260) (lf 126457259802696) (lf 909834881834991684) (lf 125355399856260)) (node (lf 8634058124478226456714) (lf 112163608838216) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1859763) (lf 16443179078) (lf 1859763) (lf 1859763)) (node (lf 12214951990) (lf 738671707447132180) (lf 12214951990) (lf 12214951990))))) (node (node (node (node (lf 548871) (lf 15435874315) (lf 8191237155624174780436) (lf 548871)) (node (lf 90067113590792198824411146) (lf 15436824678) (lf 1071975465952673862) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 9150620998433449492552) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 1130525565012131902) (lf 2039929) (lf 2039929))) (node (node (lf 352267) (lf 1053947874981527616) (lf 8781532967083465801750) (lf 352267)) (node (lf 105015777091735) (lf 1053962171115716652) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066955) (lf 1130484879457419272) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 7674512142180183867400) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 105563585773620) (lf 114354578571296) (lf 1220629)) (node (lf 864796144299327646) (lf 8633913996089433210934) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9003074083391570215076) (lf 1130531059751780372) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 1044936277747367944) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 1671220) (lf 1044949469739221034) (lf 4228128799)) (node (lf 48933166964745) (lf 123159933567034) (lf 48933166964745) (lf 48933166964745)) (node (lf 1067481769849749676) (lf 1103496268921569316) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3187075) (lf 828753600296828940) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 864785690750451723) (lf 8781650059574266019860) (lf 1597575)) (node (lf 1062952877763625100) (lf 136355146301546) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 184723389923400) (lf 136354475901048) (lf 184723389923400) (lf 184723389923400)) (node (lf 2056379) (lf 134705073340486) (lf 2056379) (lf 2056379))) (node (node (lf 112711552966797) (lf 125358016593931) (lf 8781695096670051434518) (lf 112711552966797)) (node (lf 136352328261814) (lf 1116992771199516724) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008928926708908190) (lf 1103489669972656136) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277083) (lf 8559964864919107715080) (lf 3277083) (lf 3277083))) (node (node (lf 12282224791) (lf 112162669559866) (lf 972867685371428900) (lf 12282224791)) (node (lf 5033730115) (lf 8486403093894271664182) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 1130514567211335702) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195211) (lf 1044909887320539144) (lf 3195211) (lf 3195211))) (node (node (lf 19327623198) (lf 128655075131446) (lf 114361557975110) (lf 19327623198)) (node (lf 128107132035269) (lf 112163071639616) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407344877774) (lf 1130514568285077542) (lf 131407344877774) (lf 131407344877774)) (node (lf 9060728843) (lf 1071957875780075532) (lf 9060728843) (lf 9060728843)))) (node (node (node (lf 2483200005) (lf 13690634247) (lf 999881586956828694) (lf 2483200005)) (node (lf 130854635823270) (lf 8412535047308448284716) (lf 130854635823270) (lf 130854635823270)) (node (lf 5839151123) (lf 125352782102614) (lf 5839151123) (lf 5839151123)) (node (lf 17249018081) (lf 1130531063778312272) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695889) (lf 125359359090788) (lf 1071941381092065306) (lf 1695889)) (node (lf 1126004372998078618) (lf 112163608395828) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181475939) (lf 1103463281961631756) (lf 7181475939) (lf 7181475939)) (node (lf 3309863) (lf 972852292208558088) (lf 3309863) (lf 3309863))) (node (node (lf 972878684649324680) (lf 1035937875927810120) (lf 936849888703545382) (lf 972878684649324680)) (node (lf 112713432342723) (lf 1026940574022533174) (lf 112713432342723) (lf 112713432342723)) (node (lf 8121032777) (lf 1130517866014703642) (lf 8121032777) (lf 8121032777)) (node (lf 3514795) (lf 6051198665889813790732) (lf 3514795) (lf 3514795))) (node (node (lf 15235080355) (lf 14631305280) (lf 7969876249829001691198) (lf 15235080355)) (node (lf 12175328513094792527882) (lf 8634103152771341254720) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056437) (lf 134703730999338) (lf 2056437) (lf 2056437)) (node (lf 128653330300939) (lf 6124994653782087483412) (lf 128653330300939) (lf 128653330300939)))) (node (node (node (lf 319495) (lf 112162668756999) (lf 855785094336987158) (lf 319495)) (node (lf 12550824083) (lf 900814489246040108) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470487) (lf 125359358984292) (lf 52232641470487) (lf 52232641470487)) (node (lf 3482023) (lf 828739306377019400) (lf 3482023) (lf 3482023))) (node (node (lf 1543675923) (lf 15436316774) (lf 130849266024480) (lf 1543675923)) (node (lf 69823216705583) (lf 128657491050548) (lf 69823216705583) (lf 69823216705583)) (node (lf 1603338648727339076) (lf 1130534357749841932) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391797) (lf 7674593206973476683784) (lf 3391797) (lf 3391797))) (node (node (lf 8043492070650799079562) (lf 100067101294636) (lf 12348604458) (lf 8043492070650799079562)) (node (lf 56630151028807) (lf 981890284365807674) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545428901930) (lf 138003205521440) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441009) (lf 7453160222693544607756) (lf 3441009) (lf 3441009))) (node (node (lf 30239724199971) (lf 1671254) (lf 1071964470836248644) (lf 30239724199971)) (node (lf 130306155323595) (lf 1053952271081717832) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007269) (lf 138002669437008) (lf 2007269) (lf 2007269)) (node (lf 12885426187) (lf 747678906701889556) (lf 12885426187) (lf 12885426187))))) (node (node (node (node (lf 286739) (lf 15704612970) (lf 999880487445512212) (lf 286739)) (node (lf 1417261) (lf 15302656100) (lf 8560226109981379395658) (lf 1417261)) (node (lf 7449731147) (lf 1117002667207360584) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161176) (lf 134703328313412) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1663115) (lf 112163608395787) (lf 999881586957139990) (lf 1663115)) (node (lf 105015642841239) (lf 1117015864433901612) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126021967331868874) (lf 1130488177992351752) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293455) (lf 8781316786604770230280) (lf 3293455) (lf 3293455))) (node (node (lf 10537312403) (lf 126454307012660) (lf 130849266253856) (lf 10537312403)) (node (lf 1581121) (lf 864791189785149494) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 137998775877654) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 7969849198544423469064) (lf 3522881) (lf 3522881))) (node (node (lf 6375596059) (lf 15435874356) (lf 882809992917844030) (lf 6375596059)) (node (lf 44535120437257) (lf 1026943872825851962) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960527) (lf 1103509463061299236) (lf 7449960527) (lf 7449960527)) (node (lf 3383707) (lf 76970511908876) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 119858310512647) (lf 7231817313704694988822) (lf 1335443)) (node (lf 385063) (lf 837764092583641132) (lf 385063) (lf 385063)) (node (lf 114912724066449) (lf 1117021364139524202) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105589) (lf 134706147213382) (lf 2105589) (lf 2105589))) (node (node (lf 7527046286980976582794) (lf 15033090059) (lf 828753601236353050) (lf 7527046286980976582794)) (node (lf 32439015923739) (lf 112162668757044) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610177917086) (lf 1103492968507588616) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244321) (lf 693629114103578632) (lf 3244321) (lf 3244321))) (node (node (lf 12416376981) (lf 102265051398202) (lf 1044936279626416164) (lf 12416376981)) (node (lf 6644359235) (lf 112162400550966) (lf 6644359235) (lf 6644359235)) (node (lf 1071984270166999206) (lf 1130525562327777302) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3178833) (lf 8560199052099731406856) (lf 3178833) (lf 3178833))) (node (node (lf 1335331) (lf 13691732026) (lf 130854232637510) (lf 1335331)) (node (lf 128106595131529) (lf 1035940077366984768) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407076245678) (lf 1103503965637296166) (lf 131407076245678) (lf 131407076245678)) (node (lf 94568469331979) (lf 936825693676290060) (lf 94568469331979) (lf 94568469331979)))) (node (node (node (lf 10000343173) (lf 125351036878855) (lf 7674584207470803320854) (lf 10000343173)) (node (lf 532525) (lf 7084387488397454164012) (lf 532525) (lf 532525)) (node (lf 680005) (lf 125359359737956) (lf 680005) (lf 680005)) (node (lf 3162371) (lf 1103509466550960216) (lf 3162371) (lf 3162371))) (node (node (lf 1302663) (lf 1117019160485757030) (lf 747687700647411744) (lf 1302663)) (node (lf 12953559213) (lf 1026930672914726964) (lf 12953559213) (lf 12953559213)) (node (lf 7181459491) (lf 1130493675819008012) (lf 7181459491) (lf 7181459491)) (node (lf 3244331) (lf 6125057697579801018376) (lf 3244331) (lf 3244331))) (node (node (lf 10404224882845061103626) (lf 14631403676) (lf 1071957877524906022) (lf 10404224882845061103626)) (node (lf 112713432342661) (lf 1026943872557416502) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835915977) (lf 137999715434528) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457381) (lf 7010429357724455305228) (lf 3457381) (lf 3457381))) (node (node (lf 55528894275619) (lf 128655746220096) (lf 1044939574134489150) (lf 55528894275619)) (node (lf 120410282221763) (lf 1053947874377547840) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056439) (lf 138003608223786) (lf 2056439) (lf 2056439)) (node (lf 11543085063) (lf 7674521155976508391444) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 1368199) (lf 119859250151435) (lf 1044936278686892054) (lf 1368199)) (node (lf 1387137825643986964) (lf 8633977040986658373676) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65426780905495) (lf 128657893867626) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178761) (lf 7674476113383164837896) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 94568469397548) (lf 118759604551712) (lf 1812127763)) (node (lf 96111964126363120197550110) (lf 136354475212852) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603338648727093284) (lf 1103472078591655956) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359031) (lf 101164196904968) (lf 3359031) (lf 3359031))) (node (node (lf 86322065875085) (lf 13691617324) (lf 107756837699626) (lf 86322065875085)) (node (lf 98531217821732469624815622) (lf 9150449853951027707962) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407411962059) (lf 1103473179177041956) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391859) (lf 8559964867118130970636) (lf 3391859) (lf 3391859))) (node (node (lf 10847144907794593103878) (lf 15436709990) (lf 8781587035567761784900) (lf 10847144907794593103878)) (node (lf 130306155323589) (lf 1035947774485250120) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147479) (lf 134705745166440) (lf 8121147479) (lf 8121147479)) (node (lf 1671175) (lf 1044916484390076436) (lf 1671175) (lf 1671175))))) (node (node (node (node (lf 1106053) (lf 1106046) (lf 8781559987581718446100) (lf 1106053)) (node (lf 3020201997) (lf 1835134) (lf 8560262142076933308496) (lf 3020201997)) (node (lf 14027448523) (lf 15034171596) (lf 14027448523) (lf 14027448523)) (node (lf 136904835801273) (lf 1103509465208782916) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1206988890263601156) (lf 1117002668079775816) (lf 7969930271034297679894) (lf 1206988890263601156)) (node (lf 135801968320663) (lf 1053936879261270060) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 1130493675550572552) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 6124994647185017716744) (lf 3211543) (lf 3211543))) (node (node (lf 47832446984211) (lf 900819991501799478) (lf 1044949469739221024) (lf 47832446984211)) (node (lf 141300197744825) (lf 8633941017687197483062) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029808136231) (lf 137998775959574) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 7453367386077380771848) (lf 3211591) (lf 3211591))) (node (node (lf 10671579287) (lf 102266795671606) (lf 1044939579503476798) (lf 10671579287)) (node (lf 57730333810761) (lf 1116994970625966138) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927727) (lf 134702523793446) (lf 7449927727) (lf 7449927727)) (node (lf 1105931) (lf 1044912086343565324) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1089541) (lf 1053936879865249836) (lf 738672804677025814) (lf 1089541)) (node (lf 4228243499) (lf 1053936877918650412) (lf 4228243499) (lf 4228243499)) (node (lf 8265082710607389065360) (lf 125358956118102) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007229) (lf 1130522267282505802) (lf 2007229) (lf 2007229))) (node (node (lf 385055) (lf 136348502523990) (lf 999883785980166170) (lf 385055)) (node (lf 1414162721943142426) (lf 102263037575220) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345441489) (lf 1103500665089097736) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178789) (lf 747672307484590088) (lf 3178789) (lf 3178789))) (node (node (lf 14564139159) (lf 1035933477881299008) (lf 8191327236412815376420) (lf 14564139159)) (node (lf 14161633475) (lf 1035940076695896118) (lf 14161633475) (lf 14161633475)) (node (lf 1908841) (lf 137999044313114) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 8781587002582412951560) (lf 3391829) (lf 3391829))) (node (node (lf 2886000675) (lf 125356808634426) (lf 1044949475108126800) (lf 2886000675)) (node (lf 128107668906121) (lf 123158187917376) (lf 128107668906121) (lf 128107668906121)) (node (lf 909393) (lf 1130534359494672422) (lf 909393) (lf 909393)) (node (lf 100066028249142) (lf 7969903243938975268876) (lf 100066028249142) (lf 100066028249142)))) (node (node (node (lf 11074117765) (lf 864791188308672523) (lf 7231871356900223533078) (lf 11074117765)) (node (lf 3959857203) (lf 8633913990591875072044) (lf 3959857203) (lf 3959857203)) (node (lf 5973254165) (lf 15034171518) (lf 5973254165) (lf 5973254165)) (node (lf 3227907) (lf 1130534363252768862) (lf 3227907) (lf 3227907))) (node (node (lf 1695903) (lf 12483526714) (lf 101166210138144) (lf 1695903)) (node (lf 1564735) (lf 14631403572) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 134702523580428) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 7453223270889304653832) (lf 3457325) (lf 3457325))) (node (node (lf 102815008792731) (lf 13691486334) (lf 936839987327451174) (lf 102815008792731)) (node (lf 918844288368394372) (lf 8634103147273783115830) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1117020816129425608) (lf 134703328296992) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3228009) (lf 7674512144379207122956) (lf 3228009) (lf 3228009))) (node (node (lf 125905692565637) (lf 13422477384) (lf 8560226103384309628990) (lf 125905692565637)) (node (lf 129207314800843) (lf 123158994157640) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056419) (lf 138004682096682) (lf 2056419) (lf 2056419)) (node (lf 425995) (lf 8559982885914686996500) (lf 425995) (lf 425995)))) (node (node (node (lf 1188989884648439812) (lf 102263037575179) (lf 7969849206241004863510) (lf 1188989884648439812)) (node (lf 34638307581975) (lf 1026932876770050092) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401673) (lf 9150639028225121796196) (lf 5973401673) (lf 5973401673)) (node (lf 3293449) (lf 666607513789169672) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 900814493943660588) (lf 936853181466918944) (lf 12013707411)) (node (lf 106115691405487) (lf 1117021358502264884) (lf 106115691405487) (lf 106115691405487)) (node (lf 125909316706469) (lf 1130507970007253012) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 1044909887320309768) (lf 3391803) (lf 3391803))) (node (node (lf 86321998758028) (lf 125355869110316) (lf 1071964470836232234) (lf 86321998758028)) (node (lf 44535120453701) (lf 1008916280176607290) (lf 44535120453701) (lf 44535120453701)) (node (lf 1126029664987136202) (lf 1103486373316771876) (lf 1126029664987136202) (lf 1126029664987136202)) (node (lf 3252619) (lf 76970511826956) (lf 3252619) (lf 3252619))) (node (node (lf 127005875298467) (lf 1785942) (lf 936859778536783942) (lf 127005875298467)) (node (lf 1062963875027697860) (lf 1053965471529648200) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523800631) (lf 1103489673596534846) (lf 8523800631) (lf 8523800631)) (node (lf 1785991) (lf 936849887495585812) (lf 1785991) (lf 1785991)))))) (node (node (node (node (node (lf 155653) (lf 15301927012) (lf 882786895523250196) (lf 155653)) (node (lf 1035927981531652230) (lf 1032278) (lf 1044949469739221062) (lf 1035927981531652230)) (node (lf 1695823) (lf 9150611991234194735176) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 1130517868430622782) (lf 16712130743) (lf 16712130743))) (node (node (lf 1138699) (lf 119859652853767) (lf 7674728322658879438870) (lf 1138699)) (node (lf 105015777091763) (lf 94566456410156) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950553) (lf 1103458883646619656) (lf 16711950553) (lf 16711950553)) (node (lf 3260685) (lf 7231790284410349322248) (lf 3260685) (lf 3260685))) (node (node (lf 12013756563) (lf 94568470003756) (lf 999906875724562464) (lf 12013756563)) (node (lf 105015911309471) (lf 981886985562439734) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003074085041039229124) (lf 1130517865612050452) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244351) (lf 936849886690279432) (lf 3244351) (lf 3244351))) (node (node (lf 1302559) (lf 12214255668) (lf 972888576092618794) (lf 1302559)) (node (lf 57729796874311) (lf 1053954475473846330) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676941) (lf 137999715713060) (lf 15906676941) (lf 15906676941)) (node (lf 3473785) (lf 7969732107153134878732) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1138823) (lf 837764097751072812) (lf 8560262109091584475156) (lf 1138823)) (node (lf 129754989961380) (lf 128658296356966) (lf 8781650096957661364312) (lf 129754989961380)) (node (lf 16040845519) (lf 14631403646) (lf 16040845519) (lf 16040845519)) (node (lf 9445854496202495295672) (lf 134704133701702) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 95118293049477) (lf 14631403527) (lf 8560262110191096102934) (lf 95118293049477)) (node (lf 12953526455) (lf 119858981683252) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195727) (lf 138001058430984) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 7674521149379438624776) (lf 3162395) (lf 3162395))) (node (node (lf 10256777044239291965446) (lf 100066028142646) (lf 1071978764487606304) (lf 10256777044239291965446)) (node (lf 140750441906360) (lf 981894682143948854) (lf 140750441906360) (lf 140750441906360)) (node (lf 135805726957799) (lf 1103489670912180246) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424585) (lf 936823494653034504) (lf 3424585) (lf 3424585))) (node (node (lf 14966841503) (lf 15033876534) (lf 999906881764573252) (lf 14966841503)) (node (lf 99135754527527676485877768) (lf 8486403099391829803072) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826438291535) (lf 134701315047462) (lf 69826438291535) (lf 69826438291535)) (node (lf 9060401163) (lf 972878683977744396) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1409392645) (lf 102258474123275) (lf 82468069965846) (lf 1409392645)) (node (lf 12819226791) (lf 918834391084875820) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 136354475212886) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640382) (lf 1103500669920936016) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187975) (lf 14630764555) (lf 936833390257684506) (lf 1187975)) (node (lf 9224227824150620029082) (lf 1053947873035026484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589619408) (lf 1130531058946473992) (lf 140752589619408) (lf 140752589619408)) (node (lf 3211559) (lf 74771488571400) (lf 3211559) (lf 3211559))) (node (node (lf 101165137297544) (lf 119860190478408) (lf 882806693175001126) (lf 101165137297544)) (node (lf 6778560579) (lf 1116992771199778870) (lf 6778560579) (lf 6778560579)) (node (lf 8121032805) (lf 1130511268944838682) (lf 8121032805) (lf 8121032805)) (node (lf 3277151) (lf 5534689831825006821388) (lf 3277151) (lf 3277151))) (node (node (lf 12013838499) (lf 109964048269376) (lf 1071978769453793374) (lf 12013838499)) (node (lf 8560262142083443753096) (lf 119859653361728) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 811059) (lf 138001863180330) (lf 811059) (lf 811059)) (node (lf 13691486347) (lf 8560262104693537964044) (lf 13691486347) (lf 13691486347)))) (node (node (node (lf 1105927) (lf 864793392096739386) (lf 936831191234199574) (lf 1105927)) (node (lf 12282388643) (lf 8633941012189639344172) (lf 12282388643) (lf 12282388643)) (node (lf 65426915254343) (lf 136354072608888) (lf 65426915254343) (lf 65426915254343)) (node (lf 3326211) (lf 6051162634893771505672) (lf 3326211) (lf 3326211))) (node (node (lf 14026940553) (lf 1786012) (lf 4697964576) (lf 14026940553)) (node (lf 69823350956087) (lf 136347495612468) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442787) (lf 1103496267310956556) (lf 15772442787) (lf 15772442787)) (node (lf 3260721) (lf 7231871349203642138632) (lf 3260721) (lf 3260721))) (node (node (lf 120409073901723) (lf 125354795581540) (lf 8191327237512327004198) (lf 120409073901723)) (node (lf 47833655337027) (lf 7379562422871689527354) (lf 47833655337027) (lf 47833655337027)) (node (lf 58830516477995) (lf 138002265882656) (lf 58830516477995) (lf 58830516477995)) (node (lf 3285391) (lf 675616912067182604) (lf 3285391) (lf 3285391))) (node (node (lf 1026915284114751620) (lf 128656283091016) (lf 936856480001867844) (lf 1026915284114751620)) (node (lf 8634058123378647646346) (lf 119860189904968) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1728691) (lf 16845832262) (lf 1728691) (lf 1728691)) (node (lf 12483354682) (lf 7674584206371291693076) (lf 12483354682) (lf 12483354682))))) (node (node (node (node (lf 155659) (lf 15436177510) (lf 909808493555925012) (lf 155659)) (node (lf 90068884478223274941366282) (lf 15705260138) (lf 1071978764487606342) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 1035937873914544200) (lf 7449747535) (lf 7449747535)) (node (lf 66528440295513) (lf 1103509464806129726) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 614411) (lf 105562176995392) (lf 909809593067552790) (lf 614411)) (node (lf 101717107859607) (lf 1117012565899018284) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 1103464381204840456) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 7969660047360073564168) (lf 3211535) (lf 3211535))) (node (node (lf 3556941843) (lf 109961632350260) (lf 118753161953312) (lf 3556941843)) (node (lf 864796144299262110) (lf 9150422830154240180278) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003074085041038983332) (lf 1130534358286712852) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375425) (lf 1071957875511640072) (lf 3375425) (lf 3375425))) (node (node (lf 6375612447) (lf 1785908) (lf 1071971067906097194) (lf 6375612447)) (node (lf 57729259986953) (lf 1035947773545726010) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 1103500666968145956) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 7453232280287582666764) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 112161729118219) (lf 693636808134836246) (lf 1204363)) (node (lf 1062952877763625100) (lf 15704506474) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709085573325) (lf 15034056830) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105595) (lf 138003608223814) (lf 2105595) (lf 2105595))) (node (node (lf 6346382602072256233604) (lf 128656551526411) (lf 855768595756744730) (lf 6346382602072256233604)) (node (lf 1531963) (lf 100064014286900) (lf 1531963) (lf 1531963)) (node (lf 123160269373598) (lf 1130511267736879112) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293467) (lf 693629111553441800) (lf 3293467) (lf 3293467))) (node (node (lf 100615985488019) (lf 119859250954298) (lf 1044925280483098660) (lf 100615985488019)) (node (lf 6644342851) (lf 8633977046484216512566) (lf 6644342851) (lf 6644342851)) (node (lf 135805726941351) (lf 1130517865746268182) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244363) (lf 7674755336560062316552) (lf 3244363) (lf 3244363))) (node (node (lf 158333969637406) (lf 12214845494) (lf 118759604551750) (lf 158333969637406)) (node (lf 114912455598217) (lf 119860459208768) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407344877742) (lf 1103496269055787046) (lf 131407344877742) (lf 131407344877742)) (node (lf 1278087) (lf 882782497476739084) (lf 1278087) (lf 1278087)))) (node (node (node (lf 4630683653) (lf 13690634251) (lf 1044917583901622294) (lf 4630683653)) (node (lf 4362461229) (lf 8633895976193365557292) (lf 4362461229) (lf 4362461229)) (node (lf 14698569923) (lf 126452293746774) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 1103512764549021776) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302667) (lf 15033417739) (lf 7674755346455666966554) (lf 1302667)) (node (lf 12953559227) (lf 109956934729780) (lf 12953559227) (lf 12953559227)) (node (lf 6778806339) (lf 1130484879725854732) (lf 6778806339) (lf 6778806339)) (node (lf 3326247) (lf 999873890375434248) (lf 3326247) (lf 3326247))) (node (node (lf 118759605059720) (lf 1053952274437324872) (lf 972878685722574886) (lf 118759605059720)) (node (lf 125907571876035) (lf 1053962171786805302) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282196222757368004680) (lf 1130525562596212762) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375461) (lf 6124985642184786214924) (lf 3375461) (lf 3375461))) (node (node (lf 1017911383462019235) (lf 15033958464) (lf 8781532989073698357310) (lf 1017911383462019235)) (node (lf 113813212455107) (lf 1026926276613275712) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007267) (lf 138002265882666) (lf 2007267) (lf 2007267)) (node (lf 128653330571370) (lf 7010438369321756573716) (lf 128653330571370) (lf 128653330571370)))) (node (node (node (lf 581639) (lf 112162668757003) (lf 882806692101259286) (lf 581639)) (node (lf 837769598262853778) (lf 981894681472860204) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 47834326425623) (lf 1053968771675144294) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 7231754255613330292744) (lf 3514795) (lf 3514795))) (node (node (lf 1812111379) (lf 15704752234) (lf 107764488110112) (lf 1812111379)) (node (lf 69823216705567) (lf 136354072559668) (lf 69823216705567) (lf 69823216705567)) (node (lf 1603338648727339044) (lf 1103464382010146836) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424565) (lf 7969741112153366380552) (lf 3424565) (lf 3424565))) (node (node (lf 8043618172539944263818) (lf 102266124582956) (lf 127555697705002) (lf 8043618172539944263818)) (node (lf 56630687899719) (lf 1008911882130030650) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630361895557480490) (lf 138003608223776) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457393) (lf 7674521151578461880332) (lf 3457393) (lf 3457393))) (node (node (lf 56628540137507) (lf 1786060) (lf 7969903274725300846660) (lf 56628540137507)) (node (lf 114912724082829) (lf 1117002666804428872) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023543) (lf 134704671424600) (lf 2023543) (lf 2023543)) (node (lf 12886040640) (lf 7969741118750436147220) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 548883) (lf 16644104312) (lf 1044916484390305812) (lf 548883)) (node (lf 3020251173) (lf 15436873830) (lf 8781587038866296668234) (lf 3020251173)) (node (lf 6375989319) (lf 125358016594006) (lf 6375989319) (lf 6375989319)) (node (lf 206716307046488) (lf 1103496271069052996) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1155085) (lf 119860189790219) (lf 1044917583901933590) (lf 1155085)) (node (lf 100617327796375) (lf 123156846067756) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868826) (lf 134699301470216) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326223) (lf 5682272789415183171592) (lf 3326223) (lf 3326223))) (node (node (lf 10537312389) (lf 10470015028) (lf 936859778536783904) (lf 10537312389)) (node (lf 4362592289) (lf 981890284097372214) (lf 4362592289) (lf 4362592289)) (node (lf 57731273252903) (lf 1130493676490096662) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 8191210127429340741640) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 15704342580) (lf 104465953243198) (lf 4228112407)) (node (lf 57730333745221) (lf 1053965470590124090) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960495) (lf 1103512761596231716) (lf 7449960495) (lf 7449960495)) (node (lf 3408255) (lf 909804095509184524) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597587) (lf 119858310512651) (lf 7674539171474529533974) (lf 1597587)) (node (lf 516143) (lf 900814488306352172) (lf 516143) (lf 516143)) (node (lf 123709085556881) (lf 128656551690346) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105581) (lf 138004682096710) (lf 2105581) (lf 2105581))) (node (node (lf 7527046286980775231620) (lf 15033524310) (lf 84667093303322) (lf 7527046286980775231620)) (node (lf 1414164371814629418) (lf 119859250151476) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025179345) (lf 1130514566271811592) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277089) (lf 7453178234893030866952) (lf 3277089) (lf 3277089))) (node (node (lf 14563860629) (lf 900825489059938368) (lf 8560172045895129923620) (lf 14563860629)) (node (lf 13624713411) (lf 119860459126838) (lf 13624713411) (lf 13624713411)) (node (lf 1108013067185963174) (lf 1103509462121775126) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3211601) (lf 7969930263337716285448) (lf 3211601) (lf 3211601))) (node (node (lf 2617548835) (lf 12482953274) (lf 1044946176573243466) (lf 2617548835)) (node (lf 128107668971721) (lf 1053954475876499520) (lf 128107668971721) (lf 128107668971721)) (node (lf 1076488969238724782) (lf 1130525563401519142) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 94568470110252) (lf 972854491232124940) (lf 94568470110252) (lf 94568470110252)))) (node (node (node (lf 11074084997) (lf 125351036878859) (lf 7969732112650693017622) (lf 11074084997)) (node (lf 167130062766124) (lf 7379535393577343860780) (lf 167130062766124) (lf 167130062766124)) (node (lf 679957) (lf 126458871365734) (lf 679957) (lf 679957)) (node (lf 3187075) (lf 1130531064315183192) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 11544002604) (lf 90162772344864) (lf 1433735)) (node (lf 12953559197) (lf 1035937872303685684) (lf 12953559197) (lf 12953559197)) (node (lf 15504023779) (lf 1130494775330652172) (lf 15504023779) (lf 15504023779)) (node (lf 3260715) (lf 738665108498317320) (lf 3260715) (lf 3260715))) (node (node (lf 1270031589404983306) (lf 15034056860) (lf 882796791127900198) (lf 1270031589404983306)) (node (lf 125907571875973) (lf 1053965470321688630) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899593) (lf 137999849668640) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539301) (lf 7231790286609372577804) (lf 3539301) (lf 3539301))) (node (node (lf 55528894341157) (lf 136352327729216) (lf 7674755366246876266558) (lf 55528894341157)) (node (lf 129206375243971) (lf 1116998269160849472) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023651) (lf 134705744511018) (lf 2023651) (lf 2023651)) (node (lf 11543830572) (lf 7969669061156398088212) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 1122313) (lf 123157785034759) (lf 1071957876451164182) (lf 1122313)) (node (lf 169328347742228) (lf 900814491930394668) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511432038939215151174) (lf 136354475262072) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 7969624018563054534664) (lf 3211529) (lf 3211529))) (node (node (lf 5570224147) (lf 819749700650844204) (lf 127555697704992) (lf 5570224147)) (node (lf 96114251527134608588390430) (lf 15033417780) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 130307766132963) (lf 1103473178103300116) (lf 130307766132963) (lf 130307766132963)) (node (lf 3424567) (lf 882780298319052808) (lf 3424567) (lf 3424567))) (node (node (lf 103914386186389) (lf 11543429164) (lf 909834881834975274) (lf 103914386186389)) (node (lf 98531217821735768226848774) (lf 864793391492759610) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023324234498250) (lf 134701180600356) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3424627) (lf 8781325796003048243212) (lf 3424627) (lf 3424627))) (node (node (lf 10847144912193109417990) (lf 15705145450) (lf 8191327254005001420868) (lf 10847144912193109417990)) (node (lf 114912724033677) (lf 1053962172994764872) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147447) (lf 138004280049768) (lf 8121147447) (lf 8121147447)) (node (lf 1671303) (lf 1071938082556952596) (lf 1671303) (lf 1671303))))) (node (node (node (node (lf 1138821) (lf 1032203) (lf 7969930269934786052116) (lf 1138821)) (node (lf 1351104630041640972) (lf 126459138850916) (lf 8781623070961850581072) (lf 1351104630041640972)) (node (lf 14966989007) (lf 125358956970084) (lf 14966989007) (lf 14966989007)) (node (lf 9445854497302812360920) (lf 1130531062973005892) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 147337511018506) (lf 109960491941960) (lf 8191291199919214952470) (lf 147337511018506)) (node (lf 9076653869361651925158) (lf 864791188308672564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364418639) (lf 1103473177297993736) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 828744803935240200) (lf 3227927) (lf 3227927))) (node (node (lf 47832447049751) (lf 112162401124406) (lf 1071971067906097184) (lf 47832447049751)) (node (lf 106115624304824) (lf 9150449851752004452406) (lf 106115624304824) (lf 106115624304824)) (node (lf 108203214782563847118798918) (lf 134702523662358) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 7674728314962298044424) (lf 3227975) (lf 3227975))) (node (node (lf 12819095707) (lf 105565330604086) (lf 1071961177267748926) (lf 12819095707)) (node (lf 48933703852041) (lf 918844288031850560) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523735119) (lf 138001058676774) (lf 8523735119) (lf 8523735119)) (node (lf 94567060045835) (lf 1071933684510441484) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 872488965) (lf 1053936877918584843) (lf 747680004065984534) (lf 872488965)) (node (lf 7449468971) (lf 94566456131628) (lf 7449468971) (lf 7449468971)) (node (lf 941365585509941392) (lf 128657491050582) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941693) (lf 1130525565817438282) (lf 1941693) (lf 1941693))) (node (node (lf 647199) (lf 9060728918) (lf 1071941381091835930) (lf 647199)) (node (lf 11584834533905444192282) (lf 900825483422728244) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1153045214564909264) (lf 1130522262853320712) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195173) (lf 74769609523208) (lf 3195173) (lf 3195173))) (node (node (lf 12416360585) (lf 1053947876390813760) (lf 8560262117887677497380) (lf 12416360585)) (node (lf 15235375299) (lf 112162400878646) (lf 15235375299) (lf 15235375299)) (node (lf 7047274597) (lf 1130494776270176282) (lf 7047274597) (lf 7047274597)) (node (lf 3490133) (lf 8191327221019652587528) (lf 3490133) (lf 3490133))) (node (node (lf 3422871587) (lf 126456320278586) (lf 1071971072872398928) (lf 3422871587)) (node (lf 972891882211803272) (lf 105561572687936) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 860241) (lf 16443179050) (lf 860241) (lf 860241)) (node (lf 102265050841099) (lf 7969930265536739541004) (lf 102265050841099) (lf 102265050841099)))) (node (node (node (lf 13221601413) (lf 900819985864507399) (lf 747680006213517334) (lf 13221601413)) (node (lf 3557187619) (lf 837764097147093036) (lf 3557187619) (lf 3557187619)) (node (lf 565269) (lf 1053968771272491110) (lf 565269) (lf 565269)) (node (lf 3252619) (lf 1103512766159634536) (lf 3252619) (lf 3252619))) (node (node (lf 1695919) (lf 12886179904) (lf 882796790993436704) (lf 1695919)) (node (lf 35738356244535) (lf 15034056756) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772475619) (lf 1130507969470382092) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 7969732104954111623176) (lf 3522861) (lf 3522861))) (node (node (lf 120407194837147) (lf 14631010390) (lf 972868784883286054) (lf 120407194837147)) (node (lf 8412634141899923931268) (lf 1026920779055136822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080093896) (lf 138001863180320) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359083) (lf 7969660049559096819724) (lf 3359083) (lf 3359083))) (node (node (lf 94569074278532) (lf 14631370824) (lf 8781587032269226901566) (lf 94569074278532)) (node (lf 129207314768067) (lf 1026932878649098312) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056403) (lf 134702926594110) (lf 2056403) (lf 2056403)) (node (lf 1138740) (lf 882786895388737556) (lf 1138740) (lf 1138740)))) (node (node (node (lf 145140366778374) (lf 900825483422728203) (lf 8191210135125922136086) (lf 145140366778374)) (node (lf 65424633159703) (lf 1053954474534322220) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 1053967665586847844) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 6051198663690790535176) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 112161730035756) (lf 1044939574134423584) (lf 14161191059)) (node (lf 106115691405471) (lf 136347898544180) (lf 106115691405471) (lf 106115691405471)) (node (lf 130307766132933) (lf 1103489670777962516) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440955) (lf 1071931485487185928) (lf 3440955) (lf 3440955))) (node (node (lf 103364630364308) (lf 126455380754476) (lf 114354578571306) (lf 103364630364308)) (node (lf 48933166964805) (lf 8412616119798322495546) (lf 48933166964805) (lf 48933166964805)) (node (lf 1126030764498763978) (lf 1130507971080994852) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3375481) (lf 909804095509102604) (lf 3375481) (lf 3375481))) (node (node (lf 127005875364007) (lf 1835094) (lf 1044946171204288582) (lf 127005875364007)) (node (lf 936861435992506508) (lf 1117015866312949832) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986798679) (lf 1130511271360757822) (lf 7986798679) (lf 7986798679)) (node (lf 1785995) (lf 1044936278552674324) (lf 1785995) (lf 1785995)))))) (node (node (node (node (node (lf 286725) (lf 15301640203) (lf 7674728321559367811092) (lf 286725)) (node (lf 8486322024707295297670) (lf 1835226) (lf 1071971067906097222) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 1026930674659786824) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 1103500668712976446) (lf 16577781943) (lf 16577781943))) (node (node (lf 106507) (lf 119859652853771) (lf 7969876227838769135638) (lf 106507)) (node (lf 101717107957927) (lf 123159933452332) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 1130480481410842632) (lf 16711885001) (lf 16711885001)) (node (lf 3293453) (lf 666607516339306504) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 100066027552820) (lf 1044942872669356064) (lf 14161240211)) (node (lf 7084410014100092207262) (lf 1008908583326662710) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9003074085041039229092) (lf 1103500665894404116) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277119) (lf 972878683709308936) (lf 3277119) (lf 3277119))) (node (node (lf 2214846491) (lf 12885426228) (lf 1044946171204288554) (lf 2214846491)) (node (lf 44535120453641) (lf 112162669314106) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 1103492970386636836) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 8560027917512914272268) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1204359) (lf 837764092583575563) (lf 8781623037976501747732) (lf 1204359)) (node (lf 129753983254668) (lf 136354877866086) (lf 8781695132953935151192) (lf 129753983254668)) (node (lf 1712209) (lf 125359359623268) (lf 1712209) (lf 1712209)) (node (lf 2056427) (lf 138002668585030) (lf 2056427) (lf 2056427))) (node (node (lf 112710479093893) (lf 14631403531) (lf 8781623039076013375510) (lf 112710479093893)) (node (lf 16711622839) (lf 123157516566580) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195679) (lf 1103486371437723656) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 7969669054559328321544) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 864793393506025530) (lf 828753601907441700) (lf 84023517546408279781031942)) (node (lf 1597507) (lf 1008916279908171830) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 1130511268676403222) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457353) (lf 972852292208869384) (lf 3457353) (lf 3457353))) (node (node (lf 999903581552459926) (lf 125356540198966) (lf 1044942878038360132) (lf 999903581552459926)) (node (lf 99135754527527676485861384) (lf 8633977051981774651456) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131407411994831) (lf 137999849930790) (lf 131407411994831) (lf 131407411994831)) (node (lf 15033491467) (lf 999900281742016524) (lf 15033491467) (lf 15033491467)))) (node (node (node (lf 2483134469) (lf 105557411659787) (lf 936831191234117654) (lf 2483134469)) (node (lf 16040452263) (lf 819749695953223724) (lf 16040452263) (lf 16040452263)) (node (lf 712787) (lf 15033417814) (lf 712787) (lf 712787)) (node (lf 1720444884563509310) (lf 1130525566220091472) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302673) (lf 125359359058020) (lf 972862187813519386) (lf 1302673)) (node (lf 1126004373065261210) (lf 1116998268757737524) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1859683) (lf 1103512759717183496) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 909801896485847048) (lf 3227943) (lf 3227943))) (node (node (lf 118757323341960) (lf 123158725361736) (lf 101166210400294) (lf 118757323341960)) (node (lf 6778593349) (lf 100064014549046) (lf 6778593349) (lf 6778593349)) (node (lf 7047258185) (lf 137999044624410) (lf 7047258185) (lf 7047258185)) (node (lf 3318163) (lf 5682263784414951669772) (lf 3318163) (lf 3318163))) (node (node (lf 15235063971) (lf 13691781184) (lf 1071984267011932264) (lf 15235063971)) (node (lf 1663051) (lf 1053965470992777280) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 16442245162) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 14631010315) (lf 675621310113693716) (lf 14631010315) (lf 14631010315)))) (node (node (node (lf 73735) (lf 864793387331960843) (lf 1044917583901704214) (lf 73735)) (node (lf 12282388627) (lf 864785694911365164) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1053967672163516516) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 6124949611188743929864) (lf 3350935) (lf 3350935))) (node (node (lf 114358941221000) (lf 1835164) (lf 111055640805408) (lf 114358941221000)) (node (lf 34638576148527) (lf 8456421428) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 1103500665357533196) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 747672309632122888) (lf 3309873) (lf 3309873))) (node (node (lf 120409073868947) (lf 128653330464874) (lf 8560262118987189125158) (lf 120409073868947)) (node (lf 56629748359235) (lf 918839889582620730) (lf 56629748359235) (lf 56629748359235)) (node (lf 1630363545429098570) (lf 138002668584992) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3375473) (lf 6124994649384040972300) (lf 3375473) (lf 3375473))) (node (node (lf 125355869642884) (lf 136352864600136) (lf 972885277557702724) (lf 125355869642884)) (node (lf 8634058124478159274122) (lf 123158724788296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056518695862450) (lf 138002266783818) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 12482723851) (lf 8191093040436098662420) (lf 12482723851) (lf 12482723851))))) (node (node (node (node (lf 286731) (lf 15704580202) (lf 936830091722801172) (lf 286731)) (node (lf 90068884532267570048622602) (lf 16644784248) (lf 1071984262045827142) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 9150639012831959007304) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264484952) (lf 1130531062570352702) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1155211) (lf 105561572507659) (lf 936831191234428950) (lf 1155211)) (node (lf 135802102669479) (lf 119858311184428) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 1130485978969063432) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 8191020976244990836744) (lf 3244303) (lf 3244303))) (node (node (lf 3556941829) (lf 13691486260) (lf 122052099489824) (lf 3556941829)) (node (lf 864796144030826654) (lf 7379562420672666271798) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892455) (lf 1130488178931875862) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 855758700689211400) (lf 3408193) (lf 3408193))) (node (node (lf 2080595991) (lf 1835060) (lf 1044953867785797674) (lf 2080595991)) (node (lf 48933703852101) (lf 1053962172055240762) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960551) (lf 1103503965503078436) (lf 7449960551) (lf 7449960551)) (node (lf 3416479) (lf 8191102043237306908684) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 94567060389932) (lf 693636808805924886) (lf 1335435)) (node (lf 1433647) (lf 16644030584) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 1053967670821339236) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056429) (lf 134705744511046) (lf 2056429) (lf 2056429))) (node (node (lf 7526974222789667537028) (lf 14630838358) (lf 936833390257373210) (lf 7526974222789667537028)) (node (lf 34638576115755) (lf 864793387331960884) (lf 34638576115755) (lf 34638576115755)) (node (lf 1008928926708908190) (lf 134699301781512) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178785) (lf 828747002958528520) (lf 3178785) (lf 3178785))) (node (node (lf 819742003734659206) (lf 1026922980091658298) (lf 101166076182564) (lf 819742003734659206)) (node (lf 5033746499) (lf 9150485880549023481910) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365787996386) (lf 1103500666028621846) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3260747) (lf 7969903241739952013320) (lf 3260747) (lf 3260747))) (node (node (lf 158333969637406) (lf 105565599039546) (lf 122058139484230) (lf 158333969637406)) (node (lf 128107668906181) (lf 123158994092096) (lf 128107668906181) (lf 128107668906181)) (node (lf 1076488969238724782) (lf 1130517866820010022) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 1277963) (lf 7969876222341210996748) (lf 1277963) (lf 1277963)))) (node (node (node (lf 4630814725) (lf 13691346996) (lf 1071939182068498454) (lf 4630814725)) (node (lf 385069) (lf 9150404810258172526636) (lf 385069) (lf 385069)) (node (lf 14698569875) (lf 128651317035094) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 1130534362313244752) (lf 17248821441) (lf 17248821441))) (node (node (lf 1433739) (lf 1053967664244621323) (lf 7969930273233320935450) (lf 1433739)) (node (lf 12685107373) (lf 119860189790260) (lf 12685107373) (lf 12685107373)) (node (lf 7181492323) (lf 137998104789004) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 1044909887320227848) (lf 3162411) (lf 3162411))) (node (node (lf 118759605043336) (lf 1117002669220626504) (lf 999900283486847014) (lf 118759605043336)) (node (lf 125907840311491) (lf 1117012566570106934) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 1130534358689366042) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391845) (lf 666609713483513868) (lf 3391845) (lf 3391845))) (node (node (lf 1351717) (lf 125357211287616) (lf 936853181466984510) (lf 1351717)) (node (lf 120410416455883) (lf 8634112159970596012096) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007251) (lf 138002668585002) (lf 2007251) (lf 2007251)) (node (lf 10470014987) (lf 7231799298206673846292) (lf 10470014987) (lf 10470014987)))) (node (node (node (lf 1122439) (lf 112162669420602) (lf 101165136658454) (lf 1122439)) (node (lf 169328347856932) (lf 1008916279237083180) (lf 169328347856932) (lf 169328347856932)) (node (lf 65427317907527) (lf 126458870612070) (lf 65427317907527) (lf 65427317907527)) (node (lf 3547567) (lf 630578719320277000) (lf 3547567) (lf 3547567))) (node (node (lf 3422724115) (lf 16644276344) (lf 12348604448) (lf 3422724115)) (node (lf 69823216672815) (lf 14630764596) (lf 69823216672815) (lf 69823216672815)) (node (lf 13134550210374361710628) (lf 1130485979774369812) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473717) (lf 8191102041038283653128) (lf 3473717) (lf 3473717))) (node (node (lf 8043618171440365453450) (lf 105564659515436) (lf 936853181466918954) (lf 8043618171440365453450)) (node (lf 98530627489893313900199942) (lf 8412580091001303466042) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407546245347) (lf 134705744511008) (lf 131407546245347) (lf 131407546245347)) (node (lf 3482023) (lf 7969669056758351577100) (lf 3482023) (lf 3482023))) (node (node (lf 56628540203047) (lf 1835212) (lf 8560199085085080240196) (lf 56628540203047)) (node (lf 112713566560397) (lf 109959619199048) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 134705074077790) (lf 8523817079) (lf 8523817079)) (node (lf 13422878792) (lf 909808493555695636) (lf 13422878792) (lf 13422878792))))) (node (node (node (node (lf 548899) (lf 16643981323) (lf 1071938082557181972) (lf 548899)) (node (lf 3020251149) (lf 15705309290) (lf 8560262138778398425162) (lf 3020251149)) (node (lf 7449731143) (lf 128656551526486) (lf 7449731143) (lf 7449731143)) (node (lf 141303956185305) (lf 1103500669115629636) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1206988890263601156) (lf 1035937874786959432) (lf 1071939182068809750) (lf 1206988890263601156)) (node (lf 105015642742935) (lf 1026915281496997932) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331803290) (lf 137997836353544) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195157) (lf 675614713043927048) (lf 3195157) (lf 3195157))) (node (node (lf 85771907383428) (lf 837769596718497846) (lf 972891874627551264) (lf 85771907383428)) (node (lf 175926223028256) (lf 1008911881861595190) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808365639) (lf 1103473178237517846) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178821) (lf 8781505937789120135176) (lf 3178821) (lf 3178821))) (node (node (lf 6375596055) (lf 16643981364) (lf 936853188446388286) (lf 6375596055)) (node (lf 48933166948361) (lf 123157785591866) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735143) (lf 1130534359360454692) (lf 8523735143) (lf 8523735143)) (node (lf 3441023) (lf 936825693676060684) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1597603) (lf 1026915279751708683) (lf 8191048005539336503318) (lf 1597603)) (node (lf 909359) (lf 112161729183788) (lf 909359) (lf 909359)) (node (lf 123709085524113) (lf 136353133084792) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105533) (lf 1103496271471706186) (lf 2105533) (lf 2105533))) (node (node (lf 253963) (lf 125353386082390) (lf 909811792090578970) (lf 253963)) (node (lf 1414164371814629402) (lf 123157785034804) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 141302345490649) (lf 1103496267042521096) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293473) (lf 7674539163777948139528) (lf 3293473) (lf 3293473))) (node (node (lf 12416376969) (lf 112163072213056) (lf 936838887815823396) (lf 12416376969)) (node (lf 14161584323) (lf 123158994010166) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365787996326) (lf 1130531059885998102) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3244369) (lf 8191291192222633558024) (lf 3244369) (lf 3244369))) (node (node (lf 2885984291) (lf 14631256122) (lf 972891881070067792) (lf 2885984291)) (node (lf 119311039013001) (lf 112163071967296) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944145) (lf 1103509463195516966) (lf 7449944145) (lf 7449944145)) (node (lf 10470121524) (lf 1044912086343794700) (lf 10470121524) (lf 10470121524)))) (node (node (node (lf 13221568645) (lf 8456142859) (lf 8191093041535610290198) (lf 13221568645)) (node (lf 1466419) (lf 981886984891351084) (lf 1466419) (lf 1466419)) (node (lf 729157) (lf 128657894621290) (lf 729157) (lf 729157)) (node (lf 3195139) (lf 1103512765085892696) (lf 3195139) (lf 3195139))) (node (node (lf 1695879) (lf 1278004) (lf 90164651393056) (lf 1695879)) (node (lf 12684992669) (lf 1117002666804314164) (lf 12684992669) (lf 12684992669)) (node (lf 15772459235) (lf 134699569987596) (lf 15772459235) (lf 15772459235)) (node (lf 3309867) (lf 828752500516749320) (lf 3309867) (lf 3309867))) (node (node (lf 1270046982769172490) (lf 125358017052772) (lf 7969876236634862157862) (lf 1270046982769172490)) (node (lf 125907840311429) (lf 1117015865104990262) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117020816129425608) (lf 16844668960) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359079) (lf 666609715362562060) (lf 3359079) (lf 3359079))) (node (node (lf 10773348923200854310916) (lf 12885934144) (lf 8560199081786545356862) (lf 10773348923200854310916)) (node (lf 129207314784459) (lf 112163608510536) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023635) (lf 138004279394346) (lf 2023635) (lf 2023635)) (node (lf 11543863340) (lf 8559964871516177481748) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 145136138895364) (lf 1026922976333217803) (lf 7231979443291280621590) (lf 145136138895364)) (node (lf 1499191) (lf 119860459044908) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 9150621013826612281444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 8190984947447971807240) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 837764099160358956) (lf 882809985133166624) (lf 10134659219)) (node (lf 96114251522628260181950494) (lf 125352782102580) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 128108474425541) (lf 1130494775867523092) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522871) (lf 909801896485928968) (lf 3522871) (lf 3522871))) (node (node (lf 103914386186381) (lf 14631141420) (lf 972885277557686314) (lf 103914386186381)) (node (lf 98531217821735768159698950) (lf 918844287629197370) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1126030764565946594) (lf 137999715483684) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3473779) (lf 693631311247785996) (lf 3473779) (lf 3473779))) (node (node (lf 88859811120685952352403462) (lf 16644669560) (lf 8560262135479863541828) (lf 88859811120685952352403462)) (node (lf 130306155323533) (lf 1117012567778066504) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800679) (lf 134706147819630) (lf 8523800679) (lf 8523800679)) (node (lf 1671179) (lf 882806691967041556) (lf 1671179) (lf 1671179))))) (node (node (node (node (lf 1204357) (lf 1138814) (lf 8191291198819703324692) (lf 1204357)) (node (lf 103915460010125) (lf 128658162139236) (lf 8781650092559614853200) (lf 103915460010125)) (node (lf 16040730831) (lf 126458468597862) (lf 16040730831) (lf 16040730831)) (node (lf 9445854497302812360888) (lf 1103512763743715396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 95118293082253) (lf 13691314262) (lf 8560226081394077073430) (lf 95118293082253)) (node (lf 9076653869361651925142) (lf 900819985864507444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364418591) (lf 1130494775062216712) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277079) (lf 7231799291609604079624) (lf 3277079) (lf 3277079))) (node (node (lf 10256632915856606773254) (lf 100066027814966) (lf 999917870841004064) (lf 10256632915856606773254)) (node (lf 1153027620231151800) (lf 864791192469504054) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108203214782563847118798886) (lf 138001058545686) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 7969876220142187741192) (lf 3260743) (lf 3260743))) (node (node (lf 14966579355) (lf 109963377180726) (lf 107764488126532) (lf 14966579355)) (node (lf 57729796874249) (lf 900825484362317888) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523735087) (lf 1130507971215212582) (lf 8523735087) (lf 8523735087)) (node (lf 100064618266635) (lf 882806691430170636) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1409359877) (lf 1116987274916986924) (lf 101165136347158) (lf 1409359877)) (node (lf 4228243495) (lf 6863008545114027376684) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 136354072559702) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058959936815292) (lf 1103509465611436106) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 647215) (lf 8456421387) (lf 936849887898239002) (lf 647215)) (node (lf 105016045559963) (lf 112163071459380) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709958062288) (lf 1103503963624030216) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227941) (lf 101164196823048) (lf 3227941) (lf 3227941))) (node (node (lf 14563844233) (lf 105563586281536) (lf 8781695104366632828964) (lf 14563844233)) (node (lf 1017928978064244931) (lf 119858981945398) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 66527500755045) (lf 137999044395034) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408215) (lf 8560262102494514708488) (lf 3408215) (lf 3408215))) (node (node (lf 6644097059) (lf 128655343566906) (lf 1044953873154637912) (lf 6644097059)) (node (lf 1044949476249731208) (lf 123159933616192) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 202317522337872) (lf 16845832234) (lf 202317522337872) (lf 202317522337872)) (node (lf 102265051504698) (lf 8191291194421656813580) (lf 102265051504698) (lf 102265051504698)))) (node (node (node (lf 11074183301) (lf 900819985864507403) (lf 7674593214670058078230) (lf 11074183301)) (node (lf 3557187603) (lf 7379562415175108132908) (lf 3557187603) (lf 3557187603)) (node (lf 1531272257321074708) (lf 126458467958886) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3285391) (lf 5460866824533992112136) (lf 3285391) (lf 3285391))) (node (node (lf 7600842271574581133446) (lf 13423050824) (lf 91264163037216) (lf 7600842271574581133446)) (node (lf 35738356244527) (lf 126457528238132) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 134699570216972) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 747672307753074696) (lf 3178801) (lf 3178801))) (node (node (lf 102814874558611) (lf 125354795368534) (lf 999890383050162214) (lf 102814874558611)) (node (lf 1026930679425286276) (lf 1035927978309894198) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136355080077512) (lf 16442245152) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391851) (lf 8191020978444014092300) (lf 3391851) (lf 3391851))) (node (node (lf 125355869642914) (lf 15034024008) (lf 8560262132181328658494) (lf 125355869642914)) (node (lf 8043708269824413548682) (lf 1053954476413370440) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056371) (lf 138001461477438) (lf 2056371) (lf 2056371)) (node (lf 12214919222) (lf 81368558338068) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 13490004101) (lf 112163071459339) (lf 8560145016600784257046) (lf 13490004101)) (node (lf 11437512784544503578662) (lf 112161729789996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901705) (lf 9150639029324633423974) (lf 8120901705) (lf 8120901705)) (node (lf 3178765) (lf 6124985639985762959368) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 119858311430188) (lf 107756837699616) (lf 10403111059)) (node (lf 106115691372719) (lf 7379535399074901999670) (lf 106115691372719) (lf 106115691372719)) (node (lf 130307766132901) (lf 134700107087892) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473723) (lf 882806691161735176) (lf 3473723) (lf 3473723))) (node (node (lf 103364630364300) (lf 128654404042796) (lf 127550328717354) (lf 103364630364300)) (node (lf 57729259987013) (lf 9150485882748046737466) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726117) (lf 1103489671851704356) (lf 15906726117) (lf 15906726117)) (node (lf 3408249) (lf 936825693675978764) (lf 3408249) (lf 3408249))) (node (node (lf 819750800901554310) (lf 15301640278) (lf 1071967769371164742) (lf 819750800901554310)) (node (lf 1062963875027697804) (lf 123158725115976) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986798647) (lf 134702925660222) (lf 7986798647) (lf 7986798647)) (node (lf 1835015) (lf 7674701299961603538964) (lf 1835015) (lf 1835015)))))) (node (node (node (node (node (lf 548869) (lf 15436144742) (lf 7969876226739257507860) (lf 548869)) (node (lf 58827831877675) (lf 15302606948) (lf 1044953867785797702) (lf 58827831877675)) (node (lf 5436465223) (lf 8634112164368642523208) (lf 5436465223) (lf 5436465223)) (node (lf 136356019617974) (lf 1130522266477199422) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 221195) (lf 1026926274868150283) (lf 8191237156723686408214) (lf 221195)) (node (lf 105015777091751) (lf 1026940573351444524) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354476007624) (lf 1103463281693196296) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326221) (lf 7453151213295266594824) (lf 3326221) (lf 3326221))) (node (node (lf 7748434236364146507923) (lf 102265050841140) (lf 1071964470836232224) (lf 7748434236364146507923)) (node (lf 864796144299327662) (lf 8412553067204515938358) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9003056068993060733092) (lf 1103509461987557396) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309887) (lf 999900281473581064) (lf 3309887) (lf 3309887))) (node (node (lf 2214846487) (lf 13422362676) (lf 972891874627551274) (lf 2214846487)) (node (lf 57730333745223) (lf 102263037804602) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906480301) (lf 1130514568150859812) (lf 15906480301) (lf 15906480301)) (node (lf 3539321) (lf 747674506776330252) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1335431) (lf 864785695515344940) (lf 8560289130689348747284) (lf 1335431)) (node (lf 129754989961356) (lf 15436071014) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436465225) (lf 128657894506602) (lf 5436465225) (lf 5436465225)) (node (lf 2056411) (lf 134704670638150) (lf 2056411) (lf 2056411))) (node (node (lf 112711552835717) (lf 125358016880740) (lf 8560289131788860375062) (lf 112711552835717)) (node (lf 16711688377) (lf 1026920777309929524) (lf 16711688377) (lf 16711688377)) (node (lf 123160269373646) (lf 1130507969201946632) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244315) (lf 8191029983444245594120) (lf 3244315) (lf 3244315))) (node (node (lf 12282159251) (lf 900822190525055034) (lf 101166075953188) (lf 12282159251)) (node (lf 4765294659) (lf 8412616117599299239990) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288167) (lf 137998776188950) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162443) (lf 999873890375745544) (lf 3162443) (lf 3162443))) (node (node (lf 158333969637406) (lf 126456051843126) (lf 1071964475802632260) (lf 158333969637406)) (node (lf 119311039013061) (lf 900825487046672448) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407411994799) (lf 1103492970520854566) (lf 131407411994799) (lf 131407411994799)) (node (lf 136348502523915) (lf 1044936278015803404) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 4630618117) (lf 109960223064116) (lf 972859988789952534) (lf 4630618117)) (node (lf 16040583343) (lf 981884785868062764) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 1053967664244621398) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884026638398) (lf 1103509466014089296) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1433745) (lf 125359358771211) (lf 1044919782925189146) (lf 1433745)) (node (lf 1126003273486450842) (lf 105561572507700) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6913040483) (lf 1130534357481406472) (lf 6913040483) (lf 6913040483)) (node (lf 3260711) (lf 936823494652723208) (lf 3260711) (lf 3260711))) (node (node (lf 118759605059732) (lf 1026930676673052744) (lf 909828290939273254) (lf 118759605059732)) (node (lf 11953940559313576148996) (lf 123159933534262) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738633) (lf 1130514567479771162) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342687) (lf 666609712812425228) (lf 3342687) (lf 3342687))) (node (node (lf 12013854883) (lf 12885606464) (lf 882809985267433534) (lf 12013854883)) (node (lf 1486230763019452426) (lf 123158188245056) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023669) (lf 16844898346) (lf 2023669) (lf 2023669)) (node (lf 15033663627) (lf 6051207677487115059220) (lf 15033663627) (lf 15033663627)))) (node (node (node (lf 188423) (lf 900822184887795723) (lf 1071939182068580374) (lf 188423)) (node (lf 12550824099) (lf 918844286689673260) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 1117018066946818148) (lf 52232641470535) (lf 52232641470535)) (node (lf 3449251) (lf 630578717441228808) (lf 3449251) (lf 3449251))) (node (node (lf 1204243) (lf 15302099044) (lf 127550328487968) (lf 1204243)) (node (lf 69823216705591) (lf 15034171444) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 1103509461450686476) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375413) (lf 7453232278088559411208) (lf 3375413) (lf 3375413))) (node (node (lf 6862900449933387776138) (lf 11543150636) (lf 107764488110122) (lf 6862900449933387776138)) (node (lf 47834058006599) (lf 864793388808405050) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630363545429098538) (lf 134704670638112) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408241) (lf 7231799293808627335180) (lf 3408241) (lf 3408241))) (node (node (lf 1368103) (lf 13422805064) (lf 1044942872669372484) (lf 1368103)) (node (lf 114912724082885) (lf 1026930672914841672) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040053) (lf 134704134553680) (lf 2040053) (lf 2040053)) (node (lf 12886007872) (lf 828753600833699860) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 548875) (lf 15704342539) (lf 972858889278636052) (lf 548875)) (node (lf 90068884532267569981440010) (lf 1785982) (lf 8191291228506517274698) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 1053952272424058952) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161192) (lf 1130534361105285182) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1269899) (lf 112163608395783) (lf 972859988790263830) (lf 1269899)) (node (lf 105015642841255) (lf 1053965469650599980) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 1103466580228128776) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 8559955857719852957704) (lf 3260687) (lf 3260687))) (node (node (lf 1243022085866012676) (lf 14631010356) (lf 127550328717344) (lf 1243022085866012676)) (node (lf 860289795624386718) (lf 918839889314185270) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029942616135) (lf 134700240994326) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440961) (lf 7453340364479616499720) (lf 3440961) (lf 3440961))) (node (node (lf 4228112411) (lf 15301640244) (lf 1071975465952673834) (lf 4228112411)) (node (lf 57729796874309) (lf 119859250708538) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735147) (lf 1130525563267301412) (lf 8523735147) (lf 8523735147)) (node (lf 3359103) (lf 882782497342308364) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597579) (lf 94563771711499) (lf 7010456384819777716246) (lf 1597579)) (node (lf 385067) (lf 819749693805723692) (lf 385067) (lf 385067)) (node (lf 123709085556937) (lf 1117018065604640868) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056381) (lf 138004279394374) (lf 2056381) (lf 2056381))) (node (node (lf 7527046280383705464964) (lf 15033491542) (lf 1071941381091754010) (lf 7527046280383705464964)) (node (lf 34638576050203) (lf 900822184887795764) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269275294) (lf 137997836664840) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211553) (lf 7231817306008113594376) (lf 3211553) (lf 3211553))) (node (node (lf 10134659209) (lf 1053944577855930426) (lf 936849888569327652) (lf 10134659209)) (node (lf 5570617411) (lf 900819989488533558) (lf 5570617411) (lf 5570617411)) (node (lf 9076870068535266394278) (lf 1103503964563554326) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342667) (lf 8191264170624869285896) (lf 3342667) (lf 3342667))) (node (node (lf 19327877153) (lf 109963645616186) (lf 127555697705030) (lf 19327877153)) (node (lf 119310502109321) (lf 1026932878112227392) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407344681134) (lf 1103500667102363686) (lf 131407344681134) (lf 131407344681134)) (node (lf 1278091) (lf 8560172032700990390284) (lf 1278091) (lf 1278091)))) (node (node (node (lf 9463472261) (lf 14630158347) (lf 738672806958759958) (lf 9463472261)) (node (lf 532527) (lf 819749698637578284) (lf 532527) (lf 532527)) (node (lf 119860928987282) (lf 136347898544214) (lf 119860928987282) (lf 119860928987282)) (node (lf 141303889002688) (lf 1103503968992739416) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1695883) (lf 125352782102539) (lf 8560262112390119358490) (lf 1695883)) (node (lf 12685107357) (lf 123158724673588) (lf 12685107357) (lf 12685107357)) (node (lf 7181459523) (lf 1103472078054785036) (lf 7181459523) (lf 7181459523)) (node (lf 3195179) (lf 1071931485487104008) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 109961632792648) (lf 1044936279760633894) (lf 1269787)) (node (lf 125907840344261) (lf 119858982273078) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608659657) (lf 134701180551200) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424613) (lf 828743704692031500) (lf 3424613) (lf 3424613))) (node (node (lf 29140078338083) (lf 126456722931776) (lf 972881979022819390) (lf 29140078338083)) (node (lf 129206509478091) (lf 9150639008433912496192) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007219) (lf 134705073340458) (lf 2007219) (lf 2007219)) (node (lf 10470121598) (lf 675621312663830548) (lf 10470121598) (lf 10470121598)))) (node (node (node (lf 1237127) (lf 102260353220619) (lf 936849887629803542) (lf 1237127)) (node (lf 169328347856916) (lf 8412616112101741101100) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641372183) (lf 1117021365481701482) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 7453115184498247565320) (lf 3383707) (lf 3383707))) (node (node (lf 5570207763) (lf 1278078) (lf 114361557975072) (lf 5570207763)) (node (lf 69823216672799) (lf 126458870415412) (lf 69823216672799) (lf 69823216672799)) (node (lf 1603336999258325028) (lf 137998641659924) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522869) (lf 8560036922513145774088) (lf 3522869) (lf 3522869))) (node (node (lf 8043618172539877081226) (lf 109962706092076) (lf 1071961172301299754) (lf 8043618172539877081226)) (node (lf 98531217785703672605851654) (lf 8633941019886220738618) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407546245323) (lf 138004682096672) (lf 131407546245323) (lf 131407546245323)) (node (lf 3359091) (lf 8191029985643268849676) (lf 3359091) (lf 3359091))) (node (node (lf 10846928735012479320070) (lf 15302492260) (lf 8560226106682844512324) (lf 10846928735012479320070)) (node (lf 130305886871693) (lf 1026940575230492744) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147495) (lf 138003608961118) (lf 8121147495) (lf 8121147495)) (node (lf 13422911560) (lf 936830091722571796) (lf 13422911560) (lf 13422911560))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644137080) (lf 8191264177221939052564) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 16644833400) (lf 8191327260602071187536) (lf 24741897609229)) (node (lf 7449862223) (lf 13691240534) (lf 7449862223) (lf 7449862223)) (node (lf 141303956185273) (lf 1130525565414785092) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 147335430619140) (lf 1117002667811340360) (lf 8560199059796312801302) (lf 147335430619140)) (node (lf 135802505322647) (lf 9150638997438796218412) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126020317460381850) (lf 1103472077786349576) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162391) (lf 6051207670890045292552) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 864791194482769974) (lf 999913472794427424) (lf 1237015)) (node (lf 106115691421881) (lf 8412580088802280210486) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808365607) (lf 1130494776001740822) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162439) (lf 882780298453483528) (lf 3162439) (lf 3162439))) (node (node (lf 6375858207) (lf 1032244) (lf 972881985465417790) (lf 6375858207)) (node (lf 57729259970569) (lf 1026922978078392378) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927759) (lf 137999849701414) (lf 7449927759) (lf 7449927759)) (node (lf 3539327) (lf 972854491231895564) (lf 3539327) (lf 3539327)))) (node (node (node (lf 7158066364012550996100) (lf 1026915282369413164) (lf 8559982887014198624278) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 123156845461548) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322191048) (lf 15034171478) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007277) (lf 1130517869235929162) (lf 2007277) (lf 2007277))) (node (node (lf 253959) (lf 126452897726550) (lf 972862187813290010) (lf 253959)) (node (lf 1414164371814563866) (lf 1035930175722176564) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 141302345490641) (lf 1130517864806744072) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326241) (lf 738665108095631368) (lf 3326241) (lf 3326241))) (node (node (lf 14563860617) (lf 119859653607488) (lf 972867685371658276) (lf 14563860617)) (node (lf 15235326147) (lf 1026932877441138742) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846502) (lf 1130534358420930582) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342673) (lf 8560226073697495678984) (lf 3342673) (lf 3342673))) (node (node (lf 3422855203) (lf 15033909306) (lf 999913478834339920) (lf 3422855203)) (node (lf 128107132035209) (lf 119859653034048) (lf 128107132035209) (lf 128107132035209)) (node (lf 909417) (lf 1103512761730449446) (lf 909417) (lf 909417)) (node (lf 100066027552775) (lf 1071933684510670860) (lf 100066027552775) (lf 100066027552775)))) (node (node (node (lf 10000375941) (lf 864791188308672519) (lf 828753600967917590) (lf 10000375941)) (node (lf 3691421747) (lf 8412553061706957799468) (lf 3691421747) (lf 3691421747)) (node (lf 729109) (lf 136354476015736) (lf 729109) (lf 729109)) (node (lf 3219847) (lf 1103509466953613406) (lf 3219847) (lf 3219847))) (node (node (lf 1433759) (lf 12215091254) (lf 936838887815544864) (lf 1433759)) (node (lf 864795044787617948) (lf 109959619084340) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15369789635) (lf 137998104870924) (lf 15369789635) (lf 15369789635)) (node (lf 3391789) (lf 738665110377365512) (lf 3391789) (lf 3391789))) (node (node (lf 10404224882845061103626) (lf 128656551936106) (lf 8191237165519779430438) (lf 10404224882845061103626)) (node (lf 1026932878649893058) (lf 123157517156406) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136355080093924) (lf 138001460477984) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457383) (lf 7453151215494289850380) (lf 3457383) (lf 3457383))) (node (node (lf 125905692565667) (lf 13691846728) (lf 7969930293024530235454) (lf 125905692565667)) (node (lf 120410416439491) (lf 119860459274312) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023603) (lf 134706147213354) (lf 2023603) (lf 2023603)) (node (lf 1105972) (lf 8781325800401094754324) (lf 1105972) (lf 1105972)))) (node (node (node (lf 1188989884648439812) (lf 1053944574500093963) (lf 7674701301061115166742) (lf 1188989884648439812)) (node (lf 30239992635415) (lf 123158993928236) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1035953267077333092) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 5534689829625983565832) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 864785696924631084) (lf 104458302767136) (lf 10403094675)) (node (lf 106115691405495) (lf 126452293746740) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108474425509) (lf 137998641741844) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359035) (lf 936823494652805128) (lf 3359035) (lf 3359035))) (node (node (lf 103914386137229) (lf 15033794604) (lf 1044942872669356074) (lf 103914386137229)) (node (lf 1646665) (lf 981894682412384314) (lf 1646665) (lf 1646665)) (node (lf 1126030764565946570) (lf 134702523777060) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3506547) (lf 747674506507845644) (lf 3506547) (lf 3506547))) (node (node (lf 127005338427555) (lf 1671294) (lf 8781695121958818873412) (lf 127005338427555)) (node (lf 130305886822541) (lf 119860190232648) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800663) (lf 138004682702958) (lf 8523800663) (lf 8523800663)) (node (lf 1106006) (lf 101165002440724) (lf 1106006) (lf 1106006))))) (node (node (node (node (lf 1335429) (lf 94561490010123) (lf 8560226080294565445652) (lf 1335429)) (node (lf 130303739076749) (lf 136354743648356) (lf 8781695128555888640080) (lf 130303739076749)) (node (lf 14966972619) (lf 128657491853418) (lf 14966972619) (lf 14966972619)) (node (lf 9445854497302812229816) (lf 134703730999366) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 112710479126669) (lf 13690912779) (lf 8781587010278994346006) (lf 112710479126669)) (node (lf 9076626847213796245654) (lf 112162400288820) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1576312102153994270) (lf 137997836435464) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3293463) (lf 675614715594063880) (lf 3293463) (lf 3293463))) (node (node (lf 10256777031044682629126) (lf 1026920781068402742) (lf 1044953867785797664) (lf 10256777031044682629126)) (node (lf 140750441922748) (lf 918844287360761910) (lf 140750441922748) (lf 140750441922748)) (node (lf 131407277777123) (lf 1103486372377247766) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293511) (lf 8191237149027105013768) (lf 3293511) (lf 3293511))) (node (node (lf 12819095703) (lf 13691699254) (lf 936856486981271620) (lf 12819095703)) (node (lf 57730333745161) (lf 981894682815037504) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324327) (lf 1103489671985922086) (lf 69826438324327) (lf 69826438324327)) (node (lf 105562176487435) (lf 101164465569804) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 2483101701) (lf 94567060717612) (lf 855766396733489174) (lf 2483101701)) (node (lf 7449468967) (lf 7084369473998944649260) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322158224) (lf 14630764630) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 69826438225983) (lf 1103512764146368586) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 9961593105864873558022) (lf 125358956118027) (lf 1044936278955327514) (lf 9961593105864873558022)) (node (lf 105015911276699) (lf 119859652853812) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752589668568) (lf 1130525561388253192) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309861) (lf 855758700152094728) (lf 3309861) (lf 3309861))) (node (node (lf 14564139157) (lf 112163609083976) (lf 101166210170918) (lf 14564139157)) (node (lf 1613893) (lf 123157516828726) (lf 1613893) (lf 1613893)) (node (lf 8121032807) (lf 138001058578458) (lf 8121032807) (lf 8121032807)) (node (lf 3424599) (lf 8560289124092278980616) (lf 3424599) (lf 3424599))) (node (node (lf 3422904355) (lf 136351925076026) (lf 1071975470918910040) (lf 3422904355)) (node (lf 1044953874296242312) (lf 1053962172457893952) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 974947) (lf 138001460477994) (lf 974947) (lf 974947)) (node (lf 109961632350219) (lf 8781587004781436207116) (lf 109961632350219) (lf 109961632350219)))) (node (node (node (lf 13221666949) (lf 100061329932299) (lf 7969741119849947774998) (lf 13221666949)) (node (lf 3959873587) (lf 981890283426283564) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 1117021365079048298) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293443) (lf 5534653800828964536328) (lf 3293443) (lf 3293443))) (node (node (lf 9731940489) (lf 1671324) (lf 936839987327189024) (lf 9731940489)) (node (lf 69823350956091) (lf 13691240500) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007331) (lf 137998105100300) (lf 15504007331) (lf 15504007331)) (node (lf 3211569) (lf 828753600028393480) (lf 3211569) (lf 3211569))) (node (node (lf 120407060603027) (lf 15034171548) (lf 1044926379994955814) (lf 120407060603027)) (node (lf 1026932878448541828) (lf 1053942376819408950) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 16844898336) (lf 1925227) (lf 1925227)) (node (lf 3441003) (lf 8559955859918876213260) (lf 3441003) (lf 3441003))) (node (node (lf 1026915284114751620) (lf 125357748158536) (lf 8781623061066245931070) (lf 1026915284114751620)) (node (lf 8634004080183119200394) (lf 1117004871196672072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1859795) (lf 134703329247300) (lf 1859795) (lf 1859795)) (node (lf 12214255627) (lf 936830091722489876) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 13490069641) (lf 105562176667712) (lf 8781505945485701529622) (lf 13490069641)) (node (lf 11437512784544503578646) (lf 119858310856748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930377) (lf 1117019159881777254) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195149) (lf 828743704423596040) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 1053936881274535980) (lf 936856480001851424) (lf 12013723795)) (node (lf 106115691372703) (lf 918836590779252790) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108474179749) (lf 137998641971220) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522875) (lf 101164197134344) (lf 3522875) (lf 3522875))) (node (node (lf 846763051944411276) (lf 136350985551916) (lf 130849266253866) (lf 846763051944411276)) (node (lf 40136939708425) (lf 900822188511789114) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726093) (lf 1130511269615927332) (lf 15906726093) (lf 15906726093)) (node (lf 3424633) (lf 999876089398689804) (lf 3424633) (lf 3424633))) (node (node (lf 1035923583015338118) (lf 15435874390) (lf 972891874627551302) (lf 1035923583015338118)) (node (lf 1062962225558880396) (lf 8486529204579442917448) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986667575) (lf 138001460543550) (lf 7986667575) (lf 7986667575)) (node (lf 1835143) (lf 8560145015501272629268) (lf 1835143) (lf 1835143)))))))
set_option maxRecDepth 524288 in
private def p36415 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3640c181a3033600d40d881c107ca33a40338de525464bf497b8213042a334297ec2351ac64c2471d52a38c5e05f43138cd71aea086447e4ce9833e032c6748d189063090c038883103824bf468ec3090c5e18ac31492a30306068c0cf819b06460c1c13a8d1ca62f4c5405f5311a62202fa6f4c7790d3534766f28d1c9a7f18944e8858f13a9347611a8d1d1a7e019c078811d1bd24c5634d93138ef21a32988c65d0d1d4a8e121862f0c5618a4951530f8b7232da372c6610dc94c362dc8d48a61706340c88d30a5f7001c1b752f180d6349a6f2c087011234f2418c2430c5e18ac314883125e1344e3c48696906320c418481830346067c97d8089047637946898d511b1e4c2620b806725b14c1e033803f260b01d4981c0bf255f4abc3384de58612090c41892fb036a067c0c180d900e2084c97e8de4a60311bc0924de99a3a37bc0338417017d379604686270c4a16e468e8de900ce4bdc95f8de4a5ff090c03892fd850e07f297dc24300e207f41438dbca5f31d8c35452f78476022420885610caf082c367865725eb1a2c05f4ce9806a189c31280d9033e0f946898d290426158454448318c5e18b4111830910620a1c0fc8ce925ea27046de52f58c4a288c979c595145535fe6bf8c9906fe360a4e0c629040e27042cf89ba99d318944be89810b3e25ea418c031259e00d4317862d0486023411186290c4e1894183830f062203640c181a3033e0f946748d191a62344c11a8089082e084c41886dc99d3019c67492f3047602246c38e3b0426105c36e52f38c4e18942b08a0a99d334f46e88dcb046a021c07884170011197632e869d02390c261848ce90c5e18b41115299846201a431480bf0dba1a34188865b060e1b1413a81ee861333a410886291bb2022411792990306068c0cf8e591a6e4ab403380bf0d1a196c36283091b721b7495a831104ea0c1a978c30f06160a1c19152c3a5861b02184c0710486070418481fca5334a646b752ef831a0472975c075007a342a95bc54f03c14a6695b92eb048636e403492ef04ea37dc1448d372532047496ad2d50d2d4bbe97582431b7201a406d92b71bb208bc04486290c4e0c1c18881a70d5a194c34480bf255a4aca976c7890d814bae317862b0c520c3c18592e985460c8a973c78b0d494b96317862d044d4b8e20f84b0a5c31e2438b472d8f161a2a004c1530d4a1aa432b865d0d161cb405f8009078d33a66748df6a5bf1aa43b1872ca54b18bc315862925494b7636087890d594b6e0d392d3817e4abc35652d18c52189c0b5c08f02d54b2e191830699d3376495d82131b2a085467492cb1ade4b446638065256e08bc04492d30346396495692d9817e4b5e34492d58ca61ab40d452d3845e0224314830f06160a1c1888db903724b32968c059011a18bc06f81db015600c409d817b259f066c94b52cba5763764044862f0c52031c06680d7045a090c6dc81b9042608546ca8ce900b202ac9658307062235bc9668cc703b604ec018929702f54b3695b8069034e1ab435886530cb61a243608675017e07c403d83691c654b2e6ec92bb0426365410a8ce9048636e40dc822d01ae09d41448d3700b2076c01892971a9a06340788069023a07bc964c69d0ec61b1a963c11d00ea4b1634b92c38f1219c234ac78b0d294b063c8876ea57f0fac1f0529981ce03c494c525f8122497a95ec6610d914aee3138974a5731e4c3aec78d0eb94ac636480bf0cc21a420f2c6290c4e4ac20eec1dd003e079295bc1830c52189c0c281871a9a34dc04792b0816f02e405b92b5837207ba959c4b11cb14ac607e816e8dbb094c05f86dd255f1e2434452ad882638ca955c62925530314063830ea54f01c4121876b838207f2334c6690ed54a9606392a386460c2a950c5ed0c864a7e917860ca53b008401a81daa537015492552999a9a4a5e31486272467023c0b746f58bda48ca184c2871bed0c1e18480d7060d19b633686f4a4ff49fc37b41c9838e07242f2527b85a649ea335c66b0f094a56943866f8cde1e3a949c09f08014a462f68644a4fb49f437b528f84de4a363be928b8f1a1ba2337c66f0ef61842944c5fb06d611ca943c5f90c894a1618a827f25071c2c378c7910de14a063c7927f8f221b9a3b9c7730b8949f63c8877a8ccf199c379827e858b18a416246eb8f021baa93dc09f02f949e62ec85cb248549de2bf83d507f1110632085bd0f1e1e443b24437886e032422052758bf20b8c13e5273803a00cc1ac5271838649aa937d26f1e660e0c79246238c92188a937c3991e6e0e1c791526d8f121b72163c629059a0b1a935c629058d1c063c48700a4d30b4431e439987320e0479452678e3a49963b1869ca4c7033c06a8036a4c3070c0e285e4a4bf107c1f2525d8846037292dc0fb089d49663008620a4af00cc08a525580da0edc04052538bce188a928c41b087d493e03683b10101493631584c2a49312dc31e44ab81220ccc92444a789560364253524b80da038c1d58080a4930f9c20c83dca48f161c2ed85cd248b0b5431e524385a618f2920c60f09d648fe3be874d8f1a1d3291ec5db0b9a161c31e523b81f648e6082817aa46f10b421a80dca46b17b429985370a72162c919c60f2463190c917c77b245b1e443c7522b820a05a2914c5f30c21164e2c88593017d489e12f82db0565) (ReplayFast.packedGroup 6 0xfc3b587170f12360e3388d7f80ca01d26bdc2411bb135d63b5871b0ef21a3413a819b030601949c88d751af6022411c80be8ed709d469280d701a2365497d876b01b2032c03280730c4e18946c383e51b060c94199846f1afe0db26bad3911ae94bee6ca82751a4a066c0c180d901ae034406586270c4a07f401a83e51c02372c04492fa9b2b09d469293890336060c0458d950ac236fc1209391260e35d29c8c0d701a21daa6cac2751a4a035c0688065272236542868d1d0ed6360a6cac0d901ae034431282050b6607046ca5391811634940cd818301b2035c31293910b66022c032850d1a3a37fc97d8dc6a723383c6ec92fb84724c1a692c67f271206740cd81e50306019468b8d211a621a5c68c8089047202fc344868d0f121de4338871b272209d46928d290ac24bec69b4d2581b2035c06880cb00ca189c31283e51a4e00d41928333040a349428693cd86fe0dba9c8c1e5033a34c434b819b1a4219fc68b8d19047234440c18065011202fc34787630e0a1a343bc871b0d121e2433892fb1a6e18fc18982f2a5f7036406b80650c4a16cc9c8850d1a4e34d41c592faa723036406b86250a4a16ca33fc1e503364f34690823d1a2219fc2ee85d103ce0a849c480650c5e18ac18f831310b24e429e6c67f03064f3411e92c6a6134ad46aa52c780ca1a7c3a286c903de004400292c68d3f019433c869f26114f3e20b92aca6274c4c0f953cd8336060c032937d1aae01d49e5c6750ef24f1e35881a89607189c3148b4f05be2c0a446c7630e0921960c181a68cff19fc9c4819b03ca0194317862b0c523444690823d063e0c4c9c8886505ce22329c8c1e51a22066c6908313033a34c434b818301ae18a436e8d19040e4e445b946978826349a33fc19b00ca09e49be80750ce219cc3c4878b0d121a5c33f823103360674704818300ca4f1c67c80e9023e11bc6ff53c9881e02fa9e3c19b033a38240c180d900ca4dec66d8085017e103c204841319be3802396c017017e1cb432a46d58e8a1b529e2cd4d055e3762390c7090e414f0e9c793c1a51a4e0a997d32f017d4efe9a881a6a5ff070497f53bd80ba4d929ddc065012a01dc9dcd33f0d014ede078811c84130abc10453b581120822374c78d0dd14ece94b80f703014ec62d78d6ea75f1e4c9d6c78d0df14eae0328187034e04749d4cde90d614e9e3b186d2a74b4e3c9d1c259251d4e86313862b094e12c421684c28d0b1b543a28684a73f1dfc387539d85be4d2a9cdc787271d4e6616c831ea72f1d1432f539183ca18949c85395870a4abe05f92af00ed4e4e00e804f030205b29c8c0d9033a34c431f873b8b5e34da335c66b0e754e3e2f6860e8eff1e043bf538d8d2202fa9c5cd4103ca34829c4c6250c4e282a39cc78d0e7149b612c826e971b189c312862917191b36366926d04a52dbe312862916de18949c482db05ce2f429c4c62516be0b7c58c5387a63a4e1628685a8a707096413653819c021044707537f8a7a49020f2c19903c94dee04786270c524dea9bec08f0c4e18a401d803d19b633e49bdc0f702e205b29bcc25f05ce0ad29bbc625048e4dd620e85ae8f1f1e443c792908def096415a86f70f221dec30753739a7a15846a352a5818a4a929b8c41d01b94dbe11782311b2d4c6e21184aca603019c6e88dc7263606549805361a6c20c3a9b6c4131b494dae12393698c4a16ba9b3c0f7259d4d960e081daa6bf18a49af53638c520a9c1528306a6c303642d7535f861e0a8c185535d9ac6061c694534b84b24d2a32ec1831aaa06140c38d3d03ca34622d1c65d00d21a3c36380bf0b4607d29a9c7890d994bce3c3860e99a34d4c6688cd6a533068c258465b80d208d405f868d0cb61b1431281b9263a4a6428689c125e5337e66f803b012d4d6e03492b503e614646e35359a6264ad29abc7790d894d5608e8d18a6a7086410a8d74a6a31ac499fc7790ce9194e034933e85130c2411a88310c524d449a98653033e07941448d3b060e354c1888185026a327403292daa6a702246cb53478ac236a2329c8311b2e20c468b934700ce0c249a882350c5202246a98187017e1a2432986ad26a609d41838311034d4d4e0338089030e4c449a8c4151b494d3e03380bf262a04929a3c0e701e24d1a9a6c62708de12c46d9534b84da49fc15a53498f221bda9a3d2cf1a754d1606c830e99bf189c312809107c2337c1f58e24979b18945e6859517a14d0e1369341a51a183a668c21319a14cfe01e80748dd31ba4136533d8f1619fa99dc27525694ce669d85191a894cde916874aa5831714960874aa66b022403481b9263a082c999c6c30f161b3a989d3130d894cc6034931ca65f1a243c4867ca65b023402780aaa57f106495f532b8822105471046658e4202fc33286928cc31b0436486530cc219c438f92faa6531a3405f5327817e1a2434686530cb619c438d92fba5f601e2992c0bf06de1a34991c7790e354c8636487450e3d4c7e034806b1b494c760dc81f0a57f02343138625257d4b2e317862b0c5217742e8829f25953476196846f06e933a631384b083cb023c0f2483190620c246748d1ca637039c07892cf1a794c660789310a61301d4001811ca5fb014c92a52f7812a094c33f86df8f161b7a951c09108320372674d2e5048601c431486270c4a0a1c18781fd0196)) (q (ReplayFast.packedGroup 6 0x1cd2381c2af0026055a08cc0d901ae18942d7811885eb0e2c107c065264d04663818d6f00ca0464107870310622f346ab8de503064e246aa856110ca02fc34687790e361c1417a8d388e0b219406c80cb00ca189c312859f1ac60f946af832506660dbc1bf8d5a85eb0abc3818119041e37940c18065017e1a3c3b1870505ea09d4317862d0c524e446a882230426296a581c46f269d1c0e10780d901ae032c31786270c5618b431285af10620c7c5e68d3f0e060c4c7078dbf1bba2c0c01a81c107ca088c700856112f92c0e10781191a8237940c180d701a201940fe8275051637fc690841526311c0e10780d90c4a035c2d788310c5618bc18f8d3f179a046431686291b422f446a68dd919a6088c0e0820f02324f146a6818301ae034403281fd1bee09d414582f11a6e2c0c3814bd1823237940c1806517a1368608c8de5030601947078bd18dba18942c8859b17a134fe06c862501ae16bc1288da11a7e383a6d0c2510c5226b412880d90c4a035c2d781191a7e4f126a9d32b1c6610347204cdf8d1202fa669c313055e29425e6c22f046636fa107c0d901ae18942d7820e971f379469e81b916dd2dce2098d448513104c6ff420f8512067c10785938b2608fc1208d9c8b2736e411e8e0e841f0a240cf8593041e383c72c8dd902323534043818300ca4ab434bc0bf0d161e2c35285a1855e0552107c289033e164c08c85a11b6638246a58dd1055e083c20a8e2a841f37440dc81191a96021c0c180d9019601943138625017e1a2c346878b0ef21b3c38d820f0ac238ec1f28e2b064a0ccc28c93cd1c2d1686144819f0c5e189c315831f0b421a5c5b98d531b3a18fc5c74b7396e618ac317819f063e189c9e8863f1aaa2e3e1898bc296e7105c0c18065010e02fc34687790d8a18ac317819f063e2dbc0f7851904ea37fc33a808725991a5e08c8d3c8b4318ac3178289033e0c7c20b8119030602242d08d3b1a8234e40dc83131799168620b818300ca021c05f868d0ef21b14345878b0e521a9434487890cfa0a240cf80d90196189c31285a107ca1a5c1998425257e2e3c5b98cde971f021c6d08cd30082025a5b9c0650e77146498e46978b260a2431584c1033e105c0c18065010e02fc34487890e6218a434b863f055e2e5234bce031bfe0e1421445a1810e105c0c186971c0215842d046978c4e18a431f82af171d0a262c982890232060c0328d0d1a2e34c4043873b0d2e4da469b823f16de14646934b6fa56207c22d0c3c90026054a2c9c2890342068c69085dd0ba20a8433a82890342345c39d81a31a4208f42ee85d1054201942c981f10e76046468680871a42060c317862b063e2dbc9b48d370b422f3239dc1b91a31164e03282890342068c69081191a1a021c2ee85d10542060c06c80d70c5e18ac31286c90e8a1a4418f8b6f0b261cea432c4151abd0a261448865259608f413c8b73023234e2965d2cb0512355a984c0d70b5d4b3620b8bcd847e019405f868d0ef21b140f8858d0a1a2f32965c289259635ac43281191a72021c0c180d901ae18949d884170cb63552965c1a31aad361e3c687710b89349616f899896e7060c03293b70d3a1d8c363930896071de434d93b690cb0a246a946758c4e18a458182db05c62e3a2cbc6270c522c4c5e182e716d10a265b98d250b2e045c06c80d70c4a4b2c2d782888b2f019443286b10d661de43b186750d8a1a3c03a80050002060c06c80d700ca189411880bf03e2165c2d792cc9aeb01946ba4b7383062dcc33f8b73023234940c180651a7636749db869b0ef21c0c6cb8239055e0bc25b9c1170bba17441508d251b0e046469d8d9d1b2e0abc317862b0c520c7c5b78b7326d2163c6dc536981b2035c9b4537da67e1b826c3c62f0c560c7c9be4d25862234949be8d8680f74c0c03d53d380ca4f2c03b53d1837236fa9bec1190c5209d418382791a8203c408b81a50306019431381a90d621de433a869b1b1e047c253937d1c0612cc70384651bfd4df61c28dfe9b1f019403d4d87862218a46928275060e04640c18d3b1b3a021c07882db02a21a943c586af0351349608c818300ca349469d8087276e1a743b1868f1b0e4dbc05f4d87a6da36cc0d183131b3934960c1867f84624b1a08ccd25033a036406b86250cfe1c5c6c381188e2f18ac04480850116335c6e58dc7257e11bc26088b08233066c0c18065023236fc6c78717017d363e06c80d70c4a09042d78dd88e2f35540cd87171b7d046608c8d250336060c0328d8f00064df408e8239262d363e11781830ed70194982467f833a066c0c180651c1235ac6e88089047219fc05f87178d121e24356831310c919fe0ce80d901ae189471584150b5e396208ccd250cfe06740cd818301b2035c06880cb00ca189c31282750ed636cc7048dd1011208e49c88d8f007e06d498380750ce21e2438b86511b2a38ec1f28e2b006a0c941998205002e385c286811906fe0dc26cac40d1c551dae33f876b1b2a365a9bdc2330db9365633f936d033636749c4818301b2035c0328625011208e405f868d0ef21c6c6ca8da90ac216bc6dc4cf5807600f4669937b19e94bee0328041072e01da6cac67f26da349406c80cb00ca189c31283e51b4a0c94199846f06da0dfc6d0476b81b2035c312876b1b0f105c2d792ac9aeb00fc03a476b9aea) (q (ReplayFast.packedGroup 6 0x19d42cb42f582aa36fc6e3841327c64fac6e8415582aa0bd42d0c3090c4e1894507858f14150bd63128155048e356c08c8629061e0bd411785a126ea09d40438dad052a4fbc6959421283a03c40c68b028b430bd4117811902aa18a4123830f04ea356c04380650c4a4ad436487450d2202fc0c8941d0b5d0bd66ad815526ee37320aac08700ca378c5e680bf0d161e2c352815505ea37fc6f185a085eb055417a8d5b1bc6021c0328bcd017e1a2c3c587290d121e2433e86971c06383c69f8e01257e4f7466d469782aa378c0438065179a1a5a0aacdbd1b8e1cec0aa8dbf05ea0464317862b18b636e633a831f0b2d316e313828b0962385a39dcd5b1b9a378c0438065179a02fc345878b0e5210646e58593865a0f1a17acd5b1bc6021c0328155179a02fc345878b0d4a189412285930b42380c20e85b30a1a14946ff82f51c19168604385a08b2709143128dcd083a16cc28685251b8e0bd46ea41559bc6021c0328dc30b2602fc344868b0f121e2c33886a502aa1cec62d8dfe98bb4d1c6dc4c5b9bc6021c15781571717000c6bf473b9b8e05566f1808700ca370c2c980bf0d1a1de4362868b0f161a945c58155055e367439d8e0e82ab021c0aa4b8b8ba2370c2ec85370c4e189462d8d971b8617442ec85371bc6021c0328593017e1a343bc86c50c4e18a46ec935b0a322e2c1738c5c9b87356c6f180870c4a370ca1092ad045e4b2c9858d9ca597021c0328696a55b378c6e18dc69bc7063c0c28d569b87370c6f1822f010e019405f868b0f161a9495685a11b394ab634687790d8a10740328e2b8c4a4e1a6f1cd5b0c4e18a4a148e029b87021c03286271bc610749568dbf031e02fc980868b06fe1e2c6e186a50e5212aca0383c71b95378e6e68d5b9ab6101c205940d27c238ca6adcde31ab616e47194de39ab6046431492cb048e0c3c71582871bc538ae9b581190c52091c1878275010e01942118da51c5608c40c880bf26b2371a965cd5b010e019496593ef179a108c21094151c4237fc6e380bf0d161e2c35287290e060f1a965cd5b0232189c9c2941b1ab64e14043862525963674118930b1b7d4b2e04380651ab608cc05f868b0f161a949c286250b524ec4157815700224b2c6d253b19ab6371a9c2c08700ca189406d8423282a36946ff823d017e1a343bc86c527223694032931d1b8d4c2e0dc8defa59616a26add30b1ab616e41844d5b9ab60464313941b261637ba9b4c6711b1d4c2e6ad8625259a356c9f781190c4e506c1c2808700ca4c2c117807aa6174c2c11982311b394c2e6ad83852603021c3128d97270a502a6adcd5b28464ec46ad88311bdf36841c2808700ca02fc344868b0f121e2c33886a51bde4c0415793f6a603021c032936902ad37be2dc8dd89ab74ec406d81190c52108c6ad941527fa4c2a6adc42108464ec406d83850232019431493c5061e09d41438295260208bc1c2808700ca02fc34687790e361a6ca0c8def2812356a980cdd11b963464196930108de1a84a09c72106d94f1621080db010e019431294270842036c04380650c4a504c6df53b1a7624f14a11c18f27ed4f169d893d9070a4f142dc8db8a78b021c03280bf0d161e2c35286890f1219c40a7940b00f214640018e0f278a055a9ecc593046a0c229d8c0db070a046403286250c52108c9ec80b9032250546d9830f04ea4ec46e853d9a6de508c08c80db0c52509418782750842021c03280bf0d1a1de4362940927b236a2a04c08700ca02fc34687790e365022a11c0db070a021c3128d970462508aa14c2af136950961c294292849504e1199412a853108406d808700ca1894a13c22f2827504c05f542581b6021c3128dbf1b2e08cca11d3912815508620e8e24a83f02fca07868aa83b108c20e8e44a83712c4a0a53a9a75206b269fc32d1a7d50661b68013065a0494694541788de047aa04c625281150560c781911c11504e9c8868d0ef21c6c345878b0d4a4f349e894071c014c4e98980bea82308dc95a540f8f161ca21f0c09107c150362048e2aa817019405f86890f1219c403c800516dd316e6ce8e0f0a3231742c78c5aa8134e449e653ff80ca4ffaa03c18f010e004c1968157055e372aa02d36b1c1d500e05f9315023d500605f86890d1a1e243bc86710e364ffe03b800706d94ab631292aca7fb0a5418753fb8c4e18949fcc09107c94fde2dc8e0ea7eb0e4421453ef8c4a4fba965c06525954fce1c483851c7212cc71b53f188464fbe12285aea7db106c2118e4ca7d702443138625083e0f941998119095a0f8416c814f0c5e18ac6e38dc3080e0dfc6e692bf085e05f46aa831f27d30c4c49953e7883612cc25653e584f24b1a9f1c40d1b954f86313811927bf108c25853dd842a4f6a995d32b07c9383e1848e0ea7b700ec04c53d980ca4ad29ebd33f0da14f5620682f4a79b1014032832d27994f4603293cd870a0dba9d8d2b50cc24e4628685aaa6e74e145b75369800601da995c02901b94aee10992baa64f10842d752cd848e16ba965c50d16dd4ab611685ae9cb339642378d369c2f189c6df8d191ba23764237863f187d37de34980be9b43334c6df823b1c1d35ee1c280769abf019408f4d5b88de34a26a8d38926e6353269fc5610791348616d81a699a708e46bd4bd19a8601041bf807690cb09d40fe4705a67e) (ReplayFast.packedGroup 6 0xc3c188827527be16863138629011e04640b780e703ca01e42d093ab032a35aa2d0cd11031634c205bc1551a7605546a380790512046431286291baa34f4123830f04ea02dc36485af0b561d1420e850d0e3e35249e68d4480f30a242d080790d2220c203cc5a10122046431386250c5201e40b7803307ca036c201842127b21b0203cc5a1051205540328d3b1a8a08c403c8309082a14645c745a18512168432dc1190c52090c1878287061618bc31583228b434dbc2d082892712196c2c883088cb71684201936b051116862d080890116372a2d0d3890512168436082470612019405f86890f1219c467b85610cb636a2360c6270c52023c08c816f01ce0794144806506160c3c18882751b86022405f86890d1a1e243bc86ad0d36069c08e8d108b430a2416c81551a8e34ec2d08403082250122d0c1551a8e022c144811900ca18a405f868d1baa34f43bc82470d8a4cec187428982aa046403286270c4a18a41448d412716023c0f2816f0066039c2d08e0107ca37fc20184210832107c6df8da11c1e3824044819518ba02fa2d0c15505124e2c6a086270c52023c08c816f01ce00940189389011616846ce8dbf179a158470782450cea168c0ca8e0908464fba2d1c0650b4602fa33ac40d1bfd168e032868d0ef21a6c432811c8b430554144938b0b42061c6ab45a1851205546a086270c52023c08c816f01ee33e432986710f121a24118808b00ca02fc201840f0ce90a260aa81190c4e0a242d08bcd0d22168c31286270122055408c86290d8238cc6a2816f00660f9420c85b91c491b06312862701220464032862917a21b040b7803301ce03dc1f284030832107c62d8c5d017e022468c87171ba13176032868d0ef21a6c2dc8d2b282e391262dc0651bb2342c7268089007a4e52360c155023201943138d0d1bca353420a80bf0d1a1de438d86c127f60c941998d4306fe0db423784b11a952f460aa806503ca37946a68415017e1a243c486710d824fec1998bd08d8305546a6841926191a4621093ee8b43189c1448155023216842d1d2e30d21168611981550b4235146d281e51af51686144823300f218943138091023217742e886290b4207940b782a100660f942d18419083e34ac6d68e4d1c8a09e431f846f16891686119807902aa01946a68d3b267210545c740798c4a055408c806508424fec0198333252e350c6a28d3b1a7a01041bf80790ce21e24360938685134e241448dd503ca31742d08e21051237543138629011e04640b780f719a61684032808b18b602fc201840f08224aca62dd38918b615846e34c5b8d121e24338806525d5168614493891baa079462e8dd50c4e18a4047811902de03dc6698d5300ca168462d8dcb1a02022401e80bf0d121e243388077070a4fcc6de84ac98b7189c08c84b119a6019404580bf0d121e2435686712712189c314808f023205bc07b841b18b615846b7873b8626069a2d0cdd50c4e18a4047811902de039c0f28d53271201942d0808b017e1a343bc869b0e7633b42b08e59023d33b603294171ba11cee39d8d368b4301946e58d291c760224237940285130a249f7828919fe0a2408c862709620a24676823300ca16846cb8cf51b6602249b693048b430a242d08ced03ca08cc6bdd3e51a4d33b611981550232189c6a38d3b0962055469e81b9011618943488d4b16e637ba2d0c28927de0a242d081e519fe08cc6768da927ca34a267fc1550232189c258869099db0cb4206808b0466189c314808f023205bc07381e500ca02fc344868b0d1a1e243c587790ce2195434d86c519ee33b468b934d023d33b63138629011e04640b780f701ce079403281b9002e00f46768279256933de3138629011e04640b780f719ee194c6cb45a1851205546a393ef0232189c25881551a7634f40dc840d011608cc03286250d224dca144c155023201943138629019e035406d840308461a4470681e502de00c407380f7179a0a247108d2719fe022c05f86890d1a1e243bc86710d36194c08e88651b490a2631480db019e189c08c8e0d02de00c45e680f702aa108c348841d01aa16840ff850d0a4a0a247248dcd1c6e02249ea4c5b80ca33dc6e6803d1af5168631480cf0c4e0464706816f01ee039c0f2815508461a4420e840300ca08cc62d8089017e1a243c486711c2e16846d486531a01385e6d686531a051686201823302aa108c34880db0b4138360aa84230d22107420180db1a8e35246a282330b41378e34780be9bab05546a84dc39a324eac6aa4dbda712106c9f6841f1c6e15846e64d5b84f24c4262dc40300ca372c6cb8d19011609e405f931526a90a261c2840300ca0a246e58d01011200f495745a38c52033c313811902de039c0f293890bba17441508c5b083e168c62ec1931a6e34a439dc5611a31168e6698403271201942d1873b011202fc34687790d36317403285191a6e09e408e45a38ba2176429b840300ca0a247208da91b9634a40dc80890b45316e0f28cd3070a100c0aa80650d22385c04480bf0d121e24581c7310851168e13c85a316b91cee6ec85191b2d1a5e97086708d23064c0cb8d3103ca352a2d0c62527220a26032808b0cca4f320aac2890b420a240aa840326d50bd61898b688513055420181190c4e0bd414486758962382217ac2f5055e18a431389b48b2f)))) (q (q (ReplayFast.packedGroup 6 0x5e33180168cbf197c00b46598cb2005a32ac655002d1946328801680eb019403a4c8580d2504262ec0f100ce4bba0a8c18502a1188e2f3862298b7179c92c43dd81220f72059c08d016502be04680ae8a0b17a428241fd80e207f21efc09107bd0f8e04883e28aeb18942ba420580e20812100c071040107fe03881fe840701c410142c38c520b0a30dc5e70c35124e31384928af318942bc44958c4e125224bc627092d12463138490825b01bc09640ad811a02b2055c08d015502c604680b08a0717a4281450b8bd2142a283c5e90a0d14262f485088aef18942bb457b8c4a15ea2b9c6250ae5020603680808c3b179c30e46218bce188230fc5e70c3d0b2631482c8858318a41604bbd811e48aa0b4c08f02d1059e047816682db023c0b64bb981c64bf25c6c079198d2e2603c8cbe96e701e465d4b6980f232da4e0c079196521ce03c8cae90cb01e4655477180f2327a3a1c07919391cbe03c8c988e5301e464a471b80f23232383c07919111c0e03c8c848df301e464846df80f2329a36cc07919851b3e12393708d9b1b3410546c98b0618f203ad3bf00e91b1610881da82a3021c07581508d83138401b46a987e610ea352c64f0c791a8e3b686d88d3b161c111469b84660c4c12946938dbe1b3a347c18f00d209e49db468996d21a243c486ad04a206b2346d3a70d510c863a2870686370c8431a831a8cbb1c24397465b8f121a8a05fd2b103e902de05f8ddd016e02fc2ee85d103ca0a74315862f0d81165e0428219008a02520b7c017272e1b2205fc0b7029e01e42cb8bcd02de4e2c6538e011aae019c0c3813b011633e407481411c0e02fc0ce8e090d3a1be205fc0b7029e4e2c6ab8e01011601e4653865d030e019c5e68071011e18bc96881810cb6037c701808124960ddc3948dfb1bfe02fc194846528261a4a0b7c59700e218ac317831f016e079403c816f1966358c694813b0626050471c868d033a38ec25f846117711a3671c81e51a52340407480791966019c32e8d6326ba18bc9688181034e037c35880810ef21a6c08f8461274238ea0b7c597179a02dc362813b02821a34033819302de067434e870319de35a46b580e908c21a3a34ec40f1b2905be05b862f179a1b14346819300ce1974038808f0c4e18a4968816f0302039c06f80810e521c6c3a1868f823e1a743b1868f0d491d0e6b48461274235aa394c071080603741228d528e372f3434687038326019c2c9c08b0b251a360458bcd016e0794978868d081a349a362c08b03ca01e46468c9500ce064c18986c5033a32fc20792da8d8b01e40f28c8d00ce022c31381a70d661d8c34780bf0806103c2588cbe8b2f02dc0f2814f00f21b149c58ca71c02197409d81410b2d1be623094028b2f381c6ab8cf91b3a08c403c8ca7030e165c32d8e03249611646fd465b81164b5c32d46c5816e07945de46a5811602fa346c1e51a2206242c9468b81d2047233ac07919451976028808f0c5e189c31493928b2f019c0348d16816f02dc6a38d45081a37946a08d39031235140358d3d0472164e05f86890f121ab439d42b1806a0d7a05bc0b71c02379433a8d57030a2f346ff806b017e1a2c3c587290b2502de315862f063e02dc6b18dcb06260abc43240b78c5618bc18f80b70b2e0ac22d0c1c103c1165e1578865171a15841898d6e85eb07040ef42b1979a37646aa83130822063c6f28dc700d64b6a144c0c5019212c205bc0b70c4a09149ba80b7048a18ac317831f05ea063c5e68de50c4a4fbc064842313821684144804f0cba1a2c346878b0ef21a9438d87030b560a24038850d0a4a0ac41bb808085630ac41b78e250b7638ba158c40d080a3892144c62b098218a40358dc7055e21ca05bc0b705120ac46a84289816e350469d82331a72351c045818900d2352c5b980bf0d121e243568313035a34e205bc5971c02021c6ab8185016e4e046ee8d9d00d208c405f868b0f161b3c7078079194e1b140718dbf046201e4653862f037215841058211042a336c144932c8d8b383c2dc8e02816f367415880b6893f01b402980808563108c312930919d102de6ab8185010e382420780b7083a01a411880bf0d1a1de43628dbf046201a471540b79aae061404380690462382420780bf0d1e1d8c3a1858b0c56189c31484c1016e2e2462c849f0bee190c3c9878d0df21dc415882b304b22b9a158c563056211142e24bd180f24c3a5dec5dd0ba20a84315862f1b712e3e06c930896d3102405f48658c4e18a45b445978c5618bc18f82f50c5618bc18f85dd0ba221942cb8a55826a0a824e0c62f0c5a089c0be89c1055e189c3148b6914aa0c4c10a8ccc9383189c6aa8313126d0bd603c86270c52327c64a82af05e9219631785dd0ba218ac14d86c1863a165a32ec65b2792391232dc405017d168631584c10c4e35541898bbc87cb12042614289827605ea0aac41b01b902669978098823324541718924816f189c31586250982315203cc2890cb60a2408c86270c4a18a405b809100f205bc01983e501b6107c185830f062209d42d0407982aa34f40aa8d3b016e351403c80bb01720a249c480650bb2174432e83090a6e4ce44e0897b263a4b9433092bf070a352232ec2890c4a091c99340b7816e079414486c1061201e49c4865d0ac24d72360c2890232189c31482470616) (ReplayFast.packedGroup 6 0x1bbc3c38610a84317a42c2863ca83b1d44376541b84ae09baa0cc08d011e05faa0bc2e70de950566a48576a827033c0658091011e12bc24a5411a8161ebaa06c4c909d5502e16993f2a81302341105407803600b40ed451f8a3e17923abc7570df938ce2068e32a80b006c01681e08ccf199c3ca540384fe19b43c353f7887e0ff23bbc03b0eed4fce046808f02f94fb63ac8794a7d74b1408e53e380b602ba9f0c089045e4e329eec1c103fd4f6e98482d501594f5e03481b30ca14f56208832d0a320dd29e8c51906e54f260789372a78b022c2078726a77f08f40cb9328a77717d432153b79f4e010c7fd478f8f1e1dea9d8c54309e24eae91f860e89df132427748a7868a229a9d3c6690f054e866ff836ca72f101c1c28dff06e51a1610a8684a72b08bc1188f868d0b025434293b4a72715841e45391831a03c40ab538b8afe15d29c3c24303f94e1607480f11e894e0632a8672a6e7019ca01537180c24dbe27f81e0a6db018401b536b89ba4d7630285e4a6b7032406385aea6b30b442c380a1044d1a4e11782530d264ed29aac22f036a084c105534d882a143c1b7534b833203f40965317830e4c5c091534785b20b0299dc30b057e355a8b7c2070b1e45ba99cc2f704c20b0294ac2e725294cd60548180a65f12fc260848108754cb64ca8543131d188e2418622a643131c275531d890612fa98ac64b0c794c4e2c78642a61f108c2d8530d81c210f2985c2a70c3d1d7e27483618e9e1d7a1abc35700420d82984c0e1015d4c1e02d83ed26030ccc1ac52fd8c36174c28252f78bc21422978c2df056d4bbe054816102fd4bae2c58640a5cb095c171827ea5af163c2b452d187aa1242965c16109254ad626c8036a56717b430852ad8efa184293dc5e90d9149c626c84d7006d49be166863ca4bb4e7c18a5259827e05ea92bc2590571495604580892495493e3bf875ea49713242b542bb84be0b9c15d522b80d21c7c99192bd001b4ca400681f09cb3022c20887269c9b00740ed4e45a4f60b4c06e808d02f91dbe28e87550edd34f60d38d3d0129390602d80ac9c770f849fc8333080138e602e81e09c6f4cf438c4e33865a0e2c7004e2f80ce11bc3bc9267024938ae0218067012a1a2c710cd130cf90bc6119831305e1385e2f481e09c1b136c2b94e0984660c4c703d38d06420bc2701c04106fe38061b78dff8d2e01da6fdc04f015937be0cc80fd02cd37762c383fe9bb303240638ced09b616ba6eac4810979373604a8d3d0351371e02a924e80eb0c4c0c480749b87064c13c811c9b7f011c04a4dbd8afa34da6dcc053077202020b7c16f03e136ce1d98c8c9b5b00fc03b46c189c61b026d4c6bf0cbd369619a83589b43106c1da843e9b3b06cc6ba8d97a58607ba6cac4090e4d35ee037819f01b935be01d83911ad701dc6b4d3b9012d358e2bf85789abf13542814d5786160c341678d509aab08ec9944d53855e063c0ab4d5184c249aa6a6c2fb01b9352e0d18d38993306d41058c9903a935262d885af1a8f136c2bc4d45864e0db26a1c0f502591b3e0cf806f0d9d35060d48d3f812e34f699e86ae9a77108c6764d39848e497269bc4d50af134c626d85329a570e6c9e58d8e9a5309641594d27a70649fc1594d1d81c6495268bc03b1afd344624b84b09a1b087c10e863c9a1714342ad4d01863218f267fc2750551043e9a5810e99f311bc0924cf789ce075267ac4b3087d2f161288bc499df49c40ed4ced848e16c266fc02703b5336e99f807699a7198c3734ccd8a26331e193836e844b16041114221844a18ec1104cc3848e0c2a65fc57f0c7932ee27f835c8b8b1d042e24cb781e20614340867d0d0637a432d86b3023a055c0d3827505560c441824cb3812a327664e8680995f4cfc6c74cab81c20fcc05746cd8112084c0da86cc994f4f5c03b43378e220c5219ac337066a1792651cd7f258a317264fc2470619327699f8d7e99331af43684c95808a08645b74c9184221a6a646c6190ab52236990836e8da71b4c44682f08b4701c42d1400981160022366c22f0d993226010925696df021497b4099810a02623c8c06916dd1e3603493128def17cc37b478b81164f52330c06b0cc11e260c3930684130224104471789321c5a3c0c08b1a7d1de62078d1c8eef02149dd47758a7249ba345c1870d151dce0c38d5e8cff061c33f476d880e4f423b1c08527b51d8611b93348eb701740ed439987360e6203bc06500ed07be03481ee841702241054153810e054a0abc08702ad0dc6035837086df01ac1b74095810a02521b6c06b06d90dd6035837486e701ac1b941f580d207d20f8c06903e107ce03481f2824b019c092411f80ce047a090c0670241048e0338122823b019c08e43c781160f1a04bc085012d026e042809a8793022c1e4420d811208323acc7810ee51cfe3c0873e8e471e0439146f38f021bca3a7c7810e9d1b5e3c686d68cb31de432c47498ef21d6235ec7790d791c9e3c48cde8ca31e2432847138f121c9a388c7130e211bfe38986fe8ddf1c4c37746db8e261b6a3a0c7490e811d5e3b687608eab1db43ab47258eda1c923a8c76d0ea1198e3c886628e8f1e443ad47458f221d52384c7090e8d1cde38487368d7f1d1435f46b38ec61aca32ac78b0ca91aee3c586ba8b8b1ddc2e2476f8eea1712331c76f0b89)) (q (ReplayFast.packedGroup 6 0x11c783c21501313ab664e80bf00da3ab476ac13f1e0d3ab605f87ff193a4044896837700e201bc03684b5217a0de409f86751dbe3a6c6508efd1d7a409c31e94c71d5a03c4118837900da3bf41bb8f0100e23b7c7848cbb1daa06cc0378e9b030e101c9b9836b0f21456695d8770a17b327403690bd017d44de0b08261058544b60368383217b04fc7815011993a02fc036813f1dfd32763ff80bf2022327280ec0d501860fa421d501186fe0e4419f901d0966404280ec13f299d327603c87ff017e0ddc038806f00c600a400c8c9d096612d480e813f226e0d7481385e90c7a531c46891a920de42f48a4838b010e03c48dc8cbb225e00fc0d98d750ce2344c32883630ee523461bb806f070a0e7483691af030e32ec468912ca26f529c8cf5135a84649b2813c02900320d742c18358a03b04fc877838521d9405e87e838521fd327664e9011827e46b264ec377070a404464e813f23453e9621d85830ab93276014801906b20fcc09f8c9d1f49404609f91b6a0130ddc2ae50058efa4a2ca0d4fe580e2456ca5091589fc744dc1cd91349d033a041cd839d240d3a068ff839f240502fe05f806d1d0a3a04806839d202652a40378fcf06ee3f740c38cbb11a23f82746d4a906ee3a2e014801906b13a0603680bf202201bc3cec70708e30ddca4240bf86ee035406180bf070a0e2c1c484712046407c67a902688e31ffc1bb80bf06fe0e1403784710f3a3f448028fdf030e32ec7f188d1a79635d245bc6b303511e76037806d0e0f12cc0a24471a03a402423583e7202e103419683c70e5632ec99f8d751fc911ae06a80c308750cc60368071046239f2197c519047e4ca4991837500260cc4197934f04f609dc30686630ef509ae74583811d1102fe0368e7900da01c473e8e8d00de39dc6438e7f0e0e0ddc03180290032061c0a284770ffe12cc25a84831d1252a4a57840707060de41ae8cbb294a13d473d863d036609ac7488519047e11ac29b860529723a0413c879d017d09ae0368c8700de051438384b509663a24a548377295e529431e802900320d7427a83790706101c24184771cee39fc06a80d3004a11c41b5846b04d6113c2448d4888e3162c03680711cfa01bc73b80630f4622e4a6086f5117511ae46888b708d611c422e866b0c1909ae0368c870e0e148c2f2826b05460a0c74083130fcd537638e932324ca4ca4005811ea9b70df478d54d989a61412a6bc55d0ab6134c28454d5898e13a2a69c23d27c9534627f8e388a6b4a2c13945318a6a174c29854cfa35253361bf919e997700a400c8cbaa997003c1ba54c982ee02aaa63c025003205cc08a5169842a45a2a43c4ff290d327601d8c9d012d53162f68640a9870f542b954c184f208f498b54bf8b0e02a420054bd85be4a42a5dc32d078d4f260c693c884d70094013826b05960aa2a5cc0d301a20c5c18654b78dd21df29d1d3a30c2552d60e984f09e0301b4042808b0f4239a41f68f00a967529c77f54b180da3bfc1c18f08a95f01b474783831d09380600a80051c0152b6037806d1d520e0c74f54ab80da3b341c18ec2a91f0b3ca475289888a4a22a54d4a9070a0e4480154a980da3a141bc8e82a94f0e141c8919ca94b00a400c84fb06b907b66ba867103da1c9aa51c2cd0609380e1938e02a94301c4036838107363b92a4fd321293b5074136549b80de01b479d8ea708ca3c9aa4cc4650fed525e06a80d1095d3c4e037806d1d4e09e4789526f8c5249baa4ac5950c81524e3888796a923006401385830b0e078a99ac2d52669523e0b0817aa91b0dac3fb548b80e252262698532a90f006401381e0a90b0354061843ea907007c0fe53ff8cee1c741c293fe85e30624178548184621e42330c66103e14a160c6818f250951fe08180f902f551f6193837b06d951ee0d99479847e07c2a3bc36f017a07c266dc42919b61cd2a3ac4db0af551ce2d284db0a594ff612193fca8e30fb4a37c33307b951b611a9328a8d7122c9194685839207f2104c2af042a08240ab800300221a12104c6ab25f21b543418209000a0252a34c0ab28cf0b3c31e4685845e1a12a32c067032a4e32a31c33b0bc907d611b81f4a8c3017c1af545f81be0202a2ec1b90f21516e21984c0a8b30b540be818101ee48caa2bc14f078a12523a3c7470dcd4ce61659338a8ab01bc0368144a8a701c40ff802d01b951463be874d09d1513e31482cb0c7951362f7860ca4d31934934544b8b8609c2a24c345288f1324274528d8a86511c3a884eb0b7e170c307928d04e1511e376878304e2170430754458bda1832a21c63b02fa05ec02b80aea8830f541ff542789a6509a980c5050a060184980543f89aa15d23afc58f09921d7c2b2543d85aa161c0548226a8770d2c1a98036a8730b8c18a54378122351aa1ad1a71e160dfc8d854339dbe450c1bf9144a8631614113542da27e451c2b091508ed31d3c3b447b38f6650b2a17d16b042a3e9aa16d40b0f79509e2a785028f87024404784948f7300b40fe461f8906187a3d9d40b0f721ecca0587c2a2df10bc26147cfa45a190a3e3c0911b7a0234017801b22dd1f0e048808d005e006c3e387c30f9e1f2c6de916f8afe509a3e7c0cf019a032c2af830f0f9e16bc173916ea85716c42bd54298b16190a3d9d40b0f65509e1ff83fd085e0d72a12c26f2847) (q (ReplayFast.packedGroup 6 0x3bac118837908de3c743d194d128ca3b6c95e81b303de09d413c8f110eb639cc25d47a5905a126422f87a4905b01b424c806f1e4a3a7c23087a5897a22ba1cdc06f105a1e941cd8cd121191e967408fe5093201bc01391ff211e0e44204823123ca53447f184bd22161e943c4482d80de0e241c28e1721310e7e03c837701aa030c0378063004e21fc238839f06fe0e2c1c4882d1cc63f4c84290a329a2414c21d9047007e0fcc0c583691ed9398e03c8e17073d20b624c80d5018601c40378feb20be45548b28e6308de20b21cfc07910fe11c424c837701aa030c038806f1d5a456c7f4905b072a0e7c2308e6322a620b48af4ead80f221fc1bb80d5018601bc03180271d5a423c7e78395073e08c4840909329a210ec827904307ce00fc0c5908b1afe4f14338482d905a10ea756c23110fe01e40ca847109324b1c9f2827519a23ab2764d28f0c1d3ab68e784bf1ce7034c068864d06192e2e118872726e619c45c5432f865e4a8243fc07900da21fc792806f1c2e3a9243fc87f00f139b61c383931e2d21fe037806d10fe3a7c668c4610fed21fe22f87f6905b009c7938ce929a20fcc115882d10fe334431e487f8c9a094443f4e638c6a12fa70bc46f0fed09ae1358e17201e0e6c8064e1787120e1480d426b80da09ac742438d80da02fc3ba838d07023cda64ecc9d23ca0e7c8f34c9d872a0e5c903482786fe0e2c1c491f4817f0e2405f475b80de01b475284b788de22ba1c6c06d0eea3cf205fc3850716486203cc38d017e1ffc64e84b7098602fc3ff8c9d071a209c03c838906fe01c4037875b220246848429155030e19fc11893e504ea52e48e44cb386ee11aa431c03b196501e61bb837f0712218c25b80790985218e7938e1480f30e241bf807906ee0354061807100de018c31e8ce9210a455480e8231220210ec8f5818707ea10347d6886322e9209e05f87ff193a0e3425b8827098533fe11b9330904f0e3464e88270eb647940208d7f00de423c885818700e2456c06980d10cee1acc0d683110cfe0c4c13a830d239d209e64e806f00da209c0a54ce981aa030c7564827871a0e543ff80bf193a12dc1bb875b21fa01bc84081871c2201c48a980c301aa10ec03c867f04ea09e48e3882706220c5c0d6863d0d620fd499f8d171f55209e03891530462384406180d5087601e406980d100c60c1464f91e9104e18f480e83f523c23eac208917110c700ec7834827859a209c3e99171042a3eaa3adc0c306ee035421d87ff017e32741c684b700f23c9c1f8863d0eb6218c16a8b6f8fa609443f34863817e1ea6012801902291e7e10c8cb28eb7009400c82d3022912de1bb80d5018601c40378063004e1d6c1c2837f07160e243cf84b723e6485c850922129a210ec89c911d07e600fc0c383691f8112de32680d301a201bc25b9115213219fc13a8279061a475a3cfd163096e45823adc0710f3e1d6c8ae84b71fc91e7e8d591ad073612dc8d4475b84621d6c324864d0f3e442c67f867e8f3f0e7c3cf819327c91e7e3248819107e204a3adc06f211e42441cd84b721190e3664e87ff017e01bc03680270eb61dd43d48f251fca3c8c74f8f29071a3c5ca688ed70366130c32686491d86218c213879e90c7206440985b90de91ea60368775004e218c7998f3d06f2101c78e94d11db6130c038806d1dd606cc0378ea501a60344031864d0c923b240c382310f3e3c44186827503de4d5c99487a70f5216e4950479f8462061c0318279062607bc3cf92b090c701b43ba807100de0e047748ea308ca130c32686491d8e206440980630bda4e3c3bd922d0c82191420a83130f3e530241fc78f271d1d6e64e806f00da052c1bb80d501861d6c21d4823859a059a3cdcf2906f63c823adc7ff017e327476a879b10461d6a1b4c231036608641b4482781860064a644369813202541b4868126ae07c2411c06d197232b41bd8ca88eb71d6c25b886306ee01bc036806310463c947528ec91db63c740c3804d06fa3cf441f863d203a0fd47968e73081a22244138098907f01b406980d10c76535c15387e704a20c4c3e98f11059a0a9418248238eb6218c1bb806d10463b0c78b83931e5220fca6b924900da034c06882a7054a1f9c12883130fa6528c786483f80da161c1fa8e6d104e1f4a411c06f00da0deca4c8e9c8eb7218c0128019004e52443ad8e1724920b5408a479b817e1ffc64e8ed507e20ddc79388632492009400c879b059e04523cdc0bf0ffe327476a83e707e60fc41bb8f271046218c41f879a90c703540688ce8907f009c934875a8f370c443cd82d104551e6e41f806d00de018c3cd886311122dbc76b8e971d6e3b640c3888b081a4b4a5b7c04516dd222e0c381ac911301c40368231045e3b72431c06d00e201bc0318e6d1cc239bc72f9395030e103436e483f80da209c73182131ccd20e69a0941a90473cec4119248904f085410c8ed2904703540698029004a00641ae811505aa35246de886301a60344185806d104620e441f882705be163c78a486380da0944431888b1112081c2c78efa9e77034c0688629061602da793c029003217a41ae4ed586ee0354061806d004e3cec793949b07020e1c1bd8f351e7e3c7ca6884bf0c6618d4326887f08760fcc128822b10593ab61f8843a993b1ffc05f806d193a3ab42598ed4a023) (ReplayFast.packedGroup 6 0xf4074807100c6405c86f91191cc63df4042948721ae0d960d983651aea0d8c9c04e639cc6521c86b4e6380e2437c01e806303663a2c1f6911301160cb49c0865286cb06cc0428d750ce2344c97693d7023e0d9405c81f099bf113c2f248bb80f222e6084945483d3010c04280e9030e025c340867d1bd2196439381e902391aa606a80c30d5122be1f3843a904706543a0c46f023d1cf6014801907ce0d621cbc73d07220e5c901473da3c60e748f34341872e38420dec0790e7a06f4037904301d201c486e86530ce61aec99e803d06ee018c3a09109104643f41a0827721c5208e014801906b20fcc04b8f788e8301c486e8377005200642128391073a405c8878cbb06ba435427281b303aa084c871473d80f206f401e837700e201bc3a0873d030e416c8468391073a194c84090930ce619dc35d86b3035e01bc038905b0052006465d835d209e13940d9825103a91e9e329823126050cbe03c8109065d1e9699e80948f3b061c3d2478581a2030c012801902ea208c05547418e7a061c037818b212201e403681090f391cf60de8079007a1e92239c01919bd06f6036807900de3a7c07481bd1d86061c08f8de90d6201b40378e9f0747061c0d4427b81d24b5408f4277811206e432a41df8086025a0dec0790212515423b87ff090606f403c806d0ffe3b0c0378e9f030e03a40388ee500c606a43588de90d16370c13a8e731e1906f603c806d1dfe1ffc76181df115e32b44398377098218f424c83a3204e14e478b8079009601b40378e9f030e03a40388ee500c606a43588de90d1611141a0827704f611cc39e87411b0e1e140de86130f4e1962457c06d00de3a7c0c380e900e23b9406980d100c606a435886af1bd24b9c3458dc304ea3c3418b830505560af40a88eb08cd700640138d0d03b5077e3ff80790212077ca2a8483074701b47948549102507b6037814483bf01e4036806f0212051429c806d084a3bfc23b861907461c943c18613102501e61bb80d5018601e421f81ed03be01b43358eff1dfa0de4781466b83be07b433547a980da3b0476383791d8519ae33588ba86630de4774426b9ce20de4735407983da09ac03c833100da04fc73c470989321c22198c07903da01b475e4079915e07b40ef826b00f20ddc036818b066219d46508e7f1dfe3bf42098379064e3c0c45c8e631cd222740bb87a89cc701b403180851bee08dc77848b980da3bfc0378e9b08de104c06a80d30e420dd428685190b623c2a198c1ed04d601b4198813f1d09227625c863d01aa030c1fa843a866301e424c826b03be07b445c833106ee01bc036866b1d0639dc1be846f1d1e22743844e1780c608c46fb475b8826126406a80d300da1c841ba850d0a321d6c2d88f4099a301bc0368e9d06f23a8a468c38329b522e60ef81ed04d622e403c88ad066218f425c813f117701b4a548e88915b01bc03686270e3611bc45648b980da04fc64347098c661c2426048b58c264e9c2de489d80da179c30c86491e421b641a288b50d9222723adc0d5018618cc260843b0b061552250c37700de01b438d8c8b1d3a0de41be8ea31d5212e430c84a0866301bc036875b066204fc73b475b80da0df409f8e82866311bc209818b00da1d6c45d88b90c7218bc31d806d00c600640138619027e397419881db010a49a46f182a924ca09d409148bb8032009c10e81da8eb718ec1bb875b00da22e609f8e8e915f07b4135807100da3b7c09f8e7c90ff01b40388c9b0e861286384863c83db128402081ed04d601e443f818b0f4921fe7ee813f21d920b613c867e8f4b4f2c6bf475b8c32535a384c0d501863e92344c219012912860ef81ed233a09ac09f9002871b134c28141ed80f209ac0ef837f1c2e01bc835813f1f99077e1bb802900320d640f6826b027e077a1b4c06f00da062c0ca8e9483bf01e41c684a11c2e104c0378fd107e63d0c7e2818b00de01b473b803b07163f540388fc900c60064013823106d202647e3821109fe077a250c079071a104c037806d070a0e0c73b8e8f08de1a24036870909fe128473d4709810a022c72e83ed1d0d128603680711cfa06cc198806f1cee06540318df70e1212843c880d501a601b428685950b623a42344c38d070a07b41c1806d1d1e09ac30c9008871b01e41c6875b201a01b4742839d20260ddc7ee8e8d00de3f3c0368e850f4a065403186891eaa0fb480593c50ce232ec6ba8fe08d1301bc7e7806d1d0a1e940ca840900c6021401d868901311fe60d981ee8f4b01c41188fe88eb707b4335c13f04d5146e2ca851a8c2b19ac30944b78b2a0b8c9dd438d83da09ac03c8377027e00a400c8fdd071a0d621cfc0d1004a48cc1cdc2cf02d10e360368e8500de3f3c0ca83f31eaa00ec6a041ed865e07b41bb802900320d641f38ce900da19d4793826b00f21264a4284b90c7a531c24a87f8865f01b4037814283db01b403c837700e201bc031838d08260cbc781906f22920e2c0ca846f237232ec89790ef007e35fc33892e11a26048c3b9800b002607b41ba432f80f20e34209806d04d61264038806f070a0e0ca588edf1d363c040ca846f1d7a0e6c260861508ee018ca6088b9065e22ea1cdc06d00de12dc74d438da35201b477f88d121d909ae03c849900e201bc0368027073e09ac1cd882d08260e343d28f331d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc35d81d50426418a0f4c06f19a20dfc1c29082802f19bc320400d83665202004c079037a22ec0068363001207a400b8093084a0ddc0b7c02900320d6481383fc802f06f403c832f11760034004836303d2101c3d4807100da005c7738e65011601b40388eb9030e03a40b7888926e505be1bb806d00e23ae479380d501a603442378eed02de08cc77084af096a409c31e88a7062e0c2a0b7c18701d2034c068807100da018c1b39311035a09d41888313061a3b8200bc079037a22ec006800906c607a41bb80e900da018c1b28ec52956005c045832d19760dac75b8049036608c40b7436586ee0024014801911761ffc1ac8079037a0cbc006836303d2109481383fd080e1ea479380e900da0d942378231073e022c0438f2f1d6612d43c2863c873f061c07480631cc50d960c387a31ce5005e1bb840701d20354069806d00c63b14a55808b065a32ec75b80490366005c390865d27aa0dd41e48ecf0a1a157c2d94277a57a07c20f4c07100da018c1cf82771dd207a47634277873e010c038806d04ee3ae40c38d4084ef01b403181e91d8a08c41968277032a3b2c25987fe84ef018c0f48043010a03a4036836504ee3aea0f4c043010a03a40c381e9012d0e7e074837700e201b4031839f0d5239bc7308e65011610341968187046239c41b2439f80da3b1c0c3806d1e56022c0388ee901d2018c335436380120ddc0148019073e0d620f4c681267a37a41b2811f017a0d8c0f4439f8f3200241f683770e7a00340de807902120344036802508e23b1c730840729561c240ca818d1d963aac246839f030205a2384c04300da01c475c823100c6026410c94871d6d11c600483ed001a01e407481bd00e201b4031818708e23994335c2311cc51956246816888e3061c03c826b80863502004c00d117601e40de826b001211c43d0866b01d212cc32a804b1966061c03683eb0e12104c6a08e748e13061c074807100da35047328e771ce919560c3807100da3b8c78f82310ca919ae074837700e201b475c8231290a12cc76581950cab104c2379372801306f445d800d04d61e8403c80e9001219ac20680e900e201b403186551d723afc11881931ab519560c380e906ee01c403680630e123b8418982330ca91c260c380e901aa030c0318231262221fc2378cf51e2519ae038806d00c63b147738f0f030e08c4189865586ce06b2004c1bd1176003413587a100f203a4038806d00c600247628ee71e32061c193804b04620d9413b8ef480130cbc3d481bd1176003413587a100f203a406980d100da018c206832d0e1218d431c83170eb61e14004804b114e0c1413a866b0caa1a643458c5d1d551956038806d00c6195470b81b9036a3b4270bc07100da3b740d98ed2914f18e431a863b01860064166946880131034074807100da3b8c7608eaf030e08c4004475b8c761e84074837701aa030c038806d07fe10e4259875b1dc63c7c118846f1d8221fe0c393728eb718ec1ff80d1004a006401388a70eb60e7c15e849102ce177c16a87c183b614223adc10902f21f02384c1bd065e1ea445d800d04d61e8403c83771cf652143d487a100da12cc25c84830e12061c0ca8eca8e1339f431e832d081a0ddc0368e6b06fa1d6c76687091d951d6e038806d0eb621fc777475b865a1034036806303d2385c73a846f0eb539ae038806d00c63b8c76081e91cd539f603686370bd232a41ff88a69cf71034074837700e201b423884b3113a32f464d8e77832a11bc739c23126e51ea606980d126be02da3d0c0d500da00a404587a127f627023d0c7a90662022c1bb80d5018601b43d083eb1962227421f47a98662022c042837701aa030c0368c830e0639bc80e843f0f3f12e431e4331810a02240368e67010e022c061806d00321e149ed83eb1d6509ae00681bd00da1e7c1988085010e09ac3c28eb506f23aba198c1bd001a0cc403682310f52061c03c80e900c60d947398f1b1cee0c9c02582769ce706f42038e729cef01b477b43658d320d9497a479f80da00340de88bb01aa034c7398415080e104c2068f39196a2da479a8f2b0f3e12d42d7856f0c7939ce00681bd0f520cc4118818700f239cc1bc8e77035139e69da86d527c139de0c380e900da018c1b380891de539ce3d483310462061c074806d00c63c6c193804b0f324bd413b8ef69cc70d9c0d4479f80da03540688413095e3cd21b3c6b10d5a37a4393836586ce047a198c07100da0cc4771400d917606f403c837706fe398c006836500e21aa486d80e91ce50d9600681bd07160dfc03c803d00e20d9487090db1eee521c3cf90d086cb003473188bb037a01e473b837701d2035406186530ce2344c411836519ea3dfa1b2c6530ce64cf401e809501d20e2c01e806306ca0854869948721cd39de0068e63037a0dfc03c88bb01d20ddc739c0d50186194c3388d13104633d4881400d837a01e4031800d030e398c0de837f00f200f445d80e906ee01c4a4284b31ce64b5441186a922ad39ce45d84b3030e01e407481bd00e239cc8ab92d5104539ce45d84b3030e01e407481bd06ee01c4014801906b20f9c6a08f8b1f1a103419688230d3239c6a0783c69cc706f403c8e711cc500360c380e90ca608c4338933f1a264bb43b9836b06ce0032738c03d0f390d9604283649cc70ddc1bf83850716) (ReplayFast.packedGroup 6 0x3f360e98f7908b64a327e4c5df0a6d0d9e314803704ce0d9a7e3c1d30a863f162f68f7e9f830ccc1f14fab8a8615246004fa58bda17cc5af4f8d977e3e2e1288a889eff4e3c374d2410efa170c3744f7983a6150c9d894b51eef1704a4e4f6f80ae02aa7b6c1d312ed3da65458ee916993d9e12b94249ec717b47b14f6583a625d27b1c5f1187d312e2f785f118953cfe2f082c09e7748fc3064f398212506a786cf0d09dd3cd6130830105813b8e2cf8ee325724eea799c5e70c52098430185e49e5f09841644f2da756511a78dcee325723c6a795c1d312d93c9e2eb81fd0a6d3c7e31494669e37167c2fa86409e33095c6c392ac988b11ec6224f1588ee0f02789c5c70b9614b23a2c7450ef53c4626385ef26fd17f612b85fd0cc53c3e285850506aa4ad2786d41d04e53c2e2f0926a9e0f11ec23e8be49e03123c2f24efb8992095c2fc8ee70dda1b9c3a8866308a213ba77bc1d31daf3b5c9144ef38c221df43a6928b09de116c1394ef1a68e190a777c54728913bb623d8b408a7b17bc29e4eeb8b163ada774c1d31dcf095c1364c0b859e302a772c33928c5310623d8c409dc713342cf85649dc30b2c13082f705853b6e12b8eda9dbb10642604edb839a09b276cc41907bd14f629e860e866f0cdc3cb4ed784ae52da1b0c54506c13b5606493f89da749b41378257160d3b46309877d251649b4137825716113b3e1cc86109d9b4fe420c84009d9703641864ec78a8615146064ec585b63a1244bc009112d3b0e1718e849d83038c0404ebf84ae09c275dc34f297d3ad60148eb49d73179c324863c9d6f17e417186429d6b03549fc4eb386764fe2758c4250b793abe16f938f24fa34a2756c33b0666140a755c53f0a6a3a06740879497d311ec23e8be89d5311f45fc4ea78a7e5132752d2810c853a8e1a794269d43165429f92a09d3b52dc3094e9b8efa184a1c6c54d07193a663ae87678ece16f229ac5f529290e6629a877c86c313241b09448817f02fc1cc4e9785b220fa74ac547107d3a4e01081e08e131c240a54e918bce4c522b5d25724fe4e0a1b0c3610ad53a3e3c786109d1b0d3c2844e8b8b1e4a82744c6ef04dd3a1e80292289d0b49749144e8386aa07642844e818efe4e3a73ec595277539ee03393169cef4eb491348478012211a73ac543129939ce0a383af028539c692792d69cd71514a244e658a6e155a731c2e726f24ebc3214e618b2a505a555c5ed0be62aaa72fc53b293d082611982089c5f18a4a344e178bf24a52700c1a1025906f629e81bc8a3717d428d4dfb80d24efa64ec1951c5d19ae212866a88d7023423548d187162342413c827193936760c881569ab710549e84d418086025269cc2cf25dd1e0620687808ef301ac3bc47a7838e1e9a198c19d066119560ce86549a47067c9fe4cf58a764c82674c2e3250d33460d18c9e8d1703849ed416d80ce1a2a0b5c6270c5205b4019862502d603649fc819b016d22b6068806d10e6189c06a88ad09622e22238c19d08e132ee027945e9967036c1ef4c758a321982607c1610929302e0b08c07892627862f1926a9177021c0449256914f074c10d489d838207f2444c031003a07823d4d4010002003c9d047a7850a08023d1c1c104011e8626a857d0a091e162f1829e8eeb4b1403b475b80a64d9239ec32706e11c266a1814c8d73084c34d46619c0219820fac1b903e91aa602e81148973151425c466f8a8a15042a48c748cd70e141cb465d8cba302c2c68c0e8cbb16542c78c068ca71814269852c8b5714fc4f040bf817e1dd21ccc0bf1e6e0e6479e40bf817e3a022d4c9df0973152450f44a18a7615142a18c0888e7300c29f8bfe88e30414a35446b80da037c69c439f836608f40f7436981be37ea1b3c5e5066a137c01b43658bda4a7c3204363861e0c34165926a8663107c24684ac865f234c47381d311a90c1601e8d7e857b16a406d85aa83d3016c05541bd8bde131ca28860e80f31464a3c400991761ffc004832f037a01e41bb81e906620dfc15e8305007a12cc25c806f00da1c6c31e889d19d241048438f6703163502182c06f1e4e348a15ec38b06fe12cc06980d100e201bc1b180b906ce06140c4818b214e421c81a907b20c2521c15e8317060a0d9482a4367817201bc06980d100e2410481d904b2092521c0c88197207240ac81f82bd062e0c141b2c2751b390d8e1bf803d096601bc1bb807100c60d8c820903b20921aa42098f63010a08c4982436386fe12cc1bb807100de018c1b1846b06ca421c82c8f6708261e1481882310ca6021c981436580de01c403186a907ce3d947b78f690826022c3d34363807a3502198c1e9096601bc03680090e360cbc0de807906ee322c753836906c61e7c1b3833106ca397a1b3c41300de01b406180190d524f6c3c28e9d07d63a4c1938ea101d60f1c96f815286cb01bc036800903d206f42598ea706d2104c03c804300da01bc0388e9900c608c497a933d0d12025474b821108e50d8e1bb863b19d212820f4c06f001201b41b18ea3037a07a403c94ad06ee01bc036802900323a541ae8cbb09ca3a5c036806f00e23a640d9823106ca01b403780711d3206cc02486ad0d72075412881ae86cb4bb4a4681f086c70ddc0de800903d201bc03c80710052006401e83850716427482e835d1976139482881b31aea)) (q (ReplayFast.packedGroup 6 0x11142ff86630e9639ac4628ad49193098412a88c9158a1d642648a96958b09842f180c3059e05849658497094a29fe0488e4501a64012464cac515f22b8c5548afb0992163c22285f7204d1d6661e8445184913be46480c30bae31542778f771f1913be06185d718aa030c13082551d1e13245708c6709de29fc5238a5f151a11143ac44ef83a613bc0e98bf71df62c8a570cc6709922b845518acd088a17fc9608e6a8eb31d642c787951d6d409e9f68eb69eef030c747c2cf0c523ae42f183ef82c20fbc24b47678e9a1d9a277c34509dd2d365a688c9210230825a6ce8f16993da616781591fc12d368408c5f1ed242046319081018619341678a8b187a17dc57581d304e2095c5a68bcf85ee0c7a54bca97179d3da68408bc1978209445454b438bee17e45a14e8f8186420474781591e19334e3008cd29e1b192498e8483096210ac2614e8f8186192416786291d7205f41fa84830985334e324847f0aa2186a633c64908fe45ba62ac64909064c2a628c34517bd30965a68cd31ed1232616780c30c52162475c48c5885e0f920b7c43308560372061c16f018623144648c2518a2058462a85e3200a125a62ac16f018642046284b35867e0efa0b7cc6702de3c3462a416f931a05bc7478b349e332d2c77b8a889d1f3c346334c6f9eee13aa633ca15131a05bc8408b3598b217b47b68b3498af150c7408fe895e317b474744efa93a13ba0b7c16f0186319c0b78c7318de2a445788c5703a609845aa82570bf209c46214c5782de420462b4f0d8bc640ea779c7130cf939e60dc8c37845e39e25e2c5f31e312cd6779845508ae3c323e7c60d247e50320b7cb350f9e05bc81347cf978a030c62847658f9e1d925e2cbc5186e409e32585e701861624a274c37986e05bc62a4bc5978a30de8138b35267231645738a85186e2d1c0e985f704ae09c626484450cc61d2c37384ef08b609c2669c5ff04ae334a86bc0a503014356048932aa00b058416783d1200a405a614c58f1851434e0e989808eb3095c2ff8758a1a3058493550bd829e05ea850d3372819424667492811dcd422e2648566a10f163c2b3503b82c20b3c96584971fc240ea842c5e3210105be167816e8db7074ca5a821b0db61d4a840c161059e49aa1f7c3ef02f941ee12b906183a65274a06505f826205ea72fc2571cbd409e1679026a0bb48c4308505b84a2272282cc41f07c1415620c83e0a0a70f141fc5051878a0cfc1fc504f80b605fa824d43b0a05411e2c78eb6a0870a9430e502782c2302c7f0926b0bc640ec24b501da02e49aa802c0a502f93b561678d5182c2354275ac3530a0d030e0618b350c963f4c4f64d43806a4122614c58d18d92cd64bb8a7784a2272a061c0c315b6030c53b8c288c83163c2fc864094ef350c0b08a771dc2030c6138b3504ae17cc6058c2b0932163ca6287930f2a4a2c3bf826f08ae1842722c30d05892eb620f83de94ef030c53b82511759350e0618c1897f71e0c3aa851c8da306d432c86d127692c96269850695ef163c2de4acf8bd2134c9ae46158c2a1172303c2570be609f227ac5ef15ed0d9e578847d159d0c6623e8b2484cf32ec0a140c3859e030c0b7c16118163f8425783cd13c2125a06ac08d0122030406793f6818703541a784871fa60d9c80e904701860bdc18c84f481870d541a7834d059e40c416082c504ce09a480b817124c6030c75a843f02dd13d627a852780da01bc0a544f589ea023c06580cd019e391227ac355069e0d342c182cf202e409c935803126963c3c0a58bfb1daa127a1b3c0d5069e121c1aa834d1fa60b3c80e9043208e496c27a831920620d9a27ac355069a0b3c27a86071e1649ac813934b0a4d181e134926306360be417d82bf1a863914293c06d029513d627f84f504ce401430385270395411e2c180d506aa0b3c8279043203a3f4c82383190582178413381db0a09411e1679046a09f0b3ca0c901d01aa0d541a7834d1fa6413c18c836786ce175c160436789ea0d9c2ad504f81aa0b3c8219047869e121c8234367a092409c012844f06cd4126018844f20093c1e80b82c086cf17a4802836724c601c406985af0a6d1f0678387c0a08f05ec9a58146a0874ce480ec64f1fa53c2e047926a97f7160c167926b02e24a6c1fe47c197f611e462140d59fa6035432785830f823b34052901d1d463f4c16793390c0e410c802806d00de3ad41fc8f0b06320b040ed92f69e170b3c0a58143076605c478550438b063b3480e808d014a40148135041a53a14225aec5ed0be617bc5ae501d859e178c80e844e81ab160c06a87c1806a008426b87c081ab3f4c32784870b060b3c766808d014a027c99c904107f210fc06a80d9204e405c01884d9058249ac09685030a120c640b88bb9029141062c18ecd267202940468fd3059e3ad49fc9027202e0364018812d058249ac18c817119760522266c4cd0b1a159a81dc41f095d40e62a48986a06b152456743658b1e0d92818c08f0589409e1679017006e40760ae926aa02f099c1348036a01717cc2f88b10952f094454b4ecd9d9a0ffa5e2cbc5151d402619983dea00b17a4314826709b217927f5c06726313fa62c794c48b3f167c9a393ba9fcb17b42ca853f08813c2e78585029fc7165429f85bc9fc3068c1624ea38b063a8a7e9c5e90b063c7a7e7c10902f5) (q (ReplayFast.packedGroup 6 0x124c1ef815f24c53a760ad84929d1f17b4a0192b2963718146a685e495132a2458d46a58d4a2612740c2df15f939ae01e80769a4b3154692899a9c8b0e0c1ce8efe9a9b098c6a64cab80b632aa71dc1a1029538be093814481a7034c2ba4d4d84ca00da62fc41b0871315617182e71359309612281fe971717b482e40178bda005a5b8c06917152c6e5b882e716350ade16f8645275e0ada5fec2a923792f3e24c8bbe96172c2c6394bc181520ff25a1c2df05c62c02585c47d17f92bee8cb831321e11ea603587a895130b8c16f8b0a912f1bcc3ca46a5a70626b207cc0f901f617921ccc5ed16850e3679e87771f85034e2c084d5071a14140eb850300c215e4199839901220b542f486250d4a2f3c31e864f01a613542f486250c02522c2f2947f006d034e1cc858109aa15e41c685030a0a01840eb86a506662f3c21080910b62034c06b803702be225a352c33308422a221c6c58117d20e642c082d50bd2189427f8afb071a1a9257dc4d50b0215e421085b103b2075c1cc84d50b0215e4210809101a6035c5e083db006e057c2268897895e124a423c2df1cf90e6626a85810af2108404882d517d2075c0ec943d15f60e64281833307ba211c30285a729163092423c503066610841ee80910b62034c62a43998b0213542bc84210bd22fa4a1e8afb03b2075c0e6853909fe0e642d894270c4a160416a8eb90122211c62f889718420f6c612c2d5006e30940af8c63813a05f2630c0dd013a516262fc6250b020b540488227013a317c1ed8c25001300243f64c25984a037262fc3dd06724dac12a826d0dde1e1c307938f189717c45014847908e024416a8581044e027406e898b07b630960ad84a5006e13d622684928733160426a85790842189416a8be915d650f40ec81d71d72162c06980d70b4e317c2ad82d50a7207341ee8033246613d45068c2502f604241cc4c258c1e4e3c62544f5932a13d49d38c2498bf02441ed8c55806e057c61fc11102f513d6307938f09e930962588c079d6237525f4c2d504452f3e21080910baa113401b80d3291616c257dc1cd0b1626244cf89c51dce1b9c9168eb713ed2bae16a84d50b0215d45758afb02c2301c16282470346355a57dcafb178350f460c4afba87a2bec2c082d50c4a3ae46104bbf9d02531257dc4d50b0215d457585e90af210841ee83390666140c5e082d515f6142430482a9039a00a40488227013a2f3c23b85390b160b545df80dd02b20b1c162825505b21bd45f44bbf8a7211dc12382c104aa2efa5f4ce9d15d92f3e29c858b179e0b140ac817101ba169c5ae860f0ef648b40a68bb9097a1264a628c22979f352c67684bd0a9e10ea5e0c2d50c4a09849b58ced05812efe74e8ad895f7182457585810bd2193c9374aeb89aa16042ba8579012217a45708afb287a2baa5a6c2f91a992bee53f82d502c2301c16294971a952bae2f48ae118312ba60ac82c495c316043129268951350f41ee4a7f85aa02741134a39803200a4036835f07751d6600c802900da0d7c1df43ef84e211dc1f780c30c9a12fc7b484c3085610cc16784b102c242040be85cf014a0fd471743ef84e21d6476a80c314722a241f78c5f17d210bc4628dd50c663da4258841f07f20cfc7bc8ae8947309c43ac8ed5147211ec5758c3e94731d641f78ed517810f2e1fe8e3b0796497a3acc75904e228e453f8a8915d62a32562c5ed15c12b0e2a18b4c94ff11dc53f4a398eb209c423b8a7f15f6318451c8fa5158928e651c8ac295f72bec2a1847d15d62b5c83d8b2e969f163c5a6c2e30de929fe06182cf0c5205840be8a7f07ea0fac5518c0f0b9a492257dc0c30c1211dc2178a7f01862314319842f1baa3da416784b101b6107c72283fd07f24d2c0b882a91ce52b162a18ac495d717b42a18ae188aa3cb2534c47d08f629a254bc47d08f62f8a3acc27107de11dc06182cf0c521d6454b86330c6229fc9248c0a952f1d64167862915c242042f185cf15460fa431e4759952e13243ac8aea94ff0b3c0b08afb24d6178c53f8aa295f7030c1678fe109792b8623b84c301850fbe0618649059e18a475c931d1ed23c3484283ee958b074c7bf4aa382c2125a431c21910c52a2e26485649193108486a427191922be454580c31192193413882cf0c522a8c2f185cf0c7a16241f78ae0954742045704a8b8c52030c464864d059e2a8c2e7863d04c2178c138858907de2a2c5624aa391924204061864d04e20b3c562908115f2030c545c64d059e2a8c77b8a8b15d92be6061864d059e2f3a4fcc44513f12b165458a8c95472d3c545c54327323a2a464c2711516098455188c915c128e61288a3895472a2c130825504e22b145518af90992291c2a185f3178a11447964af98a864182551c4c91546150c2f992291e5a1df42288d86958b2a2c464c5cf059e18a45628589119218f2570cf1915d12a2e8408271059e2a2c5708543059e094454693471d152b8e0e98fc495c32ba47e68a88955318142974a8b97862efc2c78543268e4a82277c445176d09c65a684ef0b9e0b3c31482710b1218f461088c98186193413085e3059e05849658497094a128c1ef817d1c8a008406380ae84e309842e782550bc6030c16786291192193431e8aa907de317c6318b43151630f40e9827087df0b3c1f74aa98c9a2be45718aa90992) (ReplayFast.packedGroup 6 0x45ba3f0c581286d1f562c392448dc70244a3a45318bae178429643978a720e2c1cb4023902e504401186030a720a943ea861c804750443d7949d02121f843f580230196033c06080cd0dc614e43ed825704de1b9c91686f1103a3adc93a858b0a2214c4405549d811a023c0bc47d5811a18cc31a82270fd609443ea549b8bd2161493454998b0603541a79152a92f023c13082c6a2d345a47cf54959e92139c7a9542b819e0334048942a9bef1c846fb5493819612baa48c08f059a0b12a46c2cb05893c3e2c18f0ea90f160c2814e89a88e3cb43a985c11d115216019844b26f7125c9bd8490927324f473e89389ddf151c777475f88020ff419f83c50ebd51fe1668f0684d30f34251849082cb1354019826923d636f4163842102ca0f72a3cc0911b7951ae66094651c8d51a62108cec879f0f3c2b954678b9e18e431b808d1e16089c3d95465870a38b2a31c50d0aad517e0748120837706cc0dd826ca68317cc9a08ee69edb3db450854598b8609b2a2ac31f055151462f485e70ab951362f481dd0c7218dc65d8226a8931a5c95853a187d603849d0471f8e3e06cc1188276a88306cca1fc23103e11c569708714a8470fb41af4e4187e63902a0ec1931fc1500e2a189fc9e3b17340678f1d0951500630282a08573096410382b8a143428498953ff89b615d29fecead07bd4fde07c8036a7db074c37441c98bca14dc0e48243051e07f29f2c5850a09303e1ea8c0e9f2f06747cb50a7831a06448534e9f80ca3a7a86dc62f0c5a088c86d4a6194ca39f45304e9f80ce01ac74f53e180ca08bc6f14c95862608cc64a53db8c7605f29bec035005a009c00f82cf1e0d38e60e08e38a2534df46ba404f809e44a29eac05926113cee7c68333016d3bbe777847d1e754f46173825f05653c063148f0124d54b3621192cc8a17160c28553c987d6015c98453c58a764efe2ca85f508814eee31c817aa76b070414a938698eb105463a4fe588ca45826fbc1891bed34c6a499438913716bc69885b0912b225450f853b1449226650f899503a625fa44ac5430a7e286a3dcc89511323f9444d46e38f7203720d5c1ab0d661b8a9d9c0f1023d4ec60788152a75f169c2ba53a985a605f292dc18724b54df69be8252a74f18242ae53a1883210ea96dc23325b540be0c4902ea73305ac37c5395865a10341b75381807601da9bfc0c501b210ea804c41920110ad612f82b4a6f706740b3536b852a0a2c18d4f758112021c7ba46cd9e921b347a65365830e4ea408e535fa536130a9aec05303c2076c9a8c5850a054d3e16a85811d714cde32484c2a663134c2a68504a65748ac1b7931d801e00543c85319870210a2646c3ad191919662be943e8503019c0348280888f37a432c84471fc131be1ea84968dd31ba42df8c6e8dd31ba4307531783f2076a98ac41f07b94c462ca853f282d4c362c7876728191da62de876909d14c2e0cb84091c0d4c0e204819726f54bde1ed8490a5df065c17686dca5cb39f499b8cf48da70a8c18d41bf855a06fc36993b48dbb102436e52df89921d4491884eaa59f163c842d085063d3a6674c8564a597018481d52c787d64c32962c64908fe186a960c2310cc1199e2fc8667250d05a60b88168a55f019495752bb811a08843ea52b9882651f295ac40708ca51f20aac0e300da068c0aa52b1881a0cb41b652ad81d606140a9529f831606a294ac0fd0ca933e60ca8cf89c43077c710816c98bf0ed407184b318bd4a3e2f891348eeb05b401e8774a51b136c8f5528585460a7a940c1610bc60b0a23ac161059e4962224c0e9089211d293fc2cf0585223620a81b31119497612c82b4a4b7069c9a88076a3df0dfc8f7525784b2198a91fc25f05b609f2918c1cd044547ce16682c0a3d716042ba468980861a226eec0a91bb9479632684c09d07161c741446b834611aa8f0c2cd044946b62bf9440a347192498e50e38b0a438a7d2c6291f49187e3018649054a187a8bac069298145be0339310a2d706149424e09831238228b1c06729b9223628c888d00f145860c38fe087230e448afc04100ed4576363867722b735fc00281f08ee74ffc1c292650ee6004c00193a0a2b3021c9e451578b1616f23c7c78f2889455604e822aa2a7023404883fe9e3b023c04884969e1b209c78e8f0d1e7944e6093829ea25f17542eb8106a25b0b3c04780cb019a355c818512981be02ba88ec5e10ba60a7288cd2e70ce5444e02181891a7914ae29585e4a1fb0b4c0c050f183460c2a5aac6050a650c6618c8b54a1cf0f8c05b50e389b2075c2824bd384ca48ca5cccb9917a53a9616f8ea52705438624c84be973b11ec23e8b9c842f44c47d3821722d51d1e3a38566a1bf084c69450dd8c6a060281dc09120753e5e0d182c29f073e0c10982191f2d3e0e7c18215225128f617182df1479436e8ac872e89eb057c27a50d58c7a4ecc0be508585b21bd2840c0610a0541ee02380969c9b00c4726505d915a05f40c0808f1f4a03dc9b3805f016e40ee199803696f311f45bc502787c6135c19985089fc303a408f4fc58ac2082a7d2c0350062189c91992cf01b23e369fd80b69eff0ce41ee40d389aa034a7bbc29b02720a827b4c24303fd16ce12385b29e4b17e49724b9997320b6c5b04f1987a20fe2786c37d1e493bee226815f1df62eb424b4efb8922)))) (q (q (ReplayFast.packedGroup 6 0x328e23094e28f133d543c48f5103363d1404381a31eba067c7a1802d1e96060c209846f16e11e267a38183062606b43c48f4303323d1404381a11eba00b47a5823d00d2060c35682030e4d28064168f468f1300b47a5818329a51d067ae820388263d520e3c2791ea104ae0c1819f0336068c7a193850e823d72016c02d02563974a7881c6825704ac0168f47033e3d4406b8d7f0cf21b9410181fd03823d3435c8f48840753c4016412b805a035c06880cb1996332401f80411e923d4c0e081ff03fa1814149812b26d904a6a778f50805b00b4a708202805b3d1c7a18e5d0f123d8409481c11e923d3401f8d7f0ce219e468986e5005a1ae47a8402d8306066c0169385023d1e2672e81832a7e1e245008001000608d48b74a018f12060c5008d7f00164faa500c06503061e2465193051e8a09040cd8f509367539c7b04203828e3d6c7a181c704ea3d1c7aa8465294a1a8439082031eba104ca3e84bd13f5080e0e38285050e06747a28f5113663d320e3c0d703fa071c7a68f552a863d0c7a781411eb6119410181a3033a3d447a289b385920abc4d9420381ae07f40e380c5003e3d54aa18f43040622740408f4f02823d6c23289fb097a334c94d83b714023d7c592854329ed550e7a6819f0332068409b8f511e8a0b247ae8f5b055e117c4d943878d421c841b9412981ae07fc2928f5502520e1a34fd267024504a67af80d703fa04a47a1954308de3d740d18f4729c21a7aaa1c0d703fa04a47a18f5f04ea07fc286818302461a8493287210cee538472e838b00ee001c1b8438781ae07fc2928f5f1eaa07f413a850d03063d6c1c381291e86119409186a124ca1c8433b83710e7a0dcc0038f53080e01dc7ac929b1cb9550623783728f1309d47a6823b0112035c0fe81c11e92007c0c180c51e9e1e24040814106ee3d547ad841508ca410a3c4ce5d0f1254fe20a8f54aa7b021c8b755379b0639ea34fce5d1ea2060c06b953b04ea1a7c19082f11e9a0abc7aa8f452a6e06747ae553b9cba3d441898233113a3d2489482131e9954e66ba8f48aa6f060c1c5846f082608cc3d4553584ea07f2a99d4e11cb900b601680271eaa11bc2328f5d1eb6352c0d194eb01c954c60cf812caa5f064ca8a536f83824dbaa96c2930bca0cd4080844eaa570cb41b7552984f23214365872108ca1cf2a93c221042625baa92c2951ea11aee2928f5f0d763974a91c0e329a11aee0da81cd1eaa14947af850d019200fc1c580771c6619c43398f5726a61aec109935503aa157ca4a85bb06663d641f383dea5874b0c03b55219a763d82a7cc46f29f1547e0c58f46aa3b3d3c97f8f48802b004c00a811f259207c2a8dc50d0b6154661c283891eb212cc7ad5517831208cc3935515811208e4994414d829a04e47a75513826e0532a88d2c303e553ae20e94ea829b09d47ad94c11cba05341458f4b1eaa02f41c48f4d0372543e0f7950da586363aa85cf4f05163d2a9b6c33526d954260c995079e9e0a2c7a155058b763d7aa81c0c7019216c2a80c22f1e9953f6118840700d6108c2108f5d1eae022c7a3818b26524c8ca7e94ff8702538aa7ed2b108de117c7a194fb826e3d6aa7cc12d1e8553de7a68f490442084c4bc4155882605547ae547da8fa4a6c7a954f58b723d82a79c5b91eb153c61458f4ea9df0a1c7a7545d81125172a76c18303163d7420d94eb896612ba6c1c0891e991e360f9878d25da00046c154e99772539e2db8f5ea9cb146420a932326ae0dbc00a8078a9c73d6ca70c1411e9d537e11f838518e940261f39008a9bb106c03680e3048e352c04880231ebe0edc6a4843b0afe16ba0aac40d080e3d5c7ac809102a9536e0cb818f1eba12347a254d18b763d62a67cf4f299304d409c8e5d07123d6aa63cf47030a4d2c7a254c1826a3d3aa5cc519064e10541ba469b8d360c4c0c481aa8a3f148c28f54b785aa02740c054b596b62f2c16d8b9697332e6458b82e716d92e6617182df160d28f651e8a3f14a20b9c5324a3d947a293c16d8a5a95132a245cc4b6ba4522d6a58acb1505ce2daa698c2cd1a6152c61898ca4a95f362c22b8cf0a95b0c9c9a654ab9952508c65854a98bd21682a52c18708ca048a405c0891015528e72d8e2d0a3236d2a50c06106bd527e02b8114a847016c2f49422a93b017c08a54238666508a158c5e9003e0ac2a4cc5e728eb11ec50b5411943e11ec4fe4d2f88ca117c6974cfd9c4e115c67e528fa51e14442898e30a51f36dc2878da2a4fb11ec5f352458bce0aa46f85043a6e6458c795c01306d93a06241861a9a630b1c0cd82c09a4307348f04bbb85be0b8c5824b87895a504c06e41678206059a459c2e31d0122865c38b4505b62eea426c9851e56273241bc6032085207607886810cfa1a0c6f4865b0d66317469081568ff70e141bc8f208f73015404041e38b5e194a011c023019e0304048808d0056006c016808f1a62042408a93db0ff61f0c24c817d092e18d416782d50bbe15e441b83fd22a610943dc88b3293210fc0f1881d074e3e0a3dcc08f0122125c2ef85d50046182406780cd0a7223142d7852d0a921ee241bc023106e11ec4504837909a20dc01148b388f622ca698c08d011e05e43d7486da45249f4913483790da4a3c450481d8046150c41b48179a6233a21fdc091011a0d3c1fd480b8472) (ReplayFast.packedGroup 6 0x64c0d6420586c601e47a28105020600b47a1812901ce00c46658cc91e8e061c2dc8f610a56360c102827522dd0d8e0e38f5d00f23d147aa802d1e8604a40738025005600c40058f5908363d1c06e818701c639741b184651eb612cc254848d1eae022c2d14363838e3d7403c8f451eaa00b47a1812901ce4dcc3d4808b06fe3d5c7a9848d0955090628c8154838f360c0168f43025206547aa846f01ce4dca0aad22b263a0dd203cc1c71ea200ac03c8025001609047a5802d029e3d547a18033003a1b1c0aa8e5d1e8e19fc13a83628d8f071c7a88079001600b47a1818d010e019c09480e725ea4b9c3638275061e0aac0ab41c784823d2c0168f4304f2071a1b1c30f202e0d8a367cd3b1eb9071e03c82411e961b1c7aa802d1e860094015800b0806101c06e8f5901c6280472e407980f23d841208f4b005a3d0c0c6812901ce091c7a88f4d055e071c0ab40799eaa10541208f4b005a3d0c0c6808700ce04a49c692bd0d9e01e472e86a7800a4c12120c14f04821a9c018820f0d8d1a9e7aa802d004a00ac018800b080610542098f611eba091410280dd04ca041c2268288848300c4120824329de07f2120cf5104823d7c29286a68d8f00b47a18087031a1aee073812922dd1a9e7aa8f61082a00b47a1818d010e019c09480e725ea3d3497386c68483053c7aa802d1e860094015800b0a721a9c12282410806101c06e8f590d76038c7a386711a26317413a953a848300b40a785390d4e09142948f43031a021c7aa80670252039c019801d004a00ac018800b199633246f19265048233e47ae84230962113458d81fc8d4f44bc298852d0bbe041a2b8c1871e8d07be03b800503dd09060189534841f09d410041c78d4e4d5c0dc827903dd00b67aa802d041e3d841238f5104823d3c09a8e5d2992363c7a386770626071a107cf550ae23d2ca608e5d082a3d3c07e8f450482021c09480310516080428694c9041d1b3e28c800d1e9216e4a748f588ae354fc120806901fa3d14043812926523d54a6794e4848303f46518f44805b3d540168f6104823d2c07e8f450252146420a8c9c805b1b3c2d88cc91996002c07e80ff020200b47a88d5b0ae23d5c2868d231ea915c62b887890bc9356e36785ae9a4709047a580fd1e8a04a42068c9d993a328e0c28f46993b533c9954789852e0d8a367cf550d9e3d641208f4b1e9a100c03480fd1e8a021c09480e70f123d842118f5d0322378c97c81528f1306e420180fd1e8a04a403c85190d96517439081910f123d74196841f1ead1b3e7a68403019200b47a882411e9603f47a2812900561b3c20d8f551ec23d7428c819128b91e26201836f0eda0e04a7d8e5c805b00b497c80fd1e8a3d340c780e70d8f0abc0ab402d805a03f47a2818f010e04a41208f4b00d2378c20186c70b62143467f8f4c805b3d84a9f8f551e9e09047a5851900d203f47a280870252063c994933f264604d4a64802d1cb90906a7882408d773d640718e5d0716363a120c03103f904a6651822d006207f465186bb1ec2090409441259a46049235dcca3045a039c01886bb083a108c2108f591eaa3d747ab8c9d040a09d466687891e8611bc67c8d23a4ce4ac23c4c031194608b464e8205052a1e247a84ccd870a53fc72e4c9d8d763d542108f57065a108c7ae841d1eb2328c05e80e700660074012802b1996332428685251ebe0e0c1b7871925ce327415590171b3a14ac0828f44993b1aec28684211eae108c7ae8f55194608b4073800b1e9a08e47a8830f1a4609d464e8f428d77328c1168025005600c400580dd1e9a08e47a881ff0d765472295c5290a55328e1188f4a93674f74a9c478984723d323b9c00700ed1a3e23881c8872708ec7e2419fa9c6038c20d8f551e8e01b4005819f1ebe008c06e89b329ba09147a88f4b1e9a0624189851319fe1b1c0e3c6b30359067e94d8bb91eaa3d4c1bd8f492a4e3d32095d16306d9002e0058f54805b01dc003836e801700b47a5812b1e86067c7a8823d00163d640e38e5d070a101c33085191ec2036406b951a838f04ac7a181c7026e0e4a1cfc3791a890e4e0058f5902563d0c0d08f5d1eb612f41c0845f17c9071e0058f59080e04ac7a181991e8a021c0c1802d1e9601a40cf8f51047a4ca499181a11eba036406b8377038e3d6c22f83731ab614342d88f608257002c7ac8407005a3d2c0c1812b08de3d740d1819d1ea23d149c2823d04f254f20e3c37707720ebc7af8ccd1ea504ae0058f591e8e101c3b98e5d29c63d1c0058f590702101c09586a101a31cdc214400b9e8e03447ad800b0d420e4c7a18f55025700b47a594a50256071a1c9c78929823972068c7892a65002e39080d100163d7c3c48e5d005a3d2c1bb83b507563d6c7aa8f530a261cf422f846522ea3d72068c7891cba03140408021003a127c0058f5f253652547a980d901a2032c21f937f1e1e277c1c984b909063d6a005c02d1e9608c40168f4b0d1e3d741018ca3010e002c7a2819903363d0c7a88d7f04f20e7a347c68f22eb06847a1468f833a3d140d18f51005a3d2c13c868f073f4b247a8802d1e961e2472e8bb9073e3d22651c7891cba00b47a580690306378c93294c11e86328c7ae81a3033a3d443478f4499471e2472e8f47005a3d2c6bf938503363d4465191749aff1e2472e8183023e)) (q (ReplayFast.packedGroup 6 0x960e0936c80170094005812d2a163d54016805500f601e4072407b8462015472e8f55004a002c096814d299e1982016cf55004a002c03d80bb005a0534096407b82aa3d2c03d8f5900f2015472e823103de19841c48f5b29da3d1a0f7c1551e9601ec7ac80790462015472e8025001600b409682750f1901e628c851300f23d82016c07b1eb205547a5823100aa39747a181ef0a1a07dc7b08079041e104c0168f5c83ef015472e81551e963d0c03d8f59046231d420a824106ee0e242378f5b1eba07ce259925083df05547a5823100aa397403281ef1ec2146420a88090d4e1e420f7c07b1eb205547a580551cba01e4289838b1e9a543467f407b9e9a05547a580551cba08c420383850cc21434a6f8f6103de07cc7a8824700f607dc7a18d7b01223d5c19685b3195e157c39583c883ef0654367407b82aa3d2c044840700aa39741c2823100ca01ea0f9c1551e9606e4044840700aa39741c2823100ca01ec02a8e5d070a05547a582312a1e064c236415582aa09147b094f302aa07cc1bb8f4d0112090c7a882451ec208b402a8e5d0b6e3d7c1d48f551ea6105402092af03123d1a0f9c155048a3d84a738f5502aa3d3404482431ea209147b0822d00aa3974032841503e607dc7ab900906660f9c255855f0cb20d6ca6d8061271a3d2436a935483ef05547a682451ec215840f982431ea207dc36683131e8d07de0e0937083e7015472e8f5306fe07cc7a681f70f46549c7a441f780aa39747a9837f008205541228f61082a3d3404482431ea208b402a8e5d2a124aba0f9c155048a3d8420a80db00aa3974286852103ee07cc7ab85631c063d4a0f9cf611e9a015472e83c50ac215ec4f1837f1ea64dc47a48221042625f20aac071001607cc7ac92a31eae3d540f98f5900e2015472e800b040a3d7420d80dd1e9a008c03c8f610ac209e41bb81551e924f74371881084f3106c02a8e5d087e54643f7420583e63d6402a8e5d040a0e2c03c8f612a3e08d4196840d0116015472e8065004a002c99493230cfe1de413c83748cff08d402a8e5d00ca3964338850d136508160f98f5900e219fc03c8f6100aa397410293688cff015472e800b0046037420e8f610a1e08d4a8f878a83e754140f9852529e907ce7aa800b0b7207fc0f994528ac70ea4457446d84ea531c7a14467836600fc03b81d50d7e19e2201c58d14550d8e01f92c284f3541ca7c420f8716198202ac40304f214347aa83631ec201547af80231e8e01b4012800b08ce3d6420e929b01ba3d4c1168245048e0df47a58f4d1ea2538404481b903123d6c3c89529041e3d0a233c0552a0909e602a8f5f2a463d5402a8f5f08ce3d2c28983631ec2008c7a3806d001616ec7ac841d253603747a9824706fa3d347a894e106263d6c4e7952904f20c6a233c3631ec201547af802300da002c122840301ba1074a68440380aa548c7af436380aa539a13cc1351e85083ea89812c80ab3d54a8094c11e8601547ac8f4729c6067e2038187070211940cf800f2085067e1c0827880ab540429c80791ec20edca608f431e8e067c7ae8417030e3d5468e846f003e01548b18f5329720c9c7a583750a1a083ca9b4279830e11940954203880e0de466341ef9eaa3d2c0f78f49040653d20f7c23100d6100c0648025001616e47b0842108463d5c7ae808b065a3334a8f932b271a1c9c9948513257a19c49918f5f06da53e422f82751eb607bc6dc8e5c840708c42108f5708463d74666808b080653f472e803f2a3e4aba0f9cf6108423d5c2118f5d199a0cb404581b100d6100c012800b03ce07047a48f4d045e084ca8f938d265230dc2dd86d526464d541b6836f0ac653e4236846708de1dbc7a182ad2a4907b626a850882ab00fc03b867126a64d547a6407980f2038c72e8f5f083a3d3c0aa8f4b04620d8c2868f5503e63d6c1d986190aba07b4330837f1ea613fc7a481b303e24bb43388d7483db080c7ae802d03d907ce7af8f550a1a01e40718e5d083a05547a582311e8e09e46c7915d258219c435980bb04064bb40d68f5d03e60c44189827519a23d421b1c079083a031c2d84155818e14942d84079883a3d7c005836304623d7c7a78f47083a01e47ad83b30c3210fc2ad84b30a1a3d747aa82030316055423781ed82723d0a03ccf5f1e9e19fc72e823100d23d1c20e800b08ee09e46c786770d661c1c1d48f5300821b1c0f680dd00f2023c0c28f4480f3107400580dd1b0601e49824707883a002c3f7800901ba1b1e1238f510d77062439d467f82820edc6e38f5b026a3d4c7a18f5506f6168e23289d886c73d2c122852528a509e61c48f54840b3d347aa87130f01071e1c5934c825300b43a0407981223d5c2068f54805b100c00584af022e1c1a012c00b00560094019802d1e863d5403c8f450252100c20a8413081a101c7b08f5d1eae3d6424683dd06623d1c0b7842f048a091c7a58f51033e20b472e4129805a3d0c2b882051e9609e47a88f55038e3d741b182051e9604a4a2e8f4c86c7143428c952084f300b47a182051e9609e41b1802d1e8604a4073916f038e3d7403c8f45004a00ac005808b1eae107c246828901b90d8e0e38f5d00f23d1400580db06c6022c7ab84a9891a12c21b1c02d0d763d0a102cf47040a3d340448129005a3d0c03382431ea2064c39386ad0626) (q (ReplayFast.packedGroup 6 0x4f7428680cb011a023c9b6936904ea4d9c1d78377017a431c04d938d84221d6a863cfb50e3a4994a528c5d219d3ed61b9952b08ca485204dd17d1f6a431c11c91d1196e026a9c2c187080e067c8b780f1219d4dc607d8acf03c14db6097813b20e14da69b383af253607040fe92a7025e08b4122813b06364da485485b921394da68d7936d26d211948de536da3b2067c8ee53698626271a9b3c13b21e54d3ea1d81e0a657194c97c531d80a60782982c4650249404e7ff9023203e404c119819ea5f3014c2d052c18382014c0369491059a3c1c16081e10066135c13085850f0a01e2239c473016d4ab6354949d0a1144660f7842123d542ae02c81e0841706e411b820aa07f4ab488c830483570c4c0d5502f8b02138c2ba502ba05606340c38193215540ae8158185031e40fa815d02f20550e6e1cd82c8a49f01c401b81ff03fa1134567452b88423094a37844d0a5538de2268106857f0e7c71b8dbe82cf066c15f8166a45f0e149604f75818a036421f411982323dd449851f7a78218328f6c2cb05813a9e914922f1d6d1336753924f099945de8fb91770ac247b2964c47d14d901e603c8080a58f01b402893f6a57b434c4cb52b988f62b92942c5b72435407680e8306a507033c1ec8495092e352c2ef857aa4cf128c24a5251882a380a915d2671d41466e044822f26512e9e31984c296e32e9c5b84f91811202147c84337866e39f28cac19d083e4a5c01993fa83d30ff40f483f8a2eb0f5400241cb89c6072a8b1c7a1069e156a457c8af062945762f98ec8a2ab22cc5bf512b8a9e536285ec34f03d9422e1548146a0bb10841ee5049862a4e7c9c74fc5839a53623c2d0e3209112ae25582430f0904667ba8118835706240d582529eeb3dd47e2893ca00b49cca4e4fc585ce245a7cccaad26f22a6a15ac2db05693e162a186e89eeb0b7c16d89229ec316ec2db911a9ebf46542dc919a9ebb178413290489eb73094150423d847a08e489f4c99845e32625cccb9929693d6607f9530968b17cc2f68b4496c30e642ff8b609eaf06140d44d5b9136356a7aac1a329d53bee20995408ff70e0c3fd43d187a252120c8c08927c1054e0c88152806300c477d4f5385a6455275ac6291d690fbe27283ee84e313941384209831e08227a8c40d29753d3e32684be9e9b10d46ea4621854a18821cfc407073d3d2e26f93ae9e9318949a74f1d81963c727a3c419258d3d1622f92b89abf15f46af4f43810a3dd2720c0e11c813c7e04890049df7007477d4eb58c5e4172758c64d28b53a860c693b29d3b08040ff8275045a45ba72ec2150ec53966246925e8f0b17543c24e0da96646a26ecc583085e0d3c1fc4d9d876e0ec4a5f4d839e0a2ee48da4d5b9ab6030a6bfc6f304f9356e2c38f1e9aaf0b9c7504d23848a227267cc4d329124fc42964ccd83f2072a665c483266d332630f812c998f0f14651c42f07f1327608490bc9903165437a4c7f8b2a1d9263ec58724dd2f4e261929b02892f061ab835d00b60ff25d3c58f0b2a31f25b8cc7f0b1a3202515c41d087d1b0e361933d0b2d28060c581890f1d1d9e2c78767288d1d963b285bc88db165423646578112195a4d9c05f06b916be06480c70b6216bc312852a915f4a0c13e489b8afe3c7a0f6c57d03d920b612f8d869023074c3a6928b28b213aa3f7c4c50b7e50a42ba478b82d21e262ef8c6e8f034f04959466580d61992291c14f05710a0e14186310a461e243c5824703461e0416981a3048e0a240b092e9061d0a0e12381a30f02108c14187a88f1b15142a18c108507148c3c4824703461e043c582d303024d9c21182f708e207c43268d3b0c0a37642f282830645148e0d18423095e34ec12381a30f021e2c3c6807100de108c29187ef0b9e12c40b09285061d1fbe3c5864d05a60c8c12381a30f021e2c16981810f1a4d9c21184b10346091c24581610a3e0a0c18747a989620584187478d9a7601c40d18247084612c40b0830f0c0a226a3c5c24703461e04211830b02c212c23c4c1a3048e352c0478781a752355a3bcc4d502d11dbe1a7850a80f7104403d47698c9a513a3abc58f21151d0616d82e7174d1cae20c83dc8e0f05f402b817a82ff017402c817e8dc7081c26645678ace1d5c15946cf80ae02b2337cb43162108a62bc8229084251c202ac66f00a91b362528e9c8d8f15fca6146bf89c605a2353c5430de91996a5684150cc91a363a6928b289613aa310c4850c06188233fc4d30a9e3ad2330c2d502f516ce16682228ae3109425e439b87360b02058c0b11f0a084c7cc431d8c6618ec18e4563833a48ca28cc26117a512ae2ea85e3053912862c3843a88e71894966830888db14ec2638768804b01c4012435b846e5172194c5850a1109e62c586588483163c758422184fe1184943420f8d1a054a102c33f078a37720fbc20727a107c60d184ae83df16042bc416987aa358a0aac5871781053607b816882530b4c18f40b184320854895407b86524e4a02ac4a108e500b602d903a80170fac05840058afe3832001d5010006015401680e5001604a47a1400380163d0c2b880051e96360c0058f4300aa39740329305000600fc8b78f4904ea01ea002c00b1e86360c2b8800b1e86015472e80650e4e4ca49828b710ce24d5c0028d8f03e20dac7aa407b838200b403cc0c703f9) (ReplayFast.packedGroup 6 0x40c97f81468207070403683b10136008c97c943b0a62014c1a5834f12a60da4088838702060a3494d86c501ce07ec2808e4904ea14341bb902b023a1a6435092e70e42316c9ca9109043a403262dd0cb23a6354c8c0495392a6014c0e092f903b6140411349d39f6a04724a9d2f903824a6c1d7805303b60d3c31a82d50986254a3d2c47b13f50a361c3929b051a3f42362c1c10ca60782298c1c1263a07041d8806d03fa091404d802309f250ec29685bb0a611686203840b080a47f2298c387076214c409d8df68a630ec4081912e870f0ec404d8023075e4a6c0e0805300da4ed409a87a5070e1b140fe87a30636091429882c90b42316c4e94d039a22375262dcf6106263d7a4e9c65913a6266c4e889c713aa11ec62a858f23bd1b160f0812728750e1e62d86210f450a361d8810902060a3494d903320ee40ac82280eb0626069c83186af25ce354a146d29b276a0a3210ec103075e4a6c8158d03043a05e41c38e73034e1b144704387a536040c0298386843b014c08181c1218e013c1b4821d02f539ce81586b11ea237a47398fe09ea303a435886af1bd24b9c7f290c31aa645ea681d02b23ae426486680e90626069c35792e71aa6461a362c3131ce514ae0c69304870f07048198f6b208a0614362831320ee0a3697f906e82070ddc94d809b02061e947e8900d075e406c232828d1a06014ca5481c100da0e1c0fe92a71fde08b41228ffd011240840c9841520850e1e0f084f920250a360e087a31ed2309413a8ffd2042064c2878415070e048a081c1c100da026c011805303c250ec081810509f214ac3d283af253652a41464e73a0ee11948e64df78382026c94d81fd048a16dc8dd428d838235940a385e5051a07f41228f60996725fc12889d28a571d6c3d2809b00460ebc029806d196614ac16c889da95207040f0814709f214041a78f5d28760a3408285e50c4a189c7e080b68a5732cc13a87a5075e4a6c1bb889d0a5637dc83b91cd23ae474c07481872609227694d889d23b637de97f8e72913b4a6c04d8023075e0704036823525f2194ca1d8f6901ce2272659c7a501360ebc94d81c103fa1e8c1168245251a16dc84f918b24364814074808908ca21fc209840d243a484c1998e58913b41dc8e691db22da475c0c38415011211949b9488ba11a418c83b909f00d64d340448189082a4c8ca3647a58136008c0e0805300da227204dd29b1116026c3d2909c913b03f49a747a5a53604d48dc46c580861b1469e409b80a607040f081c11bee30942868fd906ee026c4458cb3080e22740468f511faa425c8328f712a56010c10a87a50e313d460e08c250a1a04d48d984071a6b54ac38c940f1ea12276280834b1bee091444e81c1184a14a47ec888b1966014ca54806d1eba50ec69a93b5020202dc58d4d3586963094294850d048a101c03583771a6a425c832924f2026022ca95822f206e4c8c994818327be429a6fbc88b00a607040368df7265607fc06681e12876049c2dc90a89bef3f641bb888b196637dc2dc91c49bef1e8c28681c103fa08b4953840700d604d4825909720fa022c6fb952a9fb30704029852b1fb207f406d81e107bf0ccc1ef4fd986660704029932b03fe036c0f083df869e19641ef452b8666014c03681c120760244a548245084222749f78d4d0a560d3c97c4e49a31210849fd4cb3a12604d48d7488b81360ebc94d83770382222c65981fd254e1e8c122910f0a1a019c72484071fb2447c23283732646407c7f8952f1ffd407ea0e90fa9fb3101c3508de90e42433c23283729c93407c90c91d9243e1194a0e8415070d32ce04d83af25360ddc02994a9038201b413a8fd9203e48649018e4908ca517c0f086a1069614041a7872125624844048903b1eba14ac3298659196607fa7ecc275075e0ddc0e0805300da3f640ff8f69184a033406d81e106960d3c32c943b07be039c8c2920d22fa4744205880b8326202a8c2d18502420474232819323b9461620380670d4237a439090cf08ca4ac48c2952f23a9433e033918d2a5e47727ecc88b075e0ddc2869207080e3f64350872106e6119488f4fd9a65614a413a809b075e014ca5481c100da31740f08fd928be11947299013219d3f6668490131fb1481e445910ea313024421083dd1eba493a809c34b011e50ec0828b1a9f6b11941c3488b86ee4a6c1d7918925a6222c9ee932b0a1a09d40c381170136014c03692f906960d3c0a392ff202603a40b686a10e423ed496584210c4e0f727dacfb522fa47448fd840510153ed62038fb491174a6c1d7918925a609d40c381170136014c03680db045a09141218f3b20264b2c44580e9242a481c8c691dd081a202a969c1c103fa4a9c1168245111616e4912488b830e019c0cf917d23a24834044831308164b4c4455189830e026c1d7929b0382407c90c920301d2119496a81fd231208b4122808926e6105490f52d5a5360ddc90183af2432119404d901f1fca1a8439092b12422392408b805300da4b2e0e0903b04ca52a40f0814709f20d3c146852b0bca19642268fc08137026c073936726da061c9b4827525aa0472863c34f03c1026e03681c125964db49b4827526ce0ebc94d837700a64d3c04780cd27ba143404d920324221034863409b8136020c047813b26da4da413a9367075e4e148d7409b819a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x446c7df813d1c56408205cc053001e020406393dd038201e4362821100a6003c04080c727ba070403c827519764a3405c812b046a048c09a8137237d04ae11a822f231e3e6c874813d1c563fca091c235024502e6029800f0102031c9ee8521038201e4302850d01c6032406094a900da02e411a80bd024708bc83340bd88ee014c0078081018e4f7429081c100f2181407180c9018a0304a54806d05260784445854d096212f43e040b9817a02e413a846502461a84390837506e60c9419683811a9a222c9fc921304764602007c05303820634007822d256e4f72081c22f046a45fa04dc19508de1a7c77d400f831a014c0e092b7031a06ac04d8195076e040c09d83770382014c03687a303fe309413a80cd02560874204800f081206540ab85b9219108768dd91a9082e0654007c46f001d04ae10e817302e2076ca1881e0801f410c007812a8643061c0c990f8843b03dc644803682af021c7f541258122179419c92c68243122420f8f7e813706341db81030276070402981250242026c10e8c25237504860c6805303824adc3d1409b824a06341db8103027604840d581170136014c0e0821d03fe3da461280cd01ae036c25591bf04ea04ec0ab832101ee0e1c2469123033e482a1c3c519073648ca190c11720560c841c3840723610e1e033916f265203c46f490c9294a42ba190c089010e42ea0abc13b022e447413a806d067a168401b80e701ee40ac681916f095e055a092c18d00a6070495b812482af022404390b8824b0484081813b0f4606ac08b818d038207fc25580db01ae033413a8f69076e026c1bb8053024a0c8425e84b1091a40ac2dc8157219a430c8608465082a0c9c095415780ce021c0788c5d0d3237a49738157070e45ec15791cc870f1054a364321895e16e48db41258276045c88e82750b160ddc036833d006e039c07b902b1a0612bc19085b924020494907418d820604ec0d58117013607041c387a31ed213da090c13d0205041e902873d23e1040e0d581170136070423087a303fe3da406381031b72050427b4103838211843d182751ed206ac1bb8df70242041c232841502060edc0c68d450e3a499422c8123032616e47fe418d88c2014c0e081e102060edc0908107035637dc6a98c250cb2026c1bb87a304ea07047b481cd03b606342dc919e831b1054310818d01e21ad44e94103824206ac6a981c108c230943d1805303fe078432c80cd1ed2045c04d81cd00da040a083c12108c21e8c0e082751ed206ac04d81070f4e16dc8f347a7876e478c8e3900322e2102c074880a8c431e9c35a91f30c41041e0908d530382118461287a300a607fc0f08659019a3da40d58117013607340368e491772040e08184f70f4e4d742ef9271020e053c44e4e49824237dc2dc8459201904866fb81c108c230943d181ff045a09d47b481ab01360ddc09083b71c92119474e8e73239645e48f881930112101c8214e9da8be048c0c990009ce71a843908459256a4082090cdf70382118461287a300a607fc0f0865901b6033413a8f690356045c04d837700da13dc3d3935d0bbe49c407381070242392680a845923d1048623281210d421c849588e73239639248834e739e8a116480c9029091a3aca6fbcd530382118461287a300a607fc0f08659019a09d47b481ab022e026c0e6806d1bee040c27b87a726ba177c93880e7020e053c44e91df2242392618993649bef070423081ab076e37dc6128f692436477c812918f2412101c0c98e729bef3da46fb8e49082a064c2dc901b230e39ce07480891d3939262dc91d69bef16e48ff4d53838211843d18f690da52d162f88b449a230224042808b1f25316e12888d293f70c9c14c44618382014c95b838686430c842328461240216e49054321864211bc90b85b924450c868ff85b9241106ae04d81c103560c8414681c100a601b43d181ff024e0784066927126b90c860d5809b03820c843d18f6913f604ec27b49fb83560c843d181c1184a3da404d805303c2357c27b82a3028227ec62d8d1120960c4c83e4d11813606ac19081c10f463da427b8141184a16dc4fd4c5b939e16344e849fba14a422422c8fd6913b188435ac595080518864e789bb13224e7451344f7a23a4d72190c1ab070d0a660358415264906ae0e0889d03fe036c06b80cd1ed21e8c03f8db9076e014ca54806d03c2154c27b81ab026a0a64149936b111612c46ea89cb15f60bcea3a89fa8357227402981c105e607fc1168f6900fe36e404d862103b608440d583208c4322740e08c25076e41142dc904c86433f2c83c845920e90bce0e0889d03fe08b43d18275184a3da41db812f027641b481e806b06420bcc84f906320ee1054044818925b50c86189906885e7101c0358621031206b435a86ad06421c9c1798089101216548334953a13216e4852489d80a60872445c6270bca14c622685308c4316e483f4531889600da1efc5b9237d0e1e04d81c1051b014c0f084d326b908760e092b6820707047b480532582076a04dc1c100da0ec404d802302061e8c310929b184a2254a1d80e700a63da40ff80db07be09d41c383af06ee087481585bb1ec24a141468531065a4c1444545318b6e484a146c5b72409087607b889c82070ec404d85bb038201b41d8809b00464be4a1d834f12a60da408883af070e) (ReplayFast.packedGroup 6 0x181419c854f29150ce6401828d05260a9440983390c0a01c42a18819246a1bd42c7838789b620321b9c2590a860d1e764845b1e590ce614987e700e201bc16c940104c21f8c16f881885270a4c004432184ae457214cc2d506410a4e3d5828d0fce0a6414985e70c2e22b412887d30faa1fca190c0a90b0e08aa14cc7ab115a01b414c83c105261ffc217875916de0bd616a85851d710a66146848505510a4e154828d8ffe00242408526843b131c5fd41ff8d8e177c96841c9898e14ec27441ab80be413a0c9c2c7058a178413081a3193e47aa0b6c16d1e6e47bc901416d8cd61fec79441578b22109c2de412b8c36174c283412589b2070428241239eda2632081cfab1d8e31e2078c09b1be102f64188f8c8137026c2a185a8813712e44f2407986ba0d642c194d8801f003c02980810136031c9ee8525038201e465d81db03c20a3428080bd106e18d411340bd80a60704a54800f00f2020406393dd013603249f78525051a181405e81cd01e2040c6d2898717be095413686ef0f0e4acc5f0410381e2014c0e094a9001e01e404080c1018e4f7404d852901924fbc0f08525051a18140ed834d258e4cd446e40f181e201b402981c12952003c03c80810182031c9ee809b0a5203249f78525051a181405c81db042202f413a8cbb02760a140a08da5266a040c2a488ec8207428c88f8fc31c56408a078c1c1001e32ec029808101c6031c9ee809b03b61494146806d295201e406086050a5203249f780b901e2040c108827521de41bc7158fa08207040c879838321d9040e02981db042209d465d8103070641c47158fa6820741b47158f9e81e3003c0298081018e4f7404d8525017a048c078813d02063fea078c053001e020406393dd0136149405e80f12379048e029808101c63fe409e91b482070e0c7fb40f1870646aa05ec00f00a60204064809b27de031c9ee85290a4a070403c8605018232eca54806d08ee076c0f0828d0a0202e405e888b050a09940a3949d05aa089a05ec06d00a60704a54800f00f202040608477018e4f74302809b0a52038c06493ef0a4a0a3405c81db018a02f419a92c7028e0a9409540bd88ee0a141308265028e318435440b98526222ca96409b8382014c00780790102031c9ee850d01c632eca54806d0d8a148405c936f020602f4078809b024616e47b981ab2111048e203838108ca0dcc99181078e6a10a204dc6050a1a09d406480c5020e411487f8f7d22363594232832706f6021420a809b0532456488b8321215a12bc0e4861f02ae11c2083c4770c0a143413a80c9018a048c257861f249a055c0928465294a1a843908107082a532c73d4107a3e20dec08341258a1a427c7b59083010a0dec4fd8189030a41dc3479032824711dc25e812308be104c5f288b106f639ec8414123a13648747de8465082a021473d40f180a6003c04080e3024648148848e25018e4f740e080790d8a040c05e908d08ee148413a80c9018a05b420b8411240247e409291cd09620c4c246936501e2430a0b6c053001e020406393dd038201e43628103017a038c091908d2212061c65d8fb1010a019c05c92d88247003c65d81230b723eda091c053001e020406393dd038201e43628103017a048c2dc90948247048c2dc91108247014c00781c100f209d471085b9202a04ec8d841038246040c09d813d2355040e091800f1976040c7d981411f3d040e0b68123020602e4029800f0102031c9ee806d0182070403c86c50a42181413a94a9010a07fc7ee911101d2102c8b78193032a43dc17a910c83ff05b4091810300ce014c00781c100f2020406393dd0d8a4dbc05c8275030e388480a90030816011c9c6809882db048c0818053001e02040e0807904ea038c65d8fb123fe442409e900d271a38aa091c10300a6003c65d81c100f2020406393dd0d8a4dbc13a80e302da07fc0918141222a3eec80d81db042238aa091c053001e020406393dd038201e43628cbb01c64dbc0b68fa100a6003c04080c727ba01b406081c100f21b14a5480e304ea181429080b926de040c0b681ff010a048c7ef911b01d210548b7819506420bd488b4123810a003c0e0805300f209d404080e31976087420a938d024508760c3916f01d23fe20ffc073027604f46c1416d8206014c0078081018e4f740e080790a1a32ec0ff821d04061c74932816d027604f47d1416d84ea000c0b685b91f0108760ff800f19763eb40a08f9c83ff0704007805300f2020406393dd0a1a02e4081840700da030436285210c0a09d4a548085035607fc09e8141043a3f6c074916f0326065487a910305eb0a3c4458288843b101c0c3916f01d23fd20ffc40704ea44040c3916f01d2401c09d91a08357080c10e871909ca4cf417a82111b7d040e029800f0102031c9ee81c100f21b1408181ab0a1a038c65d81e109ca13fc0ff909f1ee6422410ec04706f20c9c1018715068d07fe029800f0102031c9ee81c100f21b140ff81410356038c2dc906e83ff06ac029800f0102038c4a941ab80e604d409b91bf0b72360a081d38d0206423c0a0906c8207003c65d93b5025e04d409b8afb201e3ecc8e79113221502e605c8102824b0704029800f00f2020406393dd0c0a52a49da92ff051e04940a3415788ee0304130888b02571f0414484bc817302e43ad4123a436)) (q (ReplayFast.packedGroup 6 0xf54607802709991e365ec878d0a4d1f865668fc714d51e361658bd702c2496429445278f1a149a2d2c5a513ce22743bd922d0f0619a43be875d0e9a08444ef81030b420b2c18882ab105a1f8440c858725be252a40cc85b17b91f862c08629128a193493488190fc1216e2f6858f18ae50343ab93130b7a10240da82ef111e30da40cc2cb251a162c84247e18596173c2e582c1223247ac17c85b08b4b279c44e877d0e9a277c08185a10fc216945ec86c517f1169608185a113ce277c3f085a517b20a640e686e910311f86165864d259e278ca0582cb0b021da453f85cf0b960b0488c87d68b4b1f842d2482d8556216c42e882d0dea2efc2de823326151efe3eb87e28b4b16049468a7f0b4a169c3eb80dd02b252323c6c2d90cd516862d0878d129e1efc2a189468f7f24cc9c7877b0de248b42f982e31d6e33a425b93132092162c20b88b303164d0430387bf00191e36458854311621e342d08103124e2e7c9c7877b245a33a475b84170b160b8c37885f3096e4c4c45993411e4a181c0e88893032a5202459c8b304a228ca493c161059e17cc9c7892715763f1c52e894105b20b124a0d38f0ef648b437a8e7d2626162c5d1928d1749249e3bd922d19d222e624c8c0a91672b4c946899291631e342d0810317420b8c5ed8bef17ce11ec7538af10b1e12646078c008f1b16840818c050f1a22743be928b15ae4fb4a0d8a7302122f8469c8bf68b43246459385a1165e22c45208ae3153922c654e86e9039a0a6458f482d8b1616542c78b29251a2caa37bc2d5015205f2335c64d0251040e0818b7d165a304417385f918062fd44a486ff1281040e08189471cea040c3358813117119ae08189428b53193419141038b52040c4ce866b0a86249c12f86f708f617b422b8ec915951bde17385ed288a1e3c3be877b09324eb4378937927a2053c2498443105a131c26486f71dee1d8430346f795921e2c4c9466b8206150c2d48927133a097c2f688b108ae3b2456641038b52249c59382e726222ffc5f7866b24fa2e2c2c5858f1166040a335cb2715a20b9c9d286f70cd604240a782d302f5249e6028b2f0f1a2b5c2f9825f1d924fb40848a73266a2f822d4cb7b15fa2abc5bf85a90bf2095c5718ec914a6249c084933516e925263cb86431cfa4c4c2c58c09181a45d45ef494185ce17e49bc814f17be1e2c5f58c0d088a4c4c264882d0f2522e6493894f12320b9c950858b288a1dec91685ed1aae4c4c4a4894b22ea24fa1adc2e704be17b475392291d8a1df43bd8e1703164eb4378841727a20d6c13e48b389b61b1c5ed48b196462ddc45882e717ed22c62f9860d0ef648b45fb94170b162f5c988931317e22fcc456c4db2715149e293883e8f1b1e34602489d8c1e4e3c2f98b2e913716942d380dc8e83226c3a08b0c8f3b00fc3ce474191361d045b1489ba2aa0b6c4598b2e8af70ba42bd4837906e261a446d2332751222e3608ee6906f074c4b7466b96f6300c5d08b270cd62b422d4c5a916f9206656a8f1115a5204e4a6880d88f6250205cc1cd2641002600480b8901700244454531801214c2403c0092505200e004901c8f0b00243c247ff80123d723fdc009254500b6004802c8fef0024a3f47f380122c6a3f6c00924e11f9e0048b868fc7002478347dd801240ea3ebc009169905be004816e8fa700246a647ab80123c7a3d3c009202d1e660048f0e8eb70024a1d47598012352a06ec00901b91c560049236806f002401b46c5a81a1b060e682988d3f0f4c4d9469998fa226c1f7468fa6fe1302335c2db0be6096476486f70212053c128866114dd18865bc8b7c8b53150c5bd434784b20d1a2d0c54316591646070843a83270b340c945199e7e07ba266c2cf25022a8a242cbc124ed11862bf83d502d215dc26d8d3a884f4b442ef8168881711ec5f6439b884612ba1c3c55b0a090dce6288c0285d7002429892f7006d0ba600486c0852711ec565428d84a225ba038c57f289d01be2c0863c80db160c200406383f22aa2004c00905260a9c1464029864e223200cc25702123b22004c0190ffe1214004402789323a5a00cc7d71026002403680290032009c1cd84cd00c60ef420581e106be0a643d540638012204c1bb853900c6118421340638736002440987dd099a200c29c8799042201c403785570c0a14643f183732802178440c80710a6e162c149831100c64e3c91a8bbf0f060ba417586690dba16f21b9c6050a321f8c03882d9103217b491a8373070d133600c80270fba076c3e9859108ee1fcc2668fcd100513362c1834f1d4614240f688070ba6203428c84cd040e1f8a2c8c06d07760f0429c93ed0816200a1cdc813001201b41cd83bb08161eac2f985910efa4a2c00c80271006078477487d3053228e22c8c06d0c1e184429c8f148a53193416983228a4f12647a74519852601c4037826105ee0a8227bc14f056913661679136895719c403b4489880e0db2213c8070a9e1fb219cc213244d0a960bd868b02f10a4e146806d05260a940048339084e0e6c4098803100e155c59a81bc87370e6c00444278012109c29c8339051a0a4c1528813100e11862f7860f0efa1ce43ff846100da12043fb84451172117419f83bb090b10bc3f9446188f61fda213c00900da1ffc24083bf08170d3c3f9439b89021ffa19cc0090526) (q (ReplayFast.packedGroup 6 0x149e87e80f727510c2e31685e501f248e2036c0090a7e01b44d3800900da0c2c2938ea3133d149e036854300122692036c52708f601b4a01452780da150c508889300da150c1858481001218249968e87140e27bc084948f10da0aa4293443f8b1e3a9a036c30b00da10fc75189ec887f10fc036c30b00da3a8c49388930616120429c806d1d46134c45981cd164a53649f287c102123a1c4c448b39dae2622036c8930a7e0c2c03689f080fb18cc31a822280db120429c842f069e1dbc2c1806d0152393403e48b189022272449c8930a7e23a2449c30b11263a8c46f489d8c9a130a449c54311cd21b632688c4905b1a5c9ca481382ba00da406c2e313051efe9c18ee7160d1e1623d8b3e82c7058c3c284950bc63e5a3c2c163092d13e627c8b5a8c432ed416d8b848ad30b2c3df430b8ad20c2a013c609004d148e89a861102121df40bd93ad0a450e5e0708226871f0e5c4688f17071e3c8a305ce451e060e2c8d445af8bda190a2b4c56909a616bc29c90390a924f940e68009133a20b476b45af8a921e1423d8acb0f0a11ec30586210a92002422b8b2104ae09bc373922d0b5e09445388a7305c64c4a3e0c63b174e32ac0c04785a07215a431085490f0a14e443685f31dae3d9c30881cd02121df4a6c93ad0c76160c0bd8bd714ce2e6c0b0833916e91e1630480090a72204c485893f1232160c7e28ed68c431e1423e856909a614e43e0886d0c4240e476d880c8c4311f423d84770dce4d24310864d09862f542f48583290e0fcc75a81248c4318247548b0b14da030c0fb862090db00244ce480d88f611f4a6c858317a91f063c2847d10191e163c2856909a617a429c85490f8221b44498501159a189c09290349127521c564486d839a002476b899c8f8300240e690391dae24623c2c5690a7253642c18549159215a429c94d90b06152449f800917ae2f745f08b1f0b1e17b412b8b8b284a0b9c084948f16e9169669286428ad3182404d4527860e2e648cb44f9979631ec54a8b97099b081c4364437869a521a15cce4d253a076c2279260853b040414e405d80b201740c0418d840e0ae4a2b8568824f049c0888526824b193492140fb8a621242004c12501f60c2c00484cd0a7212043c285a50ba6135427c818d077e003c21b885c8b4b03ec26687c10b0616923e0c0fb0616133429c8503069e16923c2c0fb0616133429c876f0b4b14fc4f8418d8a7e11ec4ff412581f60c2c00484cd004614e42f0826304ca1d6c283935d09020efa07dc89d099a049428080fb001214e4240818d077d049601180fb099a509c1a5889d00c21f4c29c84d30012049487187850902181414f80611c5e4dc4312862b11650a16313942081f71334449889d099a134c30285e9004614e428185a501f64c049399489050e0a1405b802481f714e4266889d01f6438c2d284d30a060184011834d0fa600dc4588539099a438c3e093350a9223723e0d371027604fc5b940fb8a7203ea2d2c89d099a14e4269850301f6438c3e0802300c213341a687d30c0a00dc09385a5001e002429c814300c218149b886250c5633e40f1842b0981227626685390c0a002444e848111f1249e23d89e891f3536431987a1116733e425f48b18a9220b244ec4cd0a725364449c5830f8315244eb45af8a92270a004c009087d0f0e01a83c28b5716143c2443785b210dc5c5858f0a7e288a1e1c03300424a742c283c2887f14fc50944378a7e289a185c5490b55002626680090a72018e30294888013008c266800900c60d4c1a587d31d46134c30285e903f2202c60c4063899a018c0c6c53909a6141c302829e80c714e403183bd001105260c685068013182424387c10616133429c84d327ca07642c2850321c618142f4802302920d34a44800f16e6369400482850295052630484870f82133429c84d30616161428193e503b2438c30285e9004614cc01b83590fa6003c405814916e60a8c3f9864f248e257a18bc3171a010c2e09284cd0b0615245ec41e389a6181429981fb03c50496266853929b203ee269850300c2181409281da80c7133426986050bd218240118539113a018c2c290e30a064a6c1858ea30f0a1ffc1d3843d0ca652242d780fb1c5d0c2e29c84d327ca07642c2850321c622742f480231eea10dc21f834d006e031c30293590c9e31f41858f8d01f2121c71740638a72133444e80631d46224c2be843d26b6194a44ec41d0ca5224e03184d30c0a14e4a6c850306a64c5ca4440638a7210dc2c194d909a6521c03083e703b634dc031935b1455049609285328787008c29c875b0fda140a03ec0230a72140c1e1807d0fd90a7e00794888293049c14f800f16e603e40a44781a5661df49d682df21be1e020a3c14702960144760488f9eca262a0c6c18d0779217652a829a86030c0418180dc90b7088c8558226905b11ec4ec48198a8e28823f0c1a301b913362a184cc8f1b1c5426144cd899a239a2d2c2652271133651084cd142216861518528899b27f44e6847b0b4213344dc82d909b2281a2d0c2df099909a6251849104d247941eb83d91db115c60fc8b548a4f057c71b44cd8b6e2e2a17fc2ff01b9009e04d8026820712642b840278b4a277c4f385a10206009c26680c304e211dc293402793ce16944ef85a10206009c266c90b1f8e23e2013c7e10f1a) (ReplayFast.packedGroup 6 0xde477e43df81b64d121a1c25112e10a4e3a2860e849b1d343ae944720a22a2a085c26107a21f4a00cc019021624840abc01902162c640ab82511495055e08584d1052600645a5815705aa02a4126933502fa2cac084816108fa24ca149c157021600645af806d13264e3c4a1877d05aa02a499a928b02fa04249368b4b02c22c2212ec58f05263fa2126c42f1d75042e00c88d702160064036815704ba2d141268b1104a22912126c06d0c1e1dec916877d0eba4eb400c847b049a094452389fb059e01b400c834304a227ea1a1c16124d6178c3d58496849b215c42c8a9b147e2c745898fe92626163c24c849d093609340c68e0684bb02a499a82d502fa0424088811327e61fb45a2860f0efa4a2c12e8aa1167a49b40b08b0084bb11ec2228615067e0ca40e68ecf1305055e00c899e8217042c00c8aa7162e01b45a085f10c1e1df49458b491dda247c59b815714922d6c3c08b07059e523c0b0810909ee3b220abc0a9266a0b540be810902c23b4a085c01900da28ac085801900da0f7c0ab85f11239055e00c806d09a2042c1ef8587042213243078f2d24821df43bd833f009a4a2c3ae845b068a0d0c45989050f6e49b448c825d198e055a1efcb4507bd0d1e2c392de82170064036834702161df43a69447123611544a78b30868f132448d82d5153e2cc459985f1088a183c1a3877d15fe361c0b084f784aa49aa268c0191345133e5a2860e8217183c2f8894d1555006626780190216264c27b84d104a223fa268c06d09ca134412b85f31d92042451c948f1f1513de08589d089a317cc307877d25163b9c9d6833909a1133e26780190216264c27b896100da1b469f688fe89ef13dc50e806d27da0fbc53d44f78be601b4307877d25164eb44de44cf82162f24085801914c601b49f689928377023411340198032042c4c981bb099d13462f9860f0efa4eb49a082571d92012464c922683771f242f9806d0c1e1e1c388877b0de248b43be928b04ae259425b82e31d6e3c9493a83150b3a166c0c381bb0f21133e00c810b1275006608585f300da183c3be928b0032222c4c94019821600642f9806d0c1e1df49458a530cc24eb40a782b51706058460f4019821617cc03684cf00324cd2267c10b1765133665d8ede887f07349a043df8c1e1df43a686c48527040c2de42678932301a11dc47b1505075623d8c4882af4954545924b04761b42086c47d0525042e0ab810b021a17cc03684f682af17cc036860f0efa4a2ca0d84570217055c49f815704ce0434036810b087e0944481410b8be6183c3be928b28364d04024877b0de2095c14084e50422042c2298bc5099e13443d681d482af04343968157087e094451d415780da043413384cd02ae1cb430483df0b0617a416a80a9266a4fcc0be81090222044c9a587ed05521f042228615067e52fc2858503028e2ee44a047c1887e2b921efc4811d4610bc15491b5057a0f7a396c157021a01b421f82510be6183c3be928b111626020abc7c112161334086806d02ae10fc27cc25114f9055e30485f30c1e1df4945941b021229740ab44cd91ca13e4086872d287a030c266472d89f217cc086806d0c1e1df4945888b04a225da27cc10d087e30aa266cab5099a28da0eacda903a913be65d822a84cf0434036826709de17cc27bc60f0ef648b482392b889df17cc307877d25161824520941b188204241708a5d11cd0b8623e927c84cf0434133893f00da26e421f896284cf099c49382670be60434036860f0ef60b84138843f13a62ae2170c5f312a6242a0abc2d502ae1982133c5f3021a01b4307877d2516506c08489b904ce222c170843f09f10b86a478251150d099e2f9810d00da183c3be93ad1836099ca47866109ee2e020abc1812696055a133c10d1836523c5c084cd14f1046e170811b04fd043608688da839f12340ce92e2821b01b44e585f314d62e74306877d14ce29b408689d518aa3a2a0abc2a904cd04362f9860d0f0619a43be928b291e13bc55f8b9f14be22144418bb71786095ca0d826d021a042c5e281571d160d9424e81cf099e0bb43964a6da75a198499a814f17562ed4a47937916c9299e2f98a670c1929ae2f9860914ba183c533c1090efa4a2ca0d898494bb1204845934b02f605e431a88c5097e130c0d0868b003a04b2285c58329ae142a52ac2e71d15294e79c8992803300644c94a418be6183c3be928b2836116479649bd9dce25f419c89bc9473094452c4a338b060d3478c4a2b934a25a49f6898293fb0ecc2ae49fb949e28f474549e3a60616f24e9c25f116526e6914877b0be6095c45949538d821f3a4a7c4450be201b4309877d166e13241388d87153e096457f494d96824fb4522479985a2318a28cc5f116c1135e21b8798888f0b3428c4031806600c221bc4d7086d0a461488f58844317dc11040f381e6111a114c2290ae9252e3248e80903b063c40e4075807e01d24a4c18b1b290e761ce9464928f08fc63a4239880e4c620dfc239037d034e2c080d2928b4b2454847f7a9221fda3f1d0310fc5250e0368b5927da292a4a0c6750f3d24fe484843f122524ce0368ed11325249e57a8aa7087e2b02485cabd153e10fc56f48f98b061412468c021014e017c76648b389923cb42288662881711f4205489385be3a2a3e0c06d1236255c49a8b4f12b1)))) (q (q (ReplayFast.packedGroup 6 0x2b0c00288028da300645638aad1f322afc536814f0f11082e1a3801911be1b44307877b245a1bc410593ed147a23cc4ad890392061ec4517c4b7148d256e5328a5114c2083e26d8a6c84170d1c368860f0efa006446f820b041e2afc12888f0841f4eb4484894f04a228c2105ca9b04a228ba08dc92b12b6489c15a923f0236082c075820e8bfb131c2fe46d18bda17cc3688aaa868f150c1a388ee91eb4fb454c46d1a7da293a1a3d38f11ea1b441688783068e237a47ac8f511d528ee9c7877d0e9a5034264875d1462421c0e886928da323d49c7877d0e9a1394197940d0da2264a002c58b0009111e1ea8427088d26668f9911926b21f5a47ac8e511be18942bf88f524d2172c32682d1247a241c47148f591be28ec26d899911be29ac53688f4933315fc3b485cd1332241e36392d10b162f3a47ac8f51f8e241a536d41714cf162c9c54a3b91be299c2bf87690b9628ec4ccc999121d299e53584e514da4fb45334a6d922239844834a6b91e63f1c4824a6791e623c4197934094c74a342d3894094bb07343744a539b1e08c46cb4221a45a1bc41104a4b89b61fca3f7c2df0fdd291e9a0825715863c9467492750b3606540064a39a7da2a4a4f1c0e3087526669f688fc8b53137c2d449438c56189c25384c30c4a10bc82a80b7085a4a62079c06701e519961be8664853f0ec414f42eb8f860baa213c461084d2476203922e900f032440347ff84c61ffa3fac25704b226623f8c7f10fea01b23f8c9f713da2474108831112861fd43f849438c9a247416881570fea28e2134d40b04d2250a3faca4712391fc69c7877b245a1e0c33485ed13e61fd43f8931318ae163c4f144af9f2e12ba523c58105a2088a522c55d1be128e69678c2c923b055c51c891c9483150c5104a398a8627ba4a2c54312f124760ab89f713de25c45718988911b183c9f68aaa9073260451093ed132d1a3609184f126422bbc636938f0efa116434643678c120d9c57189448f571c1c3d3440b85c229a42058fc702191cbe169891c850b0b541424343a6b63f220d5c343175503ee3ee80fa82af237c0d5815714711c963d584c28da709445ce4527888a495a194c2d325d1055e0ab88df0b420ca451587a50a4d03e607c92ac8b53098c66645278da60b646138e8b185511d6293888c874b0a8c2d4432993da15f431285e9024a237a13fca4b259e293a0abc99f13da055c46f81ab8b0a2fa20abc1ab1456055c2f98ad908ae20e20abc1ab11be28ac13f81570c9a0b4c2f9860f0efa4a2c1d28457283509fe51585f30c4e237c2f4857d024a183c3be928b0452506c22b81aa845326140f6c25112cd06ae46f85f3145617a4306877b0de206ac2c2847503da055c81392691ea61da42ec80b706524f9416c838f1c1e29146e38a4704ae181c33a89c10e5e1ca413f8c8d011610440c3850d001907b623a81ab0b0a237c16a81ed09aa08a223ac1ab0b0a17a446f82d5146e034c0ab41ab91be06ac0ab864d145611d41698c23259e307a23aca2b0be618340d588df02ae0b4c3268a4108ea1df41d293ad2516506c084817b029e26c49bc89f6874b264c9678ade835715f446f85e90c4a04940d581ed067e28ac2f9860d0efa2b643bd86f1245a1e0c392928b1dce2eac6118ec3096e3c94753879d183a09442dc83a5225625ba0d5c57d11be17a4515947903da06ac4d889f704f2505a401cab9156e12dc55641ab8c4a04941678161121606ac40182c4948f19340928f4f113a4d7c20d843b07521b6223ac0c305a605849ed8707261214a423a889c948b16144c982d3145617a43268a37259e2bb2520c2d30bd2049451b85d9204e142405b8eb525564f8a51fc54f164924de49b88fc94770f542bc493784a224da51cc97104a2271251bc64d123928ae29c87a100d9249e2c1892693f71fb440549d3990a272e999820a937b0d3428549b9a2c607b24b2c25112d52586096814492a710bc395492792a614221b9c92706e524ce499803692a70cd466f49338a6224ca442c2e9110a00da126c5bd084a09324a7c78b056916c62d88bbb16291e2e0a7878a929b12642c581fe92871b3406e494185820c34160819b24d515b6271856c8e1338ec384493f927e0b9c1718b64927f2bfc16f8b0e8adb15b442c491b9d7a246c8754349869215fc1e98ca29217058422583db092d036e06d8eca914330a44858c7089c3138444245b1972a2f1c16d8b568adb0af4174856d019a16c2337c66f114124ee2fc86431afe1e52337c66f05ce2d0c5b3493387b60cf2493c345185d24863128cbe923b189c31e491b86fe43b248cc5250ae9242e2ca8c6a91ff17d463f45b189c2216493185b0910b0f4c6b143e18c4e18b431280b71e760f823cdc55d0f35220e1e98dbc904f06140c386f903ca1c6a3cdc09b0db115ee78688271cda1e6a289d37f0af50e161c28ede8a23220c28885132361220e8a2850f22a115ee21d841d0ff6033c2bd4385a28a0e148a448598aea15dc04882e890af4e1c18f43e188020f82370c23104a61b8499f935722b50e3e123936082db0e3c0b647c19e623be42b08f408f37209c3cd47ab883612fa3c0d20d23f615848be461596d221941bc88728c17182c30a47458b1e1d92268ce0d09a25334781472d88de46c230acf0923720e148d744f7a59a4dd425e44d1a94e) (ReplayFast.packedGroup 6 0x18721f1c25112f10f4e16c80b6846f06e411b865687370b542c380a921a90d9e871803703b2135a1aec58f17b90d4624c8440853b0a742f2434d91fe25ea0f4c28903d10d26312857d02490c5e1ea937a831b51143be875d275a0d942c7849903190c3e26d8918861b0d341aa87d285f7165463d42058ece081474c42eb9326074c4be427f9dca0f8a052c351014a46b2072c4e105a6029407291ac84d3128c76e9266849b02a40aa84bd091a05f20f4d2e303d1082e23d847d13b1072e3128a4a834b0674254406f8c4a01ba017c58f0499006e00d802f06ba454a0acc2e90d8d03961ae89b321ad02fe94593ad0da1009e002943d041602fc21784e504fe009a05fc20b013e006401384e5017e0d2420540bf800a027c00c820b004e11dc25e87c7098618d425684e503ba03942a18477097a126405f40e582b21f8c3d38f97006e0c3412181ca817f027c23d866f107e280a013c09f0032001401382d50416069414c860909ca12b415481e1017e0394817842f1baa46f42c58499002e29020d2c005004e02a416a820b013e00642bf86250c12139424081a501ca0c3c2a18df10f3d02fe30484e50aba150c8de4027813e0bac105860909ca009c217855d0a862ff2013c2eb0416027c00c857f0c12139413483d306920ff4013855d197602fa134c005013e006410582eb09861f1c25e8635095a09a430484e50552150c8de855709b60c5c1838afb13910bae105809f0c121394240855d0a860bac25982a903ba43cc8e09131031606a435886af267e4cf46ba85971e1232ec7d342eb800a027c00c820b0902139401386090aba150c1548367059e138417582fa86cf0c3c65d860a862f1f8c668938a861f15fc1fe84010d3e060217dc09f060e43cc8cc8a3d06264fb455f42eb85d60f542bf84b325a2177c2bc42eb87aa15fc24242698afe0f542bc85df05d2057c637420b8a86082a107d3b92701082e002820b05d609a4107860e85d7001410580a90c12027c154801909ca03948de82eb07aa46b40aa83a7090d039605482110aba03941bb8d9d1f461ddc78242eb800a082c5a38ae70d823b5a105c7a50416109a134c5f30f09083e3be928b131a222c3c2420b813e001400c81630d1e16c41054163859e0f3c2ef8162834b04fc99a415d89ea0baa04fc543013d05660ae8c3e813f0014134943d013d03961d683b3297d027e107809f01ca05643be938f111a2a4a0acc4e50e9a048ca0640e59326133c47a409f861e13940ee82690afe18941078609013e172c26d842b062e155c0919130813f09a42bf809f286e50aa04fc00505a609a4107830f02c605641cd8367034a144c04f843100fe03920d2c4e516ba4eac346415985a60bec0ac84e320be129c0d2439b800a0b4c134820f061e058c27281dd062218241cd85fd0a26027c0c0938b0b161b3418d82d90dea20e2366c131027e04ec07284310aba428c88f913b24423f0c0ca8045043234f22fec20f0c261dec00282d304d20c3c0b189a118a62b9c4fc85fc8a27226c9c544e385f60c6a187c7b3041e09a400282d3061e138c2568885022205ec0af8426895b044c86b430f841e09a40b4830e885717848f643cf87aa2a8a1cdc57f095a4c6c1e7416387aa1b1c607816307350c3e1878ab518b229b45a3442795ce0c3e9f68a84841f0014134943d04d213941078477113a10bc13fc47d004d083e002864d05a60c4410786130efa4a2c9d68811061e09c43db93830da209fc17390d2861f083c309877d102200141348609061e10ac24c84270cd510aea0591e51d6210ac3eb866a861f1934169892109ca0774191830f1e9e21b40a081390aba34cc6b68cc10f3a3642107c26909ca2aac28989931dde083a289caab0c1a1e0c334800504d2144c24c866b05b21b32187c64d0afe49e4187866a8f6f296451d8a5a884f0b64213883f15191b3641f842715d90c3e0d1830f048e4e2a289c0050c9a09a42bf927923ca109453385bc84d31fc40e682690a262d1492045138b7e170c9a142698fe2073455592410992264c2628f110d9a11dc2728347000a2b7456d85810f1e2224169889d15c201742e681e11e9629fc2bc851304d2254a366c7f1039a1ba4366478f806a3a4a3c4ca7f0fad1b3656d87f114ba1fc4272800505a601740f081c5006a502c0e6834715563c443e789930b022b84817857914fe173456e842111361b341ee46d1a4da327492e468f94722bca1b3c60906ce2c2a276c19d0d1d133e4c98ae3151d0d1e0ee87f0841f21b4013420ba54225343c7411b867e13b2002c543068e0064002811b04160d1c00c9341039a47849f685f30c1e1dec378922d120623da105c5f30c1e1dec916890912263adc25b82510b16244494688f082370d1c002890527da00644798d210dd100161058005099e0d1c2f9860f0ef61bc4916877d275a0c8412b821111be00642af8119041e1b444a7811a8da324c43dd8a2e841f17cc307877b245a24f4492820f1271133e002820b04221b443be84ce8da3133c3c38711275a4a2c36883470032157c08c891512461edc18a883f0dea34a49c1824f0316166c0e886568da30d1c48b4005841608441a380190abe237c555860f0efa1dec9d6922d0de2241436880051566489c15a923f04be45ac03481b9046e195c489859b1d6d00161ea894f1572)) (q (ReplayFast.packedGroup 6 0x1b8c4a48b028e5b1a7499f93808e37451438d914c8e5316e48a8471ba1b2062c03582052292102438d85d9a67e176238dd0d9031601ac1029149081244fc8cd872926461c6a394c0df1dbe1a743b9471b840a45242dc915101be3b7c3b6850d2a051b8e117913e8d3b08148a4869d22961b261c091448d3b08141c28691a28a01ac1029149080e037c7c485dd267a436406f8f89010a44fc117866fa5ea061c317c13720ad17760ef813d1fcd176e12781ac840b03840718f891dbe081468b45d9a33644fa2b3c3892289148e0fb877688234cf40ef4319831606248a68f5522810ba639d9140856712b40999056840b19cc99e80e31dbe03847c48e5d227d07de10a913e82d73424683863c81cb1324054875f084a081205ed29d1c9a113a052c16b14ee27b405280e5017a00240b5898d27da2842052ca1901ca02f400480a511ca281426985830bd21814a09816b0422058c4c689b7278607342848355031b0c340acc5a9101502f650280a5056618cc05e83d51a8d02f6072809f02b206345a880bd18d10636072806d014a2394502816b0422058c3048ea3082207dc5828aa5063206345ab41f791ca28140b5821102c603942f9860f0efa4eb44db81f705d110460ac80e500da1764638941716a50566072809f02b228544728a0502d608440b1858f16ae26dc174c0e50c1202947518b0b15e62394169816b0be6148a0acc15918d10ace072809f014a2394502862705a649ec5a88c69017a162c8ba81598b1e3192052c0e5082205640048a05282623940b5821102c60acc11b80a505d205a2208c8e5140a05ac108816301ca10444db8a1326222862208c9a311ca28140b5821102c603940048779056705ac4db8a130bde183c3be875d0dc62852103c20705650566072809f16a22394502816b0422058c3d98c69017a23940ac8a04817b2394502816b0422058c5c882e701ca16bc05e879318ca4eb40fb41598b16228411b80a502b103964c680e5142e239450286270bd20b4c32586c913d903960728a108567163c15985670dfe16fc20840e591ca281416986270bb63a4450b40a5814a03922edca1713da05ac0e98a05042223940b1857f136e096450a82070bb60b6469345db8cde23922ecc8e502d608440618b9288231e5c989433d82c21cb2157c009107d05ae0b58976846f057c2268c6e82c7058c061416b93da50f447240d985aa089205ec5f905ce190c3c993ad0f164de205bc1cd14550286300861a80f711e494440338bb216140198503069e01ec1f98cbb16d216ec36c407b8c5e089a019c62f0d3a18bc2c28227014250f4019862f0bba17443128585042201ec05e831f016e036465d800f10ba3a8c2a982af00322dc205bc62f287a161401980a1042201ec05e831f09fe0fe405b816b263e08dc157c5dd0ba218943148cbb10ba3a8c2a98019057a2a247074237a7321dc436f8b6910e61d0c15784071cf105ae348800f171902de05b800f17a102f627f83f9017a20c405b830881b3209c39440bd8c4e189412388c8816f17642e8858b0a6e4e245e88cbb118a30a203dd2bf177202dc9cc87710e5227049bb8185171a20c42b08411046e1d0a019c58509fe454ca1e816b1bca189c31280d7018a03640c1833d00663e349fc81a31af60fe45dc937710ca1dc438d8b8913822e3405e93d900f6019c9e7941e867b161427f9153287a18bc313868f0f0a0cf43d2831f034613044af433d8bb2176c95f833c8f4b13fc0b58de50f4a189c4af47a5818a035c31484c3098236e40d090f110e61b7c74f861516d21ca4203951716051e1631794308e832bac3c2472d8326302a1a4c5e906911c0e8e1872d20e51be675193fc8caf149412293dc8a7b1574078446b891a4c521f0cef3012d0e3e20d87e0843b17bc10e853c847f02246aa420988d60a0a0fec05d03b5063e01083e10cea1d0401083e10c4a18a40198035031e0e3c5c786df016e1dc494b87dd0df218549d082090e05063e01083e1031e1d0c5c6823f00d21d040fe89c108221dc486d87290372158494e88270422195a0fecb8d0bb217440108033006a1f7443985370c2a21942db837b0db236cc5b9418f8e8200841f08033006a4e1c0fe8771179a1b7c05b80d7048a1f7494b8b8d10e6185443286f900d610549d0818f20221c0a3a0c02107c218bc3158629006a1e949c386df10ae1d023d2c62f0c56189431487a5071e1b7c18f87408f4b17642e88625171a14dc32e43e18c5232ec04080c901c64aa41f0479d8c1226f40ab478589aa3a0c2f482cd088e47ac0f788830fc61e9ca3482c7133234c45318bbd0395102e300840a84fb17e413e8897250d1d9e0e687f08e8f081c3a3926c8d9b002457140798c0a134c21b948706aa14cc98b80788d8723e40ab46c187c6273234fc1d90fed1a3e0ec81d7006d1a3611887f88d1706cc361943e8cdf192c094461d853e509a305c09f003117f6046809107f916c67cb84b08a970b1c2f081ee879f0f541e785df1ac513d62c18e8c89c70c1c05b44e18c9a49ea26bc06d0c1d087e02c868b27aa087c92444cf8716152a25ec40527e912b668992e108de104c7958822894f25cc12889c687bb3b941ee44a39f3e39a41bf8f9c890b01940358efe88633fdc73f837f1fe910ae8a284132299109e00486f4846f01a411b440b8a9a) (q (ReplayFast.packedGroup 6 0x10ac0c5805f25ea3f84116905703321fea08fc419000e047c76f83b50875047e08f86770d661064003843d096606a40c5914c823f004c7f3803d0832001c03b8377087503d60098fe707d602ee0ef8f88812703a4411405f88be11bc317914a80af06840969056808f0e4438284bc8027451402380571f12004c08f9056802703d4003804700ae3e247b78587014a04cc8a5801322860dec23289d9085e45241fc8283216203dc32a8dd480af03d4099914b0026450c1bd80a500ae4524217805f01ea029402b9149085e004c04981332296450c1bd812f01763b7c8a383ff081a15fc701850d04c502ee099914b0026450c1bd8047025e3b7c9c0867125c23d148a69295017503d602388de80af04cc8a5801322860dec203805708523b7c39a812f26464ad482b405f8b46415a009c01322924514099914b25363b7c1c481330026452494d8edf008e39047c4914500be452c9c086711a26045407a80f720ae42c42328ea080274514099914b008e001c2038381040a1cd4398933f036a451c10f8f8927023b7c097905721b211940c38012843f0fb43674205a28a04cc11c914a836b04cc8a58381008e4c8c99f92b10f163b7c9c082e91f1104ce09e9145026645241c2840708520a2439a4133829645140528047027a12cc8a681b5228604cc241905708de081480241b5814a12cc8a6813d1dbe45141bf804100ee0acc338414b8902029202bc3910e0a4fd2023c0471f1205c486c90b1030a052c8a18057229206a4358933f07223b7c0da813d229506d60238f890296450c02b914921b205c4858818503521ac499f83911dbe4c8c8a2878b073d015e0a59143008e3e2486c81712162061402b8edf008206a43588191a67e50cc03b4057827a452c0a59143008e3e240b88177014a36646cd914506f6015c1f5842f07ea49248a6849508be2f8a02bc14b228604f48a580471f1243640b890b1030a015c0528007015e08440038d991b3606a435893230d7a3d148a6821f0836449421d804d076e44fc8a781b519ed052e0238f8921b205c48588185014a052c0c88209a5363b7a0c8c1a90d621acc99f820907e636646cd821f227e10ac0c8414b808e3e2486c8171216206140d486b1267e052c76f83851b1d052e8a49145080e436409e914b07020b72023c14b1dbe011c0b9c3850ee5011e18d90b102e643640a58edf008e450c05280071b32366c1ba914b074e12cc3cf914d07e2062c1ab81a9228a139427d857d0d6210ec8a7806d0e92107428884ce86eb45141c48522863743640a58edf007634fc7ab414ba1b2052c8a4813d229645141c0840705bb1e140c383a308ca004c356414b808e450c003813d075604bc0a54047808e452c16e9057027a0cfc76f90d907461ac499f943327010b760238133229502ee8588395270219dc3598f5721b1011e05d9057228a0dec0238d6b025e3b7a05dc0bb08ca451205dc2dd0e3a02ec8a242dd8d6604b61d190d881770c9c1bd804706da02ec09690d8823f03d4a4f4067883601048a2802300ce001c0c3925b25f6380c33885110cb61c9c7aa822d2282037416e819d272242c2009d2e11a260db4009811e85d3001c36783ed228e10142148291995e1cd2144ccaf1dbd0a0e915839e840b3b7c1f98f8907ce451c102838b229e103419682831a160dd2141cedf00761cb438c42638cba0af48a842099aea44920a5c7b902950816a24938083ef16648a841678b6a4542003c0070e3503fe2379144818b01ac8a24007800e1a7486c8107018a450c07f8edf2796457a07fc0c52286037c7c480ff000e4364083907b0cfa196c0fb829102ce415c9d890b083ef03fc34e807f051103fe0629143040a452407f8edf1ade1d0c7c440ff818a450c00390d9020e08148a480df1f1241ec34186b30b72454410482e8818b001c86c81070d3a08148a480ff1dbe037c7c4808504c6452c1d7914500d6101c062813d1fce010c0fb80950cfa1d7c3939141046a0a0c8a840c5a1b203fc76f80df1f12098c8a583af000e1a7406280c705120a440b39057216232dc2ee4289a1b2450418d93e884c7001c86c8107040a45240d486b70e6e08e48a2412d83ee3732083c189030e4504148905681ff436407f9057030e01941029149228a101c2ec828881ff01cc03290d9000e1a741029149018a0a4407f812d2282098c2458fe7007a01dc8a28671080e041c01691470116545a245c0070522450486c8133229606241028d2b22910a2634e8d8e800f08148a48729000e3b7c34e8d8f040a452434890d90e3636646cd86770d6616ec8a782890d764502144c0c9018a0a240f88ced0986147c31a864d1986122c4f04007a28a08148a4840701be3e24348914b0d3a08e439a873326464cf40ef8fe70eda001c1b6878b88ca1e1609790568edb037c04b8f888d231a443b68f891dbe1a743b9d381007635a2396d33d012d041e7c48edf040a4524203869d0e5a041a3b6c69d01be3b7c6c7867125c21c6c06f87432286436476f820522924514203806b0d3a16e42dd9151229e0eb43af91411a7614349e69307228d1d7e16c83132a2e0c6c43d4743a1b2037c76f820522924514203806b0d3a010470180770a1a4cfc2dc91511a7645040c49515227d1cee8a485bb229d1c6e8a691450e363e2486c808500d608148a484090d3a) (ReplayFast.packedGroup 6 0x49ec4ef421f8c4a189c0c790e6841b275c106943d11b908364f2896f041a01b404d877913b50836052820d130e27949f689df0bd2160c32688dd0e5e276a106c8dd287a06d2019c62b006508261678f0b102649aa102c03f25861a320fbc009271d07ce30f80a483bf0c1c166894083a70d2ca1340ef81de47820e4c25113a906d614689c2835b004420141a5886e0d9a0ccc1c90e9648b473e846d0a6a12dc977419199820616716837f1c3105ce2128350814315340504167a672027a0b2d2cf1325058e953822282bf134ca6c812d057105463eb8301003104ce237827a825b4204282412386023cba08fc98312d2074c4d2411da57a2882087c63d0b9e0b02072c58f0b0e0392083c89b2519012e0be870701c2012a07fc1a30f5103f630489b902ad03d685e815681df13540f781d703b205941ed803681db0b2c17c82c481a3160c31385e9287a058c0928ed5003103164c9806d1e5902ee2f782930a3902c69aa803f194d017e16f84268087017c65980430d824fb4033c2511309017e02386c1008632cc3748966808f32cc091884d04a21b0402180470efa1d344b8805f068a20dc217833f12ce116c22a888f065e4e8c93b827112d5017ea2384e905d613140b4888e808f183c2f88972808732cc2a186c0805b1fcc342401380460234058883c802316542c78a22800f436400380431f12011c008806509990046008802d228e103c0c5808b25b202ec82b80c5000e45248a28013070a0e040334013805a451c196933f2646001c8a480131fce122402f8e6b1dbd0316008818b0d62176a05dc0131fce03a4008818b049e06b435891451bd2208a023d14506ee001c0089149031600b48a3832d008e450c05d914b08be122445b871c808f00b48a3832d0022001c8a4840f008e10a476f873500be4c8c24440bb86ee00440c583af05124f1a025c3f509424c22003c0bb018a415c09b86e300263f9c0039143009600b48a38011081e062c0458edf00ca064499440c58dc6004c7f3802d228e0044207818b011603a407f93728177452c0098fe7000e04b202fc05f0021019e09b914a800f00440098fe7000e415c07f916124ca19dc94d83051dbd001e94d80672162001c016914725363b7c0328011081e062c04592d8800f06640478007045a037420e823522a1019e76f8013207e3f9a02bc03d27a500460169147002210348a2401180224504062823d002245040c4802d0b26451a008c0131fce015c8a5812d00ce082402b914b0ace004c7f3803d229a019c89f80770ce64cf40088e5d1f11004633986950ce24d4c99f80131fce00f40328007227e0b640169147011a32ac3ac838f04224544a16822d072608fc106935500220614087406780863e248a4914d000e02343ac872880af453402b806701a2010c05d838481a3453402b800703e502ee65d8f8880cf453402b80131fce001c03380d11dbe00f403b8673267a03b420d84b308720fcc05d40ed80263f9c8a680d11dbe00f403b86710cb6344c0169147228a1034035808b00863e24076905701d2061c08e872701ea06740d190b122820b940a840eda29a019c0218f8900b6023402b89d9228a00b48a3840d065a004c7f380d11dbe00f403b867125c20dbc2fd806b08ee022c0038d991b36068407a8185020e0624858914101fa4d2c3ac829722a20cd428a80370362194407680ef0b8a112207ac08d005a451c206832d25c20dbc035808b000e1c9c11680dd084607da068c06700ae001c3dc4067805a451c8a2840d065a450c033867301a20dbc035808b22be3b7c337850d045a1664987915081a300b48a39145065a103438c8067a81e00b41e3914680af015c1bb802d228e4514196840d00d6022c0098fe7000e0ebc1d68edf229e00f403b80230ce24b841b785110eb2545c8a0405786ee00b48a39145081a01ac04580072286015c20d83b507663b7c8a78e0325f6008c288867106321c9c11680dd0342019c82b4057a28600b48a391490e760ee40238ede805b015c7c490d900263f9c021802d2286012c068811f01ea3b7ca198d6a80af451486c805707d645240b390b1010e06140b9815f02660244003822d01ba068c119914082e7101c03592d882cf04cc0d2815f80ae0fac8a4802d22860de4203914d08521cd4148932302be3b7a099c05707d645240b390d880af4364099914900ae059e20f816680af45140b980d10026366402b8edf06d2013c16a81b5096a1984037848d20b106d602b8edf009e0da40b980130662198202bc133229200b48a183910cee1acc203806b02e64364048800700ae037411681b5095242c20dac087030a4b620b9d0d9026645240b3d14d031606a48a2802d22861ac499f83911dbe4c8c8a6815f80be0e7a099d0d9023e0342056c379080e208c23786a10e423512016c02d1f12010c09980d0805b0ccc1f6805b06be00b40689307075a0e9c8a4914f0842059a016c0d1260e0eb400383ed27c6438c016805b015a51c40af80130cc10346068914a825b11648a140d18026115c7f34043a2924514203812d22961b240098fe70086025c0688686825b04b40b98ede825b004c7f390d9026e04b2099c3e7023e4362096d057030e09aa07ac3eb01ea3e243408683267a02146f486b31eae42c4096819d091a4f9a096d14500d6004c7f38007229a))))) (q (q (q (ReplayFast.packedGroup 6 0x206a077d3ad11761eea050c853117621d2045d3ad109e22ec43840858fd203bc3be80850116000404f877b245a4eb40508861119a233c2f9817710ea05d416c82fd118d05d63218e7d02e905de0438089057505d62c5928d1011028604280a129360292045c2d10002027c3ae808b01124b5c46781750c9a232a0bac0a1284102163be80850eba022404592d710350216000809f0efa1b5c042808902ee233441d821b039a055c46093ad000205d406887c882ef4e24000809f0efa4eb40bb88351042067c0ab881f117620943d880d11065067e3be928b039a3b9c40f41778fb2000404f877d275a1b5c04280891176086c0e68177033e1de4402419f8dae0224042821b039a4eb445d8001013e4a2c46f815705a6218443a941b02c23f3a0bbc001117e21c40ab82cb01ef138405240ef80021fa400480ef01ee4fb43ec40f78efa1fa407793ad01ee4ce43be80ef0eba49540008009275a05d40bb80a5275a22ec438800115c217342e58879120e21aa0bbc77d275a1d74077925502ea0004004884f014a2b842e685cb10aa241c4254175932622ec43b40f78002059c41288bb103d03be3be80f70fb21df4077877d26724eb445d88770afa18949d688bb0f7617a40cf40f7a75a02d442a88bb10f20bdc3e684d9118503be9d6885311764ce443a40b58002022c0448e7103ed000600087ac80f721ac07788a88003205400080a480af0fac98440018bce02d4043808b0112192400080a10faa05d40bb90b502e23fb487280f700f6460c261837700ae3bd41d5845922e505de7a480a10bce19243ea817720b2415425d847f040105de7a485e70c9202843ea8087011200c40bb848d094a332481690b30112021c100847f216e119444f4201a742332a0bbc649097e130423f93a082eb179c3248f4901421f547a18d1102ea34447c88649010a022482c8fc120aa3e3c7ca84bb06f211fc44840f78c92028407b4175891a468a07bc47f061502866f281e50116022468c8dcb0e2e46546e840018c92022c04280890002379466b8dcb257e465426040018632000203dc649266e1c942c84001999605d403d80a1086a11fc6698649097e510c0bb817100020edc09d925280030ddc000848d08d60cec01a812101ee0214044856320b215bc7998e671f223e6c10089471f0d000600080b5011602147bd93d31cdd05de23f8435288618ec0c0804f2612007432484bf033a33240a24175814201ec23f8649011602140448eb9266e10b425f817702ea0674258848d1f2505de324847f097e3d0c0bb804f261200740a281a119910286633807b80f62114128881e80f7120c19a86490bce01ec05082b70d3220d41288886856f021404488a9105622441a285450db50286324927b063501ee24183351d72192430f8ccb2346126415b833f11761bec37e873f0d46022404288a7014220241a7807b04a222021a7c25110f5028605086c0867f022c042886710de11e443583e907ea3ee219ac649010a0224167861f2346126415b833f10ce21bc23c83350c02028430d88750a720d1436d433fa34612643248085011222ec37d86fd0e7e1a8c45382511102221c43d807b0142202215bc087011220a44178825104217fc15b8840866b0b3c433886f010e0214404836b1f6605d48624331a5e2215218dc87d04a220aa18cc14710290c2e7a485e705ea1f540458089112222a41b088aa860b446417fc5810f110bf657085cf23e50be65588a35067a2b62174c4e505cb1824021415da44e1d8491f40d985aa036402e815c85bb0bf417f42c1812203340679414854f18a427142678f4e0b1a12ec675254a0202126c57520ba15e2116c3990a32313a0a3c2a7028d067e09280a4828f192c0a380a4825f1d6418f40c584ce0b7423b80a50582115423e847b13b210bc0628583069e376451983fb25260f341dd83e51baa18d42528e5901ba05ec116812f027641ac8cf90eb033e4672062c0c508f6029423b806d03aa311c9c787830ef619a4916825c818b11dc05282c104ce11ec23e89d9085e115416e806d05ca31341f285ed0c6a03147bc824d15010b9622b8455158a3a2495c426780da099c172847b182a2b14609426784ce0b9623d8c1684cf055c0e6806d271e1df4945826705ca264a133c0a500da4e3c3bd922d0f0619a4105858f04ce3fa216ec477014a0b0403682dd1ec62a5c307877d25160ba42178ba71baa0f2c05482f908f630e217cc34f1bb2107c92f8eb320810ba660d815715b20734172c45704e50b7616e847b18750b7603684551ec63cb2160c47b11c109be13789928573292404f8a4c8567264c036940c852f0b5403742938b820a46004860e816f17cc375877f1dce02dc30740efa8f203ba068c3cf01a10a3630e912a8513150c2de428387861e3a005c0e1001509ee26f857084e317a4493426b8c760c2a131c5e913f5093e12384f6847f04ec19140fb8f8603ea11ec2e31d2908e626d856c841b19240a3c6230906187c99b84bf0e120edc68e8147003a38020dac2a70a51012e05289e7047226bc46e820d0c3e332c8d18483133a1264173823d00960b4c16a81b48097332c8d1841b0906187c0be804b19763ae438493630dbd08f64ce8239135e08340a7934b26f2051c37f82a70f2e33a44e14239841a179c46e89dd0c92275c16786290d32) (ReplayFast.packedGroup 6 0x57c090848f1e9a048c4d840258026031426980b51c9a501c2a782150efa4a2c0e6826d04b6095413983770bd218140048275014a1204729845b23ea0a7c0128f3d14a64592009c0a509a61814004806705b2004c2a7810d01f2055c27e812d061e042a07cc06705b203e42698605021748d44cb40f980ce160c009854f021a0b64004830f13263a2c4cb401380ce134c30286c30026042c2c18079287a00cc29980f9052a0a1c00781428217019c009810d05b20024085812d93263a2c56f410b89a617a430286250afa357c0969489051e3692009c06705b2134c30280091d46004c143852f0b161bd456f410398462564a0c880a80cf040c08580671469042e085810315b1042e2698209020617a4302821b0fb6189ca4d815703ae134c10485850bd21814004880b0fa6074c0868ab1121a034c4c98adf11262af2081cea3021a262c10b943d09a608242f4860512261ed4085880b0c0a08543c18669001207e43bc899315ee0d947bb810284370984a4b87f7006a202a10bc96700cf019c33588d4842b00249c78c4b052108260ec8e8302ad08069c18965135907ee169812502f63e940fe419984a207342be86250bd206643ca80a50cb2162c100812513aa07ec2d78261059e4d1a100c8e309aa05a446f41fb801227549e189ac83331bac3bf829304d903e62f480f8800300040cc41f780024b620f8c0010cc9078e0009516833f0004a36417980021daa079c00101e5052600092ae827b000436e400d80020032099c00110fd04060008dfa81cf00046f140b380024ca204bc0010cbd018e0008790805b108c0f84013805a134c2a7809726a2140c319840b00260024031800f19660c7414a93bd0285018e2a78062812f153c30280970696004c01183530fa618142f484d30a9e09ec4058009026500b60098023147e0d2c2f484d30cfe1f4c2a7813d00123a8c302827b10163082009c54f1d46134c2f48605005a09ec073813d147e44ac33f93e50696004c3ad87d304d602cc10b890081cf153c0bc8101083a039c0f1410189a6153c5aa800f01ce46bc0bc83c102020ef2016c1790b16134c05a854f16aa46bc01691bd01ce04040a48425116904062a783a70a0246e408091b308421be2080c40706ee143469a40e78a9e134c13d8ea30bd218142be9479025a074c3ff880b049900b62a784d316aa02d400781fb235e09ec6f98ea306ee17a4302827508ee03141df83c10afa51e41a583530ffe00b43ad880b01ce0404082872b20e242fc29591b282f3153c32941778c0a4ce4130829b05b2134c91a808f83922602015c04b02f2157499c81770a4209840ab85830a16067c047802b018244b416487b9255a07a614a8142833f15740bb81570a160d54290879d0c52098430294510bca07e401b880b020a0a74181815706aa160c0fd81f904c208249358635014a05bc0f484c082f307e4a28860504c218a47269407277a003c01281db08620164251819f02f2128c8b48431055609d448d81431a820a5433e91930e020bc20bcc525286a0aac13a841506fe05e48b38295042a41ac715891a833f116c77e41798002121413a91911c12246a0bbd339196505d632c855c827b102c319933082673a8c6104107a0b625d204bd2c50149024e10c82151ae500e68d7803901c646e404991bd0702012a049c0010072038c8dc840700d643cc65d8fa7026e04f48388ffb030e024c8e0942f020e38ac6a08311062609d433e91990e4e334411a91c48127061c099403999763e9c040849f0f72014489891a51ff600e48e091af01261a043444039a35e32ec3dc8081003a014401c91a51be205d48dc8097237a317c25990dd02f2435c6ad819d0c7648cc24683fe812f0dec0254039a35e02043dc91a50072007465d8fa7064e025c85f8655236610341f083c6812f000465d8fa70102007c3dc91a500a23fec8798327093e44c401c80eb08b246f409b90711c42025c13a867d103a4f5c8cc9387000d024e9918de91e8a46f409b809320e105d63dc91a506f2012a08dc703234e3ea48dd82bf2361041e65d813d1f4e4edc69e40ef8aae13d42ad40b589ea055a050c5f91cc5022e32693a909da11d2044c0a921f9021e2db8746810b136c083830515d101ee26d81688003000403d877d02ea206c04287df00f6021c3c980b504f23ada043c177000202143ef807b0efa17cc307853f1012150c3c980b5106a4a3477588ce810716dc9c7407b833e01ec0438089010650f43e24083839a02d42238083016a111c1ea93ad25161d34000826d01de028401385c31bba002408d4089a75a02d404283110111021e9d680b5010a0c44043808991be229419e886b1176212a043c087016a47840454087816a111c041829901dd020e9d68085010e0224198884280f7067c9d6808309ca02d442588a5117601ea041c0b501061d043bc808a833f05dc415881f10664eb405a88bb104a0f3c3d8417784a2021205ac80f000202141888019016a206a042c0010fd202140fb8291013e2014000808503ee183c2a4853f101205dc0cf800100da136c29c87a100960a0c751824c83ef00042f685f1117905de000817703ee17cc2f8885e83ef00040bb87e9013e021404380890c1e20143ec8a2b0bd2067c0e6856b0fca0b2c51b8800833f00042be84d682ef0004042817583ee)) (q (ReplayFast.packedGroup 6 0x774a0285cb0b8e173c31c86310bce18dc71c86a90a6e089ca1e841d01c210f499787590542515201ec5e70bd2077c2ab850d03ba084444494050b96171c31c86310c6e00f471c86a9026214dc68a8227287a343c20e86e101c210f499783130eb2347a01ec5e70bd2077c2ab850d03ba08440c883770c7218c431b803d19f633ac02081e905520c4418f86e102c633ca0f4c275051607a4679403d8bce17a40ef85570a1a06441d98377028a00f42f4888903ea09d414581f903d2367a0fcc03d04ea0a2c22c81e91b5d07d631c86310bce0aa4a98831e82e306441bb81df0bd2179c6568ca919820c9c1d98557197214340b88c8b0262116464341718bd222240ee86390c6e119422b8371190e1c743549265044e3a840b88c8e8323012ca28819083bf077c6ef81ef80c217a431c863703ba1e3c1af83f3044d077e2f485e703ba328402081df1be215742ab83770a1a37840f7800700ee19c49768cff1b7507be32b92511be907a6118951100ed077e10885e725f619cc99e81e903be00244fa876311da02a466c41df8bce17a404d80a5085e27d42db8df50bce17a444a85cf0c7201b452085a714c634940ef8dda83d318e43188322831b0d1c44c41858aba391a039c073031a06120e9c041007e35f20c8c191031b06341a08cac831b0df41c58ca882ef17a42f3809a82bf179c179415999821ddc673414d8a662252096c5e71129048e2c682fa824351ac025411b8bd2263a086c2df0da103f600980fc821712dc046410586920292081c7951de1040610c825281f702446b140e794ae09445b6401b803610bc2fe40d591121fc205ec5fb0a4d02ee4c89383137502ae4e581f4811b3adc674841705c6095c38886ef0cda0c5477392750316003203cc5950a76131c13a821501763aac78884270f061a343aa866926ae146c7f184070201019e2a68601129500ae32480a4804b062411986bb0d66039a009c605042a1df494585e909a6004c033862904c217940818211004a055c0e68273021202f4a4788de804b18140338103267200942c1810b0c5217a426982610bca00ac284879d06aa16a403c844d101603542fe80fb011a12cc7c1407984220984227810524d60b3c49b402b804a019c081821100f200ac2c186290bd2134c30282610bca4a74726940709fe113c08680d10156202c02c83ff079a123c30281231e5e0a1c1a141038206046ca0392ba8237040c012811b00f2160c30280670c5217a426982610bca029409088fd025a13fc3bc80ab1016016420083ff08660532055c605003e07e41a180ab08020ffc0a6c419091e048a096c6290bd2134c30282610bca11342c1850906aa16a413141218c0a019c31485e909a609842f282cf01a2350c91d81fd04e1046e081801300ce08543be928b02ae0734139810911f6523c53a402b8c1200ac0bb41038c0a134c1048067292e17a4130811b1016040ca1e88e28237075c2d441038c0a134c0338261292e04842f486290412055c0eb880b04fe00946d285850bca0b3416391f31a622ef408d80c9093e089c0a682d90c0a04b491a8102825b0a1c0f4411b859a3cd413091f3292e18146a485b1060214dc04e8397001e0a1c14a84d102360d745f04121859a18a42f481208217019c1308629004a134c2f48605018a51e40858a69059a048688c81ef0e823c041ee410b804a019c99c86d280cf009410580670026134c2f48605042a1df4945810b0b0604849c181cd0a120d540528159025a09444e487eb031904b6033810b287a004c10a877d0242160c269928b2706073428480a502b209643bd92bb025a057c2f68663088a129a0afc10b00ce004c10a877d251604849c181cd014a160c269850902b2057a096c2150efa004c033810b0242160c269928b2706073428480a5025a0566945926d02124eb416984e121fa0fb41e986d0825b042c2c184d3002608543be928b02424e0c0e68509061a019ca1e83550bd218143bd922d0012057c096815914bd057e0858067028750f4047412d91261fbc4be41218216019ca1e80a512d6042c2c180670bd226d4313812504a226b2086c4d30bd218943bc8cde8217004c10a877d2516055c07cc1cd270626c2033c013042a1df4945806702ae07349c18928806700cca4d406791de085400485830f0619a403394790f9609042fe406780ce0734471858309a614241aa85e9061a03e2033c013042a1df494593830c0a134c033820904da09542f4810b03ae1ef4405892a8217019c2698209002608543be928b270617a449582150efa4a2c9c1860504da09543de815880cf004c10a877d25164e0c136825500ce24ac3de858309a614241aa85e901f318140ac4067802608543be928b2706009413685c300f2160c26987830cd21d7400484ff00ce05a4497893115ee163c21290530ac9019e00982150efa4a2c9c1892a804b004c10a877d2516134c05a81cd0a9e18141398109004a161414680a50902019ca3c8e2f0b55019e0098025014a12043028585051a084410a877d2516134c05a81cd04e6042413682550a9e0ddc00480c500ce02341c640678a9e00243028585051a1b6456784d3016a075c1048ea30bd216ac40581050cc22542012c0251d46153c05284d30afa08543be928b016a0734009826d04aa1894567860528e651e49c185e91b7a) (q (ReplayFast.packedGroup 6 0x384a01ec6390c6e00b41159423007a362471a803f105a01da01ec5b91b2638fc01f807700531a5c9e640258a72143400580250b76388c1c5804b077a00a4016c061295100a62f486390bce18dc6c4803f1c6638d4a118ce3045608644a28898804b002c2dd8cb48043139c2f485e72821002e01080250052002c29c83be804b00f403980290042016c023802d00ae0ddc0118025007e01dc03586770d6603846ae8075253e37f41c78e28804b0384032805706ee008c6c0840d1a9e363c01286771af21acc1c7929f1b1901ce02d8047007a00a401080731b02333c01d806a80e70ddc01f80770ce64cf4035859719b901ae2f485e7026238ca02dc04700420ddc01e805b07ce0fcc039405b808e00f40148021005a015c1bb80230bd201ac070942300b6387c6c2835f007e01dc19286710cee4b8435981c71c7e107406e818303523582035c047007a00841bb88df00d601ce6c281ef19c101ae2f48639066651840c04047805200b402b85e90c72011c658833328460f9ca30818111bd015e29c85cb0b8e0914296812c808f011c014800b02f2008c318805701c232ac21e80dd0422324c25f869b0346329202bc021195a00f464b8377005217a42f38c830b2e1a0499181312729011e0108cad065a10340058179007a325c016837700520fcc64185970d0219f49918713269a4e541e48cc50a1a157c12285ac804305dc014400b805217a42f3809b007a18e431b8223005a011c122841d0b1611dc0148023007a18e431b8d4900e601ac070800b1e8e015c06e80210e0e056c4a94073805218e42e486310c6e01cc00489811716024c16c810e812717a42f38b8b147a027c15c82e714ad01ce2f3897e80d7024c667821319a9011e0148539008b17a42e585c70bce14b444a402d82e200a60228377005a0ecc660803d074e01346c880770ce24b847168029008e12cc7aa8f1d1cb6251c6da8243071e03840ac821919cd011e1d98e2d074e386419383771cae104c1b6846f1a6604e46f8402d805a011421680a4805b011401e85e90bce00b47288d8b0132155a016c073008a00a401e818901620ea4026802d06ee01dc33892e125da06341bb944100d6367c19393951e8a0dbc6d38db1082a02440a58db6805b00f4022802900e6062405883a9009a0ddc25586390c6e088c12183a906ee4b840c680471b8237147a28327272a373c1b78dc9034610540488715005a375a0c6c3771b0235f419393951e8a0dbc6c28d8d082a02440a58d92808f0ddc2f485e7045e084c03b86790dca094c188804681630ddc6c883bf1c5a00fc03b867125c24e5471e80b1201106260228189077e1434014815f085e0ac47b48ced0321062628681d280e7179c2f48cc128c601ca0bcccad1972172c2f386370b9a106420e841b0ae632f424880c508be30f2039c045198232b41d48ca9007a325c65c80290bd2172c2e385e700e6326c73282470e3e0ddc39e93951e8a52646588cbd086a068c3fd4073808a00f464b80290bd218e42f3863700e610bc650828704460634154407382be32e2022c04b007a17a42f380450aba364403985e906ae0fcc4318ce6808b17a42f3855d198100a6014804519820ecca284045805201140bc8377076636b433c86e503d235b20bcc04528a2382c11985e90c7218c42f3831f1ada011c1898211225101aea208da2808b00a401e85e90bce27f46c8402983be143401e804506ee00a464b8d911b020ea40268d7d064e01dc33892e125da0dbc20a8d930a4a35c467f8d72805305e40228cc1075232a40ef8cad01320ddc286803d084a18e4318806b193600a4a2086cb0e423d1439e8463293210bc18f8c93088252c45da406b995a0ea4654832700d632941bb850d0a4a331420a836f264606240cf4179808a0ddc2f486390c62179c01f81791bfa01dc33c86e5063e3574648804682f301140f183a902f2382a0f1c03f00ca077c022809906ee14341df81f51bf201dc33892ed2882367c2928e1d082a078c6ac41f5864e00fc1bb850d084a179c03b867125c23d141b78371082a118c220847b145902661bb850d1ca232e471383a9007e385403b83270ce24b84976836f082a39542928daf036651da022c03d0bd2179c02581f5008a15747284045809617a40fc8ca5195a08cc035837b19520d5c1f383f31962320c2068045043202640c4c189192507e602585e9072a0e24708835707e6218c66e41f5992e36041c48d8a8163374c2af80b083df083c2cb4029995232b464b80291935006e31c85e90c6e006c9f988de83bf074c660803d1b22382c0ef804d03de35b20f4c1e91c1507be03980770cf21b940f4c6b91ba5074e2f485e70aad01360e98ca9009a325a0efc5e90bce077c1d4855483bf00f46c88e0b1c5a05e6660803f046635b40c48179081a38f4a118c9519cd05e60bc8cc0807b07bc01e4191a51e528a0b8c5390bd204fe2e585c70bce053201ec191027e00f20a5c631048e068c3c6802c827f14e40a583be825b17a409641318a1a225201ec19106ee077c31c86310c6e05c401e83bf027e05ac09881391a65058e42d81dc826304c413a87751ad904c6716813102c61e8c6da41639cd619c42568e571a2603a44a38dc31cb634ec70541318b96171c7898d230a6500f60c885e90bce0ecc2ab803d022e077c0a285e91112) (ReplayFast.packedGroup 6 0x3c00583b9026a37aa00bc003002e006c00583b5000600f40018044802f003c00581370bd2179c011400f8bd2179c00b800f003e008e04d8e50803f5144007c003002e3954005801f076e003a00fc0170006006e72a85b71ca1005e00b8003001617a42f3801b1e26007c44a80030079007e07184b31b41006e00583b928a1005e00b80030016050409d801f1caa34b47278d6701d208d420b813308de33f200bc0030036005c00585e90bce008c1da80291ca1008e012801b8016005c07183b71772002c2f486390c6e32ec040822b00a2008c0a0801b1b15008e31b8639045617a46bb801b83020cba00bc00b0bd2179c01180170036000c2f485e71c5a00a678988948047000c0118f13005239546968e4f1ca211bc28789fe8053008c0058029075e05040018df51a3637b46f88ddf046a06540f840298c62179c26084868047002c2f485e7002e006e1dc855c802f000c72a800f8b72390a001c00b0042000c09a81410276008c00783b7076233f400b801f1a5a390c70a8e4f01d202b200bc0210016050409d8135004633f431884bf002e179c6978c42801f003c00580210c6e18e409d81410c6205ac22b8e50801f14e4005801b0bd2003c09f40238016008431b8639003617a40ee813b044e04d406f9405001e000c2e385cf0eb20a84020401b8042002c0a0801b002e04242f486390bce18dca5782231131006e010801b003f002c0a0803e8037000c005801b076e007c0af401b88ee005c010800b0bd218e431885e70c6e04ec678816b143e139c67d935f02bd000e00586390c6e006c2778002803751340054003801632ec00580210276050400b86390302006c001802308ae362a011c0170bd2179c44c400399e20864001401b8bce240200bc0290846005c00d9492802f00a40168109002e010401082a3001601fc09a81410b1612640118bbf0846171c2e787590542091406e819d277624f422b8e050626359a020c00b00fe008409a81410c7218c42f3908b28ce04ba011c0170052008400586390c62179c011800900fe1d64a2a4017805a00a424c858b0bd2012c22b8041002e2062020c02d08ae008400585e90bce0504728855919765134286852519ca362c3458dae805b008400585e90c7218c42f38637005a012c09d85490aba05aa016c021005a0104014800b0c7218c42f3813500fe011c01180090eb20c7c8454047808200840168d05005212642c5800b0c7218c431b816b177e0edc2618c44808300840a0800a807f04ec682402d8276002a014c0a50042002c3188141097d008605280211bce00a4025802d07063782016c0290bd2179c52240298042002c31880291be20ee42614029804216ec6f34021801617a42e585c70bce00a41db8df1029a002c01483b71be20eac6ef83b51bd6003c0108d76805317a42f3853c804b179c2f480f0803f18c41f2400b8bce00a42868025001617a431c8637005a077442d81b10082007c6d5943f25da19c46c783770972061200fc047009618dc31c85e903ba216c0d8801f044e1e3c444850d1b1e19c4976943f007d011e2f485e706ee15741ce40418c6e18e42f4802d03ba216c0d882270bce00a42868025001632d464d85bb287e3304365855d0e420ddc023403f86ee143401f8d9f072219c497082031b4500fe2f494232942368c6d380a9279a04543908cf30cf639aa016c5e7004a00a4286800b0bd218e431b8041007e32d464d85bb28823304365855d005a1c841bb822b008f32b49ca8203295500fe01485e7004a0104286800b0bd218e431b803f1b5616ec6da855d005a0ddc1158da31b5a19c497093cd0406369ca118d9e807f00a42f38041007e14342f4944125da19c403b84b90099010628680250016325c6b880471b1100b6014850d0bd2179c2ae8377005a009429c850d0b72010464b8d71008f24746c040418bd2179c44c811d0dea2efc1198409032e003464d803f029100b6012800b196a36ac6c48363288100a6012800b0bd2179c2ab8895198236d409083770bce17a444a85571c8e16e472d82311ba600a40dc802d039a01045128a1f19ea1d4c377804704ea543a023c5e7132a491418893830d2501062f385e90aae22546e98029057a157c3b089d31e224d0408d402d805217a431c85e70c6e36441118467113208140218275013d009600585e90c72179c31b81e7004a155c44a8e47005200b46c88223113225ec4bc85b9043900b62f486390c6e07040b140298bd208440ee8d910426374a012c025001600b4012804d0052002c0238040809b002c2f485e706ee1574a3540478bd2077402385251c8e38b46c88407007e336a023c04b0bce17a4021831103ba14342e585c70a5a0eb402385b91b26395401f88991c6211ec9cb40479c96388c6c48235007e01dc338867925c21b949ca81011c6a508c67140418bd200a40ee80250a1a002c02685250082011c711404da8d60ef40254041809a14342f485cb0b8e179c296855d06ee16e471880571c3900f672385b91cb500a6012800b005200b66608cb50a4a16e46624029804a002c0148e231c5a14942dc8e3080530094286800b0c7218dc01e85251c8e51ac02583bd005a08ac6c89423007e01dc0148e3c807b143400585e90b96171c2f3852d0aba0ddc01e80470b72387402080579bfe080a023ce4b24a2)))) (q (q (ReplayFast.packedGroup 6 0x287c61a930d1861023e0b0833d291a1e6440387d6811b161c0314089909a266c4e689851cbe273a001c00303f5021e00182968103000c1cd407f8006072a037c00300dd01de0018a3680eb000c490407380060492038c0030ed101ae00187d480cb000c9374063800649a202dc0031a19015e00185e4809b132412c808720c1011e02b801f009a0294001801905a6055c2c1804680af00ac00f8b451456183c00f84d502ae0134a1e83cf168a1b1c2c580a506921dec91685a5011d013600f804d11c613540b48156809b235c00f804b11d602940018157145611f400c85830ed223bc52a88d8807309444c0401f803e012c0208039009a0424032802700b6018c02b405b804e151c23e80571d4e08f420b805a80cb00e400c8041000a012c00f804d0226160408882390212151c035938f0ef648b40328eb70b1647aa032c02700c901ae0208027003e00e4025806500c7012c2a385f30c1e1df4945941b15bd013600285470032018c10893350cc2053c03285f30c1e1df43bd8787275a48b437882b508fa0be4015804d067a2e12032c019000a0b542a3847d0c262ccc59d877d153e0cf494593ad021a2bfa031c063004e015e23e854700ae3a6a031c005004e151c2f9860f0f0e1dec916877d275a1d341a281bd09e200aca478063146a0ce455840639022023453e405b8be6183c3c387110ef61bc4916804d146a2124a1c8a01049607da02bca9f1022290a028c277012d007e025804100720d1423e802b201600142a38019004e0d5c306877d161e2ed43a693ad0e722ea4222845d29aa04245d8948f060e2d9449f9379003e46448e4814f0c764962020c0390096010400b891e808300640208bcb08fa015c5cc8af117161264028405780322ebc1e7802a80a3162c01581ff175d01060208851154e2bd4171847d1d0a2bc45c5818b082e08d40fb404180820b92026ce871dae012412b85f305023b0c75382e315e23a3c0469275082e08d40c5851703d602cc0798bc4808300642c082d5009a11f4020877d251648c43df404d80320cf40154041a5662daa01cc09f05c200e4026804b00a2010404f89631c2e24b42a48365014a000c32680711439010602080510be6027c01c804b09323b5c30889630f061dec33486f10a92029432684c112ba109424e849b1fc616f411a863f0c0e06cc0314051813e247c01cc04d00821824025809b0aba00e43cd809f134a000c169832102120604052812507ee0fd40b6404d868e0294001804d00aa2b84036864d05a20104028938f0efa4a2c02d8065259e000c0848ae1013e015c5ac4065800618a402a864d05a2060468687f080b7000c0268ae100da014402a864d00b60424a5b866b05b20f7c41f84990876130202dc003009a2b840368051271e1df494580550082027c9d28b0700af1d9c75f405580062b8432682d10b0e02243ea80a90dee28dc4688fa503c208aa028c04d0082000c04f8b5b0be62b84036860f0efa502c32682d10cd60b6405f8b97005605843cc826902a1013646f800305a2161c023ca37005501160018ae08083027c4c740398c1200e40a0804480731824023820b19764e9c01c81350081011e09d809b008b157401c404186223f0c8519023223e061c0d384110d5d00f632680a4806715f426a93010af100ae01589c9028e00ca015c98b0066283c01e80410056029417182570906468c01284991dce205c333827d07464b74a2040418066010450780a51996468c21284992789010601e8a07014a00cc13a831111c60104083403d807a2682020c003287a1924665829705ea4154153403f8a82012a01ec0a50c3e00ce01e8a0b141e00fc0228a0d11c600cc16a803d003208543bd922d008209842cf801314110116503804515b228340198045007e00f400c82150efa1d3403688e30d8a264a022c03d14160114503803f11c6283401e806d141e17b40198019042a1dec91693130f0619a457b8fe9287a065c20482110efa1d7437481d10eae228c61b4045941a283c01988e3007e0b5401e8019042a1df49d6928b270604340e68299175500f60198a0d007a01144d089c90be6262c05b8795141e12dc75b808d0b6e4bca022ca070066041c506803d0a863d8c3078a0f0ef648b44e489a11d6e12dc2c5928d141100f601e8a0711c600fc5758041941a08543be928b11c650f40ab81cd13164e0c4da403f8066041a01ec03309ca010c01e81cd11c60a644f5403d93163e145064033941a00f404f8a0f006625d4366898a8067000c506803d141e238c01f8a0b02ce2b84506803d013e00244718033039a0a6460c403f813e08543be874d001250340728766807b238c5038105141a283c03688e305a6029432692cf141500ce5068a0f13164f0c4da401f803e505a016d38f0ef648b43c186690bda4c4c57b864105de0bb409e402985a6264c03680c30c9a4b3a012c6e7245a43846744023800631f2010c03311bd007e2c593fe8037163ca06874f0205005e13a800511cd003e373922d0b6e190a005c53f1901000e0058021001e11dc318813b0006130c0af4003802e003c001800b0bd218e431885e70c6e0edc789889508ae05aa00bc00b002e4a6c2f485e728a2026c025800f1c320dec71640178006012c00785e90bce514478980551c5a0e04723400f8bd2179c00b855d002e) (ReplayFast.packedGroup 6 0x1749c1400b8016005c00c8029014a0b4c3268021069201b401687f5004e23143f881cd2682267a016c06d02ca265a014c00b002e029446a87f5004e21b446f40278096011c2a481cd04da4d04377939b1355008600280288033002c0028019014a0084020886d004d006601d800a802f002c0028019042200b400f8017142100b600c800b014a18a404688de804f00144aa40198016001400c80a500520b2c31484e111bd006600580a5000a00640138029808221b41a340278c9a0b2c7e983490fe201b40e6934113564b3c4d44019800a263c4cb83490051005e0058311002e007c57587fd13462864036802d1429005e005802111c9002e00b80270016006400b80d3002e235446b80b70f2a23bc0858eb70f0e020a005c02f0016316a017c8db0017005c0058027930a266c013804b008e152421f4027803203d40e68ed708f6271a005c00b04a225a200bc019000a18244c789a50086095c00289cd002e17cc16a8a21008a0b8c007826d039a0892005c0550055001e10a877b245a00e44238964800b150c013802f013e27140178005000e182c2c082c105aa157c013821100162cec2f9860f0efa1dec3a693ad0de200dc5c2815d0172088a01bc08f1845002e017860b000a001c2c082c100c64e3c3bd86f1245a1df49d6802f000a001c305809f004e24fc2d7883f0b161264817800b01b22cca005c02f013e009c49f800b0bda001c305855f042205744d8402f805e00dc0038581058201c401389b080e3001c013802b011e237a031c08f005500be01582150efa1d340138009006e018c2748451000e13ac46f877b245a1e0c334875d042201e42f68663036e00bc5c1886900e100be26c82d9005d01e616a8d511709018e01382150efa4a2c2e184c91706255c60f948f021209ba01bc007006e18942c0807900c6029203cc02713ee00dc00382150efa4a2c013802b00f224d416a8225039a4e0c55e4079800e08543bd922d004e52f402f84990b1640bc06c88de806f009c01b89f3001208543be85ed0ef648b43ae88b326260ab43ab4037804e30cc0138009042a1df43a6928b288e116c9368ade805f22e41574027812a00dc01382150efa4a2c3a68009000e161c0178079039a01fc04583d50af21314274845b24da2362045c09511c501fe00385870b6501e601380090dd200da017c095004e08543c186690efa0024003858711d600bc4774037812a024c013800709ca025c1668079280a00da03cc007012e0b3404a8093004e502401bc0370d7e00aa01bc079000e161c01b801d04ca243c22683d518de4b4403f8def08c2022c7ad8576812f024c01586bf000e13942c3885a812b50f40034093804e002410a877d0e9a264c15981cd000e0a643c186690b0e00bc489408b8ba605a201bc21500f21e0c33480090b0e00dc053890f07aa0c5c1fe85df084a455c363407987a2243a03ac2d300e9001e174809f042a1dec916877d0eba1d3400482750622022c00384c9281a4af42f6858f18ae1d5c9898a8b0932065c0df83c50cc6110c049400785d2027c15182e9013e022c00392bd00f225ec174800705d613941a3807b80f600aa003c4e505d2027c1a381dd011608543be874d001218242759131098a155c04a80070a4a4e2c4be409585d2027c27281dd042a1df43a68cf5011609d4055912681271244015408b8116162c17480a5013e002410a877d10221d34272834701260acc27586250afe131403986c7121d024e27282e9013e0d1c2c58009042a1df440892bd00f2163c4c888ad1325022e04582e9013e0854004877d1022265a045c2e9013e08543bd922d0f0619a4a6284990512109417491e5014901c62f68c5715ee4c4c3ab8197081230da02ec2df274a3abc92e810d297a03ac0a9863509321aac25f86d508ee224c9aa405784ea24fc310405584ea00642af805505c6002c02b805d029e022c94884990926177c2af80710b1615d431982e30016022c9488499014a0d6c23b84be811717cc3c98795275a1bcc128815c80e3097c171800b0be6190c128893b0f261d8473b405784ea0064052805500ae0b8c03886f50d4e152402589b107aa10bc6ec815501cd01c6171858b0b6e20fc24c81ff136101762f980a126f21bec3bf85b70c1d015e167912d02c2242c3d590d080ab09d400c8055079e0cf427c405584ea00642f9805505b6015c013854304a2183c53e877d05aa02fc56f405784ea006402a89f7014a17cc11b87c7129e094437d877f0c1e184429c823b034a075202acb85004e0f546de8b96808b4e3c3bd922d02161e1a01dc0a5003f0b4c0da804500ae015401d8373074a007a01dc057008a01541ab864d036a084416983110136157488281af0d621abc99f933d00ba43f47d78095007608fc790405d9c3632ec02d8f211aea44ca02bc045009619342c2949b287a0a14038808b0cd602740518cbb00ae063c1ef83590876185202bc2a304b901160da886d00ae011403689f480af12047a780571286526a02bc4811e9e1264458842510da16842168435036a0114a0582d3012e024c30580d50fe21e3c02e8bad006e07140e181c100ae3e3423985d105b2093c0918e650a5e20fc63b405785a6017424c804528161934031805b0ad24f6c335847105b2015c41f85eb018a2e5c8fb8af4812f07343f889f48127)) (q (ReplayFast.packedGroup 6 0x28403c859502e5013e16c80af0bae009c042804f0026015a05dc059015e029200dc5f7003502e60358988800702940018b3880a306cc0284025932200d44bd8ee9004a284a05bc06b11b102d60138054809735d4025409582760252036c06d012900c60188094816701c402e402580e20092058c8d705c6010a056c97b04a200d2008c01100421d9421280a0812b02b4052408983420252003c9e3000d019e05080a4803b00740444057803a015a001c067000502be4a58002815b083400140ab803a1b02054c12b0005029e00e80da8147007449f40a19996000a04fc2f50005027600e8d248137007408c40959992000a048c01d1099023e7a48002811b319c001408b99a6000a042c01d1269020e75c800280f3468c0014075a5fa000a039c01d05ad01c6241800280db185c00140638c92000a02cc6010005015600e899a809f0074587404d803a2732023c01d0fd5011600e89c48087007446d4041803a0c1a01ec01d130900ee00e89d08073153400140378aa2000a01ac01d139d00ce2a9800280631864001402f93e20a64474400f8bf2003a016c01d101a2612015d3370005005e2bf8016805327dc477801d0285009e0f98002804317d42fb89fe803f00fc4c8401d828e000a009c07d24fd001600886b5144d000e0138037000600ec00e40038006004c0164003803e000c010801d005200bc016806d009a160c0024003803a000c052401f803a00b401e8074803b00dc016943d0071004e009801c802f023c2bc40138c66004c2bf8016803b01f4314801d0122030406580cd019e44b401580730fcd007600e862900e6004c01c401d8026030c00e82cf0e0e1e9c935401d80f2022c049401380fa0b3c0be82cf058a00d400f912d01460074009807904cd007601a801f003a064c0198030806b007403e80350126178c1634035809e0b6403e804501da1e6477080410042010c1e28091264e3b8c3eb8047010600d42ea85df04ce520c29b404f808a0104010807d00860b3ca4882c30bc6024c0098035078a126478d8046808b01f416782c50082010c019c2d9004201f4167926b0bc6175c2f082610126004c1e2803319a23b8c1218537008d010603e82cf0a96021c1628091011a0bfc327403581da1e6416780851dc2024c0099327175a107c01a84dd1e4e12ba019c2cf24d60b140d1933a805701f4015401d80fa1bda001c003028e00da001c1090c9a43f4169801f02f6013c26080e100e200cc3169297003a02bc2178cbb0006436a019c1b5009e042487e8f4f0902193426080e1003e01cc1fa93d51e9e0b4c1918141195610949d0843b054619ac20e82d90082162401080450a0e14e402a87450065013e084804f0c9a04a406480c705a605ec19480fe809f0424169817b009e43f4335809f090232ec0508073003e0164a0587590082018a022c09d0129010600f864d069201d40ba809b008a4f8c02040a18c4a4654239877113821584010409f809e12cc665405983ba01642c180ae8083010489940958b12008427987810f8202548bb404f85a6193418f90fd113a0384326872505a605ec0ce801f28160b7404f842f009e4c2400e8960813f43f444e80e10c9a1c94169817b197610ec0a283f503ca01ca04ec03f0136134c02340998a7222549628603134e14ec4d24097807e269a007d41b05c6003a025c3a1009502561bf804a805712540154093892e00aa047c3d5005502361ec802a81170f6c015408387ae00aa03fc4a5005501f60b0802a80f3112c01540778c4e00aa038c19b063d01b601b80a505a601dc0154063804e193401b8021005219ac16c802d002e00cc0178259040d017e2a2804a80bb0efc0034005800a287a02ac0050459011e0028a24808b001444c4043800a31ca020c00506e500e60028cb2806f00144764033800a28b2018c005186900be00289be805b00144fa4029800a25fa013c005132900860028a28802f00141f78fd3143d004e249802a80173b9c9c189148013136c07d80c701ae144a003c57b0095001600388d5000a002c10a877d2516001c00480130ef6182446c801711c223a49c180bd039a131407786c2801300840028007001608543bd922d0f0619a400488db11de17b400b88e3005223ac9898af705b210940138c5a8053001400388d5002e1ebc005874101fa066446940279466008c34f807c804318a400282cb01ee005e00388de800b00144738007800a18240038017008650f44f74017800a001c052800b00120b4c326801f14420d1c03a92cf1439001e052800b042a1df4945800705a6193400f834915f200b4015862709c203e43f840078016001c16a801704c2434401540178056001c16a80a50b0a50f40ab81d903ae07340dd800b042a1df49458009002602ec00b80210fda1d6c49981ad13624e0c4c2805f132d00861328126802f50f40ab81d703b214c414285850c12156c00b868f006600c200bc6090ab63ab4105803309220af40d684b52449001e0058013002e055c0108157039a002c10a877d251602ec00386a4804300640b081aa80330b3c0bf8cee802f005c068802a802f08a400582150efa4a2c00b81cd0401005e00580a5002e07242c1800b042a1dec00486090bda09444d693a508a6495c2628013016a0e1a00bc2150ef648b43be93ad251600244b6898112d6) (q (ReplayFast.packedGroup 5 0x3c2618499084a09f43338765277e061c2cd800c8007001c01480090006424424c800e8007001c014800905c617e400085390006263c85092e51326264403d898880070024128800312cd002601e8007008e00a40008539014a3b9c0508079008a1bb4212849900fe19a457b93bf02de00ec00480348023094401e4007816a001c128802712d1001e014800100da14e4001800b000e0044166802300de267c4f789f313d2098400d4011936201dc05b400b80ee02e446a4007814a00a40368077000a4e0c373922d0dda19a43a8806d006214e416f84bf0056126421286470c8a2bdc2c585bf0bee008494684eb188d0016021806b0089000e0528029000201b401c85850006019446a804311b223a401085951d49000e0008039006601b4a1e8087013e0af40028309004e087a000c0a5000e018c008802900020734001800b0046237a005c0af0bd601c401380130015000e05785d100c6016c001806b05aa1e3c0c094a1012a02ca005c06300161b9c91690e10c89004e013809b015e009c2e8806300d6028a003c0af0ba2004400081cd004e077400b800700e6002c041857d01360072003c027002e01040088001015e016494e8013280e39340ee87a30bd6174c2ea807100c600a405080790e4a01fc00c81cf1b7a0af4124816f0f1a0d64003401980f2022424c80a10026073400c8093021202549e4827301664f6c3739009245a4bac42c4019814201c403182a517a6521a00bc001002e007c03e8018803f00040ee80af00b2009c0538ced0cb20b6400881cd003a3b9c46b401d8bd6016401486e7245a001432140178002004c0ed937d18b6010a008c029004e00b4008401380a601840594011814a02bc02c8001039a00a4008898f25ca2642008c03d014a02bc2e881ed013e2352001c0af0ba2027a000c0290006000402f853b09ca0294031808b013200bc012400f80f20292001c003017600443d0802900020014009800f003e1dbc4c440138002009c04b876f133d003e0078eb702121e5437980a51e4a018c038811717a602a2008c00311ce0f8c14c89ee800702ec0268001006a00fc3b780448003029405785d70052009c00082d9013a004c05840018022000c05280af0ba201c403180270002008c035804123ba115c7ff8c89012a02344d9805c800302940088003015e01640388029004e007400b82bd000a44f49128251015602b408f84550fa2000200bc0af0ba6005a008c003014a02bc02c8029004e004446f808f0142007421282510699000e05280af00b200a43d08011014a018c03880750b0600a402782e300c601c403a8583015e17ac01480270006) (ReplayFast.packedGroup 3 0x806d000600140058966800b0044001c0270006000403685390052001c0028091007200d40218009013a3f4c0224009801a23fa002c02900aa17e40008539000a00243b2800d884a019a004c0010052010c036858f010e00ea002c06d013a18a4002400780060004036800704a225a4052800f00fe235c040899e800f00a429c82570bf20b8c0038315102e0cdc457870d0e1e1c2c034928b0de61c8c916941b1e4a3adc024819501d21674a3d805125da0054338822108d211bc33184cb0656012c01b80331435001e12b82e30bf201b40188539014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36415 : (runProg 6 (evenMask 217) (s36415,get4 s36415 0) p36415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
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
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h20 h24 h28 h30 h42 h46 h56 h64 h76 h80 h84 h85 h90 h99 h106 h107 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s36415 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4163 u20 20) u48 48) u84 84),Z7144,(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z7824 u99 99),(R Z967 u84 84)⟩,⟨(R Z1976 u110 110),Z5694,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3046 121),Z6580,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4435 u107 107),(R Z7265 u99 99),(R Z190 u84 84)⟩,⟨(R Z1365 u28 28),(R Z5281 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2286 76),(R Z5871 u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3375,Z6739,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),(R Z4935 u14 14),(R Z7464 u80 80),(R u65 Z428 65)⟩,⟨Z1590,(R Z5422 u107 107),Z1590,Z1590⟩,⟨Z2605,Z6148,Z2605,Z2605⟩,⟨Z3606,(R Z6842 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z7673 u85 85),(R (R Z704 u80 80) u110 110)⟩,⟨Z1823,(R Z5536 u38 38),Z1823,Z1823⟩,⟨(R u126 Z2807 126),(R Z6374 u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3861,(R Z6945 u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4195,Z7166,(R u65 Z23 65)⟩,⟨(R (R Z1123 u85 85) u88 88),(R (R (R Z5182 u20 20) u84 84) u127 127),Z7849,(R (R Z1123 u85 85) u88 88)⟩,⟨(R u71 Z2019 71),(R (R Z5730 u38 38) u45 45),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3121,(R Z6632 u99 99),Z3121,Z3121⟩⟩,⟨⟨Z289,(R (R Z4520 u38 38) u107 107),Z7287,Z289⟩,⟨Z1393,(R (R Z5318 u90 90) u107 107),Z1393,Z1393⟩,⟨(R Z2426 u48 48),(R Z5990 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3430,Z6758,Z3430,Z3430⟩⟩,⟨⟨(R Z517 u12 12),(R Z4962 u14 14),(R Z7485 u80 80),(R Z517 u12 12)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5445 u107 107),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2643,Z6200,Z2643,Z2643⟩,⟨Z3651,Z6861,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5094 u20 20) u45 45) u84 84),(R Z7744 u28 28),(R u71 Z749 71)⟩,⟨Z1842,Z5592,Z1842,Z1842⟩,⟨Z2837,Z6420,Z2837,Z2837⟩,⟨(R Z3931 u38 38),(R Z6996 u28 28),(R Z3931 u38 38),(R Z3931 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4251 u127 127),(R Z7194 u80 80),(R u1 Z39 1)⟩,⟨(R u7 Z1149 7),Z5210,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2082 u120 120),(R (R Z5796 u48 48) u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6672,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4635 u45 45),Z7372,(R u71 Z318 71)⟩,⟨(R Z1495 u85 85),(R Z5346 u90 90),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6022,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3498,(R Z6785 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4993 u14 14) u107 107),(R Z7588 u28 28),(R u76 Z592 76)⟩,⟨(R u42 Z1714 42),(R Z5475 u107 107),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u56 Z2672 56),Z6260,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3722,Z6883,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5114 u20 20) u84 84) u127 127),(R Z7766 u28 28),(R u65 Z840 65)⟩,⟨(R Z1869 u99 99),(R Z5630 u45 45),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u57 Z2941 57),(R Z6462 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4078 u14 14) u38 38),Z7031,(R (R Z4078 u14 14) u38 38),(R (R Z4078 u14 14) u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4347,Z7224,(R u65 Z71 65)⟩,⟨(R u121 Z1274 121),Z5242,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,(R (R Z5834 u45 45) u127 127),Z2196,Z2196⟩,⟨Z3326,(R Z6716 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R (R Z4912 u14 14) u20 20) u84 84) u107 107),(R Z7421 u80 80),(R u71 Z364 71)⟩,⟨Z1559,(R (R (R Z5382 u45 45) u90 90) u107 107),Z1559,Z1559⟩,⟨(R u121 Z2550 121),Z6078,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3547,Z6809,Z3547,Z3547⟩⟩,⟨⟨Z635,(R Z5043 u14 14),Z7623,Z635⟩,⟨(R Z1764 u106 106),(R Z5508 u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2735,(R Z6326 u80 80),Z2735,Z2735⟩,⟨Z3806,Z6900,Z3806,Z3806⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5133 u20 20) u84 84),(R Z7797 u99 99),(R (R Z914 u84 84) u90 90)⟩,⟨Z1921,(R (R Z5662 u38 38) u127 127),Z1921,Z1921⟩,⟨(R u121 Z2962 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4132 u20 20) u84 84),(R Z7088 u99 99),(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4171 u20 20) u84 84),Z7149,(R u1 Z11 1)⟩,⟨Z1044,(R (R (R Z5167 u20 20) u45 45) u84 84),(R Z7829 u99 99),Z1044⟩,⟨(R u7 Z1986 7),Z5700,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,Z6592,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4454,Z7271,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1373,(R Z5288 u45 45),Z1373,Z1373⟩,⟨Z2332,Z5960,Z2332,Z2332⟩,⟨Z3382,Z6743,Z3382,Z3382⟩⟩,⟨⟨Z440,(R (R Z4939 u14 14) u90 90),(R (R Z7469 u80 80) u99 99),Z440⟩,⟨(R Z1602 u127 127),Z5427,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2611,Z6164,Z2611,Z2611⟩,⟨Z3613,(R Z6846 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90),(R Z7680 u85 85),(R u7 Z713 7)⟩,⟨Z1827,(R (R Z5559 u45 45) u48 48),Z1827,Z1827⟩,⟨(R Z2821 u120 120),Z6382,(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨Z3866,(R Z6961 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4203,Z7171,(R u65 Z27 65)⟩,⟨(R Z1127 u85 85),(R (R Z5188 u20 20) u84 84),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R (R (R Z2052 u8 8) u38 38) u48 48),(R (R Z5736 u38 38) u48 48),(R (R (R Z2052 u8 8) u38 38) u48 48),(R (R (R Z2052 u8 8) u38 38) u48 48)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6642 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z293,(R Z4531 u38 38),Z7292,Z293⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5325 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2449 u107 107),Z5998,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3446,Z6762,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4968 u14 14) u38 38),(R Z7508 u85 85),(R u76 Z525 76)⟩,⟨(R u1 Z1666 1),Z5449,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,Z6212,Z2652,Z2652⟩,⟨Z3663,(R Z6867 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u14 14) u48 48),(R (R Z5098 u20 20) u84 84),(R (R Z7749 u28 28) u99 99),(R (R (R (R Z780 u8 8) u12 12) u14 14) u48 48)⟩,⟨Z1856,(R (R Z5599 u38 38) u107 107),Z1856,Z1856⟩,⟨(R (R Z2872 u120 120) u127 127),Z6428,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨(R Z3971 u127 127),(R Z7000 u28 28),(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4269 u38 38) u90 90),(R Z7199 u80 80),(R u1 Z43 1)⟩,⟨(R (R Z1177 u85 85) u88 88),Z5216,(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨(R u57 Z2099 57),(R (R Z5806 u107 107) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3302 126),Z6684,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4652 u48 48),(R Z7382 u99 99),(R u71 Z322 71)⟩,⟨(R Z1499 u85 85),(R (R Z5352 u38 38) u90 90),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2512 57),Z6030,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3505,(R Z6789 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z596 76),(R Z4997 u14 14),(R Z7592 u28 28),(R u76 Z596 76)⟩,⟨Z1739,(R Z5482 u45 45),Z1739,Z1739⟩,⟨(R u56 Z2683 56),Z6276,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3763,Z6887,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5119 u20 20) u45 45) u84 84),Z7772,(R u65 Z853 65)⟩,⟨(R Z1897 u45 45),Z5639,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2950 121),(R Z6470 u85 85),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4107 u14 14),Z7040,(R Z4107 u14 14),(R Z4107 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4377 u38 38),(R Z7248 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5249 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2202,(R (R Z5842 u48 48) u127 127),Z2202,Z2202⟩,⟨Z3335,(R Z6721 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4916 u14 14) u20 20) u84 84),(R (R Z7433 u80 80) u85 85),(R u1 Z389 1)⟩,⟨Z1568,(R (R Z5393 u45 45) u90 90),Z1568,Z1568⟩,⟨(R (R Z2581 u54 54) u58 58),Z6100,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3564,Z6813,Z3564,Z3564⟩⟩,⟨⟨Z647,(R (R Z5058 u20 20) u84 84),(R (R (R Z7645 u28 28) u85 85) u99 99),Z647⟩,⟨Z1771,(R Z5513 u45 45),Z1771,Z1771⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6336 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3828,Z6911,Z3828,Z3828⟩⟩,⟨⟨Z928,(R (R (R (R Z5139 u20 20) u38 38) u84 84) u107 107),(R Z7802 u99 99),Z928⟩,⟨Z1953,(R Z5676 u107 107),Z1953,Z1953⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6552 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4139 u20 20) u84 84),(R Z7100 u99 99),(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4176 u20 20) u84 84),(R Z7155 u99 99),(R u1 Z15 1)⟩,⟨Z1076,(R (R (R Z5172 u20 20) u48 48) u84 84),Z7835,Z1076⟩,⟨(R u7 Z1993 7),(R Z5707 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6602 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4471 u38 38),(R Z7275 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1379,(R Z5296 u48 48),Z1379,Z1379⟩,⟨(R Z2342 u110 110),Z5968,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3388,Z6747,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4947 u14 14) u90 90),(R (R Z7473 u80 80) u99 99),(R u76 Z467 76)⟩,⟨Z1606,(R Z5434 u107 107),Z1606,Z1606⟩,⟨Z2620,(R Z6176 u80 80),Z2620,Z2620⟩,⟨Z3619,Z6852,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z7733 u28 28),(R u7 Z720 7)⟩,⟨Z1831,(R Z5566 u48 48),Z1831,Z1831⟩,⟨(R u56 Z2828 56),Z6394,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3881,(R (R Z6975 u85 85) u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4221 u45 45),Z7180,(R u65 Z31 65)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5194 u90 90),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨Z2069,(R Z5748 u38 38),Z2069,Z2069⟩,⟨(R u126 Z3200 126),(R Z6650 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z297,(R (R Z4595 u48 48) u107 107),(R Z7322 u28 28),Z297⟩,⟨Z1464,(R (R Z5329 u38 38) u90 90),Z1464,Z1464⟩,⟨(R (R Z2453 u107 107) u127 127),Z6006,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3471,(R Z6772 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4978 u14 14) u127 127),(R Z7529 u28 28),(R u76 Z575 76)⟩,⟨(R u1 Z1675 1),(R (R Z5455 u38 38) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2662 u99 99),Z6224,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3689,Z6872,Z3689,Z3689⟩⟩,⟨⟨Z811,(R (R (R Z5104 u20 20) u38 38) u84 84),(R (R Z7753 u28 28) u99 99),Z811⟩,⟨Z1860,(R Z5603 u38 38),Z1860,Z1860⟩,⟨(R (R Z2876 u120 120) u127 127),Z6438,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z4055 u14 14),(R Z7017 u99 99),(R Z4055 u14 14),(R Z4055 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4289 u90 90),Z7210,(R u65 Z63 65)⟩,⟨(R u56 (R u24 Z1197 24) 56),Z5222,(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z5817 u45 45) u48 48),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3317,Z6694,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z327 71),Z4702,(R Z7398 u80 80),(R u71 Z327 71)⟩,⟨(R u126 Z1541 126),(R Z5357 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2525 57),Z6048,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3521,Z6793,Z3521,Z3521⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5004 u14 14) u38 38) u45 45),(R Z7596 u28 28),(R Z620 u14 14)⟩,⟨Z1751,(R Z5488 u48 48),Z1751,Z1751⟩,⟨Z2700,(R Z6296 u80 80),Z2700,Z2700⟩,⟨Z3780,Z6892,Z3780,Z3780⟩⟩,⟨⟨Z873,(R (R Z5123 u20 20) u84 84),(R Z7780 u99 99),Z873⟩,⟨Z1902,(R Z5649 u127 127),Z1902,Z1902⟩,⟨(R u121 Z2954 121),(R Z6484 u85 85),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4121 u20 20) u84 84),Z7048,(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4391 u45 45),(R Z7255 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5254,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2209,(R (R Z5849 u48 48) u127 127),Z2209,Z2209⟩,⟨Z3351,Z6726,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4921 u14 14) u90 90),(R (R Z7449 u28 28) u80 80),(R u1 Z398 1)⟩,⟨Z1574,(R (R Z5401 u48 48) u90 90),Z1574,Z1574⟩,⟨(R (R Z2586 u54 54) u58 58),Z6114,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3572,(R (R Z6819 u28 28) u85 85),Z3572,Z3572⟩⟩,⟨⟨Z683,(R (R (R Z5062 u20 20) u38 38) u84 84),(R (R Z7660 u85 85) u99 99),Z683⟩,⟨Z1789,Z5519,Z1789,Z1789⟩,⟨Z2757,Z6350,Z2757,Z2757⟩,⟨Z3835,Z6915,Z3835,Z3835⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5143 u20 20) u38 38) u84 84),Z7811,(R Z940 u20 20)⟩,⟨Z1962,(R Z5682 u45 45),Z1962,Z1962⟩,⟨(R u57 Z3021 57),(R Z6562 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R (R Z4145 u20 20) u38 38) u84 84),(R Z7116 u85 85),(R (R (R Z4145 u20 20) u38 38) u84 84),(R (R (R Z4145 u20 20) u38 38) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4186 u20 20) u84 84) u127 127),Z7162,(R u65 Z19 65)⟩,⟨(R u24 Z1088 24),(R (R (R (R Z5177 u20 20) u48 48) u84 84) u127 127),Z7844,(R u24 Z1088 24)⟩,⟨(R u71 Z2007 71),(R (R (R Z5725 u38 38) u45 45) u48 48),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3117,Z6622,Z3117,Z3117⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4508,Z7283,(R (R Z270 u8 8) u38 38)⟩,⟨Z1387,(R Z5309 u127 127),Z1387,Z1387⟩,⟨Z2401,Z5976,Z2401,Z2401⟩,⟨Z3424,Z6751,Z3424,Z3424⟩⟩,⟨⟨Z509,(R Z4954 u14 14),(R Z7481 u80 80),Z509⟩,⟨Z1639,Z5439,Z1639,Z1639⟩,⟨Z2632,(R Z6188 u85 85),Z2632,Z2632⟩,⟨Z3644,Z6857,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5088 u20 20) u84 84),(R Z7739 u28 28),(R u71 Z742 71)⟩,⟨Z1835,(R Z5586 u127 127),Z1835,Z1835⟩,⟨(R u56 Z2832 56),(R Z6410 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z6980 u85 85),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z35,Z4238,(R Z7188 u80 80),Z35⟩,⟨(R u7 Z1143 7),(R Z5204 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2078,(R (R Z5790 u45 45) u107 107),Z2078,Z2078⟩,⟨(R u126 Z3206 126),Z6660,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4614 u107 107),(R Z7340 u85 85),(R u7 Z314 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5339 u90 90) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2497,Z6014,Z2497,Z2497⟩,⟨Z3488,(R Z6780 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u76 Z582 76),(R Z4986 u14 14),Z7561,(R u76 Z582 76)⟩,⟨(R u65 Z1703 65),(R Z5459 u38 38),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2666,(R Z6236 u80 80),Z2666,Z2666⟩,⟨Z3708,Z6877,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5109 u20 20) u84 84),(R Z7761 u28 28),(R u1 Z823 1)⟩,⟨Z1864,(R (R Z5618 u48 48) u107 107),Z1864,Z1864⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6448,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,⟨(R Z4064 u14 14),Z7023,(R Z4064 u14 14),(R Z4064 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4319,Z7219,(R u65 Z67 65)⟩,⟨(R u57 Z1242 57),Z5231,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2151 42),(R (R (R Z5822 u45 45) u48 48) u127 127),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3321,Z6708,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4907 u14 14) u20 20) u84 84),(R (R Z7413 u28 28) u80 80),(R u71 Z331 71)⟩,⟨Z1553,(R (R (R Z5365 u38 38) u45 45) u90 90),Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z6062 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,Z6800,Z3531,Z3531⟩⟩,⟨⟨Z628,(R (R (R Z5011 u14 14) u38 38) u127 127),(R Z7613 u99 99),Z628⟩,⟨(R Z1760 u106 106),Z5495,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2716 u84 84),(R Z6318 u80 80),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3795,Z6896,Z3795,Z3795⟩⟩,⟨⟨Z909,(R (R (R Z5129 u20 20) u84 84) u107 107),Z7789,Z909⟩,⟨Z1911,(R (R Z5656 u38 38) u48 48),Z1911,Z1911⟩,⟨(R u121 Z2958 121),(R Z6492 u85 85),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4127 u20 20) u84 84) u90 90),Z7066,(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4419 u127 127),Z7261,(R (R Z164 u8 8) u20 20)⟩,⟨Z1358,(R Z5262 u38 38),Z1358,Z1358⟩,⟨(R u42 Z2244 42),Z5858,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3357,(R Z6733 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),(R Z4925 u14 14),(R Z7456 u80 80),(R u65 Z421 65)⟩,⟨Z1581,(R Z5413 u90 90),Z1581,Z1581⟩,⟨Z2596,Z6136,Z2596,Z2596⟩,⟨Z3591,(R Z6827 u85 85),Z3591,Z3591⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5067 u20 20) u84 84),(R Z7666 u85 85),(R (R Z700 u80 80) u110 110)⟩,⟨Z1819,(R Z5525 u48 48),Z1819,Z1819⟩,⟨(R Z2770 u85 85),Z6366,(R Z2770 u85 85),(R Z2770 u85 85)⟩,⟨Z3854,(R (R Z6939 u80 80) u99 99),Z3854,Z3854⟩⟩,⟨⟨Z958,(R (R (R (R Z5157 u20 20) u45 45) u84 84) u107 107),(R Z7818 u99 99),Z958⟩,⟨(R Z1971 u110 110),(R Z5689 u48 48),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3031 57),Z6570,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R (R Z4158 u20 20) u45 45) u84 84),(R Z7132 u28 28),(R (R (R Z4158 u20 20) u45 45) u84 84),(R (R (R Z4158 u20 20) u45 45) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4166 u20 20) u84 84),(R Z7145 u99 99),(R u1 Z5 1)⟩,⟨(R Z968 u84 84),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R Z7825 u99 99),(R Z968 u84 84)⟩,⟨Z1977,Z5696,Z1977,Z1977⟩,⟨(R u121 Z3048 121),Z6584,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z194,(R Z4437 u45 45),Z7267,Z194⟩,⟨Z1368,(R (R Z5284 u107 107) u127 127),Z1368,Z1368⟩,⟨(R u76 Z2287 76),Z5954,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3376,Z6740,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4936 u14 14) u127 127),(R Z7465 u80 80),(R u65 Z430 65)⟩,⟨Z1591,(R Z5423 u45 45),Z1591,Z1591⟩,⟨Z2607,Z6152,Z2607,Z2607⟩,⟨Z3609,(R Z6843 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z705,(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z7674 u85 85),Z705⟩,⟨Z1824,(R Z5538 u38 38),Z1824,Z1824⟩,⟨(R u126 Z2815 126),(R Z6376 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3862,Z6955,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4198,Z7168,(R u65 Z24 65)⟩,⟨(R (R Z1124 u85 85) u88 88),(R (R Z5183 u20 20) u84 84),Z7850,(R (R Z1124 u85 85) u88 88)⟩,⟨(R u71 Z2023 71),(R (R (R Z5731 u38 38) u45 45) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3123,(R Z6634 u99 99),Z3123,Z3123⟩⟩,⟨⟨Z290,(R (R Z4521 u38 38) u45 45),Z7288,Z290⟩,⟨(R u76 Z1426 76),(R (R Z5319 u45 45) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2429,(R Z5992 u28 28),Z2429,Z2429⟩,⟨Z3441,Z6759,Z3441,Z3441⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4965 u14 14) u127 127),(R Z7487 u80 80),(R Z518 u12 12)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5446 u45 45),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2644,Z6202,Z2644,Z2644⟩,⟨Z3654,(R Z6864 u99 99),Z3654,Z3654⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5095 u20 20) u48 48) u84 84),(R Z7745 u28 28),(R u71 Z751 71)⟩,⟨Z1843,Z5593,Z1843,Z1843⟩,⟨Z2842,(R Z6422 u99 99),Z2842,Z2842⟩,⟨(R Z3939 u107 107),(R Z6997 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4259 u90 90),(R (R Z7195 u80 80) u99 99),(R u1 Z40 1)⟩,⟨(R u71 Z1172 71),(R Z5211 u38 38),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R (R Z5800 u48 48) u107 107),Z2083,Z2083⟩,⟨(R (R Z3233 u61 61) u64 64),Z6674,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4647 u45 45) u127 127),(R Z7378 u99 99),(R u71 Z319 71)⟩,⟨Z1496,(R Z5348 u90 90),Z1496,Z1496⟩,⟨(R (R Z2506 u80 80) u110 110),Z6024,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3500,(R (R Z6786 u80 80) u99 99),Z3500,Z3500⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z4994 u14 14) u45 45),(R Z7589 u28 28),(R (R u76 Z593 76) u80 80)⟩,⟨(R u42 Z1720 42),(R Z5479 u107 107),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u56 Z2677 56),Z6264,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3754,Z6884,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5115 u20 20) u84 84),(R Z7767 u28 28),(R u65 Z845 65)⟩,⟨Z1870,(R (R Z5631 u45 45) u127 127),Z1870,Z1870⟩,⟨(R u57 Z2946 57),(R Z6464 u85 85),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4080 u14 14) u38 38),Z7032,(R (R Z4080 u14 14) u38 38),(R (R Z4080 u14 14) u38 38)⟩⟩⟩,⟨⟨⟨Z88,Z4370,(R Z7233 u85 85),Z88⟩,⟨(R u121 Z1276 121),Z5243,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2197,(R (R Z5837 u45 45) u127 127),Z2197,Z2197⟩,⟨Z3327,Z6717,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z4913 u14 14) u20 20) u45 45) u84 84),(R (R (R Z7427 u80 80) u85 85) u99 99),(R u71 Z367 71)⟩,⟨Z1560,(R (R Z5388 u90 90) u107 107),Z1560,Z1560⟩,⟨(R u121 Z2551 121),Z6082,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3548,Z6810,Z3548,Z3548⟩⟩,⟨⟨Z641,(R (R Z5046 u14 14) u127 127),Z7627,Z641⟩,⟨Z1767,Z5509,Z1767,Z1767⟩,⟨Z2738,(R Z6328 u80 80),Z2738,Z2738⟩,⟨Z3823,(R Z6902 u80 80),Z3823,Z3823⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5134 u20 20) u84 84),(R Z7798 u99 99),(R Z915 u90 90)⟩,⟨Z1922,(R (R Z5672 u45 45) u107 107),Z1922,Z1922⟩,⟨(R u121 Z2963 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4134 u20 20) u84 84),Z7090,(R (R Z4134 u20 20) u84 84),(R (R Z4134 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4172 u20 20) u84 84),(R Z7152 u99 99),(R u1 Z12 1)⟩,⟨Z1046,(R (R (R Z5168 u20 20) u45 45) u84 84),(R Z7831 u99 99),Z1046⟩,⟨(R u7 Z1987 7),(R Z5701 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3079,Z6594,Z3079,Z3079⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4466 u127 127),(R Z7272 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1375,(R Z5290 u45 45),Z1375,Z1375⟩,⟨Z2334,Z5962,Z2334,Z2334⟩,⟨Z3384,Z6744,Z3384,Z3384⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4940 u14 14) u90 90),(R (R Z7470 u80 80) u99 99),(R u42 Z450 42)⟩,⟨(R Z1603 u127 127),Z5429,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2612,Z6168,Z2612,Z2612⟩,⟨Z3614,(R Z6847 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5080 u20 20) u45 45) u84 84) u90 90),(R Z7681 u85 85),(R u7 Z714 7)⟩,⟨Z1828,(R Z5561 u45 45),Z1828,Z1828⟩,⟨Z2825,Z6386,Z2825,Z2825⟩,⟨Z3868,Z6965,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4211 u38 38),(R Z7173 u80 80),(R u65 Z28 65)⟩,⟨(R Z1128 u88 88),(R (R (R Z5189 u20 20) u84 84) u127 127),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2058,(R (R (R Z5737 u38 38) u48 48) u127 127),Z2058,Z2058⟩,⟨(R u126 Z3195 126),(R Z6644 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z294,(R Z4539 u38 38),(R Z7298 u80 80),Z294⟩,⟨Z1447,(R (R Z5326 u90 90) u127 127),Z1447,Z1447⟩,⟨(R (R Z2450 u107 107) u127 127),Z6000,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3447,(R Z6764 u80 80),Z3447,Z3447⟩⟩,⟨⟨Z531,(R (R Z4971 u14 14) u45 45),(R Z7510 u85 85),Z531⟩,⟨(R u1 Z1669 1),Z5450,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2657,Z6216,Z2657,Z2657⟩,⟨Z3665,Z6869,Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z782 u8 8) u14 14) u48 48),(R (R (R Z5101 u20 20) u84 84) u127 127),(R (R Z7750 u28 28) u99 99),(R (R (R Z782 u8 8) u14 14) u48 48)⟩,⟨Z1857,(R (R Z5600 u38 38) u45 45),Z1857,Z1857⟩,⟨(R (R Z2873 u120 120) u127 127),Z6430,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨(R (R (R Z4050 u14 14) u20 20) u84 84),(R Z7009 u99 99),(R (R (R Z4050 u14 14) u20 20) u84 84),(R (R (R Z4050 u14 14) u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4271 u38 38) u90 90),(R Z7200 u80 80),(R u1 Z44 1)⟩,⟨(R u24 Z1184 24),Z5218,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u121 Z2126 121),(R (R Z5810 u107 107) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),Z6686,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4671 u48 48) u127 127),Z7383,(R u71 Z324 71)⟩,⟨(R u126 Z1530 126),(R (R Z5354 u90 90) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2515 57),Z6032,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3506,(R Z6790 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4998 u14 14),(R Z7593 u28 28),(R (R u76 Z597 76) u80 80)⟩,⟨Z1741,(R Z5484 u45 45),Z1741,Z1741⟩,⟨(R Z2690 u20 20),Z6284,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3775,Z6888,Z3775,Z3775⟩⟩,⟨⟨(R Z859 u85 85),(R (R (R Z5120 u20 20) u48 48) u84 84),Z7775,(R Z859 u85 85)⟩,⟨Z1898,(R Z5642 u127 127),Z1898,Z1898⟩,⟨(R u121 Z2951 121),(R Z6472 u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4108 u14 14),Z7044,(R Z4108 u14 14),(R Z4108 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4379 u38 38),(R Z7249 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1282 u90 90),(R Z5250 u45 45),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2204,(R Z5843 u48 48),Z2204,Z2204⟩,⟨Z3337,Z6723,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4917 u14 14) u20 20) u84 84),(R (R Z7445 u28 28) u80 80),(R u1 Z392 1)⟩,⟨Z1569,(R (R Z5395 u45 45) u90 90),Z1569,Z1569⟩,⟨(R (R Z2582 u54 54) u58 58),Z6102,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3566,Z6814,Z3566,Z3566⟩⟩,⟨⟨Z649,(R (R Z5059 u20 20) u84 84),(R (R Z7650 u28 28) u85 85),Z649⟩,⟨Z1773,(R Z5514 u48 48),Z1773,Z1773⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6340 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3829,Z6912,Z3829,Z3829⟩⟩,⟨⟨Z932,(R (R (R (R Z5140 u20 20) u38 38) u45 45) u84 84),Z7804,Z932⟩,⟨Z1954,(R Z5678 u107 107),Z1954,Z1954⟩,⟨Z3018,(R Z6554 u28 28),Z3018,Z3018⟩,⟨(R (R Z4140 u20 20) u84 84),Z7103,(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4182 u20 20) u84 84),(R Z7156 u99 99),(R u1 Z16 1)⟩,⟨(R u24 Z1077 24),(R (R (R Z5173 u20 20) u48 48) u84 84),Z7836,(R u24 Z1077 24)⟩,⟨(R u7 Z1995 7),(R (R Z5719 u38 38) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6610,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z247,(R Z4483 u45 45),(R Z7276 u99 99),Z247⟩,⟨Z1381,(R (R Z5297 u48 48) u127 127),Z1381,Z1381⟩,⟨(R Z2344 u110 110),(R Z5970 u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3390,Z6748,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4951 u14 14) u90 90) u127 127),(R Z7474 u80 80),(R u76 Z477 76)⟩,⟨(R u24 Z1614 24),(R Z5435 u45 45),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2623,Z6180,Z2623,Z2623⟩,⟨Z3620,Z6853,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5084 u20 20) u84 84) u90 90),(R (R Z7734 u28 28) u99 99),(R u7 Z722 7)⟩,⟨Z1832,(R Z5568 u48 48),Z1832,Z1832⟩,⟨(R u56 Z2829 56),Z6398,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3882,(R Z6976 u85 85),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4223 u45 45),Z7183,(R u65 Z32 65)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z5196 u90 90),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2071,(R (R Z5749 u38 38) u127 127),Z2071,Z2071⟩,⟨(R u126 Z3201 126),(R Z6652 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z298,(R (R Z4596 u48 48) u107 107),(R (R Z7336 u85 85) u99 99),Z298⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5332 u45 45) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2485,Z6008,Z2485,Z2485⟩,⟨Z3472,Z6773,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z576 76),(R Z4979 u14 14),Z7544,(R u76 Z576 76)⟩,⟨(R u65 Z1692 65),(R (R Z5456 u38 38) u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u99 99),Z6226,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3690,Z6874,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5106 u20 20) u84 84) u107 107),(R Z7757 u28 28),(R u1 Z814 1)⟩,⟨Z1861,(R Z5604 u38 38),Z1861,Z1861⟩,⟨(R Z2877 u127 127),Z6440,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R Z4056 u14 14),(R Z7018 u99 99),(R Z4056 u14 14),(R Z4056 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4291 u90 90),Z7211,(R u65 Z64 65)⟩,⟨(R u24 (R (R Z1203 u8 8) u20 20) 24),Z5223,(R u24 (R (R Z1203 u8 8) u20 20) 24),(R u24 (R (R Z1203 u8 8) u20 20) 24)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z5818 u45 45) u48 48),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3318,Z6696,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4904 u14 14) u20 20) u84 84),(R (R Z7399 u80 80) u85 85),(R u71 Z328 71)⟩,⟨(R u126 Z1542 126),(R Z5358 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2535 121),Z6052,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3522,(R Z6794 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R (R Z5005 u14 14) u38 38) u48 48),(R Z7605 u99 99),(R (R Z621 u14 14) u45 45)⟩,⟨Z1754,(R Z5490 u48 48),Z1754,Z1754⟩,⟨Z2706,(R Z6300 u80 80),Z2706,Z2706⟩,⟨Z3783,Z6893,Z3783,Z3783⟩⟩,⟨⟨Z882,(R (R Z5125 u20 20) u84 84),Z7782,Z882⟩,⟨Z1903,(R Z5652 u127 127),Z1903,Z1903⟩,⟨(R u121 Z2955 121),(R Z6486 u85 85),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4122 u20 20) u84 84),Z7049,(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4393 u48 48),(R Z7256 u28 28),Z141⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5257 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2210,(R (R Z5852 u48 48) u127 127),Z2210,Z2210⟩,⟨Z3352,Z6727,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z402 1),(R Z4922 u14 14),(R (R Z7451 u28 28) u80 80),(R u1 Z402 1)⟩,⟨Z1578,(R (R (R Z5402 u48 48) u90 90) u127 127),Z1578,Z1578⟩,⟨Z2587,Z6118,Z2587,Z2587⟩,⟨Z3575,(R Z6821 u85 85),Z3575,Z3575⟩⟩,⟨⟨Z684,(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z7661 u85 85),Z684⟩,⟨Z1790,(R Z5520 u127 127),Z1790,Z1790⟩,⟨Z2766,(R Z6354 u85 85),Z2766,Z2766⟩,⟨Z3837,Z6916,Z3837,Z3837⟩⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5144 u20 20) u38 38) u84 84),Z7812,(R Z942 u20 20)⟩,⟨Z1963,(R Z5683 u45 45),Z1963,Z1963⟩,⟨(R u57 Z3022 57),(R Z6564 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R (R Z4146 u20 20) u38 38) u84 84),(R Z7117 u85 85),(R (R (R Z4146 u20 20) u38 38) u84 84),(R (R (R Z4146 u20 20) u38 38) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7163,(R u65 Z20 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5178 u20 20) u84 84),Z7845,(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R (R Z5726 u38 38) u45 45),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3118,Z6624,Z3118,Z3118⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R Z4512 u127 127),Z7284,(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1389,(R Z5314 u90 90),Z1389,Z1389⟩,⟨Z2418,Z5978,Z2418,Z2418⟩,⟨Z3425,(R Z6754 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z512,(R (R Z4955 u14 14) u38 38),(R Z7482 u80 80),Z512⟩,⟨(R (R Z1653 u80 80) u88 88),Z5441,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2634,(R Z6194 u28 28),Z2634,Z2634⟩,⟨Z3645,Z6858,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5089 u20 20) u84 84),(R Z7740 u28 28),(R u71 Z745 71)⟩,⟨Z1836,(R Z5587 u38 38),Z1836,Z1836⟩,⟨(R u56 Z2833 56),(R Z6412 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3907,(R Z6981 u85 85),Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4239,(R Z7189 u80 80),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),(R (R Z5207 u90 90) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2079 u120 120),(R (R Z5792 u45 45) u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3208 126),Z6664,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4618 u107 107) u127 127),(R Z7342 u85 85),(R u7 Z315 7)⟩,⟨(R Z1473 u61 61),(R Z5340 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2501 u110 110),Z6016,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3489,(R (R Z6781 u80 80) u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z586 76),(R Z4987 u14 14),Z7562,(R u76 Z586 76)⟩,⟨(R u65 Z1704 65),(R (R Z5463 u38 38) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2667 56),Z6244,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3713,Z6878,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5110 u20 20) u84 84),(R Z7762 u28 28),(R u1 Z825 1)⟩,⟨(R Z1866 u99 99),(R (R Z5624 u107 107) u127 127),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u56 (R u24 Z2897 24) 56),(R (R Z6454 u28 28) u85 85),(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩,⟨(R Z4067 u14 14),Z7027,(R Z4067 u14 14),(R Z4067 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4321,(R Z7220 u99 99),(R u65 Z68 65)⟩,⟨(R u57 Z1244 57),(R Z5234 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5828 u45 45),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3322,Z6710,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4908 u14 14) u20 20) u84 84),(R Z7415 u80 80),(R u71 Z332 71)⟩,⟨Z1554,(R (R (R Z5366 u38 38) u48 48) u90 90),Z1554,Z1554⟩,⟨(R u121 Z2544 121),Z6068,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,Z6802,Z3534,Z3534⟩⟩,⟨⟨Z629,(R (R (R Z5021 u14 14) u45 45) u107 107),(R Z7614 u99 99),Z629⟩,⟨Z1761,(R Z5498 u127 127),Z1761,Z1761⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6320 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3801,Z6897,Z3801,Z3801⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5130 u20 20) u45 45) u84 84),Z7790,(R (R Z911 u84 84) u90 90)⟩,⟨Z1914,(R Z5657 u38 38),Z1914,Z1914⟩,⟨(R u121 Z2959 121),(R Z6534 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7074 u80 80),(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4423,Z7262,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1361,(R Z5264 u38 38),Z1361,Z1361⟩,⟨(R u42 Z2245 42),(R Z5859 u127 127),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3359,Z6734,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4926 u14 14) u38 38),(R Z7459 u80 80),(R u65 Z422 65)⟩,⟨Z1582,(R (R Z5417 u90 90) u127 127),Z1582,Z1582⟩,⟨Z2598,Z6138,Z2598,Z2598⟩,⟨Z3593,(R Z6828 u85 85),Z3593,Z3593⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5068 u20 20) u84 84),(R (R Z7668 u85 85) u99 99),(R (R Z701 u80 80) u110 110)⟩,⟨Z1820,Z5526,Z1820,Z1820⟩,⟨(R Z2771 u85 85),Z6368,(R Z2771 u85 85),(R Z2771 u85 85)⟩,⟨Z3858,(R Z6940 u80 80),Z3858,Z3858⟩⟩,⟨⟨Z961,(R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107),(R Z7821 u99 99),Z961⟩,⟨(R Z1972 u110 110),(R Z5691 u48 48),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3032 57),Z6572,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R (R Z4160 u20 20) u45 45) u84 84),(R Z7135 u28 28),(R (R (R Z4160 u20 20) u45 45) u84 84),(R (R (R Z4160 u20 20) u45 45) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4167 u20 20) u84 84),Z7147,(R u1 Z6 1)⟩,⟨Z969,(R (R (R (R Z5165 u20 20) u45 45) u48 48) u84 84),(R Z7826 u99 99),Z969⟩,⟨(R u7 Z1981 7),(R Z5697 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),Z6586,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4439 u45 45),Z7268,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1369,(R (R Z5285 u45 45) u48 48),Z1369,Z1369⟩,⟨(R u76 Z2288 76),Z5956,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3378,(R Z6741 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4937 u14 14) u90 90),(R Z7466 u80 80),(R u65 Z431 65)⟩,⟨Z1600,(R Z5424 u48 48),Z1600,Z1600⟩,⟨Z2608,Z6154,Z2608,Z2608⟩,⟨Z3610,(R Z6844 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z7676 u85 85),(R u7 Z707 7)⟩,⟨Z1825,(R (R Z5541 u38 38) u127 127),Z1825,Z1825⟩,⟨(R u126 Z2816 126),Z6378,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3863,Z6957,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4199,Z7169,(R u65 Z25 65)⟩,⟨(R (R Z1125 u85 85) u88 88),(R (R Z5185 u20 20) u84 84),Z7851,(R (R Z1125 u85 85) u88 88)⟩,⟨Z2030,(R (R Z5732 u38 38) u48 48),Z2030,Z2030⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6636 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z291,(R (R Z4523 u38 38) u45 45),Z7289,Z291⟩,⟨(R u76 Z1430 76),(R (R Z5320 u48 48) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2431,Z5994,Z2431,Z2431⟩,⟨Z3443,Z6760,Z3443,Z3443⟩⟩,⟨⟨Z519,(R Z4966 u14 14),(R Z7491 u28 28),Z519⟩,⟨Z1659,(R Z5447 u48 48),Z1659,Z1659⟩,⟨Z2646,Z6204,Z2646,Z2646⟩,⟨Z3656,(R Z6865 u99 99),Z3656,Z3656⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5096 u20 20) u84 84),(R Z7746 u28 28),(R Z754 u80 80)⟩,⟨Z1844,Z5594,Z1844,Z1844⟩,⟨Z2863,(R Z6424 u99 99),Z2863,Z2863⟩,⟨(R Z3947 u48 48),(R Z6998 u28 28),(R Z3947 u48 48),(R Z3947 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4263 u90 90),(R Z7197 u80 80),(R u1 Z41 1)⟩,⟨(R u71 Z1174 71),(R Z5213 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R (R Z5801 u48 48) u107 107) u127 127),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6680,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4650 u48 48),(R Z7379 u99 99),(R u71 Z320 71)⟩,⟨(R Z1497 u85 85),(R Z5350 u90 90),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2507,Z6026,Z2507,Z2507⟩,⟨Z3501,(R Z6787 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z4995 u14 14) u48 48),(R (R Z7590 u28 28) u99 99),(R (R u76 Z594 76) u80 80)⟩,⟨(R u42 Z1726 42),(R (R Z5480 u107 107) u127 127),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u56 Z2678 56),(R Z6268 u99 99),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3756,Z6885,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5116 u20 20) u38 38) u84 84),(R Z7768 u28 28),(R u65 Z847 65)⟩,⟨Z1871,(R Z5634 u48 48),Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6466 u85 85) u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4091 u14 14) u45 45),(R Z7038 u80 80),(R (R Z4091 u14 14) u45 45),(R (R Z4091 u14 14) u45 45)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4371,(R Z7236 u85 85),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5246 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z5839 u48 48),Z2198,Z2198⟩,⟨Z3328,Z6718,Z3328,Z3328⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R (R (R (R Z4914 u14 14) u20 20) u48 48) u84 84),(R (R Z7428 u80 80) u85 85),(R (R Z386 u80 80) u88 88)⟩,⟨Z1564,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1564,Z1564⟩,⟨Z2560,Z6086,Z2560,Z2560⟩,⟨Z3550,(R Z6811 u99 99),Z3550,Z3550⟩⟩,⟨⟨Z644,(R (R Z5053 u14 14) u127 127),Z7628,Z644⟩,⟨Z1768,(R Z5510 u38 38),Z1768,Z1768⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6332 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3826,Z6904,Z3826,Z3826⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5136 u20 20) u84 84),(R Z7799 u99 99),(R (R Z916 u84 84) u90 90)⟩,⟨Z1923,(R (R Z5673 u48 48) u107 107),Z1923,Z1923⟩,⟨(R u121 Z2964 121),(R Z6548 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4135 u20 20) u84 84),Z7092,(R (R Z4135 u20 20) u84 84),(R (R Z4135 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4174 u20 20) u84 84),(R Z7153 u99 99),(R u1 Z13 1)⟩,⟨Z1047,(R (R (R Z5170 u20 20) u45 45) u84 84),(R Z7832 u99 99),Z1047⟩,⟨(R u7 Z1990 7),Z5703,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6596,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4467 u127 127),(R Z7273 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1376,(R (R Z5291 u45 45) u127 127),Z1376,Z1376⟩,⟨Z2336,Z5964,Z2336,Z2336⟩,⟨Z3385,Z6745,Z3385,Z3385⟩⟩,⟨⟨(R u42 Z460 42),(R (R (R Z4941 u14 14) u38 38) u90 90),(R (R Z7471 u80 80) u99 99),(R u42 Z460 42)⟩,⟨(R Z1604 u127 127),Z5431,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2613,Z6172,Z2613,Z2613⟩,⟨Z3615,(R Z6849 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90),(R Z7683 u85 85),(R u7 Z716 7)⟩,⟨Z1829,(R Z5562 u45 45),Z1829,Z1829⟩,⟨(R u56 Z2826 56),Z6390,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3875,Z6968,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4218 u107 107),(R Z7176 u85 85),(R u65 Z29 65)⟩,⟨Z1129,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1129,Z1129⟩,⟨Z2061,(R Z5739 u38 38),Z2061,Z2061⟩,⟨(R u126 Z3197 126),(R Z6646 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z295,(R (R Z4590 u45 45) u107 107),(R Z7302 u80 80),Z295⟩,⟨Z1458,(R Z5327 u90 90),Z1458,Z1458⟩,⟨(R Z2451 u127 127),(R Z6002 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3469,(R Z6769 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z545 u107 107),(R Z4973 u14 14),(R (R Z7524 u28 28) u99 99),(R Z545 u107 107)⟩,⟨(R u1 Z1672 1),Z5452,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u99 99),Z6218,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3666,Z6870,Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u48 48),(R (R Z5102 u20 20) u84 84),(R (R Z7751 u28 28) u99 99),(R (R (R Z783 u8 8) u12 12) u48 48)⟩,⟨Z1858,(R (R Z5601 u38 38) u48 48),Z1858,Z1858⟩,⟨(R Z2874 u120 120),Z6432,(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨(R (R (R Z4051 u14 14) u20 20) u84 84),Z7012,(R (R (R Z4051 u14 14) u20 20) u84 84),(R (R (R Z4051 u14 14) u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4272 u38 38) u90 90),(R Z7201 u80 80),(R u1 Z45 1)⟩,⟨(R u56 (R u24 Z1186 24) 56),Z5220,(R u56 (R u24 Z1186 24) 56),(R u56 (R u24 Z1186 24) 56)⟩,⟨(R u121 Z2128 121),(R (R Z5813 u107 107) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),Z6688,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4679,Z7388,(R u71 Z325 71)⟩,⟨(R u126 Z1535 126),(R (R Z5355 u45 45) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2518 57),(R Z6044 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,(R Z6791 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5000 u14 14),(R Z7594 u28 28),(R (R u76 Z598 76) u80 80)⟩,⟨Z1744,(R Z5486 u45 45),Z1744,Z1744⟩,⟨Z2694,Z6292,Z2694,Z2694⟩,⟨Z3776,(R Z6889 u85 85),Z3776,Z3776⟩⟩,⟨⟨Z864,(R (R Z5121 u20 20) u84 84),(R Z7777 u99 99),Z864⟩,⟨Z1899,Z5643,Z1899,Z1899⟩,⟨(R u121 Z2952 121),(R Z6476 u85 85),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4119 u14 14) u127 127),Z7045,(R (R Z4119 u14 14) u127 127),(R (R Z4119 u14 14) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4380 u38 38),(R (R Z7250 u28 28) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5251 u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2206,(R (R Z5846 u48 48) u127 127),Z2206,Z2206⟩,⟨Z3339,(R Z6724 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4919 u14 14) u20 20) u84 84),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u1 Z395 1)⟩,⟨Z1571,(R (R (R Z5396 u45 45) u90 90) u127 127),Z1571,Z1571⟩,⟨(R Z2584 u58 58),Z6104,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3568,Z6815,Z3568,Z3568⟩⟩,⟨⟨Z650,(R (R Z5060 u20 20) u84 84),(R Z7655 u85 85),Z650⟩,⟨Z1787,Z5515,Z1787,Z1787⟩,⟨Z2746,(R Z6342 u80 80),Z2746,Z2746⟩,⟨Z3830,Z6913,Z3830,Z3830⟩⟩,⟨⟨Z935,(R (R (R (R Z5141 u20 20) u38 38) u48 48) u84 84),Z7806,Z935⟩,⟨Z1957,(R (R Z5679 u107 107) u127 127),Z1957,Z1957⟩,⟨(R u57 Z3019 57),(R Z6558 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4142 u20 20) u84 84),(R Z7112 u85 85),(R (R Z4142 u20 20) u84 84),(R (R Z4142 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4183 u20 20) u84 84),(R Z7157 u99 99),(R u1 Z17 1)⟩,⟨(R u24 Z1079 24),(R (R (R Z5174 u20 20) u48 48) u84 84),Z7838,(R u24 Z1079 24)⟩,⟨(R u7 Z1996 7),(R (R Z5721 u38 38) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3114,Z6614,Z3114,Z3114⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4496,(R Z7277 u99 99),(R (R Z268 u8 8) u14 14)⟩,⟨Z1384,(R Z5302 u127 127),Z1384,Z1384⟩,⟨(R Z2345 u110 110),(R Z5972 u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3413,(R Z6749 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4952 u14 14),(R Z7479 u80 80),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5436 u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2625,Z6182,Z2625,Z2625⟩,⟨Z3632,Z6855,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z7736 u28 28),(R u7 Z723 7)⟩,⟨Z1833,(R (R Z5571 u48 48) u127 127),Z1833,Z1833⟩,⟨(R u56 Z2830 56),Z6400,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3883,(R Z6977 u85 85),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4231,Z7185,(R u65 Z33 65)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R (R Z5197 u38 38) u90 90),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2074,(R (R Z5752 u38 38) u127 127),Z2074,Z2074⟩,⟨(R u126 Z3203 126),Z6654,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4598 u107 107),(R Z7337 u85 85),(R u7 Z308 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5333 u48 48) u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2486,Z6010,Z2486,Z2486⟩,⟨Z3473,Z6774,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4980 u14 14) u38 38),(R Z7547 u99 99),(R u76 Z580 76)⟩,⟨(R u65 Z1694 65),(R (R Z5457 u38 38) u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2664 u99 99),Z6228,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3691,Z6875,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5107 u20 20) u45 45) u84 84),(R Z7759 u28 28),(R u1 Z817 1)⟩,⟨Z1862,(R (R Z5607 u38 38) u127 127),Z1862,Z1862⟩,⟨(R u56 Z2884 56),Z6442,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨(R (R Z4060 u14 14) u90 90),(R Z7020 u99 99),(R (R Z4060 u14 14) u90 90),(R (R Z4060 u14 14) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4311 u90 90) u127 127),Z7212,(R u65 Z65 65)⟩,⟨Z1235,(R Z5227 u45 45),Z1235,Z1235⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z5819 u45 45) u48 48),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3319,Z6698,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z4905 u14 14) u20 20) u84 84) u90 90),(R (R Z7404 u80 80) u99 99),(R u71 Z329 71)⟩,⟨(R u126 Z1546 126),(R Z5361 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2538 121),(R Z6054 u85 85),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3524,(R Z6796 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R Z5006 u14 14) u38 38),Z7608,(R (R Z623 u14 14) u45 45)⟩,⟨Z1757,(R Z5492 u48 48),Z1757,Z1757⟩,⟨(R Z2713 u120 120),(R (R Z6304 u80 80) u85 85),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3784,(R Z6894 u99 99),Z3784,Z3784⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5126 u20 20) u84 84) u127 127),Z7785,(R Z887 u20 20)⟩,⟨Z1905,(R (R Z5654 u38 38) u107 107),Z1905,Z1905⟩,⟨(R u121 Z2956 121),(R Z6488 u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4124 u20 20) u84 84),Z7051,(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4399,Z7257,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1341,(R (R Z5260 u38 38) u45 45),Z1341,Z1341⟩,⟨Z2212,Z5855,Z2212,Z2212⟩,⟨Z3353,Z6728,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R Z4923 u14 14),(R Z7453 u80 80),(R u65 Z415 65)⟩,⟨Z1579,(R (R Z5407 u90 90) u127 127),Z1579,Z1579⟩,⟨Z2589,Z6120,Z2589,Z2589⟩,⟨Z3579,(R Z6823 u85 85),Z3579,Z3579⟩⟩,⟨⟨Z686,(R (R (R Z5065 u20 20) u45 45) u84 84),(R Z7663 u85 85),Z686⟩,⟨Z1791,(R Z5521 u38 38),Z1791,Z1791⟩,⟨(R Z2767 u85 85),(R Z6356 u85 85),(R Z2767 u85 85),(R Z2767 u85 85)⟩,⟨Z3839,(R Z6920 u85 85),Z3839,Z3839⟩⟩,⟨⟨Z943,(R (R (R Z5146 u20 20) u38 38) u84 84),Z7813,Z943⟩,⟨Z1966,(R Z5685 u45 45),Z1966,Z1966⟩,⟨(R u57 Z3029 57),(R Z6566 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R (R Z4147 u20 20) u38 38) u84 84),(R Z7129 u28 28),(R (R (R Z4147 u20 20) u38 38) u84 84),(R (R (R Z4147 u20 20) u38 38) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4188 u20 20) u84 84) u127 127),Z7164,(R u65 Z21 65)⟩,⟨Z1119,(R (R Z5179 u20 20) u84 84),Z7847,Z1119⟩,⟨(R u71 Z2013 71),(R (R Z5727 u38 38) u45 45),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3119,Z6626,Z3119,Z3119⟩⟩,⟨⟨Z287,(R (R Z4518 u38 38) u107 107),Z7285,Z287⟩,⟨Z1390,(R Z5315 u90 90),Z1390,Z1390⟩,⟨Z2420,Z5980,Z2420,Z2420⟩,⟨Z3427,Z6756,Z3427,Z3427⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4957 u14 14) u107 107),(R Z7483 u80 80),(R Z514 u12 12)⟩,⟨(R Z1654 u88 88),(R Z5442 u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2635,(R Z6196 u28 28),Z2635,Z2635⟩,⟨Z3647,Z6859,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5090 u20 20) u84 84),(R (R Z7741 u28 28) u99 99),(R u71 Z746 71)⟩,⟨Z1837,(R Z5589 u107 107),Z1837,Z1837⟩,⟨(R u56 Z2834 56),Z6416,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3915,(R Z6993 u28 28),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4248,(R (R Z7192 u28 28) u80 80),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),Z5208,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u120 120),(R (R Z5794 u45 45) u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6666,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4619 u107 107) u127 127),(R Z7357 u28 28),(R u7 Z316 7)⟩,⟨Z1476,(R (R Z5341 u38 38) u90 90),Z1476,Z1476⟩,⟨(R (R Z2502 u80 80) u110 110),Z6018,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3491,(R (R Z6783 u28 28) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4990 u14 14) u127 127),Z7566,(R u76 Z587 76)⟩,⟨(R Z1706 u99 99),(R (R Z5473 u45 45) u107 107),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2668,(R Z6248 u85 85),Z2668,Z2668⟩,⟨Z3718,Z6879,Z3718,Z3718⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5111 u20 20) u84 84),(R Z7764 u28 28),(R u1 Z827 1)⟩,⟨(R Z1867 u99 99),(R (R Z5625 u45 45) u48 48),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z6456 u28 28) u85 85),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,⟨(R Z4068 u14 14),Z7028,(R Z4068 u14 14),(R Z4068 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4323,Z7222,(R u65 Z69 65)⟩,⟨(R u57 Z1245 57),Z5235,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z5831 u45 45) u127 127),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3324,Z6713,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4909 u14 14) u20 20) u84 84),(R (R Z7416 u80 80) u99 99),(R u71 Z333 71)⟩,⟨Z1555,(R (R Z5368 u38 38) u90 90),Z1555,Z1555⟩,⟨(R u121 Z2547 121),(R Z6074 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,(R Z6806 u85 85),Z3545,Z3545⟩⟩,⟨⟨Z631,(R (R Z5023 u14 14) u107 107),(R Z7615 u99 99),Z631⟩,⟨(R Z1762 u106 106),(R Z5502 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6322 u80 80) u99 99),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3803,Z6898,Z3803,Z3803⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5131 u20 20) u48 48) u84 84),Z7792,(R (R Z912 u84 84) u90 90)⟩,⟨Z1919,(R Z5659 u38 38),Z1919,Z1919⟩,⟨(R u121 Z2960 121),(R Z6536 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4130 u20 20) u84 84),(R (R Z7075 u80 80) u99 99),(R (R Z4130 u20 20) u84 84),(R (R Z4130 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4427 u38 38),Z7263,(R u76 Z182 76)⟩,⟨(R Z1363 u28 28),(R (R Z5267 u38 38) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u42 Z2256 42),Z5864,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3372,Z6735,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4929 u14 14) u45 45),(R (R Z7461 u80 80) u99 99),(R u65 Z424 65)⟩,⟨Z1584,Z5419,Z1584,Z1584⟩,⟨Z2599,(R Z6142 u99 99),Z2599,Z2599⟩,⟨Z3594,(R Z6840 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5069 u20 20) u84 84),(R (R Z7671 u85 85) u99 99),(R (R Z702 u80 80) u110 110)⟩,⟨Z1821,Z5530,Z1821,Z1821⟩,⟨(R u126 Z2803 126),Z6370,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3859,(R Z6941 u80 80),Z3859,Z3859⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z7822 u99 99),(R Z964 u84 84)⟩,⟨(R Z1974 u110 110),(R (R Z5692 u48 48) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3033 57),(R Z6574 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R (R Z4161 u20 20) u48 48) u84 84),Z7140,(R (R (R Z4161 u20 20) u48 48) u84 84),(R (R (R Z4161 u20 20) u48 48) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4170 u20 20) u84 84),Z7148,(R u1 Z7 1)⟩,⟨Z1032,(R (R (R Z5166 u20 20) u45 45) u84 84),(R Z7828 u99 99),Z1032⟩,⟨(R u7 Z1984 7),Z5698,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6588,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4447,Z7269,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1372,(R Z5286 u45 45),Z1372,Z1372⟩,⟨(R (R Z2289 u106 106) u107 107),Z5958,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3380,Z6742,Z3380,Z3380⟩⟩,⟨⟨Z436,(R (R Z4938 u14 14) u90 90),(R Z7467 u80 80),Z436⟩,⟨(R Z1601 u127 127),Z5425,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2610,Z6162,Z2610,Z2610⟩,⟨Z3611,(R Z6845 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z7678 u85 85),(R u7 Z710 7)⟩,⟨Z1826,(R (R Z5558 u107 107) u127 127),Z1826,Z1826⟩,⟨(R u126 Z2818 126),Z6380,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3864,(R Z6959 u85 85),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4202,Z7170,(R u65 Z26 65)⟩,⟨(R (R Z1126 u85 85) u88 88),(R (R (R Z5186 u20 20) u84 84) u127 127),(R (R Z1126 u85 85) u88 88),(R (R Z1126 u85 85) u88 88)⟩,⟨(R u56 Z2036 56),(R (R Z5734 u38 38) u48 48),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6638 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z292,(R Z4530 u38 38),Z7290,Z292⟩,⟨(R u76 Z1439 76),(R Z5321 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2448 u107 107) u127 127),Z5996,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3445,Z6761,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z522 76),(R Z4967 u14 14),(R (R Z7502 u28 28) u85 85),(R u76 Z522 76)⟩,⟨(R u1 Z1663 1),Z5448,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2648,(R Z6208 u99 99),Z2648,Z2648⟩,⟨Z3661,(R Z6866 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u14 14),(R (R Z5097 u20 20) u84 84),(R Z7747 u28 28),(R (R (R Z779 u8 8) u12 12) u14 14)⟩,⟨Z1855,(R Z5597 u127 127),Z1855,Z1855⟩,⟨Z2864,Z6426,Z2864,Z2864⟩,⟨Z3967,(R Z6999 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4266 u90 90),(R Z7198 u80 80),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),(R Z5214 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),(R Z5803 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6682,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4651 u48 48),(R Z7381 u99 99),(R u71 Z321 71)⟩,⟨(R Z1498 u85 85),(R (R Z5351 u90 90) u127 127),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2509 57),Z6028,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3503,(R Z6788 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4996 u14 14),(R Z7591 u28 28),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1735 u38 38),(R (R Z5481 u45 45) u48 48),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2680,Z6272,Z2680,Z2680⟩,⟨Z3757,(R Z6886 u80 80),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z7769 u99 99),(R u65 Z851 65)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z5637 u48 48) u127 127),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2949 121),(R (R Z6468 u85 85) u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4096 u14 14) u48 48),Z7039,(R (R Z4096 u14 14) u48 48),(R (R Z4096 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4375,(R Z7237 u85 85),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5247 u38 38),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,(R Z5841 u48 48),Z2200,Z2200⟩,⟨Z3333,(R Z6719 u85 85),Z3333,Z3333⟩⟩,⟨⟨Z387,(R (R (R Z4915 u14 14) u20 20) u84 84),(R (R Z7432 u80 80) u85 85),Z387⟩,⟨Z1566,(R (R (R Z5390 u45 45) u48 48) u90 90),Z1566,Z1566⟩,⟨Z2576,Z6094,Z2576,Z2576⟩,⟨Z3563,Z6812,Z3563,Z3563⟩⟩,⟨⟨Z646,(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R Z7644 u28 28) u85 85),Z646⟩,⟨Z1770,(R Z5512 u107 107),Z1770,Z1770⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6334 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3827,Z6909,Z3827,Z3827⟩⟩,⟨⟨Z917,(R (R (R Z5137 u20 20) u84 84) u127 127),(R Z7801 u99 99),Z917⟩,⟨Z1951,(R Z5674 u107 107),Z1951,Z1951⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6550 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4138 u20 20) u84 84),(R Z7097 u28 28),(R (R Z4138 u20 20) u84 84),(R (R Z4138 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4175 u20 20) u84 84),(R Z7154 u99 99),(R u1 Z14 1)⟩,⟨Z1049,(R (R (R (R Z5171 u20 20) u45 45) u84 84) u127 127),Z7834,Z1049⟩,⟨(R u7 Z1992 7),(R Z5704 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6600,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4469 u38 38),(R Z7274 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1378,(R Z5294 u48 48),Z1378,Z1378⟩,⟨Z2339,Z5966,Z2339,Z2339⟩,⟨Z3386,Z6746,Z3386,Z3386⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R (R Z4944 u14 14) u45 45) u90 90),(R (R Z7472 u80 80) u99 99),(R (R Z461 u12 12) u14 14)⟩,⟨(R Z1605 u127 127),(R Z5432 u38 38),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2619,(R Z6174 u80 80),Z2619,Z2619⟩,⟨Z3616,Z6850,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z7684 u85 85),(R u7 Z719 7)⟩,⟨Z1830,(R (R Z5565 u45 45) u127 127),Z1830,Z1830⟩,⟨(R u56 Z2827 56),Z6392,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3880,(R Z6974 u85 85),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4219 u107 107),Z7179,(R u65 Z30 65)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5193 u90 90),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z2067,(R Z5741 u38 38),Z2067,Z2067⟩,⟨(R u126 Z3199 126),(R Z6648 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z296,(R (R Z4594 u48 48) u107 107),(R Z7306 u80 80),Z296⟩,⟨Z1461,(R Z5328 u90 90),Z1461,Z1461⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6004 u99 99),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3470,Z6771,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z574 76),(R Z4975 u14 14),(R Z7526 u28 28),(R u76 Z574 76)⟩,⟨(R u1 Z1674 1),(R Z5453 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2661,Z6222,Z2661,Z2661⟩,⟨Z3670,Z6871,Z3670,Z3670⟩⟩,⟨⟨(R (R (R (R Z784 u8 8) u12 12) u14 14) u48 48),(R (R Z5103 u20 20) u84 84),(R (R Z7752 u28 28) u99 99),(R (R (R (R Z784 u8 8) u12 12) u14 14) u48 48)⟩,⟨Z1859,(R Z5602 u38 38),Z1859,Z1859⟩,⟨(R (R Z2875 u120 120) u127 127),Z6434,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨(R (R (R Z4052 u14 14) u20 20) u84 84),Z7014,(R (R (R Z4052 u14 14) u20 20) u84 84),(R (R (R Z4052 u14 14) u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4283 u45 45) u90 90),(R Z7208 u99 99),(R u65 Z62 65)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R Z5221 u127 127),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5816 u107 107) u127 127),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6690,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4691 u127 127),Z7393,(R u71 Z326 71)⟩,⟨(R u126 Z1536 126),(R (R Z5356 u48 48) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2524 57),Z6046,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3519,(R Z6792 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z599,(R (R Z5001 u14 14) u127 127),(R Z7595 u28 28),Z599⟩,⟨Z1750,(R (R Z5487 u45 45) u127 127),Z1750,Z1750⟩,⟨Z2695,(R Z6294 u80 80),Z2695,Z2695⟩,⟨Z3778,(R Z6891 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z869,(R (R Z5122 u20 20) u84 84),(R Z7778 u99 99),Z869⟩,⟨Z1900,Z5648,Z1900,Z1900⟩,⟨(R u121 Z2953 121),(R Z6482 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4120 u14 14) u127 127),(R Z7046 u99 99),(R (R Z4120 u14 14) u127 127),(R (R Z4120 u14 14) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4387 u107 107),(R Z7252 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5252,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z5848 u48 48),Z2207,Z2207⟩,⟨Z3341,Z6725,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z4920 u14 14) u20 20) u84 84) u127 127),(R (R Z7448 u28 28) u80 80),(R u1 Z396 1)⟩,⟨Z1572,(R (R Z5398 u48 48) u90 90),Z1572,Z1572⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6112 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3570,Z6816,Z3570,Z3570⟩⟩,⟨⟨Z651,(R (R Z5061 u20 20) u84 84),(R Z7659 u85 85),Z651⟩,⟨Z1788,Z5517,Z1788,Z1788⟩,⟨Z2748,(R Z6348 u80 80),Z2748,Z2748⟩,⟨Z3833,Z6914,Z3833,Z3833⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5142 u20 20) u38 38) u84 84),Z7810,(R Z938 u20 20)⟩,⟨Z1960,(R Z5681 u45 45),Z1960,Z1960⟩,⟨(R u57 Z3020 57),(R Z6560 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4144 u20 20) u84 84),(R Z7113 u85 85),(R (R Z4144 u20 20) u84 84),(R (R Z4144 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4184 u20 20) u84 84),Z7160,(R u1 Z18 1)⟩,⟨Z1082,(R (R (R Z5176 u20 20) u48 48) u84 84),Z7843,Z1082⟩,⟨(R u7 Z1997 7),(R (R (R Z5724 u38 38) u107 107) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3115,Z6620,Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z4506,Z7281,(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1386,Z5308,Z1386,Z1386⟩,⟨(R Z2346 u110 110),Z5974,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3422,Z6750,Z3422,Z3422⟩⟩,⟨⟨Z493,(R Z4953 u14 14),(R Z7480 u80 80),Z493⟩,⟨Z1633,Z5437,Z1633,Z1633⟩,⟨Z2626,Z6184,Z2626,Z2626⟩,⟨Z3642,(R Z6856 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R Z7737 u28 28),(R u7 Z725 7)⟩,⟨Z1834,(R Z5576 u127 127),Z1834,Z1834⟩,⟨(R u56 Z2831 56),(R Z6404 u85 85),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3886,(R Z6978 u85 85),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4232,Z7186,(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),(R (R Z5201 u48 48) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2077 u120 120),(R (R (R Z5789 u45 45) u48 48) u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3204 126),Z6656,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4602 u107 107),(R Z7339 u85 85),(R u7 Z311 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5335 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2488,Z6012,Z2488,Z2488⟩,⟨Z3475,(R Z6779 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4983 u14 14) u45 45),(R Z7548 u99 99),(R u76 Z581 76)⟩,⟨(R u65 Z1695 65),(R Z5458 u38 38),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2665 u99 99),Z6232,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3696,Z6876,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5108 u20 20) u48 48) u84 84),(R Z7760 u28 28),(R u1 Z819 1)⟩,⟨Z1863,(R (R Z5617 u45 45) u107 107),Z1863,Z1863⟩,⟨(R u56 (R u24 Z2885 24) 56),Z6446,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩,⟨(R Z4061 u14 14),(R Z7021 u99 99),(R Z4061 u14 14),(R Z4061 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4317,(R Z7217 u28 28),(R u65 Z66 65)⟩,⟨(R u57 Z1239 57),Z5229,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z5821 u45 45) u48 48),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3320,Z6702,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4906 u14 14) u20 20) u84 84),(R Z7406 u80 80),(R u71 Z330 71)⟩,⟨(R Z1547 u90 90),(R (R Z5362 u90 90) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2541 121),(R Z6056 u85 85),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3528,(R Z6799 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z5008 u14 14) u38 38),Z7609,(R Z625 u45 45)⟩,⟨(R Z1759 u106 106),(R (R Z5493 u48 48) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6316 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3789,Z6895,Z3789,Z3789⟩⟩,⟨⟨Z897,(R (R (R Z5127 u20 20) u38 38) u84 84),Z7787,Z897⟩,⟨Z1908,(R (R Z5655 u38 38) u45 45),Z1908,Z1908⟩,⟨(R u121 Z2957 121),(R Z6490 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),Z7052,(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4407,Z7260,(R (R Z163 u8 8) u12 12)⟩,⟨Z1355,(R (R Z5261 u38 38) u48 48),Z1355,Z1355⟩,⟨Z2242,(R Z5856 u127 127),Z2242,Z2242⟩,⟨Z3355,Z6731,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),(R Z4924 u14 14),(R (R Z7454 u80 80) u99 99),(R u65 Z418 65)⟩,⟨Z1580,(R (R Z5411 u90 90) u127 127),Z1580,Z1580⟩,⟨Z2590,(R Z6124 u85 85),Z2590,Z2590⟩,⟨Z3589,(R Z6824 u85 85),Z3589,Z3589⟩⟩,⟨⟨Z695,(R (R (R Z5066 u20 20) u48 48) u84 84),(R Z7665 u85 85),Z695⟩,⟨Z1818,(R Z5524 u45 45),Z1818,Z1818⟩,⟨(R Z2769 u85 85),(R Z6362 u28 28),(R Z2769 u85 85),(R Z2769 u85 85)⟩,⟨Z3840,(R Z6933 u80 80),Z3840,Z3840⟩⟩,⟨⟨Z956,(R (R (R (R Z5147 u20 20) u38 38) u84 84) u127 127),Z7817,Z956⟩,⟨Z1969,(R (R Z5686 u45 45) u127 127),Z1969,Z1969⟩,⟨(R u57 Z3030 57),(R Z6568 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R Z7130 u28 28) u99 99),(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4191 u90 90),Z7165,(R u65 Z22 65)⟩,⟨Z1121,(R (R Z5181 u20 20) u84 84),Z7848,Z1121⟩,⟨(R u71 Z2018 71),(R (R Z5728 u38 38) u45 45),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3120,(R Z6630 u99 99),Z3120,Z3120⟩⟩,⟨⟨Z288,(R (R Z4519 u38 38) u107 107),Z7286,Z288⟩,⟨Z1391,(R (R Z5316 u38 38) u90 90),Z1391,Z1391⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z5984 u85 85),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3428,(R Z6757 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R Z515 u12 12),(R Z4960 u14 14),(R Z7484 u80 80),(R Z515 u12 12)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5443 u38 38),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2640,Z6198,Z2640,Z2640⟩,⟨Z3649,Z6860,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5091 u20 20) u38 38) u84 84),(R Z7743 u28 28),(R u71 Z748 71)⟩,⟨Z1838,(R Z5590 u45 45),Z1838,Z1838⟩,⟨Z2836,Z6418,Z2836,Z2836⟩,⟨Z3923,(R (R Z6994 u28 28) u99 99),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4250 u127 127),(R Z7193 u80 80),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),Z5209,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u120 120),(R (R (R Z5795 u45 45) u107 107) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3231,Z6670,Z3231,Z3231⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4627 u45 45),(R Z7360 u28 28),(R (R u7 Z317 7) u8 8)⟩,⟨Z1485,(R (R Z5344 u45 45) u90 90),Z1485,Z1485⟩,⟨(R (R Z2503 u80 80) u110 110),Z6020,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3495,(R Z6784 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4991 u14 14) u38 38),(R (R Z7568 u28 28) u85 85),(R u76 Z588 76)⟩,⟨Z1712,(R (R Z5474 u48 48) u107 107),Z1712,Z1712⟩,⟨(R u56 Z2671 56),(R Z6256 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3719,Z6881,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5113 u20 20) u84 84),(R Z7765 u28 28),(R u1 Z828 1)⟩,⟨(R Z1868 u99 99),(R Z5628 u45 45),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u57 Z2939 57),(R Z6460 u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4075 u14 14),Z7030,(R Z4075 u14 14),(R Z4075 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4335 u107 107),Z7223,(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),(R Z5239 u45 45),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,(R Z5833 u45 45),Z2194,Z2194⟩,⟨Z3325,Z6714,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z4910 u14 14) u20 20) u38 38) u84 84),(R Z7418 u80 80),(R u71 Z361 71)⟩,⟨Z1557,(R (R (R Z5372 u38 38) u90 90) u127 127),Z1557,Z1557⟩,⟨(R u121 Z2548 121),(R Z6076 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3546,(R Z6808 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z632,(R (R (R Z5029 u14 14) u45 45) u48 48),(R Z7616 u99 99),Z632⟩,⟨(R Z1763 u106 106),(R Z5505 u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2719,(R (R Z6324 u80 80) u99 99),Z2719,Z2719⟩,⟨Z3805,Z6899,Z3805,Z3805⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5132 u20 20) u84 84),Z7793,(R Z913 u84 84)⟩,⟨Z1920,(R Z5661 u38 38),Z1920,Z1920⟩,⟨(R u121 Z2961 121),(R Z6538 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4131 u20 20) u84 84),(R Z7077 u80 80),(R (R Z4131 u20 20) u84 84),(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4434 u107 107),Z7264,(R u76 Z185 76)⟩,⟨(R Z1364 u28 28),(R (R Z5277 u45 45) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2285,(R Z5868 u127 127),Z2285,Z2285⟩,⟨Z3373,(R Z6738 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R Z4933 u14 14),(R Z7463 u80 80),(R u65 Z427 65)⟩,⟨Z1585,(R Z5420 u38 38),Z1585,Z1585⟩,⟨Z2602,(R Z6144 u99 99),Z2602,Z2602⟩,⟨Z3596,(R (R Z6841 u28 28) u99 99),Z3596,Z3596⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5071 u20 20) u84 84),(R (R Z7672 u85 85) u99 99),(R Z703 u110 110)⟩,⟨Z1822,(R Z5531 u127 127),Z1822,Z1822⟩,⟨(R u126 Z2806 126),Z6372,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3860,(R Z6943 u80 80),Z3860,Z3860⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z7823 u99 99),(R Z966 u84 84)⟩,⟨(R Z1975 u110 110),Z5693,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3034 57),(R Z6576 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R (R Z4162 u20 20) u48 48) u84 84),Z7143,(R (R (R Z4162 u20 20) u48 48) u84 84),(R (R (R Z4162 u20 20) u48 48) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36415 ok36415)
