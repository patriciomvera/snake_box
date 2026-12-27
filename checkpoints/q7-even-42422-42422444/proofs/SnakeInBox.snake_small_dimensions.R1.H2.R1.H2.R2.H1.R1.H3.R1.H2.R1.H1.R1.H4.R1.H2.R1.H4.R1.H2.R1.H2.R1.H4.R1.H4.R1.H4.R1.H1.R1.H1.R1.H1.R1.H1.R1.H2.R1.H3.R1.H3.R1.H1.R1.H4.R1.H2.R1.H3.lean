import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s42237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 891813891624452122) (lf 57349)) (node (lf 1008894837821505680) (lf 1035913683047710748) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177349128326) (lf 8043681238323460374586) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394310) (lf 6125039683181291503624) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 109960357789828) (lf 819740903416971292) (lf 1044949473765752868) (lf 109960357789828)) (node (lf 7181131819) (lf 109955995041832) (lf 7181131819) (lf 7181131819)) (node (lf 130306155323595) (lf 8265060189303468556360) (lf 130306155323595) (lf 130306155323595)) (node (lf 974947) (lf 1071984263790706696) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 837769595577647158) (lf 127556906319946) (lf 14027202705)) (node (lf 65424633159703) (lf 1117018059967332392) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569875) (lf 9150612001129799385178) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 7453160227091591118868) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539944263818) (lf 1117002667811340360) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926222913568) (lf 1117018059967332404) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457348640) (lf 114361558327376) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3506485) (lf 7305631311597431685142) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597573) (lf 3441003) (lf 7305676353091263610912) (lf 1597573)) (node (lf 12013854883) (lf 8412553052910864777244) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 8486484160886587736122) (lf 15638012103) (lf 15638012103)) (node (lf 61030076604459) (lf 8191093033839028895752) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5167620109) (lf 1116978478555529244) (lf 7674728331454972461094) (lf 5167620109)) (node (lf 164929965686796) (lf 1035927976698888232) (lf 164929965686796) (lf 164929965686796)) (node (lf 5436465223) (lf 8486511190180933402696) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 5903633720499123699724) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 1116992772206690358) (lf 1044949476047454278) (lf 12013756563)) (node (lf 12282290327) (lf 918836583665713204) (lf 12282290327) (lf 12282290327)) (node (lf 2040009) (lf 127552476635144) (lf 2040009) (lf 2040009)) (node (lf 3293455) (lf 7453205263087864905748) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397525) (lf 126450683002891) (lf 88521223397525) (lf 88521223397525)) (node (lf 5570617411) (lf 8043645207327418089526) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 6493884492663606050824) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 7674593214670058078230) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 8191237162221244547104) (lf 2483134469)) (node (lf 15302172834) (lf 8633977032190565351452) (lf 15302172834) (lf 15302172834)) (node (lf 58829979623499) (lf 8486403099391829803072) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458493610) (lf 828759097586614280) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433745) (lf 125353386082344) (lf 1044943976610185258) (lf 1433745)) (node (lf 1958063) (lf 1026926274868150312) (lf 1958063) (lf 1958063)) (node (lf 14966972615) (lf 8486484170782192386124) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 1044923083875680268) (lf 2039929) (lf 2039929))) (node (node (lf 819742003734659206) (lf 1035930175722176523) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104749883086422042) (lf 1116998268757737524) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122060489244826) (lf 738672810515529750) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391773) (lf 7674611227969055965204) (lf 3391773) (lf 3391773))) (node (node (lf 2214846491) (lf 1117015862219309152) (lf 2214846491) (lf 2214846491)) (node (lf 11953832472922519257092) (lf 8412634131997808754742) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108474425509) (lf 7231790284410349322248) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424585) (lf 891813891356016662) (lf 3424585) (lf 3424585)))) (node (node (node (lf 73735) (lf 3539325) (lf 7453250307880231714852) (lf 73735)) (node (lf 1035923583015338118) (lf 8486484144393913319452) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478226456714) (lf 8265123235300205346880) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994799) (lf 7674728314962298044424) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5435957261) (lf 9060401204) (lf 7674737344151785357360) (lf 5435957261)) (node (lf 3691421747) (lf 1053954470104891432) (lf 3691421747) (lf 3691421747)) (node (lf 114912724066449) (lf 1117012562409111638) (lf 114912724066449) (lf 114912724066449)) (node (lf 1933500) (lf 999900281742016524) (lf 1933500) (lf 1933500))) (node (node (lf 50031738724379) (lf 1035933474257109003) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581243) (lf 119852807929908) (lf 1581243) (lf 1581243)) (node (lf 12913153249393488019486) (lf 936836691678330912) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3375401) (lf 8191246162823429537812) (lf 3375401) (lf 3375401))) (node (node (lf 1318945) (lf 85767678656540) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 8634085132875273601078) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 7453160220494521352200) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 8191264178321450680342) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 1044942876024799258) (lf 548871)) (node (lf 1008911880453062800) (lf 7379517370382741323804) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535120453641) (lf 8633977048683239768122) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 7305631303900850290696) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 221195) (lf 900805696441352220) (lf 828759099599880230) (lf 221195)) (node (lf 837765199679471754) (lf 123151745187880) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886871693) (lf 9150503904843137646664) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007667) (lf 6051198665889813790732) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 918834388602028086) (lf 127558248497246) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 864791188308672564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14094467220) (lf 8634103170363527299168) (lf 14094467220) (lf 14094467220)) (node (lf 3211529) (lf 828747003763834900) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 981896878281670732) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526449) (lf 7084387493895012302902) (lf 12953526449) (lf 12953526449)) (node (lf 15101321425) (lf 936859781019861066) (lf 15101321425) (lf 15101321425)) (node (lf 3424567) (lf 1044923084546768918) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3285391) (lf 7305703374689027883040) (lf 1204363)) (node (lf 8338730055520019054755) (lf 864776896133988380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035269) (lf 8486511182484352008250) (lf 128107132035269) (lf 128107132035269)) (node (lf 13355992209000575352874) (lf 7231871349203642138632) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 702640716170477700) (lf 100064618266664) (lf 828759099868315690) (lf 702640716170477700)) (node (lf 7449485359) (lf 900822184887795752) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 8634103157169387765832) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 828744804203675660) (lf 8121147495) (lf 8121147495))) (node (node (lf 3557007381) (lf 900822189384204346) (lf 1044957173300052048) (lf 3557007381)) (node (lf 136902151184567) (lf 1026922976333217844) (lf 136902151184567) (lf 136902151184567)) (node (lf 52233044189259) (lf 720652914447876108) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227927) (lf 6272631656766815633428) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186389) (lf 1026940570868416602) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161584323) (lf 9150449851752004452406) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 7453115184498247565320) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 7305676347593705472022) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 1044943975939096608) (lf 4630814725)) (node (lf 15302172804) (lf 8265060165114212745244) (lf 15302172804) (lf 15302172804)) (node (lf 99740291233317385788735498) (lf 8043699256020504772672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 7674638242969750470664) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695883) (lf 128652189450280) (lf 8781559999676346351658) (lf 1695883)) (node (lf 3288719401) (lf 918844280247222312) (lf 3288719401) (lf 3288719401)) (node (lf 44535523156041) (lf 8486511192379956658252) (lf 44535523156041) (lf 44535523156041)) (node (lf 25233924212) (lf 828753600296828940) (lf 25233924212) (lf 25233924212))) (node (node (lf 819742003734659206) (lf 1116994971229945914) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916399583387) (lf 1008916274136809524) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321755) (lf 936831194120192022) (lf 6510321755) (lf 6510321755)) (node (lf 3522845) (lf 7674638249566820237332) (lf 3522845) (lf 3522845))) (node (node (lf 6375596059) (lf 1053968763756265483) (lf 6375596059) (lf 6375596059)) (node (lf 13490495683) (lf 981884780365398070) (lf 13490495683) (lf 13490495683)) (node (lf 130307766132933) (lf 8191020976244990836744) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244363) (lf 127555698081814) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 102263641554955) (lf 7674638258362913259556) (lf 1122439)) (node (lf 26940786663461) (lf 8486511165991677591580) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 9150566950839874437184) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 7674737322161552801800) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 119856096297012) (lf 1044949474571059248) (lf 3288604689)) (node (lf 12550856883) (lf 126450683002920) (lf 12550856883) (lf 12550856883)) (node (lf 8265082710607389065360) (lf 1117015860944044118) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1958111) (lf 7674737324360576057356) (lf 1958111) (lf 1958111))) (node (node (lf 85232590831888008332066826) (lf 918844284206678088) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581231) (lf 128649974693940) (lf 1581231) (lf 1581231)) (node (lf 123710025195679) (lf 127554355683364) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522857) (lf 1044946174157078548) (lf 3522857) (lf 3522857))) (node (node (lf 4362346513) (lf 1035913683047612444) (lf 4362346513) (lf 4362346513)) (node (lf 56630687883331) (lf 9150611981338590085174) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777123) (lf 8781325793804024987656) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359067) (lf 828750302701420570) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 7674584212968361459744) (lf 286739)) (node (lf 2886000675) (lf 8412535038512355262492) (lf 2886000675) (lf 2886000675)) (node (lf 1477224663142154248) (lf 8412634134196832010298) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 136904835915977) (lf 1044923083607244808) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1269899) (lf 85771235803164) (lf 882806693175001126) (lf 1269899)) (node (lf 8633913991695749628042) (lf 136347495333928) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886822541) (lf 1053952271081717832) (lf 130305886822541) (lf 130305886822541)) (node (lf 111830139851395718072385586) (lf 828743704692031500) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3422773267) (lf 981884783385329718) (lf 1044943978355015748) (lf 3422773267)) (node (lf 101717107957927) (lf 981884780365135924) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641372183) (lf 9150639026026098540640) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 8191048004439824875540) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 1117004866834595916) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171361) (lf 8043618185729653817398) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709957996704) (lf 130857453969518) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391803) (lf 7305649325995941199894) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3441009) (lf 891813892027105312) (lf 1597587)) (node (lf 55528894275619) (lf 8633941003393546321948) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638077641) (lf 9150611983537613340730) (lf 15638077641) (lf 15638077641)) (node (lf 131407546245291) (lf 1044926382142177288) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 918820095354028164) (lf 105562444922920) (lf 891813892698193962) (lf 918820095354028164)) (node (lf 11879702695) (lf 1026922976333217832) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 9150639012831959007304) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 7674521151578461880332) (lf 7986798647) (lf 7986798647))) (node (node (lf 85771907383428) (lf 981886982677020730) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644513974) (lf 900825483422728244) (lf 16644513974) (lf 16644513974)) (node (lf 104576584825608357357961290) (lf 936825696562053132) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3424537) (lf 7453223277486374420500) (lf 3424537) (lf 3424537))) (node (node (lf 103914654638221) (lf 1053962168632688730) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235342531) (lf 8265042165009354391606) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 5534689829625983565832) (lf 1876069) (lf 1876069)) (node (lf 3293509) (lf 828759098526138390) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 8781559994178788212768) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 9150503880653881835548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410282221763) (lf 8633995066380284166208) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960551) (lf 882806691161735176) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433759) (lf 102263641554996) (lf 936849889374634032) (lf 1433759)) (node (lf 4362477609) (lf 1026930672914726952) (lf 4362477609) (lf 4362477609)) (node (lf 6510223437) (lf 9150611993433217990732) (lf 6510223437) (lf 6510223437)) (node (lf 16712016057) (lf 1044928581433901068) (lf 16712016057) (lf 16712016057))) (node (node (lf 2214764553) (lf 918839886160166976) (lf 2214764553) (lf 2214764553)) (node (lf 846779546229620890) (lf 1117002666804314164) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321693) (lf 999883787524096026) (lf 6510321693) (lf 6510321693)) (node (lf 3277089) (lf 999900282278887444) (lf 3277089) (lf 3277089))) (node (node (lf 1319071) (lf 1117021359509012586) (lf 1319071) (lf 1319071)) (node (lf 125907840344261) (lf 1053942375477067830) (lf 125907840344261) (lf 125907840344261)) (node (lf 1062977070778040516) (lf 5903633718300100444168) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457357) (lf 7674728322658879438870) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 119856096296967) (lf 936849888569327652) (lf 1122313)) (node (lf 1333091880732508196) (lf 8634103132980131954716) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 42336231399437) (lf 9150593972437638709312) (lf 42336231399437) (lf 42336231399437)) (node (lf 24696963120) (lf 7674755336560062316552) (lf 24696963120) (lf 24696963120))) (node (node (lf 10805715085) (lf 125353654517812) (lf 936856486981271620) (lf 10805715085)) (node (lf 12550824083) (lf 1035947767908483112) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229187940496) (lf 1053968763756265558) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195139) (lf 8781559983183671934988) (lf 3195139) (lf 3195139))) (node (node (lf 120407194837147) (lf 981894679258415176) (lf 120407194837147) (lf 120407194837147)) (node (lf 1532063) (lf 1035947767908483124) (lf 1532063) (lf 1532063)) (node (lf 14967070879) (lf 936842188833816618) (lf 14967070879) (lf 14967070879)) (node (lf 3391789) (lf 828747003898052630) (lf 3391789) (lf 3391789))) (node (node (lf 106113677910173) (lf 837755296490618908) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821735768159698950) (lf 7379562422871689527354) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777095) (lf 828747002958528520) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490139) (lf 828752501724708890) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 7305658338692754096160) (lf 1106053)) (node (lf 11476967587) (lf 7379535384781250838556) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147973) (lf 1035930175722405946) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 828752500516749320) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1946296333) (lf 1026906486276390940) (lf 999900283486847014) (lf 1946296333)) (node (lf 3288637453) (lf 100061329932328) (lf 3288637453) (lf 3288637453)) (node (lf 1062962225558880396) (lf 8486484168583169130568) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 7674512144379207122956) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 1026920779659116598) (lf 1044957172494745668) (lf 14161191059)) (node (lf 101717107859607) (lf 1053942375476805684) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419007622332438) (lf 666607519493423112) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162383) (lf 6493974571253223391252) (lf 3162383) (lf 3162383))) (node (node (lf 10478164982626875818004) (lf 123154362794070) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1597507) (lf 9150422830154240180278) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 5903588682303826657288) (lf 6778806339) (lf 6778806339)) (node (lf 3522875) (lf 828753600967917590) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 127555698163744) (lf 1409359877)) (node (lf 6778429477) (lf 8043681221830785957916) (lf 6778429477) (lf 6778429477)) (node (lf 8560226109437932765320) (lf 900825484362317888) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407411765419) (lf 7305676339897124077576) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 9060401192) (lf 127555698245674) (lf 81605370723245044590002182)) (node (lf 1433771) (lf 918839882200645672) (lf 1433771) (lf 1433771)) (node (lf 16040730831) (lf 1053954470104973388) (lf 16040730831) (lf 16040730831)) (node (lf 16712130743) (lf 1044919785340747788) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691241495) (lf 1008908580441292858) (lf 3691241495) (lf 3691241495)) (node (lf 32439015923739) (lf 1008911876090232884) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066955) (lf 101165002874900) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 7453232284685629177876) (lf 3195163) (lf 3195163))) (node (node (lf 846764701413228684) (lf 1035951068658057312) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1613893) (lf 9150485880549023481910) (lf 1613893) (lf 1613893)) (node (lf 13134604253569890156580) (lf 6124985639985762959368) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227975) (lf 7674638250666331865110) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 828753601907441700) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1053928081825906716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 1026926274868330560) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927727) (lf 999900281473581064) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 109960223064116) (lf 7305793455477668479024) (lf 1187857)) (node (lf 11879694480) (lf 981896874993221672) (lf 11879694480) (lf 11879694480)) (node (lf 114912858317001) (lf 1008926169741606998) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007675) (lf 882806691430170636) (lf 1007675) (lf 1007675))) (node (node (lf 153933775552520) (lf 981890280943468608) (lf 153933775552520) (lf 153933775552520)) (node (lf 105565801365660) (lf 1026932871938015284) (lf 105565801365660) (lf 105565801365660)) (node (lf 53332690034775) (lf 101165808132128) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 7453367392674450538516) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 837755296490520604) (lf 14966579355) (lf 14966579355)) (node (lf 13758931077) (lf 8634058111277509328950) (lf 13758931077) (lf 13758931077)) (node (lf 1062977070777794724) (lf 6493929528659879837704) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3211601) (lf 7674737329858134196246) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605864921497911300) (lf 85771235426332) (lf 1044942876695887908) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 9150638988642703196188) (lf 1400875) (lf 1400875)) (node (lf 12249052440094493458500) (lf 9150620994035402981440) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 958563) (lf 8191291192222633558024) (lf 958563) (lf 958563))) (node (node (lf 11879456905) (lf 128652189450292) (lf 936857586492899398) (lf 11879456905)) (node (lf 11363716796102272647188) (lf 1035951066443415592) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794259) (lf 8486511200076538052698) (lf 1794259) (lf 1794259)) (node (lf 3326211) (lf 6493929535256949604372) (lf 3326211) (lf 3326211))) (node (node (lf 120409073901723) (lf 1026930675532202056) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 1035951066443415604) (lf 1581121) (lf 1581121)) (node (lf 53332690051105) (lf 127555160940592) (lf 53332690051105) (lf 53332690051105)) (node (lf 3375413) (lf 6272613643467817746454) (lf 3375413) (lf 3375413))) (node (node (lf 123705863938193) (lf 85767678754844) (lf 123705863938193) (lf 123705863938193)) (node (lf 927851487757353094) (lf 8265006138411358617658) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108608413863) (lf 7674539163777948139528) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277151) (lf 7453250302382673575962) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 909828290133966874) (lf 90117)) (node (lf 1008911880453079196) (lf 1053928081825628188) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1646665) (lf 8265042167208377647162) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 6493974564656153624584) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 109960827576454) (lf 837755301926486044) (lf 6494019617145101828134) (lf 109960827576454)) (node (lf 90068884532267569981440010) (lf 112155286732840) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 8412634141893413404744) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 5534689831825006821388) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252833928) (lf 864791193073483830) (lf 999913478834339920) (lf 7674638256168252833928)) (node (lf 1396146124410372118) (lf 1117019159478976552) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1728709) (lf 8634112174264247173210) (lf 1728709) (lf 1728709)) (node (lf 3547567) (lf 7674521155976508391444) (lf 3547567) (lf 3547567))) (node (node (lf 8043618171440365453450) (lf 1117002668079775816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559225) (lf 1053968763756265524) (lf 12953559225) (lf 12953559225)) (node (lf 12986944728738600452128) (lf 122058139721822) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522869) (lf 7453205264187376533526) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204359) (lf 3457387) (lf 7453250305681208459296) (lf 1204359)) (node (lf 15235080355) (lf 9150422815860589019164) (lf 15235080355) (lf 15235080355)) (node (lf 13490512009) (lf 8634058113476532584506) (lf 13490512009) (lf 13490512009)) (node (lf 58830516477995) (lf 1044925282630533128) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000833945388945089052676) (lf 1116978478823964700) (lf 7674737338654227218470) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1053942375476805672) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 8634085142770878251080) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 6051207673089068548108) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 864793392096739386) (lf 1044957172628963398) (lf 14161240211)) (node (lf 16577388711) (lf 102260353220660) (lf 16577388711) (lf 16577388711)) (node (lf 16711950537) (lf 666609718516678668) (lf 16711950537) (lf 16711950537)) (node (lf 3326223) (lf 7674566191972782178324) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397517) (lf 126453166162006) (lf 88521223397517) (lf 88521223397517)) (node (lf 6644359235) (lf 8265006136212335362102) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 828739306377019400) (lf 15369789603) (lf 15369789603)) (node (lf 3473729) (lf 1044926383081701398) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 1044942876427452448) (lf 4630618117)) (node (lf 125355399856260) (lf 9150485866255372320796) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 8633977051981774651456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1062978719843958954) (lf 7231916385199915925512) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695889) (lf 125353654517800) (lf 7674755355251759988778) (lf 1695889)) (node (lf 1450033) (lf 1035933474257109032) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 8634058123372137234508) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161204) (lf 828752500785184780) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 86871553228934) (lf 1035930178205564986) (lf 86871553228934) (lf 86871553228934)) (node (lf 12685107371) (lf 918844280247222324) (lf 12685107371) (lf 12685107371)) (node (lf 122060489179290) (lf 747680009770287126) (lf 122060489179290) (lf 122060489179290)) (node (lf 3440925) (lf 828759098391920660) (lf 3440925) (lf 3440925))) (node (node (lf 2214846487) (lf 1035953265466703883) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 8486421108292781178934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497681093) (lf 7305577260705321746440) (lf 130307497681093) (lf 130307497681093)) (node (lf 3457353) (lf 909828289865531414) (lf 3457353) (lf 3457353)))) (node (node (node (lf 188423) (lf 3383707) (lf 1044928583044513828) (lf 188423)) (node (lf 1035927981061849222) (lf 8634058096983858167836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058123378647646346) (lf 8412697187890150195264) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 8191237149027105013768) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214731785) (lf 9328836660) (lf 1044943977012838448) (lf 2214731785)) (node (lf 3959857203) (lf 1117004865827602472) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556881) (lf 1026943867054456918) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577847519) (lf 127555697999884) (lf 16577847519) (lf 16577847519))) (node (node (lf 50031738740763) (lf 1053947875249963072) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953510063) (lf 123151745466420) (lf 12953510063) (lf 12953510063)) (node (lf 12913148743045081579550) (lf 1071944680499691552) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3408169) (lf 1044943975133790228) (lf 3408169) (lf 3408169))) (node (node (lf 4362346525) (lf 981870486713860124) (lf 4362346525) (lf 4362346525)) (node (lf 47833655337027) (lf 9150593966940080570422) (lf 47833655337027) (lf 47833655337027)) (node (lf 65427854647335) (lf 7674521149379438624776) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408215) (lf 1044946174291296278) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 1044949473094664218) (lf 155659)) (node (lf 1335331) (lf 7527091322972686172188) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 9150485882748046737466) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 7453205256490795139080) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 352267) (lf 900805696709787676) (lf 7453277330577507614758) (lf 352267)) (node (lf 1053937981793255562) (lf 125351036878888) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130306155323589) (lf 1008916274136924232) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 6124985642184786214924) (lf 811091) (lf 811091))) (node (node (lf 3422724115) (lf 918834388870463542) (lf 130857454469230) (lf 3422724115)) (node (lf 1396180759362191382) (lf 900819985864507444) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 52232641470535) (lf 9150612004428334268512) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227913) (lf 7305604288900155785236) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 1008918475777507404) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526433) (lf 7379535399074901999670) (lf 12953526433) (lf 12953526433)) (node (lf 15101321377) (lf 127557308424272) (lf 15101321377) (lf 15101321377)) (node (lf 3506487) (lf 6272631657866327261206) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335435) (lf 3309935) (lf 7453277327278972731424) (lf 1335435)) (node (lf 1351717) (lf 8043645193033766928412) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 8634085135074296856634) (lf 15638012101) (lf 15638012101)) (node (lf 13355992207350703931434) (lf 7305658325498614562824) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 7526974222789667537028) (lf 100064886702120) (lf 7453277332776530870314) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 918836583665713192) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 9150611991234194735176) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 7231799293808627335180) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 918836587625283642) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12886417590) (lf 1035930175722176564) (lf 12886417590) (lf 12886417590)) (node (lf 52233044189211) (lf 738667312957390860) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277079) (lf 6493992585651732906004) (lf 3277079) (lf 3277079))) (node (node (lf 103914386186381) (lf 1026940571136852058) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235326147) (lf 7527172402059630149686) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 7674476113383164837896) (lf 15772442819) (lf 15772442819)) (node (lf 3178821) (lf 7453250300183650320406) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 7674755349754201849888) (lf 9463472261)) (node (lf 1368103) (lf 8412634117704157593628) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 8265060184905422045248) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676941) (lf 8191147077034557440008) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302663) (lf 136348502523944) (lf 882806693846089776) (lf 1302663)) (node (lf 4362477609) (lf 109956934729768) (lf 4362477609) (lf 4362477609)) (node (lf 5436465225) (lf 8634085144969901506636) (lf 5436465225) (lf 5436465225)) (node (lf 16712130793) (lf 7453232280287582666764) (lf 16712130793) (lf 16712130793))) (node (node (lf 2214780949) (lf 1116994971498381370) (lf 2214780949) (lf 2214780949)) (node (lf 12550824091) (lf 1026930672914726964) (lf 12550824091) (lf 12550824091)) (node (lf 6241869901) (lf 1071939182941552662) (lf 6241869901) (lf 6241869901)) (node (lf 3178785) (lf 891813891221798932) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 1117019160485757030) (lf 6375596055) (lf 6375596055)) (node (lf 13758931139) (lf 1008906378532274230) (lf 13758931139) (lf 13758931139)) (node (lf 130307766132901) (lf 1044916486537379848) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260747) (lf 1071957876451164182) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1237127) (lf 109960223064075) (lf 1044931881579446308) (lf 1237127)) (node (lf 22542605918217) (lf 8634085118581622439964) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140427) (lf 8412724209487914467392) (lf 51132727140427) (lf 51132727140427)) (node (lf 1076488969238724782) (lf 8191246156226359771144) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5436088337) (lf 123154362794036) (lf 1071984266475061296) (lf 5436088337)) (node (lf 12282388643) (lf 136347495612456) (lf 12282388643) (lf 12282388643)) (node (lf 941365585509941392) (lf 1035953265466703958) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16510730462) (lf 7674755338759085572108) (lf 16510730462) (lf 16510730462))) (node (node (lf 85232590957989897477251082) (lf 918844284475113544) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581215) (lf 136347495612468) (lf 1581215) (lf 1581215)) (node (lf 15101321423) (lf 101166479220778) (lf 15101321423) (lf 15101321423)) (node (lf 3195179) (lf 8191291198819703324692) (lf 3195179) (lf 3195179))) (node (node (lf 6510092321) (lf 1053928081825529884) (lf 6510092321) (lf 6510092321)) (node (lf 98530627489893313900199942) (lf 8634112154473037873206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643271) (lf 5903651732698609958920) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391835) (lf 7453205266386399789082) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 8191093047033168429088) (lf 548883)) (node (lf 3422871587) (lf 8486322014807327686684) (lf 3422871587) (lf 3422871587)) (node (lf 1477224663142137864) (lf 9150503897146556252218) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 136904835899593) (lf 6125057697579801018376) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1400971) (lf 981870489734168604) (lf 891813892429758502) (lf 1400971)) (node (lf 3288686629) (lf 837769590141796392) (lf 3288686629) (lf 3288686629)) (node (lf 1062963875027697860) (lf 1117002666804428872) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023651) (lf 7231790286609372577804) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 981884783653765174) (lf 1044946177378304068) (lf 10134659219)) (node (lf 12416639143) (lf 1008906378532012084) (lf 12416639143) (lf 12416639143)) (node (lf 65426780905495) (lf 9150621013826612281444) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244301) (lf 1044919785877618708) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521685) (lf 1117004867103031372) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115557105825) (lf 8264979114614571089974) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859683) (lf 5460866824533992112136) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 7453223278585886048278) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3457393) (lf 909828290536620064) (lf 1597603)) (node (lf 3557105701) (lf 9150449837458353291292) (lf 3557105701) (lf 3557105701)) (node (lf 14027399305) (lf 9150620990736868098106) (lf 14027399305) (lf 14027399305)) (node (lf 130307900137643) (lf 6494019600652427411464) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 253969) (lf 109960223064104) (lf 909828291207708714) (lf 253969)) (node (lf 1450159) (lf 1053944574500093992) (lf 1450159) (lf 1450159)) (node (lf 14027448523) (lf 981896874993303628) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 6272586616372495335436) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 1008908577555300359) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 918839882200645684) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 675621316220600340) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490073) (lf 7674584206371291693076) (lf 3490073) (lf 3490073))) (node (node (lf 103914386137229) (lf 1117012563415990362) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 8412616117599299239990) (lf 14161633475) (lf 14161633475)) (node (lf 55531981545509) (lf 5682263782215928414216) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342661) (lf 7231916392896497319958) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 8191291205416773091360) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 981870486714236956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206375243971) (lf 9150503900445091135552) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960527) (lf 891813890416492552) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695903) (lf 102263909990452) (lf 999900284157935664) (lf 1695903)) (node (lf 4362477585) (lf 1035937872303685672) (lf 4362477585) (lf 4362477585)) (node (lf 6510223433) (lf 8634112166567665778764) (lf 6510223433) (lf 6510223433)) (node (lf 136905708339384) (lf 828759097855049740) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1261025489326342152) (lf 918839886428602432) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 12953559227) (lf 112155958018100) (lf 12953559227) (lf 12953559227)) (node (lf 6241755165) (lf 738678308073668640) (lf 6241755165) (lf 6241755165)) (node (lf 3326241) (lf 127555698065428) (lf 3326241) (lf 3326241))) (node (node (lf 14966595743) (lf 1117021359777448042) (lf 14966595743) (lf 14966595743)) (node (lf 15369576645) (lf 1116992771199778870) (lf 15369576645) (lf 15369576645)) (node (lf 1062977070778040484) (lf 6051207670890045292552) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490125) (lf 8191237156723686408214) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4899020805) (lf 126452897726475) (lf 127555698196516) (lf 4899020805)) (node (lf 1333088032240467976) (lf 9150611967044938924060) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 51132458688525) (lf 8634103152771341254720) (lf 51132458688525) (lf 51132458688525)) (node (lf 202317522141232) (lf 8191264170624869285896) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 11879456909) (lf 126452897726516) (lf 999906881764573252) (lf 11879456909)) (node (lf 837769598262853778) (lf 1053962166686400552) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728595) (lf 1117019159478976598) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 5682272796012252938260) (lf 3227907) (lf 3227907))) (node (node (lf 102814874558611) (lf 1008916276754251848) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499311) (lf 1053962166686400564) (lf 1499311) (lf 1499311)) (node (lf 1008928926708908190) (lf 101166881873968) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440941) (lf 7231817313704694988822) (lf 3440941) (lf 3440941))) (node (node (lf 123705863954589) (lf 864776894657495068) (lf 123705863954589) (lf 123705863954589)) (node (lf 127007083520195) (lf 7527136375461634375738) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777063) (lf 7231817306008113594376) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178845) (lf 1044925283838492698) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 7453232291282698944544) (lf 1138821)) (node (lf 12013838499) (lf 7527109337371195686940) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 1116994970223034426) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355080093896) (lf 7231862342004387381256) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5167521805) (lf 1035913683047514123) (lf 127555698212902) (lf 5167521805)) (node (lf 164929965735972) (lf 981884780365135912) (lf 164929965735972) (lf 164929965735972)) (node (lf 1062963875027648652) (lf 8634058121173113978952) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859763) (lf 8191020978444014092300) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 1035927978913873974) (lf 7674755370644922777670) (lf 10403111059)) (node (lf 135802102669463) (lf 1116992771199516724) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104422856248573974) (lf 666607519896076296) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211535) (lf 828750302298767380) (lf 3211535) (lf 3211535))) (node (node (lf 10478164982626875817996) (lf 123154631229526) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4765294659) (lf 7379562420672666271798) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 6051162634893771505672) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 7231871356900223533078) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3359091) (lf 1071957877122252832) (lf 2483101701)) (node (lf 6778298373) (lf 8265042150715703230492) (lf 6778298373) (lf 6778298373)) (node (lf 1663051) (lf 8043681241621995257920) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 7453250292487068925960) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187979) (lf 9328836648) (lf 7453367404769078444074) (lf 1187979)) (node (lf 16040452267) (lf 105558888153128) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 1117004865827684428) (lf 13893198023) (lf 13893198023)) (node (lf 2023655) (lf 828750301761896460) (lf 2023655) (lf 2023655))) (node (node (lf 5838725143) (lf 1026922978682372154) (lf 5838725143) (lf 5838725143)) (node (lf 1414197357163462698) (lf 1026926274868150324) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 122610245066907) (lf 936830094205911060) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 7674593213570546450452) (lf 3244315) (lf 3244315))) (node (node (lf 846763051944411276) (lf 1035951066443415563) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55530236715075) (lf 918834385313693750) (lf 55530236715075) (lf 55530236715075)) (node (lf 1603345245796859940) (lf 6272559592575707807752) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3260743) (lf 1044931880639922198) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 7674593222366639472676) (lf 13221666949)) (node (lf 127005875298467) (lf 1116978477548617756) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 1035933474257289280) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503516619794991923246) (lf 127555697967112) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140957193) (lf 109960491499572) (lf 7453367408067613327408) (lf 1140957193)) (node (lf 105564995960976) (lf 1008918473160097832) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085573325) (lf 1026940568519524438) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007709) (lf 891813890684928012) (lf 1007709) (lf 1007709))) (node (node (lf 153933775536136) (lf 981890281211904064) (lf 153933775536136) (lf 153933775536136)) (node (lf 12953542839) (lf 1035940071326974004) (lf 12953542839) (lf 12953542839)) (node (lf 53332690001999) (lf 101165808181280) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260711) (lf 7674728321559367811092) (lf 3260711) (lf 3260711))) (node (node (lf 1302679) (lf 864776894657396764) (lf 1302679) (lf 1302679)) (node (lf 125907840311429) (lf 9150566945342316298294) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 828744803935240200) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 8191246163922941165590) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79174032212100) (lf 85770967089180) (lf 7674737337554715590692) (lf 79174032212100)) (node (lf 3154468899) (lf 100059182432296) (lf 3154468899) (lf 3154468899)) (node (lf 12249052440094493458444) (lf 9150639008433912496192) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 958547) (lf 1044949471886704648) (lf 958547) (lf 958547))) (node (node (lf 14026940553) (lf 136348502523956) (lf 999907981276201030) (lf 14026940553)) (node (lf 1387172460461588500) (lf 1053965465221333032) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1728707) (lf 8634085152666482901082) (lf 1728707) (lf 1728707)) (node (lf 3350935) (lf 828744804740546580) (lf 3350935) (lf 3350935))) (node (node (lf 120409073868947) (lf 1035937874518523976) (lf 120409073868947) (lf 120409073868947)) (node (lf 21475369008) (lf 1053965465221333044) (lf 21475369008) (lf 21475369008)) (node (lf 53332689952801) (lf 127555160989744) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 6493974572352735019030) (lf 3391797) (lf 3391797))) (node (node (lf 123708011454621) (lf 981870486713958428) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486430125394151096454) (lf 9150449853951027707962) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 8191047997842755108872) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 1044928582373425178) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3473761) (lf 936849887898239002) (lf 286725)) (node (lf 8265006124671624773776) (lf 1116978477548339228) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453701) (lf 8412616119798322495546) (lf 44535120453701) (lf 44535120453701)) (node (lf 8781695141208057757862) (lf 828750301493461000) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1138699) (lf 864776899690758172) (lf 828755801064947750) (lf 1138699)) (node (lf 129205167055019) (lf 5771788328) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886871749) (lf 8486421118188385828936) (lf 130305886871749) (lf 130305886871749)) (node (lf 1007715) (lf 5682263784414951669772) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 900819990092513334) (lf 127557308973136) (lf 1204243)) (node (lf 1396180759362289702) (lf 1117021358502264872) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1728661) (lf 9150621008329054142554) (lf 1728661) (lf 1728661)) (node (lf 3383707) (lf 8191029990041315360788) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 112159246434380) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559217) (lf 1117019159478976564) (lf 12953559217) (lf 12953559217)) (node (lf 1585320401457250336) (lf 15570763899) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359031) (lf 7674566193072293806102) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3506539) (lf 828759099197227040) (lf 1335431)) (node (lf 12013887651) (lf 7379562406379015110684) (lf 12013887651) (lf 12013887651)) (node (lf 128106595147913) (lf 9150566947541339553850) (lf 128106595147913) (lf 128106595147913)) (node (lf 13355992209000575549514) (lf 6494001586253917896712) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 112710479126669) (lf 9060122664) (lf 1044943976341749798) (lf 112710479126669)) (node (lf 3288719403) (lf 1116992771199516712) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 9150593976835685220424) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 6272568601973985820684) (lf 958517) (lf 958517))) (node (node (lf 7748434236364146507923) (lf 864793392365174842) (lf 8191291228506517274698) (lf 7748434236364146507923)) (node (lf 16577388695) (lf 981886979388424244) (lf 16577388695) (lf 16577388695)) (node (lf 16644833480) (lf 666609718919331852) (lf 16644833480) (lf 16644833480)) (node (lf 3178773) (lf 8191075026037589147668) (lf 3178773) (lf 3178773))) (node (node (lf 103914654638235) (lf 136348502523990) (lf 103914654638235) (lf 103914654638235)) (node (lf 13356277955) (lf 8412580088802280210486) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 7231754255613330292744) (lf 15772475619) (lf 15772475619)) (node (lf 3506497) (lf 6494019608349008805910) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 7674737335355692335136) (lf 2483200005)) (node (lf 125355399856260) (lf 918820091662532636) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 9150485886046581620800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071985919098699946) (lf 7305703361494888349704) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302667) (lf 126452897726504) (lf 8191264189316566958122) (lf 1302667)) (node (lf 3288719401) (lf 1053947873035026472) (lf 3288719401) (lf 3288719401)) (node (lf 16040845519) (lf 9150566957436944203852) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 7453223273088327909388) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 100065692762246) (lf 1053944576446644282) (lf 100065692762246) (lf 100065692762246)) (node (lf 12685107355) (lf 109956934729780) (lf 12685107355) (lf 12685107355)) (node (lf 120410617757850) (lf 101165137092630) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473693) (lf 7305703368091958116372) (lf 3473693) (lf 3473693))) (node (node (lf 6375612447) (lf 1117018060974129252) (lf 6375612447) (lf 6375612447)) (node (lf 11953940559313576148996) (lf 8633995060882726027318) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307497681061) (lf 7453151213295266594824) (lf 130307497681061) (lf 130307497681061)) (node (lf 3162443) (lf 936849887629803542) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 9060024331) (lf 828759099465662500) (lf 319495)) (node (lf 1035927981531652230) (lf 9150566931048665137180) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478159274122) (lf 8486484164185122619456) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 1044942874816839688) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288473609) (lf 119852807651335) (lf 7674755358550294872112) (lf 3288473609)) (node (lf 3557187603) (lf 119852807929896) (lf 3557187603) (lf 3557187603)) (node (lf 123709085524113) (lf 1035951066443415638) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023663) (lf 7305793435686459179020) (lf 2023663) (lf 2023663))) (node (node (lf 50031738707987) (lf 1116998269764829248) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953510047) (lf 125351037157428) (lf 12953510047) (lf 12953510047)) (node (lf 123710025195727) (lf 101166076616740) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424553) (lf 7674755343157132083220) (lf 3424553) (lf 3424553))) (node (node (lf 6509830173) (lf 1008892084880736284) (lf 6509830173) (lf 6509830173)) (node (lf 47834058006599) (lf 8486529194683838267446) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400242012121219142) (lf 8191029983444245594120) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424599) (lf 1044949472826228758) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 828752502127362080) (lf 286731)) (node (lf 2617548835) (lf 8043600157037493141532) (lf 2617548835) (lf 2617548835)) (node (lf 1477224663142154308) (lf 8043699252721969889338) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 136904835916005) (lf 7674566185375712411656) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 614411) (lf 918820095219302428) (lf 1044931881713664038) (lf 614411)) (node (lf 1053944579064422538) (lf 126450682724392) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 114912724033677) (lf 1026930672914841672) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 6272559594774731063308) (lf 811059) (lf 811059))) (node (node (lf 5570207763) (lf 100064618528822) (lf 7674737355146901635140) (lf 5570207763)) (node (lf 11437512780695877238806) (lf 918834384642424884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 47834326425623) (lf 8634112177562782056544) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 7453178241490100633620) (lf 3326217) (lf 3326217))) (node (node (lf 51129505521691) (lf 1008918476045942860) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953460897) (lf 7527109351664846848054) (lf 12953460897) (lf 12953460897)) (node (lf 123710025113761) (lf 127557308473424) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522871) (lf 6493992586751244533782) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3375473) (lf 1044931881311010848) (lf 1597579)) (node (lf 3557072931) (lf 8412580074508629049372) (lf 3557072931) (lf 3557072931)) (node (lf 13490495625) (lf 9150593969139103825978) (lf 13490495625) (lf 13490495625)) (node (lf 131407546245347) (lf 7453232278088559411208) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 918813498284261508) (lf 102263909990440) (lf 7674638261661448142890) (lf 918813498284261508)) (node (lf 7449468967) (lf 102260353220648) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 8634112164368642523208) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 7305586270103599759372) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 102263641784378) (lf 10537312403) (lf 10537312403)) (node (lf 136352328261814) (lf 1053944574500094004) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398212635) (lf 765688910319009804) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326231) (lf 828752501322055700) (lf 3326231) (lf 3326231))) (node (node (lf 88521223348365) (lf 1035947770123173978) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 900819986804178998) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 8190984947447971807240) (lf 15772442787) (lf 15772442787)) (node (lf 3195205) (lf 7674611229068567592982) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 8191264183819008819232) (lf 10000343173)) (node (lf 56628540153895) (lf 8486421093999130017820) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 8412634137495366893632) (lf 120410416455883) (lf 120410416455883)) (node (lf 130307833233612) (lf 1044931879700398088) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1433735) (lf 100064618266676) (lf 891813893100847152) (lf 1433735)) (node (lf 401449) (lf 981894675969933352) (lf 401449) (lf 401449)) (node (lf 53331750395977) (lf 9150593979034708475980) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775456441) (lf 828755799320117260) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1543675913) (lf 900825487650652224) (lf 1543675913) (lf 1543675913)) (node (lf 12550758555) (lf 1035937872303685684) (lf 12550758555) (lf 12550758555)) (node (lf 6241869853) (lf 765696606900404250) (lf 6241869853) (lf 6241869853)) (node (lf 3211553) (lf 909828289731313684) (lf 3211553) (lf 3211553))) (node (node (lf 10805829787) (lf 1117019159478976523) (lf 10805829787) (lf 10805829787)) (node (lf 15369543875) (lf 1026920777310191670) (lf 15369543875) (lf 15369543875)) (node (lf 128108474179749) (lf 8781316786604770230280) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342667) (lf 7305793441184017317910) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 112159246352395) (lf 891813892295540772) (lf 1368199)) (node (lf 26940786663433) (lf 9150593952646429409308) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 8486511185782886891584) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449747505) (lf 1044943974328483848) (lf 7449747505) (lf 7449747505))) (node (node (lf 5436219409) (lf 123154631229492) (lf 891820490707484740) (lf 5436219409)) (node (lf 12282388627) (lf 1008926169741606952) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322190992) (lf 1053967664244621398) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162371) (lf 8191264172823892541452) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 109960223178824) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532087) (lf 1008926169741606964) (lf 1532087) (lf 1532087)) (node (lf 15101321375) (lf 101166479269930) (lf 15101321375) (lf 15101321375)) (node (lf 3260715) (lf 1044949472692011028) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293649) (lf 1116978477548240924) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217785703672605851654) (lf 9150620988537844842550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 6051225685288554807304) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 7674566195271317061658) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 1044925284241145888) (lf 548899)) (node (lf 6644097059) (lf 8633895967397272535068) (lf 6644097059) (lf 6644097059)) (node (lf 114912455614661) (lf 981886979388653626) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129425608) (lf 6272631650169745866760) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1663115) (lf 981870490002604060) (lf 909828290939273254) (lf 1663115)) (node (lf 3288686605) (lf 864791188308672552) (lf 3288686605) (lf 3288686605)) (node (lf 936861435992506508) (lf 8265123239698251857992) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023635) (lf 7305577262904345001996) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 1008906381149601846) (lf 8191291225207982391364) (lf 10403094675)) (node (lf 12416639127) (lf 1026920777309929524) (lf 12416639127) (lf 12416639127)) (node (lf 12618104422856248672326) (lf 9150639028225121796196) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260685) (lf 6051252713483388846100) (lf 3260685) (lf 3260685))) (node (node (lf 51129505521677) (lf 119855827861590) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115288670369) (lf 8412553067204515938358) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 5534653800828964536328) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 7674584207470803320854) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 936849888300892192) (lf 7158066364012550996100)) (node (lf 6778331173) (lf 7527172387765978988572) (lf 6778331173) (lf 6778331173)) (node (lf 128107132035209) (lf 9150639005135377612858) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411962059) (lf 828755799051681800) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647199) (lf 109955994943499) (lf 936849888971980842) (lf 647199)) (node (lf 16040468655) (lf 1116994970222805032) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 1008918473160179788) (lf 14027448519) (lf 14027448519)) (node (lf 2040055) (lf 828747003226963980) (lf 2040055) (lf 2040055))) (node (node (lf 3691175955) (lf 1008908580172857402) (lf 3691175955) (lf 3691175955)) (node (lf 16644571321) (lf 105558888153140) (lf 16644571321) (lf 16644571321)) (node (lf 104576584816600607743361050) (lf 693635714730115092) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522841) (lf 828753600833699860) (lf 3522841) (lf 3522841))) (node (node (lf 720662262378037388) (lf 1117012563684425818) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 8486403093894271664182) (lf 15235375299) (lf 15235375299)) (node (lf 1603345245797105732) (lf 5903624711100845686792) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3162439) (lf 7305703369191469744150) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 1044949473497317408) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 1026906483659030556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314784459) (lf 981890277923536960) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960495) (lf 909828288926007304) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695919) (lf 105562176487476) (lf 127555698294832) (lf 1695919)) (node (lf 105564995960976) (lf 1053952271081603112) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436416017) (lf 9150621000632472748108) (lf 5436416017) (lf 5436416017)) (node (lf 1007723) (lf 7453277316283856453644) (lf 1007723) (lf 1007723))) (node (node (lf 153933775552532) (lf 105562176667712) (lf 153933775552532) (lf 153933775552532)) (node (lf 12685107357) (lf 981896874993221684) (lf 12685107357) (lf 12685107357)) (node (lf 12839366271999406604316) (lf 747685507328426016) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3162407) (lf 1071957876316946452) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 85765396955164) (lf 10671579287) (lf 10671579287)) (node (lf 13490495621) (lf 8265123229802647207990) (lf 13490495621) (lf 13490495621)) (node (lf 1044961022799544484) (lf 6124994647185017716744) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3539277) (lf 1044942875756363798) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4899086345) (lf 136348770959367) (lf 7305793448880598712356) (lf 4899086345)) (node (lf 1333091880732508168) (lf 8634112140179386712092) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 51132727140421) (lf 9150611986836148224064) (lf 51132727140421) (lf 51132727140421)) (node (lf 24696717360) (lf 1044946173351772168) (lf 24696717360) (lf 24696717360))) (node (node (lf 14026940557) (lf 126450682724363) (lf 127556503666756) (lf 14026940557)) (node (lf 1387172460461703204) (lf 1117012562409111592) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107619411) (lf 1117021358502264918) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 5903633724897170210836) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 1008916277022687304) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499295) (lf 1117012562409111604) (lf 1499295) (lf 1499295)) (node (lf 1843297) (lf 101166881923120) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 7453178242589612261398) (lf 3457325) (lf 3457325))) (node (node (lf 123708011454623) (lf 900805692213329948) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007486189767) (lf 864793388808405050) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288199) (lf 7305604282303086018568) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342685) (lf 828753601236353050) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 8191102054232423186464) (lf 1204357)) (node (lf 15235063971) (lf 8043618171436002656284) (lf 15235063971) (lf 15235063971)) (node (lf 14027399367) (lf 8265123232001670463546) (lf 14027399367) (lf 14027399367)) (node (lf 136355080077512) (lf 7453223270889304653832) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1946263557) (lf 1053928083772227612) (lf 1071957877524906022) (lf 1946263557)) (node (lf 164929965735948) (lf 1008906378532012072) (lf 164929965735948) (lf 164929965735948)) (node (lf 1695823) (lf 9150566955237920948296) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 1044916486805815308) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 1053942377423388726) (lf 8191264204709729747014) (lf 12013723795)) (node (lf 12282388647) (lf 864793387331960884) (lf 12282388647) (lf 12282388647)) (node (lf 1843401) (lf 101164197568520) (lf 1843401) (lf 1843401)) (node (lf 3244303) (lf 7231844334202947633172) (lf 3244303) (lf 3244303))) (node (node (lf 10478164980977407000588) (lf 125353386082390) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5033730115) (lf 7527136373262611120182) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 6124949611188743929864) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 7305658333195195957270) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3391859) (lf 7305793446681575456800) (lf 4630585349)) (node (lf 55528894275589) (lf 8412616103305648078876) (lf 55528894275589) (lf 55528894275589)) (node (lf 50033081294923) (lf 8265042170506912530496) (lf 50033081294923) (lf 50033081294923)) (node (lf 1071986469458690250) (lf 8191120055436793167880) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187975) (lf 119855827861544) (lf 7453376411968333201450) (lf 1187975)) (node (lf 1433767) (lf 981890277923356712) (lf 1433767) (lf 1433767)) (node (lf 14966972619) (lf 8265123241897275113548) (lf 14966972619) (lf 14966972619)) (node (lf 2023607) (lf 7305631306099873546252) (lf 2023607) (lf 2023607))) (node (node (lf 5838921751) (lf 1026922978950807610) (lf 5838921751) (lf 5838921751)) (node (lf 1414197357163462682) (lf 1035933474257109044) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 122610245001371) (lf 936830094608564244) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 6494019607249497178132) (lf 3277083) (lf 3277083))) (node (node (lf 846764701413179532) (lf 1053965467167572064) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 55530505150531) (lf 8043699250522946633782) (lf 55530505150531) (lf 55530505150531)) (node (lf 130307766132963) (lf 6493920521460625080328) (lf 130307766132963) (lf 130307766132963)) (node (lf 3293511) (lf 8781442895090918227990) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 1044926384021225508) (lf 13221798021)) (node (lf 127005875364007) (lf 8265123215508996046876) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 1053947873035206720) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943847) (lf 1071957875511640072) (lf 16040943847) (lf 16040943847))) (node (node (lf 2214731789) (lf 112159246352436) (lf 7674728336952530599984) (lf 2214731789)) (node (lf 105564995960976) (lf 1026932871938015272) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085573321) (lf 1035947767908483158) (lf 123709085573321) (lf 123709085573321)) (node (lf 208915397509212) (lf 909828289194442764) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 1269787) (lf 1008911878707740736) (lf 1269787) (lf 1269787)) (node (lf 12953542831) (lf 1053954470104891444) (lf 12953542831) (lf 12953542831)) (node (lf 105784551419033653416149022) (lf 891800695404544032) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 7453376399873705295892) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 900805692213231644) (lf 14966579351) (lf 14966579351)) (node (lf 15369543813) (lf 8412724203990356328502) (lf 15369543813) (lf 15369543813)) (node (lf 61029808365607) (lf 7231799291609604079624) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260753) (lf 1044943975268007958) (lf 3260753) (lf 3260753)))) (node (node (node (lf 900799099506311300) (lf 85771235524636) (lf 1044943976207532068) (lf 900799099506311300)) (node (lf 3959808043) (lf 102258474123304) (lf 3959808043) (lf 3959808043)) (node (lf 12249052440094493409292) (lf 918844280918343752) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 958515) (lf 1044957168468213768) (lf 958515) (lf 958515))) (node (node (lf 11879587985) (lf 136348770959412) (lf 127556637884486) (lf 11879587985)) (node (lf 1499191) (lf 1117015860944044072) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 9150593986731289870426) (lf 1728659) (lf 1728659)) (node (lf 3449251) (lf 7231799298206673846292) (lf 3449251) (lf 3449251))) (node (node (lf 6862900449933387776138) (lf 1035937872303685643) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 21475368992) (lf 1117015860944044084) (lf 21475368992) (lf 21475368992)) (node (lf 53332555735073) (lf 108864000188486) (lf 53332555735073) (lf 53332555735073)) (node (lf 3424565) (lf 828750302432985110) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454609) (lf 1008892084880834588) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035937878814244998) (lf 7527172404258653405242) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805726941383) (lf 1044919785072312328) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342687) (lf 7453277323980437848090) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 999900282681540634) (lf 548869)) (node (lf 1008911880453079184) (lf 7084369465202851627036) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 40136939708425) (lf 8486403096093294919738) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076843046387410583718) (lf 7231844327605877866504) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 106507) (lf 900805692213133319) (lf 7453250308979743342630) (lf 106507)) (node (lf 129205167022243) (lf 119852807651368) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713566560397) (lf 8633995070778330677320) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007699) (lf 5903624713299868942348) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 900819990360948790) (lf 1071971072872398928) (lf 1543675923)) (node (lf 1396180759362289686) (lf 837769590141796404) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1613973) (lf 9150639022727563657306) (lf 1613973) (lf 1613973)) (node (lf 3178761) (lf 1044917586854330388) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 981896878013235276) (lf 1286173) (lf 1286173)) (node (lf 12953559201) (lf 1117021358502264884) (lf 12953559201) (lf 12953559201)) (node (lf 1585320401323032608) (lf 127556637384774) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3408183) (lf 8191075027137100775446) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3539307) (lf 7231916398394055458848) (lf 1597575)) (node (lf 15235113123) (lf 7527136358968959959068) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 8412724206189379584058) (lf 14027399365) (lf 14027399365)) (node (lf 13355992209000575549482) (lf 828753600028393480) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 112710479093893) (lf 9328558120) (lf 1044949473899970598) (lf 112710479093893)) (node (lf 3288719399) (lf 864793387331960872) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 8486529204579442917448) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 6493929530858903093260) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 900822189115768890) (lf 1044949476315889738) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1008908577555300404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 720652914045222924) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 1044923084412551188) (lf 3227925) (lf 3227925))) (node (node (lf 86322065875085) (lf 1008926172627337306) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 8633941017687197483062) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 7305541231908302716936) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 828755799991205910) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 8191246169420499304480) (lf 4630683653)) (node (lf 125355399856260) (lf 8043699236229295472668) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385855918090) (lf 918839882871832640) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726117) (lf 7453277314084833198088) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433739) (lf 126450682626059) (lf 1044946175633473578) (lf 1433739)) (node (lf 4362477615) (lf 1116998268757737512) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 8412724216084984234060) (lf 1712209) (lf 1712209)) (node (lf 206716307161204) (lf 1044925282898968588) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 100066162565254) (lf 1053944576715079738) (lf 100066162565254) (lf 100066162565254)) (node (lf 103916399648939) (lf 981894675969933364) (lf 103916399648939) (lf 103916399648939)) (node (lf 999919527894007962) (lf 936831193717538838) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490077) (lf 7453277320681902964756) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 1117018061242564708) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342723) (lf 9150503894947532996662) (lf 112713432342723) (lf 112713432342723)) (node (lf 125909316706469) (lf 7674512142180183867400) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 999900282413105174) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 100064618266635) (lf 7453277329477995986980) (lf 581639)) (node (lf 8486322024707295297670) (lf 8412724189696705167388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 8634058116775067467840) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 7453376393276635529224) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957257) (lf 119855827861556) (lf 1044946176036126768) (lf 5435957257)) (node (lf 3959873587) (lf 125351037157416) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322191048) (lf 1053965465221333078) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023647) (lf 7674728317161321299980) (lf 2023647) (lf 2023647))) (node (node (lf 85231410240267290920763402) (lf 1116998270033264704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581239) (lf 126450683002932) (lf 1581239) (lf 1581239)) (node (lf 15101321435) (lf 936838890701586468) (lf 15101321435) (lf 15101321435)) (node (lf 3457321) (lf 8191264177221939052564) (lf 3457321) (lf 3457321))) (node (node (lf 53330676293661) (lf 1026906483658653724) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 8634103147273783115830) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 1044917586049024008) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490135) (lf 8781587010278994346006) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 7453223284083444187168) (lf 548875)) (node (lf 3422855203) (lf 8264961085922410414108) (lf 3422855203) (lf 3422855203)) (node (lf 1477220814650114056) (lf 8265060181606887161914) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 128108608659657) (lf 8191075019440519381000) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1155211) (lf 85770967367708) (lf 8781442903887011250214) (lf 1155211)) (node (lf 1053944578863022218) (lf 128649974415400) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306155323533) (lf 1035937872303800392) (lf 130306155323533) (lf 130306155323533)) (node (lf 679987) (lf 6493920523659648335884) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 100064886964278) (lf 8191246189211708604484) (lf 1812127763)) (node (lf 12416639155) (lf 100061329932340) (lf 12416639155) (lf 12416639155)) (node (lf 65427317907527) (lf 9150621011627589025888) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178765) (lf 7674539170375017906196) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 1035940071326973963) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 837769592020877366) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101206689) (lf 127558247997534) (lf 15101206689) (lf 15101206689)) (node (lf 3359035) (lf 828752501456273430) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3408241) (lf 882806692772347936) (lf 1335443)) (node (lf 6778298403) (lf 8486367050803601473564) (lf 6778298403) (lf 6778298403)) (node (lf 128106595131529) (lf 8634103149472806371386) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407546245323) (lf 7674593206973476683784) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 918820095555379338) (lf 105562176487464) (lf 1044931881982099498) (lf 918820095555379338)) (node (lf 11879702699) (lf 1008908577555300392) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 9150620998433449492552) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 7453160222693544607756) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312389) (lf 981886982408585274) (lf 10537312389) (lf 10537312389)) (node (lf 136352328261814) (lf 1116994970222805044) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 101164465954828) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 7305649324896429572116) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638229) (lf 1035947767908483083) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161600707) (lf 8043681236124437119030) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 1044912088490803208) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227973) (lf 1044928582104989718) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 1044946174962384928) (lf 11074084997)) (node (lf 56628540137507) (lf 8633995046589074866204) (lf 56628540137507) (lf 56628540137507)) (node (lf 129206509478091) (lf 8486421113790339317824) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 8781442887394336833544) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 100064886702132) (lf 909828291610361904) (lf 1695879)) (node (lf 532529) (lf 1008916274136809512) (lf 532529) (lf 532529)) (node (lf 5436448841) (lf 8634103159368411021388) (lf 5436448841) (lf 5436448841)) (node (lf 16712130745) (lf 7453250294686092181516) (lf 16712130745) (lf 16712130745))) (node (node (lf 2214780937) (lf 900825487919087680) (lf 2214780937) (lf 2214780937)) (node (lf 102816351084699) (lf 1053952271081603124) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 101165405528090) (lf 6510321741) (lf 6510321741)) (node (lf 3244321) (lf 936849887495585812) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 1117019160754192486) (lf 10805829783) (lf 10805829783)) (node (lf 13758963909) (lf 1035927976699150390) (lf 13758963909) (lf 13758963909)) (node (lf 130307497435301) (lf 5682272789415183171592) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391821) (lf 7453367393773962166294) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1630343) (lf 9060401163) (lf 909828290805055524) (lf 1630343)) (node (lf 26940786647049) (lf 8486529180390187106332) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132458688581) (lf 8634085138372831739968) (lf 51132458688581) (lf 51132458688581)) (node (lf 24696963152) (lf 8781541966586139164680) (lf 24696963152) (lf 24696963152))) (node (node (lf 9731940489) (lf 125353386082356) (lf 909834889216999492) (lf 9731940489)) (node (lf 12550824099) (lf 1026940568519524392) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322158224) (lf 1117018059967332438) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3187075) (lf 1044946173620207628) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 981894678989979720) (lf 87421711769747) (lf 87421711769747)) (node (lf 1532079) (lf 1026940568519524404) (lf 1532079) (lf 1532079)) (node (lf 14967070927) (lf 909820591069544490) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 1044957169273520148) (lf 3309867) (lf 3309867))) (node (node (lf 87046201075363972919820304) (lf 819740897712701468) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821735768226848774) (lf 9150639002936354357302) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726957799) (lf 6272586614173472079880) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473755) (lf 1044923084815204378) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 828753601639006240) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 9150404801462079504412) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 1008908577555529786) (lf 13490512069) (lf 13490512069)) (node (lf 136355080093924) (lf 6493992579054663139336) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1155085) (lf 1008892087766876188) (lf 936849888703545382) (lf 1155085)) (node (lf 2885984269) (lf 900819985864507432) (lf 2885984269) (lf 2885984269)) (node (lf 1062963875027697804) (lf 8412697192288196706376) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023603) (lf 7453151215494289850380) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1008906381418037302) (lf 1044949475913236548) (lf 12013707411)) (node (lf 16577405111) (lf 1035927976698888244) (lf 16577405111) (lf 16577405111)) (node (lf 12618104422856248672278) (lf 9150639029324633423974) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326221) (lf 6125039689778361270292) (lf 3326221) (lf 3326221))) (node (node (lf 51129237020685) (lf 119856096297046) (lf 51129237020685) (lf 51129237020685)) (node (lf 869298094524989600) (lf 8633913996089433210934) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7181475939) (lf 5682227753418909384712) (lf 7181475939) (lf 7181475939)) (node (lf 3506491) (lf 1044925283570057238) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3506545) (lf 999900283084193824) (lf 872488965)) (node (lf 55528894308389) (lf 900805693153017884) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012041) (lf 7527172407557188288576) (lf 15638012041) (lf 15638012041)) (node (lf 131407411962027) (lf 7231889363602151653384) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647215) (lf 109960491499560) (lf 999900283755282474) (lf 647215)) (node (lf 11745452199) (lf 900825483422728232) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 1035940071327055948) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 7453178237092054122508) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659603) (lf 1008908577555300363) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 981890277923356724) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 738671711003901972) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162395) (lf 7305658332095684329492) (lf 3162395) (lf 3162395))) (node (node (lf 846764701413228692) (lf 1026943869403299936) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8338874188302428700867) (lf 8633977046484216512566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603345245797105700) (lf 6051198663690790535176) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3211591) (lf 7453277321781414592534) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 6494001601647080685604) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 1035913683047989276) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416439491) (lf 1008911876090413120) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449927759) (lf 936849886690279432) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842271574581133446) (lf 105562444922932) (lf 1071957878195994672) (lf 7600842271574581133446)) (node (lf 12886352046) (lf 1117002666804314152) (lf 12886352046) (lf 12886352046)) (node (lf 101553310987325458780586000) (lf 9150639015030982262860) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007707) (lf 1044931879968833548) (lf 1007707) (lf 1007707))) (node (node (lf 153933104447496) (lf 105562445103168) (lf 153933104447496) (lf 153933104447496)) (node (lf 12953559197) (lf 1008918473160097844) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 792721503602212896) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 7305793440084505690132) (lf 3211559) (lf 3211559))) (node (node (lf 1302683) (lf 819740897712603164) (lf 1302683) (lf 1302683)) (node (lf 15369609413) (lf 8412697182392592056374) (lf 15369609413) (lf 15369609413)) (node (lf 1062975421309026468) (lf 6272568599774962565128) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178833) (lf 7453376400973216923670) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4899282953) (lf 136348502523915) (lf 7674728330355460833316) (lf 4899282953)) (node (lf 1333091880732491784) (lf 9150620974244193681436) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535388872717) (lf 8634112159970596012096) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007733) (lf 8781559980984648679432) (lf 1007733) (lf 1007733))) (node (node (lf 10805715081) (lf 128651921014836) (lf 909835988728627270) (lf 10805715081)) (node (lf 1387172460461703188) (lf 1026943867054456872) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5839151123) (lf 8412724223781565628506) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 6051207677487115059220) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 1026930675263766600) (lf 120409073885339) (lf 120409073885339)) (node (lf 864793395251757214) (lf 1026943867054456884) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 53332690051153) (lf 936845487368699952) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522861) (lf 6051252714582900473878) (lf 3522861) (lf 3522861))) (node (node (lf 106113677893777) (lf 918820090991247388) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007486173379) (lf 8043645209526441345082) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288167) (lf 7453178234893030866952) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162463) (lf 828755800259641370) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 1044926383752790048) (lf 1335429)) (node (lf 11476983971) (lf 8264979100320919928860) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035271) (lf 8412697184591615311930) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 7674584199774221926408) (lf 1925227) (lf 1925227))) (node (node (lf 5167489029) (lf 1053928084040663068) (lf 7305793449980110340134) (lf 5167489029)) (node (lf 164929563033612) (lf 1026920777309929512) (lf 164929563033612) (lf 164929563033612)) (node (lf 5436465227) (lf 8412724213885960978504) (lf 5436465227) (lf 5436465227)) (node (lf 135255098540210) (lf 8781316788803793485836) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161207443) (lf 1053942377691824182) (lf 8191291226307494019142) (lf 14161207443)) (node (lf 12282388631) (lf 900822184887795764) (lf 12282388631) (lf 12282388631)) (node (lf 2040033) (lf 127552476585992) (lf 2040033) (lf 2040033)) (node (lf 3260687) (lf 7305631310497920057364) (lf 3260687) (lf 3260687))) (node (node (lf 10478164982626875768844) (lf 126452897726550) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5033746499) (lf 864791189785149494) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 6272523563778688778248) (lf 15772459235) (lf 15772459235)) (node (lf 3408193) (lf 7453232285785140805654) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3424627) (lf 7674728328156437577760) (lf 1409392645)) (node (lf 11074289796) (lf 8486403079600620503068) (lf 11074289796) (lf 11074289796)) (node (lf 50032947060803) (lf 8412616123096857378880) (lf 50032947060803) (lf 50032947060803)) (node (lf 1071986469458690218) (lf 1044928581165465608) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1302673) (lf 123154362794024) (lf 7674737340853250474026) (lf 1302673)) (node (lf 16040452263) (lf 1008911876090232872) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 8412697194487219961932) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 7453205258689818394636) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279781031942) (lf 1035930177937129530) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414197357163397146) (lf 1053947873035026484) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 122060489244874) (lf 720658412006014998) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326235) (lf 7453250299084138692628) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 1117015861950873696) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 8265060179407863906358) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425541) (lf 828743704423596040) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342663) (lf 882806692101259286) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 3506557) (lf 828755800930730020) (lf 1105927)) (node (lf 819750800901554310) (lf 8412697168098940895260) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634004080183119200394) (lf 1116998268757917760) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994831) (lf 7453367386077380771848) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288473613) (lf 5771788295) (lf 7453376415266868084784) (lf 3288473613)) (node (lf 1466419) (lf 1035940071326973992) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1053962166686400598) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941693) (lf 936849886958714892) (lf 1941693) (lf 1941693))) (node (node (lf 32437539397651) (lf 1035933476472012864) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953542815) (lf 1117004865827602484) (lf 12953542815) (lf 12953542815)) (node (lf 12913153249393756454942) (lf 936836691275677728) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326247) (lf 7674737328758622568468) (lf 3326247) (lf 3326247))) (node (node (lf 1826975) (lf 918820090991149084) (lf 1826975) (lf 1826975)) (node (lf 8412634141899923931268) (lf 8486511180285328752694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 56631493189671) (lf 7305586267904576503816) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342673) (lf 7674755344256643710998) (lf 3342673) (lf 3342673)))) (node (node (node (lf 900799099506311300) (lf 819740903148535836) (lf 8191291207615796346916) (lf 900799099506311300)) (node (lf 3959775267) (lf 105557411659816) (lf 3959775267) (lf 3959775267)) (node (lf 114912724082885) (lf 8043699260418551283784) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007735) (lf 8781650052977196253192) (lf 1007735) (lf 1007735))) (node (node (lf 14027071633) (lf 837769595309211702) (lf 936859785516154954) (lf 14027071633)) (node (lf 30239992635415) (lf 1053967664244621352) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569923) (lf 8634103167064992415834) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 7305586274501646270484) (lf 3482023) (lf 3482023))) (node (node (lf 8043492070650799079562) (lf 1053952273028038728) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926222913568) (lf 1053967664244621364) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457348688) (lf 114361558278224) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473717) (lf 7231844335302459260950) (lf 3473717) (lf 3473717))) (node (node (lf 864779649745649808) (lf 1026906483658752028) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035941177416278150) (lf 900822185827434554) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143297191) (lf 6051252706886319079432) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375457) (lf 882806692369694746) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p42237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35a8a8c09322a14a4e034804f00fd45e6260860a8e3f012c8bc40b98e3e02e2948c04f22f14a3e080928d896e035a935c01724d61c4a945c2b505b94a2607a81bc8a1f143c2859152a50f1ed4383528580c2023437b9270a50720e43d487a707014a0639c87b6a417482c05c51f3855647ca93fc55322a50abe08082aea4fb1edc3e3c8530f8d0abe04982af01ad118604a84608e33018405c871910a21c1c03c800523e949ee07e820088cb025423252798816135a93bc0c301aa0b622eec5dd22a549be9378464a4eb030c16e5271893e01841cf9270a4e70184938c40907d91c7638e80b8a4df009c06b471d8e3a1c2c03c526d8b1e13ba391c723017149ae42086f2a4d302fc06882d8a4cf188422446f580c21bd2932c719017147d68fa8252a4c71b44197483d90b220f4348526180b204c2905d20b04ad497e06882dca403005c05c92010de11dbe3fd876ea4bb044c92d414580d6051292dc06b03ba050a92bc06b0226495a3d7c8410f5d49660899228a4af073c0a147bf8f361efa92ac38905b9494e02a9251843208fa38dc71b0171481e10b9206a49f152427a85590a6549363b3884aa4970b2c1c051cda39a1d923c8c8590f214926414876ca48f1b4419a52458fbe1e6c38b43f980de12d41d283f8a487211c3d046c58d8a490636e884510b2215a91fc3d70bad48f63bf8767906a1d9a91dc6d1066148e6035811302891fae42c87eaa46f18342e9523585a20dea423c849108d1c8639080b8a4671a940a582f6a4631a9417182f68f1f0dec382c7050f1d48be17182f4a3e303c48f8522d8d420b8c19e878f10c6210c362522b8972035a37dc0ef0df5489e3529226a45301ac0ed83150281489e1719226a343013c8d0475990821d62385c8410e15483603180b9241a04fa913c2f504460cf2912c8630f1d488e07f92218b1e081a90fc6a505ea476c362471190a61c428a9c6910dba454c41d52178b6e47f634891fd10191dae429876aa417482c3ac520983f60e5a3aec065242d1d560e0818b0172028c38c88510e1d1bee047804b01511bde3df80b90df61c8a377c7550eba1bbc37b87070f7a48223dcc71d01711bd605c87190e3a1bbc37a87070f7248269048078a43b02e41f6871d243721043dc52198eba1fec3de52178422094a90ac39f0a220fc2909c04f22e14846026807aa41f025425980d68e532104394520d8e52482e420871ca413001c1f651f1811e06b48f85207857a01b4189825ea40b20a439e51ffa3fe1d52901c8510ea91ce642987388f6b21443da520190a61c6a3e5c73d10521f2a0c0c09103011d6e08981408e571cac414875aa3ff214438351fd90c620ea124c0930491460604a9180a3f71bdc3ae481f90b2207a8fcc2b323ef03cc16c51f58eba02e437b872084930ae414642418482007c1244185812206128f9c21104a1061608d8184a3e3014c05451ef80d202028f6c06d057a085c13048338ce21bfe37f8832a3d701bc1d283fca3d300848f3c033047d215642a86dca3cb03e416c51cb898e124a3c6c09103091c0e381878c8447472c3c742218442088c34f51b786ae46da8f1c55103ca16028f0c0a50935477e35486c2a3bb05840cc51c3a3861e3a8edc8450ef721643bd46fd908e1bf48ecc7a106f5475e35783e70a29473e36e8583239e215a3ced18500691c16382879ca3ab07ac1be51d386fa0c1c8e8c79d0f0b218c3c251cf90b220023bec77d06fa473637e87a0a397218c3bc51c985ee461e36e91870ef9471e09e8306907f20fc348473382421a7a380c7010e65471602c82428f2f1fc440487968fd3218c3f451c390c6210a8e0c6fd0f120c1a3f0c8630fc146fe3a191bd90921df28ddc02f006216ba8dcc0a503f206e28dbc1f7014a06e28dac6b3027a145a169c2b9051107a616981e9070146ce15b828aa363192c1eb8492a35f0f0400b87ab10a21bb28d6c64908aa124a8d5c6c30afe13c642388491005139e27380c309e146a61a8809304320ae414551a784320a228d2c4c122f5468e03480f900f5468603484370101467e08b8130a2bf0eb48af519d812a12ec1d68464a33704c48ccc02f0489465e05f80c30ae5465606180d30401464e03783f880fb01a407b807c8f771eec414872aa3230fec8c7c5eb0bea1a7a8c6c0c9019e00d28c5c6a30b76462636e8811230f212442d51858436087434f518380de12ec1fc5181897a11928bfc06901fe10cc03e517d898a035a8bdc1d30ae545e607b917780d201ea8bac0f722e701a4216807c8fef21443fb4209817a032c1024203841202fc101517180d210d403f516f8b1a45b625b84eea2d701a407c807ea2d301a4217807ea2cf03f416d516581fa458e1ca82dca2c31ad435d8614a2bf025425d845ca2bb02541d3847f096611728adc6dd06f6215c42c879ea2b30d5c37051578a961b5c22091558a621b743f4915390c621528a8c2bb0519453e10f8288a29b1a8436285b722972114407c859101d452614d91478dba1dd441a885ca28b1b5c2a584410a69450e26e84e501ad1b1e35086ab0d8d4506091817ea27f1a8489ec6ad0d8d44ee27d84fd006944e61678674a26f1b64173833aa26b087c15b8266a267152436b855909ea14c2898c54f08f144be167829aa25b093413846c38d421b0a895c4cf09a63332206c3e70819) (q (ReplayFast.packedGroup 6 0x744108806501160e2c92c82071d5e15d40e3858f0b163bac77684a30e4202e48fd87f904a204f42b04ef18dd23bc27f0cf3101020a5474b8fe11dba053418a8eae9fc30a5479892c11db93cc604080e50e3e0194152808b1e624134790903324b2403c7c180f5038e412c82782fd23e647ec7f08720a09f48ec827500f9e6202048268f2100a641440d98293015a403c8ccc6e10c960902828c053015141360a68f831f3e40ca7f0c4a509464144374904c9e63020438f8f3123e23d340a68fc3052641bc0e88055256e03c437080ad0c9646640a14f59a30a091a798c0f103a2039403282a501160e2c10381ff035a06c479892791fc201547ac4fe181e200e40a6858f0b163f7c7f086e10392128c9338fcf0f72102c7b3c70b00f13d660788f010b1e3d9405684670aea071c2c58f670dc2128c24887c51eb21f5c4294f3183a203c41c581ff035a3cc40a6829324f23e4a798c2931e61492626183a507f548863488778810348840408ebf852a3afa040c08124914a9e027917681034a440405221a5764a9c07692a11ce2488472a52bfa57e1b82910c0f103a20e2c91052c585821baa953c0f10e3e4a841498e1d00aa02b472a92b701e207441c58207254e39c496292c7a4f23782962c38b04220194152808b038e162c73984a30e4247ec12882fd06554b0e1cd83eca5830e2c19552bf891e02b295ec2fd04a14aee9508e0a843b08fc10e8642a5731f5c26b52b780aa03c40d880a8a03719243704ecb9ce61ba473b4e2da54e3f7a38fc71f20363b2c7164f9f862a3ce60ed81468d9b21048cf81310b82046434f83170d9a0cc2765d2a11d9538b6716909502a23ce492c814f1f3d4a7e07a848d01594a760298131015202c401780f5253d4a1618a832a8e3f1c7c7655279862a051a939c6dd245b1e9c1be471fa45a1c7c84a43a987560ea434f526780aa1244056526583921f1238fc31523e23e7c79c871f029a38b2916c71f1c5a4a740e8814d028e3e7a913c54b1011485637085cb0481484607b920b809a45da8fac857100e15fa8cdc7d310ad464608981429d8b4a44762513188061492431c6d10c35218603291f490bf0194905485d8d5a48b23aac0dd0ea9216e037919090b3129c94246ef80ce1bba429c0e724f121460469266909312a490a484180b2466a41fc4a124e520ee36c9226906b016411f407980c201e2314c6d50c5118ae36a862a8c4f1b5431346258daa189229bc6d70a6d14c636b85308b731a8c2dc41678112059a128c06504a105a6044816882db02240b643ed80ce0fb2222c08d08890fae03383ea87e3019c1f843ef80ce0fba0b5c08902d50956032825484b3019412c425380ca094a12bc06504ad04fe031813e888702342214447811a111a051c087014520ae268913085f31a9417c42f78d4a0bda17dc6a505f50bd635282f48507022c1414449811a112219dc6d9067514d636b85348a671b5c29943418db20d0219fc6d9067d0cf636c833c8d931a8436445bb8d4616ea2dac6a30b6916de35185b6905301ac9084823909220fa40cc84910311f9642487e48f8321243e0478990921e223b2c8490ec91cc6424873090232124408480990b220ea3e7c8590f9d1dc642c87708e8321643a046f390821bca393c8410e4d1f1642892648ddb214437647a990a21f123d3c7a90f4d1e663d487988f071ea43c147778f521dda3b4c7a90ed11d263d487488e6b1ea439a48079012201a3f8c8090fe11f9e40487e68fa720243e9474790121d1a40ec8351045206e41a881a8fa320d43e847c3906a1f0a409c83510251a464318690902f218c40e479b90c6205a37cc79b0df11ff63cd87fc8fbf1e6c3ef47b38f361eca3fdc7fb10551fe641487f88ea320a43a846f190a61bc23d6c8530f591b7643086dc90af217c36e483b90ae1b723fac85d0db91fce42d86dc8d2320ec34845558fe6155237cc7f50aa9005e37c80168de71bcc00b46f18de2005a376c6ed002d47ce03291f2a55f0704957522f8d4a48ba927c6d7249d46ce04991b285a7024c16951a58b1646928cfc059233d469e04991a6a2df03fc8b7445d812a1172058c08f016102b604780ac84bf01b412f445f812a117a231c09508c5099e036826684c701b4131426180da0982132c06d04c90a4604982908513024c144428b81260a2a146c0930519453e049914e851f024c14743fb80de0fea0a4c06b0291020e03480828157023c05540af811e02ba0a1c06b028501fe034807ea28302448a0417f812205fa0bec09102f9060e048818287fb01bc1fe43ff80de0ffa8c1c3ad230545ae027916aa42703ec909517580a245d289ac06d22694ad6160922aa567192c37052b18b420eda3adc06b0eb54abe04481090312059a956c5ab006942ee28390baa557123427552a98efe1dd641a8774a54f123c37052a58dc24a8e3258242a17b073c0a3c06b028d418607880a9811e02a20a0c06b039e0502762c29920c1020614a82931d8901ee044806900f6020407d842d0846430c85d90bd08ee010c2508754a543012c0779176a53f46c4123473d81121cf294ed1f11e714a6e2c58202880301bc2004eb79d6e0a547fc473d82da1cf414152998da21492924c2951b513b2e14a8eca8e7b492439e47cd8f361f328d1c04f23451cde4288736a52f08dc8a65295839e) (ReplayFast.packedGroup 6 0x22c97947d3a60202340438825103a1f4c97d86490c9627244e186d50d461fd2980c08d010e022c2a7898f0c92192c4e489c30b2e18ac413877725ff0a7c11a88c6a5fb211c41052fb931e4be6268847a83370d540cd85511135066e044808706aa226c0f3819aa5ef211c36152f58112022c1a052f38b2e18aa978c4bf0cd51ef603287bd243647ec3dc800d04a54bbe04780f101ad4bb617992eb803a08fa974d1b706ae035c04781b8a5cf0e9420b9192a5cb015c05552e188c211941d3849aa50f0fb49438078a5bf074c07f928c8f77018c28888490f7604fa956c5a50c7948a625c866aa42b075408d817ca2d303e4843c05122d1408e2e6842b07bd3ede08a81cd034205f275bc6471d6d3eae0be8181024614fa16bc04f086e01fa03dc07b05ae3eac71d9087204605440a78fb72165449616c80d509d5431e3838078a10f42cc1ca9247218d3eae8439023216603e490a8f3f22ee052c00e92291f5544760e7838d040d40ae219808285af4b7c81582d700f5446e0ed8142a067040416c4fc38b5a4ab2790c5270ae50b5e15982d7017e076c790814f24aa3f0a790c2b324aa40ca16bcf2123220acc88d814f05ae3f0a88dc2b305ae40ca2fec5fd094612b488d45fda24a128488e45fb8bf617f434f528589f21512790d2e525c24a1479052e587124b867a6815120653c867908f8302a23c02790c14d029e3c8292fc0fd24bd16be2d7869ea05701ec8158e5507120cd43688e74a05701ec8d192e101f240aa970d2a125c14b8e35e86eaa5c33b7414b906ea5bf431403d52dd87620ebc34f508781f2421a8ffd1ff04a54b6e159838925a10e4e1c986e0a5b312d41fd52d7870a1b8296ac1cf02854b4e07c9254a5a3040416e42d787120b5a967c41907f54b361c492cb85660b5a964c4a30f894b1e03581db01ad4afe02c92bd906a4aee0178130a56b0e54861529d871e1b8294dc2fd028d4a563248642a4f347441bd52598c92456291dc6630dd5485607c920aa2fb0acc16c5171803a45da8b3c59f0ba1439e0ed82b307120c541bb50e58a921fca86fc06b2529436e06881fea193040427550c5871a430e1599166a177149c0b6508785660e3416e506783be0dda815c38920070acc16e4ffd86be035a7f5c2b303be4a3a76ac1df1da93f862d286428e3f0e6c1f5407b80f61c7c8674fcf83b601ac95a471f80f61c7c8594eed864a0c7c34f4ed5858245f275fc4c107fd3ade2cf86428e3f0a5403d900300f63b7475f807b254239540a8814f1e9a3f0c366c1db23210206260919280f7020403d90ab0d9a40ac38f8eed1c8d3abe2a5915a8e3f3b5484582ab1ffa40ac14b906701120194027917723de03ec872842d0846436c86f804308ee12843aa46cd8716491c873407b81021b3438f8eb700f63abc0a8814f1f6f3cfc92c8faa9d8b0b8c19d4eaf852a054474b9259029e3aba03dc0e9054e01947628ecf1c763edc7d59229003a01ea7dbc14b1e7e013403d4f4788ee028a762c2951b523b147cf8eae9ddf10b48f74ec5852a052c74b804d23de10dc7774e1d81f645c238fc0811d6e1b34153806501023afc767902301be07447628e3b04da1c7c93c8faa8e3f0e2c0e88089038e053479f92231d9e00dc8618e1d0f8a1c1c03c840b21751b3638f908681034a840408e470d9a3bb48154f31896a464a786c2f50ef63bc63cf837a9ddb05440a78f4724b23eda366c6cd23e23edc0a68f468edf1b4430e4081a542020471d876f1e7e49647d591f1029e408a3b7c76f02a2408a70ec4a50946432437490c48edf1b340a68faa8d9b074493c4081a5421c7c04080f50ede09a41368e1d1bee39d402a8ebf1dda48ec366476fa5423bc43b78f0c9c5b489442a476f810203d477884c70ede3cc40299259029e02a405681b31c593dd62ed861a81031c7c9508f75017e03c4040826904da38747058e7500aa3f846e292150d9902067ba80f1254202047868f7501e2020438f8fcf0edd3f8e1d291929f9f036410882a51fd649640a78fdf0a0e3f3c01e840b00f23f8c38386d124064af4198504f80660f7a7f5c0bf02a2053c93c8f009f271f1439187070f7e4a6a040c0811fd53dd616692a11de23e4c786cdf702a23c3492c814f1ee93e4e778876f209e3cc492c814f05263e4c82892158366485294dc0792333001c1f5421d8c920872827d04f24b2053c7f1504f82a23da2798c151029e3e7c7804ef1a54202046fb8feb03a247c47869279029a3dd21e2c7ad07893b2e288813e9cef1624277476f9d7e1c7c778904f018202fc07780f51ce203a40e0821100ca0a940458ecb0e421f148fd876f0e96094414182fd05260cdc70e837706f24a740c3866d03de39dc2bd8f30a09f3afc778904f00a60a4c05480ad1c3a06cc8cc523b83664afa827c05322ed41360ef85729d97128c2528eca9fc3052c9634f318dd239ca778d2a11ddb37140a58f9f1bc13bae96283769d7f0b34040476d804a08fa040cf311d7e3cc4040871f1fc2030407f904f209a0394152838b24b20a540e8821100ca022c7758eaf038e043c3b6833706ee0bf48f991fb0e42128c2528ef11dd91db604582830eda1dac902871b02ce128c0c3929b1dd94136826904f852a3b72826c1d1052a3a5c0a692791d5d403e19b83769fc33cc4040871f1fc2039415282951dba))) (q (ReplayFast.packedGroup 6 0xb8417b53af811e02440dd53a386ae023c04893a2a43f08cc78bc2e1243d234e36c86a1119e245c46992310f063c5a9d6d39f025223a29d5d1bd245d10fe21e843f240123c68c3922e918721143bd922e914f229c11982391185229e453823511e135361408d4ca7531ab49d3c6a10d8922ae4558330a74b025404885670a854e8e0fd81b8915722ac1ab838b27354e762cb85b69e2f4e7c9ce891291c70a0431448d3811e024445dc127037522ae9ca88ab1176234c09488ce91a7006c05d9177273e04a446988a711d2058478b813d11c53c5e0488dcf00ee148446d48bb803602ec8bb8881117621e2455c8ab1102220c43e82e705ee1de43c28891120f0b9c8e348bba73e225406480c50a42147c44588910ae6225c03b813d0ab23792455c8ab0052006c09880c70056097c05d9177272a03140478091274604f428f8201120e3c5c45d490783ca266a455c901119e22ac17182f70f021c0448381e50a3e245a483c15b00ee148448353a387164e8a78bcf171b6a09b41c48f18a7473bcc741818b1de9471e35991c6a74326d49cfc09501224a129cec5490db94e6e047809103714e6600d802b047d4e5e27a9144a72b03140148148a72717a434f53918d4a23f29c7c7f51c5b1bfc3374d4d8db2024c04883411a9a38b29c6c81d0f2920ce41987f4a7171fd440985b4a5ff4bfc31353898db22022113c6d9044d4e1e3569386a6f31e0c9bc5387860e4e163618703109d4e0e2778496a7030b8c8e4537f8dfe1fd29bec6a10d8621149bdc80f10121a142db5379909e1b0a9bbc2b7043e09829bac0570159089e1408855244a0cea112c225044e1a7a9b9c69f044e0d429b8c7eb100216029b7c21704c14db608084eca6d7019410686eca59f0e94967536989560e7c2f083f087df17841f75367811a12a43e2536583ae0d340be536381fa4d860e880d6a6bf1214370535d8a8245729adc0fd26b3074c06b535789860ffa9aac1d105660e341bb43e9821e071c031871b0f724834378875907d209629a9c5bb26a3452c361534fa676035c0488350a69b11b42348e92a697490489f5349859e456a9a3d2fd0c4d4d1633893438dfe212a9a0c6450c92117200bc7cd002d0c2e07f80f11d310c0e181868306154cfe2978442a67b201c42b533b81260ae406b53398c9218fa99bc03b007a3bdc9338efca66b04843c653338de21c22998c5cd04894cbe2d3932d8d7e1a7a995c1d50236052298bc4bb262d4ca60eb834d05720dda993c34d05a54c9607980aca64746f43d053218b2a16da98fc79b10194c7640785b6a42f165490b531b822a05f23a0c74110014c6615d91a6a62f0eb41fd53158fea1bfc33a531381ea02b2988c2e10f060bd2987c5490b014c3627c8508a60f05dc0dd530389f24bee1eb8508a5eb1fd47fcc81d0c5534b63c991bd246127362cf863c9393115429f49c38e8e215a4ddc8010afd26be0bb854093430b7c17b498f83d6161a4bec8c705ed25861dc85b4928304bc28448f58b46168401a48c78d061b0a44dc4f90a7d21ce0bb87d389f2150229bc6950a7d066e0cd87ef0eea021c045829d059a231a19fd24306f907ce0fc81f301ad066e0cd89bb0a6e21cc042808901161f4c4e188f5135e26844c78553113613e42a0817712820cfc3e9808510e6066c4dd8537138623d44d789a1131e13e429f855311361e4c3ca88470eea25844be86e10c5e1baa4bec6a712f92586043808b06ae2584167829c934311542a18d2d0a7d23d60448087011615342a5889b131e192447a4537811202342ab8567135e268427a853693872724983898f01120234045930325f61a4c35386b5139a1b0c4228791103e4bd44128ff913860ae432583d70faa175a97dc9c9033626ec046808b0dd6193c16086290cd6209c25c87a70f32164497d81e112c20dfe167837ea607272498186eb097e0b0433553038d6a27343538695260e263c044808d01164c0c3618845103e4bd431588250a821a344e189af0682192c2a689410dc20d5444d5307833626ec044808b0a96154c4d7889b0ace13e42a0817712820cfc981c08d01161e4c3ca8847103a18a4315864f0d021bac4bec6b50d8627323e9c7d312fa26ba696c69503ae1bac16086490cc61b8406b834509c63eac0fc859092fb066c4dd856709f214fc2a08d2d0d4e1ad44e686c3108a1e443e7897d131e1a8422a89c90daa4bd497fc81d0fe94bd6046808b0c56209434689c30c961b8497a8345128125f6046808708f6133c28e897c9a5b066c4dd856709f2150429f8089010e022c37581d7058212fc33586350c5e18e434f86e1069604844a0817d0db20cfc0d587991a5a1b723e9c089011a14d427a89a083371f4c04480870116066c2a8889b11eb1b841aa88f512820b8c1a093070f29066e3e9930312c24bfc4a0819b0dc14c2e3a18749108e4c2636e867f0d85066e043808b03361d1447a93078eea0a7c11988c6a5ff4bfc36c808901164c1a981c08901164c0c4a086d911ea1a94982530791ea4c1642a82e3244a0d02981c7d326030d4c37052ff8d4a23d297dc08901160cfc1b08940a5f30b8c1a047d584320a2a3e9d3010fa61f5497c898f0c92192c4e4882513854be6046808725f11f56046808b0fa21f544e1864713921b5431586790fe91f563ea8777010e022c97f4825811a) (q (ReplayFast.packedGroup 6 0x33c06680bd00da01ac03484ef27c73f1484b8e5727c60d9c9f4826d05b243429f4c8b9027a22a29f3c26d04d641929f2c905049a25ea9f1c0cb017a081c03580691f8a395c0a79034a7c301bc03693df8b3a181a9eec26d21994f6e00c802504894f662bf87ff8fc21ffa9ebc0cf017a13ba9eac0cd017a0b629e9c43701054f4600f825ea79f0a9c43046ef8dde094a8e9c1c723a547468e8837ca793048408b81b6a78707540a153bd855a094a7b3c4d71ece1f6a770c04b1dc13bbe0288eeea773127c23493ad88860f049d0c7af0f910fee26183faa72b1694322539184da407a9bcc0d30186081a8ffc65f0b4a18028cdc48721a70e9c22e50b78212063c0b4453b8a761e32845c22104bd420e054906f86aa1b82834c52f02d93fde0e3810f027d3fce03181cb0e413fc607881a301513f861da869e9f070aac12c4f79834e4c6a770c0ef00fd3b361ee80590bad35b619f86c89aa306a498d4d4f93361a7a6a6c1fd09c616424d5c1b9037a04543c6499b897e18d41da845e932f07cc2c849938fea207431247ef903a1fba4a1c15d067923064a188c1046623ba4a1c239046a229249ec06d04c200ac06b4931908a245e40785b492271aec375490f809a47ba485c5970b6924061df85b491d323a440985b70d021a3436191db05f123a63bf884b118e0be2469d3190c79233e22a849890e3167443848ad814222ae3fa87d108f9228e09681bc913f153c8cd882a913319442cd8624912f138c05291b90dbe125a44ac0570161224604a80931fc1220e35288f09103148430c4875902a1da41384799a10a4254310909c887f2044418421d8d6e1b4a0b2c12705f1026e35a86d280f701ec04d894b1156240435693950d86059435686a10126024442288430f0a202436b86890daa35b46a28d4f060a0aac10881c7021e1cf20b2c21d12724e8c441854d02c909fe8ff8078843b15240b2d39f1261027e85c8ee3052a435204dc07b120222ac440851f0d6a1b4c04d89430192031c05d8095012622b416c809f059a09348458eb72106251c3358621211d027e49e80c70176006c01588ad05b2090c1668235049a415a04dc9390192031c05d801b0056184430688ad12520b64277893d04860b3411a84d320d102163f0851680f701ec28f807b274608743cc88ab114602149d093a311460b9c0b0854d013635344e9409b812a023c00d80930056024475b8649138e125c32184df0b4a185447e824704723fca042c08f0122264c050939f112a26d203dc21d05ce1e644558095012601ec9cf89b51122264c04293c913a502163cc807b11560874173889113264e7c4da8875012a023c042801b012600ac0488eb7138e23f412382391fe23b0c837905f02c6059404f809b04fa09fc21f489582c23ad2448c9c1019202ec04a808f1122274c32493bc91234e7c4da85492722089a438c60f0ba10276358859b22a5026614c8ecc80f722ac03d809906ae0324062808f012602449cf81b90ae63b8485b8295071a434a04cc07b013222ac9cf88910192031404889970ae6227a03dd39f013222ac04e8871132e220404a8091012601ec29780c5017602444cd93c3112121c64cb809301220a0444881611fed02761ab88ab013918b6267866e813b155c35a86eb013a1b4a2adc0950122150a0afc2ab0f89026604c83571156032406286b50da64e7c2b986eb013b025404780290056024429081bb0dc222642828507092a0bcc34f862d0b7a193204cc0c9018a4e7c2b9821d11564e5405d802d012214848c98201119e04f47b88099112e156444a4099839202540478085012605840af8871134e156c0f28f791d423e0c7c0827d04fe026404e839f2401233e09e8fc6913f05848034899819202ec2774881818e00ac12f487d85e61a7a10ec21d2772245c36c808f0122152443e888106ae06e448781e10ab2233c352888da67a160243ec161122e152429386d9019203140488573121e493c2ac87f11aa2215a10ec8ab27724e8c10e88808f3322ac46993790f3222049cf8913043b058404a808f0036024c0488ff71d6a0a040508297123e242c10e8ff08f33234c9bc86ad10fa22343cc939f11d202540478899276e12641dc83d7279e26aa44cc6a10db21b743c193ad24611e66350854d02c20b9c36c8798911b234c9bc887d05ce1a8436c888d0a9a05843ccc6dd0f320cf2446d3951156234c9cf80c9005a006c4d3888d0a3a163c4cb8971232601f409e8fc11bb610247e2488d8dbe22ac06380bb05b20e5a43ed39f112a21f435686a10db222ac44c888d0a961b1244cc6a10db2025404980910c92227c14086c31fee42cc422852d101121f69cf88950d5a0254047887d278e152c446849907720f5c44c93cf84724d4a9e6c6a10db21b129bcd3a326f2245a9e4c281088242ca9bcc6ad27460d5c04780910376049c476913da6f248c2469d3c911a64e7c35086d9227a4f2c44a513da73e1a8436c808f01220d5c0dd8127227a4f2e2a4934aa27b1a8447493c12279234e2ba888106ae234a9e4c6a10db215449e48855273e1fa44898161249e243a9e4c551278f1a8436c934aa78b3c6c784818b1d214f0e10081e51fd14f0642293bf8ef648c29dec499092e0f3c27753bba6f20bda9dcd39f12254ede2a9854d13114ed6409877ea7670b8409482f6a763) (ReplayFast.packedGroup 6 0xbda73bc8450ef64ec210ace77042a01bc0348dc328be3daa73bc21500de01a46e18f6100d63bfc2c583a3829e3c7a17fc40327ad085620180cf017a085420482ff1eda39dc7b742ff842a517c20182ff27ae101c20483a31eb53dae03b88be87470e8ca1d8f32874701b479d826b117d0bfe10a840900d60bfc2c4858b27e63c8a17fc06b1ed63c142c79408842b01a46e48403289a01a40368db900d636c46df80cf00be162c6da81c30b12371c4bb91230942101407586d105fe0f9c2868513042a0e8c1d08087011a02246c98dc51b6614f48cd43a380d201b46dc80cd017a0a9c92a8dbc8743070c39091fb074108560348dbf0da2346c0368db91a32083410a82131b6e203442185cd0b721b0c4e243a1827a0962109c21504261a4217fc0691a3601b46dc806b1b62346402f886f134a004c03486e91b99004e2f082ad0f72486c1f8801307460e84906830105fe518e3618691108551862778dc6a8bf15d4a27545d8dc20d5c098545b849a232aa2cd4530dc1515e2ce85d2a803500471854559142079c4b250dd8c3a186c2ce85d6826b0a9c02f872123f604d41284ee7819602f481f944704020e540d690dd05323b9aa29c13128a30d5c19a544f8806513616a8524a89716542da544989de3db2304c77b05f5181630486930c09511e06580bd040d51169eb9440a8873efc0a7902ea88343e4a1fc40721e150f60d980a8a87717349ed5439829e40f2a1bc5c90dc13e06037806b1f02053478f543588aa18f2a19c06d00de01a471582ad28631ba4737542f8716081aa13c39f0885507e1ab832ea7fb23ec11c89c4a7832114853c77b05e9257e11b922e918b4f0436448af847216ea454c5c907bd21b606580bd040e25a21f7c069010e02344368da3090e395216ac0cb017a01a416a8889118a1b441f78207115210242028e510a0e25a2454c6d127d921ae9f88e5287df231436586d11112032c05e806d00d6081c4b4812707de0c9c1748521124e25349fb88d90def1df491843ef8196222405e8207118a1b4406683ef0c220b7437b93fd1152509c81246f780da01ac37b8955115e257c09e824d1f311bde06580bd040e01b403586f7214e07ac09e941d1f311bde036806b202e3df409e941a87df032c44480bd040e231436882d500de01b4035806900be21ac9fb89052062405c7028f7d206e12840738139027a1ba481d82ad0dee0fba9c8c0691cb5448e0348dca918b032c44480bd040e01b4462941f2246053c0a68521129a2364459823305f61dec3cf93910701448e46280cb111202f4103912300d63e22943c015000a4a1aa0fc0cb111202f4103942d118a2224891c52127ed231644482d500de01b489186b5118a1ba4304541780d601a46f35405829e4122462c0cb017a081c037941f282e22e4462940507ce4122a0bc0cb017a081c03b942d03d6429ca0b89b8a85b01a4708541780de01a4a0b541f80de01a4457895512be01dca0bc3e71cd94ffe1aa93fea7cb102c7e6497b80d239424bbc06f12ee10242058f5692ef01bc0348dc3080a37024b4c06b00d2505a444c36712f61b4416a941f11121024205806f00d63f04876814d0a0e3d2a444c52112f61b4416a8973120a25b409e942d27ca25dc44483570dc250bc2688968a85f236403592a304723e3a444c973019602f40358201111207947be542d80da01ac7cc541f8a4225eca0f8905285a25b2a0fc97b0da20b54269941ea85b04f4368806b00d2376aa0fc915133201ac034813d1bb504d609c813524014fc6204840b21d94f969f2942d117d25ee9f4852112f54fa635c83290da525ee16a806b00d225ec04d93f10812379c9f4806b27e210240348de7080a39940368e310d9e0064012941f27c20914711850704d2372c726814b072a3842a0fc06927e201b4204941f1c614fc603780691cda01bc035807727e23f72891c06f00d2448c9f5c4091cf925ee482806b27d601b47d188d900d6006401288b3049a25ec35b93e112ee091411b8f96a85b184c26988b29e1b0b84786542b8ef61e7c92553e58c1a4f94a0fc4d3283d50a611b9424a7cb183430993e4a84f0b444815425a642508e9da82f4a8430e6c1e0541f922a09344dc541d922a26e412688bea837267c486824d1171505ea0a94171b7e01ac03494198296376aa0bc06b282a01a47025415a82a053c0a88efaa82b3c6ca09c14d1ef91cae12c872b027d50466f1814b1b8d503e323845ea81b05347e2540b819602f41038357040150260a6814f1e49501e03580691bca383c0a58dc8a80b22fc0f588ae8fff1ffc8eb5403a5461b82a00c2691c994a8e00c802525454ffe0bb81b6a7fb24540f58902a7f71dec17b53f98ffe46d29fbc97303d625329f9c14f02a23c0a9f1d1bd1005429e4cc81eb12a90b569f186d100d6148416a8329214e4fcc9f48fe4a7e714849eb53f186524fa2853d3e30da2148416a83290d6a033c05e84ef214d4fae09e896ca14f01a400c802527d609149f08e7b00da01dc482897b049a429a16ac0cf017a4fc427780cd017a01b49f990a704da0b5487453f58466385a9f9c0691cf54fc606580bd040e22fc45781eb27ae41529f7c0cd017a0b729f5c06d00d239ec853826b21014f8e35a80cd017a01b403580690da64fac21893e2a7db01bc03580691f82394c0a79030a7d7)))) (q (q (ReplayFast.packedGroup 6 0x510403a8fbe80e701dc2048407042a00440358073248e3f42039c86f080e0044035858f00e63bf40a78f1c80e721bc2c783a300e6101c00882150046006469d8511029e34f4370813127aa0d5c1d090269a7b101c008886f0b1e053c82186d10746100c8874d3b88ce12b4201806b1faa3dfc368910f00d601b47cd805f0046006437081311c864f540d48eab1f663dcc04382a70ea921be1d18409080e0044201806b1a7621bc69e814f25323f5269ed3d71dce40fc83b8fd3280534ee201806f288921be9eb8f5a8747100c00884070812033c05e806b074613ac7e843a380ee491c10a4075829e163c81740118806033c05e806b07460044283807510de10247838f6d1e6613a2437c0690a0e372a03acf1b0da2100c0088507042a0e8c25680cf017a01b4035805f1e5e10242758f031e7634f469d81cb0a2221bc4d286c900ea212c0098e2c9e5f00440348507074608540358db10a22261420180cf017a01a427584cf1b8d004628380109c6f01ac03481c503963742127c7a706f5004678d8f2f049e38dc00891231eda3cce2c7814f1e4d004610a83a31e363cbc71b851107721b4400884130f86212c78ac6c91349004678d821507463cbc1278e370a22072c256806d27aa3c54799848d090e3cec7a48f65011a0e7c0084f339d32163c78cc14f1d0d3c5671b86d127aa3ccc2c784030c3a173478c814f05323c5278cc14f1e313cce7998f489c6f100c066806b1e060c042468e830dc23cdc71b8ef89e6f01ac7838019004a0a649988ef6849f3cbc1d18403042a01ac127851127ae3c0a127cf2f042a0e8c2568f1b080601b40358f371e8a4f5c7818f3b039650f474c848709223d941cf919b1e920234008c2a704da039402f87b900e6486c09a83f10022093c906543d88064f5c79993d51e91466e94e93ee9e670064012829926623cca7a2c0cf017a512279bc069019e02f4a304f2f87ae0e8c2048f1b00d2372c368925487473c6c10a806f287a141c7af84d300de01a46e18f631e8a1b440358eff0396128c073806d1e6e100c02f83a323361ee43ac861d0b9a3cbc135820d029e094478f82fd07160cba1d1c06f00d2370c0358eff0746149c03780691b863d140358eff0396128c0738557019602f402f944f0f721c8c3ac87fd0aba140c29f854128a64d7ca2fc39128bb06940ff545380de01a46e18f6300d63bfc0368f37004e00648118077027a3cbc1068250a89f02f40378019010e02340448e951eba3c2c0d1848701553d16036806f1e6e0a9c7a2838927dd466e067806f010e023474a919b1eb951361409136a87b0bfc283806f00d2163c0358dc307463bfaa19c0cb00461e341aa817ea8631e0c17d4f1ba862100c06780bd0a0e50cc9368f1aa86701ac77d8069029e36faa18c06f00d2141c6df8f4b08123d3aa0fc7fd0ac1476e8ed82f6835f008c00c81af0dc10e3e1c793eea48f144445c49998a2226628b1c0cd017a458a8ebc21110c1411611c82fb1fb74ed42dd475d85561d72180c0cf017a0c027e9c023003206be0d781309c8702f400c943c9c6f0e3c9684e1b84d24f3a6d6c023003204c24aac025106924ae0668069004a0a241f48d9b0526367a1f4c295053238521d0c2cf12a90c0624584ea842b513c10a840300d23f4c18085891cb239f403483a127aa392a1d0c0cf017a008c00c924709d6517403480cd004a1924247828b1b5a0a5471e43019fa608540348301074239e420285071cc50e8610a8fd30602100c1d0840500d224ac1f485071ca124ae03680690a0e38a21f4c3e91256141c03480230032399437086d128a524ae05e80690032141c73286d10c3a192c2e580ad1c3601046d243e980d20fa42838e650da2239e03488e71c6e187405e80690032192c2e580ad1c360a5c6d248e7819a009414586470c390fa647386e10da20fa406680690046006401281310a0e0d541448e3691cf01a42838e6487d30fa49ea88e687d3128407682110556022c03580690046006409885070dc237740d4941f1be60bf41f448e780d2141c72143a1842a3f4c03480230032395c73d86d128b23f4c0348e571cf61b44201910f289e159c7e98069042a395c73d85071cc21b440358de3074201a4067802708ba39c405e801908e202b46d543a19322261446e813d0d562424361836d108a4efc49543019fa601bc0348e6906023f6c7e9806900de394c73686d1289e39ac2c58e0901d601b4715806b1bbe017ca1988e710ee26cc47d813d09ea24841b6894924620b8c3bc92250fc2475c82284a50742084419d504580de01a4a1848e78d561b0c42288430ef61f8428a84f511ce04f4918891106da24ba180cfd300d201bc7298e6d0da226947ed8fd300d201bc7298e6d0da2513c735806d1c5601ac6ef904505fa0c0436188450ef623841979231223f0d84496504580d201bc2c58e0901d601ac6ef81c300d201bc0358ddf0196008ca1986e910de2434737836d094a1e34906810f1be93f6e7e9806900de513c2b38e6a9fa7513c037806b1fa6102c2038fdb223e3f642c5814f20893f6e037806b0b12163c7ed814f208d3f4e10a8fd3289d4456275910f8c9618727e9c50700de01ac7e98409221e3f342c594389fa73f4c88a8fd10b16053c81f4fd38b12163c7e9814f20815026327866ea4ab100c30e4f6b8d06) (q (ReplayFast.packedGroup 6 0x161c0afc8070f49011e008812712d201a41d0840300d6011c6ed84091a7a5032023c011024e25a41d08403019602f4034814d02be011c2888e590b16081c444852482bf01a4008812712d20e84201897b080a34f472b4047808e01a4008814d024e25a41d08403019602f469e8e5709424e447218e191c7221b40ff858b1cb2072c734846707de057c37085c90a3e18720afc18700da01a471380cd00be00940d883551b460a2407080a302be38d2734c58b00d2033c0668027003200941ef85030b92261437081b1034a0d546d18541051211b422e82971c7538e60368069002205347138403024e25a469e8e571c8638641069391008e009c00c8e6f1cd20f7c2e48e389cdf0044093896903f6223c09488e09cd300440a6846707de041c09389690742032c05e806900be08040c38e39092212146d18e5501c2028c1cf926a9c8700440a6943b272138e6008812712d2502c370404780d200440a6812712d202f401f8047008a368c7288e19256e499c3704e09819e02f49554e07817a0064056497788fe13aa1d0c3a1002201ac0378977029a3f024bbc4031c0e00441d0897722c601bc0358e09029a3ed4035806f28763e44013801907160a647568db50b9238b624883de9c130534037806b1fb9381e1d0801112ee381c0a6806f00d64f947ec4e07880634f26e0d111081644826dac0cb017a07fc0d886e092ef00441d08977024e3e024bbc01102a20e820d5c0bd003206ac05443a180de01a4008806b1ca6377c4bb83a09b4b06446d24dad817a00640544da7811608443784da581ba028a4bbc977133b0e2ca2349778a3e25dc0fd833492ef032c05e838b03fd057e0af870e92ab1b841c883348743052c70441af8ba201ce34c85088023100c06780bd035e13bc039801100de01a41d08e531ca2101472b43a1802201cc1d0886e91cf01bc0348e071c1a1014704486f80de01a473685fd9cca101473d43a1835e21ba10acdab080a36920d7c07300220854066806f00d200941d0899d1b5a17f47048dc30b1e06bc73491f11b4e4594722866d052a39bc71c8631051517f620180690bfa370470381af0a3e239c73245fd8aae100c03489770b1e384436885fd1c064fbc716929c8bfb01a44bb858f1b6a384436884031dce1b844aa8e430bf93b9e2ab8e2c92ef10142568575019a01a402f89771dfa38340e5851123e236ac8b28e4901bf507c04382a701be1c8a6d6c99d00e6004403780691ca6394470284050b1e395a4cec3a10aea01cc0088215080601bc03481c5133a36fc7298e51095a101472b8dad1dce368c7218f1a9dcf1c5c06780bd00d2017c011808701ba010c39182ab09d638d423380a3030e062c9b28df09b5b01a40378e5300d6376c28884ad283d26760398215080603340378069004a26746e18f1d1b4e3b9c6d693d506aa391414482951c713b9e03780691e3a369c0f085570b223b9c3704f1d83c2155c72185911e373c743704ee7819e033405e806f00d200942758649051638e414a82d91c8926762018073042a26742ab81e10b223c740e2806b00d23c6c6f38daf01ba3b9a78ec0cf017a123c2754f1b8a3e08542ab81e1133a100c7164eab854e3aaa77ec06b00d237742028de2933b00440398215133a1b824bbc06912ee371a716ce2d0b213b9e043801100e60854288851f095a0e84034805f1a3e34847328405134a004c772c6c91d7b4d0c3374eab855638ca69dc40300d601a46ee84051bc6379c3688eaa933b01ac034899d1b62379c6d686d128a126764ce876d80321db24cec5110dbe100c69d86df00d2388c2ec88e1047226722fec06912560d546d68db70532364a1d0c0730022100c037806d00d2008c00c8e2b1c4e36e471484051c5e38c43688eab12aa04c472193d506aa24ac7124073880601bc036806b00e60e8420585fd21263e7485190a52532163c0a790189d5738b437045fd80e617f47558ee50b1e3af4773806b00de053c7e04ee780de008c00c8ee71ec61b84098851f28a13b9e037806b1dce3ba60a78efe9dcf1b44011801928b13af6066806f004600640128f1f0dc204c472193d506aa3af48148289052a4082772c2ff1d5717f41d0840b00e60044201806f21f23d7c89089551a771b4486e45fd8742102c039840300de009469d8ee50bfa08441068ee71d5620d483d4ee7819a01bc00c8025218241f41458647048d3b960378f5f1ec63aae3688e2c9a770e8420580730022100c06780cd017a01bc012944109d61924247828b1db642c414a82d9219917f61d0840b00e6100c037806b0bfa3f748908d3d280917f61d0840b00e608542ab8403019e01bc03580270da24f547168fd921c2072c072826d1a76219430e85db279e192c32384a908be17f2716c0cf017a445269ec58f27ad34ee06780cd017a01bc00c80250c2a192c32384eb051602b485f82951dd10e860398011042a100c037806b21da3d5c7e681cb0742443407384a322221b4469d8d3d207a3aac037806d213e4f5486c826d054e38b47ba82529d5701bc036909f004a083441a90749c5b01bc036909f054e017c3ac87b9010e47c47724d3d8aae07842c84d3b80de4444437c6d122610e8620180cf017a0e8427743a38b3a17421d0c01100e601bc0358fcd0b1e50e203ac84b0d9101ce008806f00d6101c204886f00e6) (ReplayFast.packedGroup 6 0x19242d584530c79085610a8233046a27fa10ac9e7047227520d5c21704cd04fe02b80a8826b022408781c72401043607c93d281bf020c8f780c30042464a023c6a90b2a24c436140138bc24ef2008c06b00d2004c02383a10806009c00c810d026a004409f8dd11a7a511c06f8395282e3764a1d8dd30dc20a642e48e2d1b2904fe0358403019e02f40138019081204fc27480df1fca50dc1ef413f8806033c05e84ef027e037c24886e0827f100c06780bd09de102403580df1fca3ac4a1d93d51f2a0a647dc401180220544034801300d6043417f8de327aa376426982cd117d04d608680130742100c06780bd026a0ee420384ef1df904d6086940b00d601a400983a10022100c06780cd017a01b402f8025027e37546e881351bba06ac6f184e91c12119c23f8d951bc200fc0c884a7073e369438787370f52110c22285270c3e50cc6e7810903821d540b382ab066e0a446eb41ab80d2004c035806d1baa011c1d080110942505c075943b1ba60114106838f1bb20a9c14c82151b2904fea05806b024e102417f813e821b004c1d08011021a06ac203858f00d6100c0a88f7f1f1238249ea8ea11ef650ec14c8f76835704342c4858f00d601a40098047074200442018dd11bca38dc12986e103560c046ca41ab895a01ac03480191c124c4c0d58ddd08ce120c6e7839b1bc204240c4852f08861f2c0b4430180260c021f1c52f1bc10c06034806b27aa376414c876d1ba5094e20186df060234ea10ac135017a01ac034805f003206ac05680a91b9e121c0d881091bc237441cf81c1240104d6066806b00d2009404580891bae38e46e7410d802604d40358069282e0e8406f810d2876374a086c06b002601a409a8de3008e0e84a0b86d100224f546ec80ed094201b46ea805f008a083413488cb10ca22e415383e707c61aac9e782530d861d5c421884d0de21f84380810d02b2071428b413588060e8400980df00d6011c008812708123f9409a813fa7e63e1209ac06b004e0064a1d8f9522c63ee409f85c907be124409a413f80d61b841c88db5026b0a6475840df80d63bf420384091fa1004e008814d0026004402383a1024e052c2fe813500d2142427c80df11ce162c39484051cc6144409f8995080a033c05e8069004e00644c2845d1cbe11b429782151be6068c05547298b16033c0658069004e008c73c8e610a22265409f898508ba39c429784711bf208540d1817e827f21bc201910f0dc2126c1c88db481bf04d420180cf00d2009c263858f0b12383c9ea85111c06265409f8ee70dc250cc6f5852f1c16117424180df1b3117f68988135880601a436885fd098e04fa009c011029600441d080130e5200440a68403008e04d469e86d100260ee41d0806908261f0c425892b0b1639e42888f14925734f4a1d80691c3e009c00c940b0dc24f542e48e4905320f7c2488daa8e53100c09380cf017a01a40a68e0d1c124f546cc8e0301be13a41eb8e6e81bf01a40368e0100be15d42c49407039612b428880de826b004c2018011026a053409f455d8a82119209fc0691cf634f4708413582960042009c0110296004a083c20d1c35004e1d084090806011c009899d253250b2009c01307421024201804700d2041c09a813f1b5e36b424881fb1b6904fe368943b027e0fa62e4861c827f1b4406580bd00d21b84394839103fe36d41aa892b1b4104d62c583a108120044034851f1c0e36bca1d8135008a366a09ac403004e006428183df008e0e84250840900da01a4a1d85c91e5e1b8429f8729072250cc6da8d971b5236746cd8da10112071c1cf820d04d203b409a4107881202f403480191b3202b403484091b32121c201942d0da2131c4aa40138742102426384030022041c023803f002604fc28f83e9285a15744aad1b10c3915760348403004e00641ef85c90b9a37fc14c919b1c050fa628f8403004e00642c583e907be15742e489548abb10240348e7527d611b4288898487d3162c0708097010e128420484c7019a01b4034805f004a125c324828b07d238c473a8e3f27d60e7c1558da703961c6a1f4c087019a01b4034805f287645941f48e251c96391c7198eab03960e7c4bd43e980d20fa209fc403004e0064012813f288e502c1ca86e113160f7c952876f081201a42ae498b881201a42e485cf0abb393414c8e22827f1024a1686d10aba131c8d88d1e80270e8402384090806004c09f898b07ae1b84a05942d0da2347e20492552859262e009898a8abb0064201802707be01a4a1685cd27aa37fc14c8e02827f033c0138019090a503c1ef401380220e8402380e1007e021c2508409020e033c036806900be009c2ba851f1c4250b47188d1f1a42162c9f581cb0a2226940098e81027e117422f85270c72157471f87f9055602e2710c0110742011c28f850301c200fc2048403020e01a478d943b0b163cbc242813f0e52144472582991c413cbe01380cf019602f400c83df08ba17242a0945f0dc13c6e1d08047004e033c78d845d1e3f131c78ec5670b213c6e20480690a3e12141eb87291c0639be9ed82991bfd1ca694e8334827f119c06580bd00d2162c9af839103fe061c0d280a3065e1c4c17e87291fee04fc0e58dfa9cd34cf42c3498b899e134c4c54e438686469a71cc349051125ee6d3871a91130bf499443ef8702))) (q (ReplayFast.packedGroup 6 0x31bc16790751a193cde3b888449a1b0f5c3258cfb0936343423283b5295a175a686c3d70c961b5c06a8f37295a48fc34c859d1ed634342a686a928ee29aaa56c09718de0b3c11582a10ee646f41b6936517c152ae0938f759eea1b22988c239262152a62a785491985529e2a8854914c550ee42a87e9287552960f281988e933aac3a1c7430e9246f436e868905f1528e35287430e9246f436e868905ed528668a8d1717de527e11c9365293b4ed49904eab8aa23aaa3a0c5510e8151ce11c9472a93702846f55499a932152c2a48ccca93333f42a78cc4a92f1afc2d4869ea92b34042a48d0aa927014c07980a8a92313d4679548fa91e33f42a68a6ca91f15242a88a64a91b2d5c2a58b6ca91701dc0ad54798d321a54a3c5439a90a1a5c30582bd2871522605383d90935521e04a9123006a0e9c24d81a70a1152161a882b90515520e5b7854916ed5206a4089fd0a9a2db2a40c5490aa227ea7cdc6a11f3551fe5ee854917ad312ea3e8c4b0a963182a3ec5490a9e3122a3dc77b1ba151e612d860aa7f7049c9fd547786aa142409381a70d860d4442282df27f53dae35087f3237a14240938f6b260951d60f38f64a8e71fcc6ead1bd10220be46ea85b89bd70b840948deb0339179641088190bc951c602d83de95f308cc57c546f8a9e29a2a36c59b281951ae1198af6a8d308d45444dd587723752a33cb7d0aa22812a32d46514a2153c53654658aa615446665461a8c2153c2a88a4a9343049c4d054638aa62792a30ccc70aa6299aa2fd45f16ae154c4fe545f8a9e15444fb545996b2154c4ff545389f2514602e944f80b21422a24c2e90d721a7aa22d1bd26c93cde79b828aa8831bf43615351a6a2242aa1ec2cb1e1950ee6888cf52266341a952d2a50d8550e612f860a9e6f168c79b54178f06505aa1bc15d286709e41a8543185c2518aa16c2352299505e34182f4a82746f46e8540d87ce5034361540f8f36210aa06c84b10361792a05c5950d524532a02c2e10d621a42a01c6a9162d4fbe0f58e68a7d71a6c8d453e5812e0a829edd39117c54f5e11c92aba55644fa9e1c2391e2d4f0699182faa77b1ad437553b980aa02c29c8c23926cb0b8417a4df986aa37e27f0c3b31fc14d8ea1886dca68308e417d5311a6221b7299ec6950a814cde0f39272a66314040bd8540a61712cc22f53058d4a1b1297ec3ad0976117a97ac6d50b2e46268c485b6a5570b849e049938daa165c4c952a5908a1fac8995299896613ba935c6b70c15499e91882f705c22e5292ac4310a49491e2ac86d71119490e7ba86c2a40304b401a51dd8ab222328d9c13d270d466e23284b3093545960f28e68a2c70794516514f8dae341a891c3d91281447608a8130a22b1a843518b80a21f079c2698586a21b00444c0497f802225fa860c3cf218143b686e85d8a1b31a8435288faa18304c428450bf8f2e0d0285cc6ab0d89057e0af838093771fac4dd50b1824e48c2852c12705ed41ee269866ea0ef138406b5075898e347a81ec027207941a60f0837ca07f205c416503d819e1192813c3b508c93b9e263866e9c031aec2ce860a8fdf088c76246798db21a949c0462b9c0219e433d862b0fde14d2700c8551dce1fa470050238d76182a810c60d27bd36563548d95113140661e888709fef08ac2eb4fd381fe13ba7e6c8070b0d3ece9e086c89f3720243f98845237a25f27bfc60d0b3a3dfa4e1c9c3033d3e562ca938a874718341d14f838da238127c0c5971b593dfe35b86009ef73d543368f4e9eef46f417d4f758c1221127b9d3b11ecf4c8c1c04f658702490c3614f5b846e23a27abc025019a0a427a4c0d1040d3d1e2c384f189e21b227a2d2f9044648ba79dc3e70bc93cde10c85d69e670f442eb4f2f80ba126a73bce77227d3c6e8ed913e9e2b0cfc89f4efd84560bea773c6d525e9236600888d89d6319fc4044e6f8d4639ba755c1e703311d060f385870e820662750c21f056e0a4273cc1cd040939be36a8e6e9ce31b649824e6f8b2e4bd2731d2410d91398636c86d51659397e0738f66915b154c4564e4b80724cda724c6a12615391e02e902290bb1b6442e4e4381ee020a71fc39d27711eee0e587ba90b3039c42c4931898e24c271cc0fd223938de0a894129c5b07248344e2181c23d1a70fc2b326c5214625588509093019c424486f80ba21ba2fec49f0bf9369601f8da49c37046c9e149cd8c8e273229dc1d90a75382e15c8e429c130adc8a74e0788c2117c27c83a70a11380e2f086ee9c031a2c29a4dff82ee150a6fcc1770a821a741a84df389824b9a6f5d1bf05ed3776268857e9bab049c2844dd384720a7a6e8c12705f537060fd85909b6b183436986030c020af418984c125ce17546d7c21704bd36b611b85b69b57078416183969b5308d49904da7856209926cec02f003a09126ccc21704c5365e22e8eb69b2b4bf43614d3d8d36181a69dc59f0c8e174a690d3410c7d347e33a93430d91267607286ee931712fc15d86390cd51bbe94386ee92f708447c14955a202442c31090b8926310246e0492b8d7e167430048e781f20b7245cc43f0ce114ee091853a90df1734121c21904851f2e0ec931a8eab15348ee47298d3e0ea4378c5a9006917f61ce846908850e862f883fa872b087c8d9438f80ba090a180c0f727a50bfe971837684a7) (q (ReplayFast.packedGroup 6 0x466c24c446f81ea13ba0bcc35502f211bc27c887302ee15bc2b885090a8a0db43ad81270876333c97e845f00660ed4a4282df0d2e0d841b682f70efe1e043bd881d0e021e7c75786e91b6a3c6c44c8cb518d93c6e65a8c6e9d5f34445f1832f18e233a42928899059e04f46878fb102ae183c9b68071087111be2378ccf0a12049c1b686a506c23abc36a8fd105c20bdc3c1877b0dba1e7c6258cb5859e0dea57cc5a10b3a4634335446f89f6333c231836106da1a64279850502f23c6c3528eaf0daa3f44170846f05c21b5435286dd013a1e0c17a822b0baa183457c446f88de312c2a58cb5059e40f609e86b3238247627e8cc7326922e8a757cccb19f631bc16786d71d5d3c6e3528cfd18e25264695c6d7269105e61aa817909f221cc0bb85090ade15141b68127199e117c019948505be4eec5e5c6ab0d5a2f2a5efc3b7006905e60bc836d199e3c6a0bcc17909e60db4667903d0daa1a940ef86e906c215cc695849d09822f7c9c386ad1fa2070c36286c318962114421884f0ef620f43c287a705ea166c182837b049603a4700819b020d05e60bc908306da3c6e81e86d50a12049ca5b8bdf1e3631ca841c36106da1a6427981790d821a9481e86d51a562f7c35686c30d8a2114292877b107a0bd42cd822b0baa183c67c854b199140f63528ccb19f62f8436b854b26953f463568f1518961b12695cc731fa22e8a5efc6a50d060b8463986c482f31b041aa864b02f21424891852517be46c424c8431034e34aa5efc64b290e420c91f91e708c905e632586c10d3217440bc9255236105e634e83550c961a6491f91a9012208ac27e84fb0876467481e836d02f2119425984bf291200d410b8e010d92211440f8fb30d1a0b84312865117bd4d4e268854f23e948061eb90e1874e117a852c2ef0b461a7a83ac559137644ca80cc2cd15e931de279868f18ed3f4636a8eb18d4a4d22237cbd519b232f4284852109fa139c64a8145099e04f47ef846f1fa1353e34c85a30b4248042844d3184660bd2695c5d127d61762686c6070c06130c8c94d09847e1752669c64b2031333e325906e9973049c9dd4c77a14a1422639cbd50a962efa45dd185047d0a7e35287f30fea46f43ba82f9053e025c45d4a59a6ca2f624d0c23326c925fe3569304915b20243cf83808e93528c0cf47418c9e19c2102c4d1014211ea0bcc9a109f221cc2a0815d06c222b40bc82050e9225fc52c81290e8129d6457843f22712966686834526bd25fe3a484f910e6150410283a707720d849988095087625fca1d86850cfe1b0c422880f0f9e16d44158cce92ff0f641e7897f006a0bbc3948a5918e631dc11c940a94b30b3c52c47298d761ca252cc1e70aa21a941c094751d621e7a44ec0a11a551d2627c88730a8208141dc8a7126a629e42908d0d090a52ea102c36102ba142409382050aa2528c2a894a48e8315443528d1518f608e43a4420594e228c411c82cf06da3c3450a4179934222b41b084f90a8205e4998887308761d041dc83d7074e0f4c1ee92fd1a1a117c273918d01aa030c17785a305b6081434f86a70d76227452c8c7b196233d468b82cf03ce0f9c8144a598d86211442587cf0f8620ac6438cb919a6134c206489d949e28c45208a5914ea134416783e721c11d061b0887309f215040ae8509024e22748a78d0d1a62342463d8cd709a21d02698d4b714f1343635a93bd0696353a44ec4f90a12049c1b088730a820574998809508a2192ca3b889d1a1231ec3a084c709a6126c6588053218134262a894b6913b192c093889d14f228c41678d0c915b0d84684887314d61a9483a83b907ae0f4c665889509ce328c05084cf1a6222b283ac36118de0b3c4398a6b09f215040ae8509024e41d466585530142528c0ce507589f2142409389bd26620254228864b28ee3444686cd0d006a014c83a849aa31708e48c554bb94e2290426988af101e20bc89c9301146152ce14c82faa877453c35287f31022227c4578ccea29f15442a78a4e9a1b0f5c32585a329652686686943b087626841d38465097e0d849de914f1a112686686943b0d4a10ec1b08d09229e1ad49de836d097e52ec23286d70a920ecc1da87f30a121a7c8de89a0a29f341c2a4914e9a1334246378239059e52a61b68f0d17c1529e3bd87e2a87750ec1eb83a708c550ee21d94bf28761184a5484bf277a453aa1dd4bf0876192ca539477229f453c352943aa98b1f943f654a78c9641bca5354bf9a2252fc23094c3897e4ef2a5fc64b28ef0e8c35a86eb06de4bc2686cd0d28ee0d84a5f54c1847223a2841c509018612cc841849aa97f0db4a5d86d70a921a9473154bd8d564c12a5dcc6719fe2f64a5cc2cf04723c32a43c3d70a12192c81e869b0b460ed4a428465022a034c259948702fd51de686947708c652a41d983a7296f1424a5ac1271f373e6c33f8689277552cea5885d6a8ef192c1eb947708ca0ecc1da85090bae049ca58c22b1ee951de1eb864b0966126c06194770a12420e0299082a8ef0f5c32584b30936030c34c85d700aa420a686cd0d28ed52be8a68845214f1a3485354779a1208e4a3b535384724d4c45794ad8d06508aa3bcce71f661aac346914c9a1b33ec36b86a51a1a51dc665854b06b64d2c5f054778c964c02686ccfb0dae34342318ccb07660e9c2a58f6a9a1b) (ReplayFast.packedGroup 6 0x4f665988b371612134c2a48b350d6604f42ac84f527b2145aa8ac2cf2a2744e4a88d4f106f5543e36b86d519fd543607b81bcaa1753e435a817709f221cc9cf85452246155c22882d502f25402a84d32305ed1cbe3bd872eaa0f166c35886512a0b09342f35503a49e1fc4a7a550186aa52141a884f9044953fe2b7844d0a8547762a491dca9fb12f42b95077897e3f8423244d989b241da942c177250953ee9c88baea9f302741aa94f78c9a1b8297ac6a325e9054e3558152a9eb1b5442b54f389a6347aa78c6ff0f4536d62ce8db4a9df193ca76c557277953ae1688d1ea9d3047c0a254c5a98a44ca8e5c43b2395539e9a18674a9cb0b3c1668abca9c70b3433854e189a2537e1668d1e90670b3c41954dd83d62232a6dc6d70daa330aa6cc807106d535e7ef94d580ae06eaa61c4f50ab246d2a5dc2cf0ce120b63cd882ca8fb0b3c1668abea81b12f422f5383898e155c2bf53478c9e1baa996c23315e9476e15f825ea33b0b848e450758b3a17527f3c1eb07013f7e0db81bb01e202b27ecc59d26593ee616794409bbb4d1c3614d898c96008405383db1d5d34261669314973b0b3414d49bb85c21ab41824803811e025405d80c92705054e2cd865128190506048802b290902761aa880302a60f341eb947d08c60f741e9809d0d6a0d8437085c30a06512428390a50d3e26ec5ce82f1028236224ddc8ed11d6476a401d47502a51cc626884d31685054e6848ccf06aa1484273836d0d6a02744dd84f9273e21cc0bb856f0ae2142485285570a8a1d6c09382d508764bf41b786e901ae3dfc06c82671fbe37742a784d10afe200440187cf103e1cc4415847b012e06e40f08e1f20ea054c09e8b6911322d9a0a9c1531fb23f9c7d08fb904da12bc20382a91c0541d658c8899162d37765a98b43161a2d6c269813d1bb93f7e2738b6316ae2c4c5a48b79027a133c6eec3e71fb126ee684836d0a42333c04e94c31bba0d846c489bb29a93626a3b94c709ce535c2688d89233a531c7ef855920ea15fc22088030fca52ea4ddc09d1a12333c290836d29863774a3b94c709ce13f41b081450a0a52940ae94d709a246744dd8d8996c22da459a84411b124fba4ddc9bb1fbf3f7c59b49bba49e15644dd519d96322c448ce8b0ea9af2d4c5a18b0d1666134c7efc13d1a8e4fba6eec4e716da2d8c5ab8b7b16262d24220813d099e3f7c6ee94d5828a534e0968508a9871184984c4bd2985377627d84fd08c605147ef4d0986aa027498484f910e605dc2b785710a12155c2a2836d0eb604bc2928ccf08be00cc2d0948505be1ba4a678d090862183c6ee8b8716362d7c5b58b850ca2134409e8fe69bbb52fca68854f0d8621344038ddca9a32d4c8d98b0ca99f2d8c5be91b31625532626893eea613333c1b6809d299251dc984836d013a52fca6754bb96d22c64a5d84f52369533ea3b94cda98e4e9aa64d4c729914c265c38b7516be4c245b554cb8b36194431354c9a91a2df45e593a6a98f1b5c36a8b72a97f1ab43558b0ea7cb4f9424d54bb96e615645b454b7859a2a22a52c35527d607440db54878d42398aa3bc54f0a922d5204ec09d28ee51f627c887302ee15bc9008544a8ef02741ee83cd07ae0d54a3b86b50dc217242e185030d3e141c85282f1275e2e748c691db22f64ef406693e10cd551de04e947587a614928edc35502f200d48abc173290938de16791d8973b0d549d781bd036e4dd40b980bd006905e617782f1006902761aa8179013a13e443981770ade14242ab8545024e10ec667845f25fa00cca4282df06c21ba45ce8f7f28760bdc3bf8781103a201c71b8f6b8a9e377271bcc4f113231425cec36d2876476c5ce8c7b18a61b546a7c54f23912e7636186ad0d562e7a57cc2070371027657c8557013a1ad416a8b9d214a4134284812f025a032425e84c1231a353c1db4b9d999e0d5404e852109ce2be41b6817909e61a6427d84fd08c605140ef83610ae6030c282820727d606f40ae834d1dc202b402a85d50da21a945ce81eb282a381204ec09d199e3daa57cc1791c6e1424093812d025e333c8ab86b5277a0d84852836f15f21a7c16f943b28fa46a48e4c6a5239150ee17b877b23cd455e6678e371ed70db40bc8509024e3dac35282f728761e0c8de867f109e1fcca4c913f1e353dae35286890d1e0b8478d8f6b22ad50ee35282f7277646f4a4c91c10fe5454e26991389c6f0db40bc835509e61a6427d84fd06c2333c231814506de0dc404e93bd0a4214149f5815d069a139c3528e37173b2e74170947d2876312462a8c6709a21acc09e86d522a63f7c3118faca8771b5c42a87e9249e14d4623844118b938de352943b05c207ac1be879f0ef64d9417b822b0baa1834368866b0186081c0418e371c0950ee78d919b26db20248f3c79f23a9027666783610d3213cc1b681790d4a479c8ab94990d4a47043f991bd10121e7c17082f504561754292860f196a31ec04e8c78a3cf0db41b08ccf02f2479c9b653eb836e06ec0788206a6db1a94a3e8b9d0d5a46a43624b9da8fa2e845ce8b9f174e4c26268919ca3cf479c92ac1eb1e29479e78d919b1d61470636b86d51a0d455e5ed8bd3178e2fbc2ac9156a3531b5c36a8c66a33b110483a519b8dae1b545ec5083909e4c227e8c6c9108e3ecc34487f29e37153c2a48bbc9d5f))))) (q (q (q (ReplayFast.packedGroup 6 0x54e44d7854505be1a5c2b78ce70fca049c6a78cd0853f0fbc14f82df05d21b1447e8b7b1a222f8411c82f50f06213c89f48fd9e2e23f257cc23900e923f614f86c515f223f417482df16261ab45b685970daa1a8c3618845107a13d45b14af991fa1b1414f82e905be1a741aa8177135e15142b78bcb19ce049c9dd829f05d20fbc36282df299d23f61f786c51e2e2df2362c6c5053e0ba447e8af917864d1c2a493c2a68f0a7c47e8af905be1a8c841878304720bd25e1c2e905be1a741aa8177135e151425e8ce7024e4eec35586ad17a12be647e86c507de0a7c34e8af92382341c2a4912c95f31b141f7823913a2274c14f82e905de1a5c34e809d06aa05dc4d785450fca0d842b78ce719ae04bc2a7832f048e359489648fd8d8a0a7c1f78b8705d22c6417886970d3a1a8c47e94c727962dca47ecb8711ee23e458c89af0fca0d842b88b6916ba05242a7934b065e04f46a246c586c22be447e85970daa0a7c17482df0d3a1b14a1b85490d4651ca362caf911fa0a7c17486c50a922cdc9a38b108d8b2be447e829f05d21b14a344af991fa165c14f82e905de1a6c16f869d06aa05dc4d785450ade10ec6738127286250f42a782f70efe1e0c40e884f0c4a477c32786e115f24bf4a1c913f17852be61aa869d02ee26bc2a28571273e1a5c3f28489017a2be2a1ec29f06aa1a740bb89af0ade15146739431024e1b5416f91c8a8630a7c17483ef065e23f416f94bf2862153ca68903d86aa1a740bb89af05e20ba42b88149273e1a5c3f280cd119a2354470903d027a0b3c7d8543191fa488636a93a691fb0d8447e8f17853e0b7ca924ce78a1206ec2438e0691fb1b5414f82e90d2e1a8c1f788fd11f650f45a08b7510e6155c3f28b5f0a9e537214fd431053e488411c83ef1a220db467386ab1e2e2f82a22d4ad0b6d4886a1882392442165c14f836d17964532378c5a70de1488614f83ef2a7233f4a1885970daa33a427a836d244150c614f8b7b288a0a7c5b186ab2861529e1e58508a88b0a7c1f78b7c853f53d4a22829f0a921a8ca535533a9f6493aa16c597285953d61b69445053e1b16a5f85490dae1b1203ac0750b6d51161b0836d288902160428842a88b511414f9539286f54cc11c9437278754cc9e18bd8a88b0a7ca9c8b37162251a49a3d13f1096213c37f87a725eb0b3c89c857d070144b635182390b721fca411c557268d16e640891bd05f60bd4093868d0b72142214fc36d10460fbca1e912d02ba0a7a896c2390a921b5c29386a30fe65114896429f87de208ca1e85490dae0d541a88279053e08e497a429f853e2fba97ac54925e950f62a483ef0d462e1c58d8b6b29ea156427a87e72369208e1b08822a3b307ac09e8f7c90470db41f7943d02ee2dd48e08d0718d22bd45ed8ce12a6e165c165882323b150f61f7953516ea31a457a8bdb2a6e50f2a9cc1772a6954de11c8b74aa6b0d5427c88730dce34aaa99c6ab0d5a2f22a81c7710f3d540635086d526962c54a5e8bcca95331d436a915b05962c02922d24509ad51a63519469294f08e47e85469a98e4d2c5884075902601d28a5d14b0d9150c6a349436a7b71ab4a1852218d462f8c91093daa86f1b0c8a5d14b27391b1635186c4a28b50dc8a2512d97de2f4ca818bdaa07b0b6c07980fd0371296640a876922591f960bb84f92a0215148918a5887df0d841f7809d0fca40f41b68bdca07b0fbc04e87e518d60b3c5bb82e1207a338a57dc2f7294e145a3f2c3ef0fca2deca54835b17c20b8411c82f50efe1d9c2908afb194654c6166950b80ee09daa54c3ef0fca31bc1f787e5059e2dec11c94a8a8d308e4a3448b985a222e49ce5157849e20523f2c3610fc92e8e1aa802f22ad1f96a85836d07de14845d182cf06f654543cf87a1101e1f949ce890b04722db45898b63169213d4359813d2a5f101428c4ba38b2e1b543518ba318c2315c59c84f50d6654b611c82e10d2220349ce552b95b6152c57655298eca09da910c6b305c24882a91c6670c3149be04a926eaa130cac04d482385c21a8c41184f31ba90a7e11c82e1053d208e17086b3104553ee0ae81b6a9f34cac0a2802f05e25212a77ca7b027a2a129f7c59510794dc62a4937122654dce2688e688b730ee42dc531d8b2e189a8d4c23729f534ae9b9948494b311440bc43ef86c20fba3d2d123079605e21f7c52129f20db404e83ef235254243528a59059e34ac2a48c9709a607ac1c087a30f4a1bfc403867329de1612695c2cf263a134c6958cff0daa4fba98ecc970dae548a52cd31d0a922962a7dd365276a4e7252cc239059e53ec2699139105e203c3bd939d14b153eea7d952783d63d9a98ec6a504720b3ca9384d322724d2441786852639549ea9386d70daa326aa93c6a52a4720243cf8fe6aa1341bc35a835502ee540434e82df0a8a12240dc81bb03c2049ca84837ca3530fbc352852129f241bc1b6809d06aa542c8d49523187e318c5d284d30a920b8473491c903c205440a58127037a06dc2478ee102e605146f15523aa4615246338ba105c2549611c9423a8464e72a91d1a92a431a9411c951f8fe646f4408951985ea4f6634685b687df14841b6809d2a164f64a8c8b4b2906134c16781eb07dd54669ec95190a922d1ca8ec4d303d6546e1679283a50619d2a8cc6a3298e4d22a8bc7351015) (q (ReplayFast.packedGroup 6 0x556e9808b9716325566171955782524eeaaa9c1fb142a07f448f891d06c255445cb856b2aa61a5435386b517de4f342a6855317b22f14aaac44d0a7d554e0fd8a1506c22e5c36c891d123e07f4aa8856b03ea1bac33384bf17d63eac2a18bd90a9a147c5e88bef0d5e4e9aaa8c36b06d2035aaa7c05123dd553631f8e090c15552e04780950931552604880950a890c5e18b869eaa8f1a5434b8124a91b03bc0565477a8ee5232aa2c5a1079a1742aa1c2811d8955060a8814b1bb154fe1ab81fb037954f635f8606aa77153c48c553989f213f43c64f4981823d22a9bc1cd0f1954d60e881b4a833153c5414e71850239c2a0ac281053536fea0a8e05283236fa207c077081d54be1eb849aa95b08cca56552d85260deaa80c3cd09f61422a7cd4f9183a152c60754f98a92153c60654c184f2530282fd32d16e90266854809920bd534604a94d09f7f05d47df54f785020ceaa18c59f0ba650c4a7ac05d0ba138860218e20a9df086414754dd83ae1e32975c02f25d553461d3803487670ecc22e54cf8a121a5434e84fd2276085ca64d11b064d5306327863e82df05bc0db81cf024952b691a9323245d46362808175231a52a6a068544a31b14fc2a0845f02ea4632a52c1710a8122ce008922d1165528635f934f0d3d52160f5924aa7cf153ca64522da45a38649f39058a8e70b8c1135469846609c2a1ec233245d50e61939437823e1a7aa19cb2f05022e1aa18c59f0c8649442e9534f85d650c294fc057253d48b69a7922ca8630bb401a44e9896e13a29fdc01111654fae15f8260a17342e49f553cb9cb23f1c0a79036a69f09bc1348e26a697396c86a934784da426a970c6a51ce11036267840ca4df0544720522da1124f9c72043a985e60ea28fec11702321a7a8dcc32b0da5460630686b70c0d42e60e981b6a07b0b8c1708b929ffb133c98a4fdb95fa09346874fbf8a02150271bc609105d34ae26984d118fd2be65a082d115210d761ae8ffc922f13fc22f47e5892e4b8422591808f4b120437047299fb60bd20a0c36102811b1661c813d1735050604e851d02820ba416f872906aa1b8432686c524de1e949fd88450d911b1604e851d11b234aa16dc597120105061aa94f706da1b1416d87290fca027428e926f06aa050436491fd109e1e9c83489168fcb1b142cb8af90e511b161b68729297e1b0c42386c51c6e2cfa362c2db013a1ca428e94bf0d862114407890b0772142427d8695273a2364360832f06aa05041b8836f122e1b141f781f92596187413283fd0106441484d8e5b12622a0413490d48d8b0dc41b7891707de162c3f242db86aa53dc1b6903d0a0e049c04e851d0e520d54a7c82db21725304360832f16322da45a78b3f297e1b0c27a813d059e210c7df8d1f0fc254ba16dc355013a53e439486c1065e141c282812f0a3a0504916926f0d8a45847e482db034240e40a791ef1cb50b6e1b8835523720dbc37282db07de442c86a866d220949be00893d7120948b604e851d0a0a141c39488d90d8a4584a5f86c1065e04bc1aa81410d862114407939d045648b40d086e7279548b61aa809d29f23f2428e835123720dbc1ca807f05b653bc84d93e71cb51b161b786c4a07b02741aa817710e652141a891b903be1594012933a9e7708e45c24729813a147c28e910d06aa1b843268d2b0e5118962cb86249a571e9434e8f170d2e0d541b78371069646e4695939b0372035c2b58f3a9a57488c2c58d2b17461baa3d2c69d06aa4ebc3d24d2b8a0e06b424a4ba3897e49ba394c09d0a3e4d2c1aa81410dc2193428e910d0e52245e1b7837106aa06f49e580a50ad64d3a394c09d06aa050428e851f06da4434370864d06de4d2c30e824117460cbc0f0858b20e634ac916903d2246142439483b9268e165c1be89170f3d40f604e83550282147428f836d221a0dc41f795390d2a140c3f286eb207a4d1a916d22d104d4f2e1b8836f07de16429e1ce191f1e053c806534b813a147428385050a3e1874120837106aa0504370864d06da0cbc886836f07de1b1435d86e70b2207840d081ad06a2125413c843b268e4bcc41387a706fa34ac8395347a9422e1a695c23916811b1604e835502820dc41f795391a561a7c0d086c50b2212f481351fd967e4f5c5d350b9a7862dca83bc6bf0c0540f63279077263a1b14a194f3b8dc2123c2c84f178ace26ba676c6511e7522e611a88b899cf1f1c3ec4be18b2e1a8ca964bcba3fa4c825e1cfbf0da23f523f2c6eb0b22199c0f946c587de12540d180a50b2215ac06b43ef89c6136c06b429f824e05dc1b094a4813b0a7c362809d19c60fbc68586ab0d86211c1b08e3718d51b1614f809d0d8a2f0c2a487e519fd2f0e04e829f0d8a33b404e83ef053e1b1468a86ab16fe1f94a8793048fcb02741f7829f0d8a34545bf8bc32a711b161b0836d0d8a027414f87e5179651fc2a48c630dfb0b3c37e913e97971b1404e829f2a01246635090b891fb078404b81bc8fcb1b1436a829f013a0d5427c81772a7226bc9cf836d0a8a0b7c34b856f19ce049c47e82f70f06213c8e4854f12321f9489f8bc0923344fc48c48fd86da0fbc19795390d8a0a7c04e903d2a02153c5ac46c586c21b123d2c7a50a111b1614f83ef013a1b54362949517021a94a5446c5813a0a7c1f78b81138a271c1aa84f902ee) (ReplayFast.packedGroup 6 0x21143f5804506ae04d4486891111fe21fc182c161249d04d635386c3109a201c18281350b010c162a48551112504d617086a70d86210c3c28307108a1dec91940458d4e1aec35e86c3109a201c4218785108a1a84372885d0afe1604075888f008a1b5c3f587910d4e1a4c48688ff09ea44cc1718ec5107a10ec31182790c8a2472022c6d70fc21e143f587910ef61a8402f82e1060a0c1c45e899f127e13d4899924f246248bc762851504260e7c2538045055604d245ec14f00de01a473585e11cfd223e48889ad05c222f4182485d8a92153c3708911130e0b84324864b136254944d44027914a09c427680270d7a155c353885d125e223c09e887f136e555a447c90d111e26e61709556925f1af43538361125e0b8c4dc9557111d26e62ac813d1221217635386bd0d8621143c8855710ba26e44868559122126e62ab86a70d8621143c8885d027a26542a4911f0d4e4f32497c92d0ab224ba42ec6bd0d2a26bc2a0815d10ba246c09e88fe92370b8c19e485d921a21744964027914a13b435386bb0d7a009c48682e128364e1418440278d7a1aec45284ed004e26f448d402784e215642768557114a009c4dc89bd85c24e1a4dcc6a70d7a1b0c42187e10a320f9c3508911120a26dc4dc86a700d617842ef86910dca352a4dcc06d00d6350c348859b1f462474218842b235a3e842688908936f1af434a868905c623fc4d7887f11e7154448c402784e215642ab850b004e01bc035806d1f3a1af448888bd849a22f2013c06f00d61a5406780270a7e15044cc8361136e117c7ab8489254623cc7d449b780de01ac05e8019004a115431986471f5202b412388f39d5a0a5c7c848a589da1a9c35d88f30d7a233445286c310861e141b088eb11a1229612688a4810b02143634981880e445a276c6b509da1af419848a184e2032c05e806b004600644508131040207940948ef489db00444c089a50d2a01ac01180190d7a248427690c106ae1b8409e92a30c964ff47c744ed8d76272c13880cf017a01bc036899109da134487c90970bc21b9488349998196008c98086e106ae05f24b9c14d029638424aec69b0d260c9a49ace270bc2394a48ac03b26d6431a45fd33300f109c613888be91d70b9c182427192ba23ac0088973133226fc72289b90c1e26dc11b8271137a165c9ce9297102a1ab43c18915245e0db449a427192ba19741384e458d7625724dcc999137e23ac4ae806f00da181c9f08593136e08dc03a4999802225cc475895d00de01ac00c802505aa26e430889b7048a08dc7cb899920f926e62ce806f00da46024aec95d137e0044290897292bb26e4138864f0d521b0c42586ff1c8a257416886709c8b09c406780cd0cd626e435486c31096206c32788450ef63914a0e85e70b2a26dc32388eb287a4c0449a4e4586da24d4a1e88ea84e33ed41388e4513721aa436188430f0a0d9c48a941d060a0b9c1b089349c9f01cc2eb4e45802225cc036806f0c0a183c4db827120460d9c2c989150d5a474a138c06d00de09c470089b70c0a00444b98611137e486488a891484e3257405e80cd05ba26e41388e4f137e1aa4361884f0f4e3912138c2711f6b26fc727d4ed05a909c64dc80bd019a0b74036895d05a2423c32889bd12ba26e435486c3109e1e9c4258767002225cc05e80cd05ba0b44875923f136e167c3238e4504e210ac7fb4e4585a201bc03580691c9e39147da9447029e40a2727c06b00d217847de8e4f029e0e02875c06f00da43ac87185e1211948fe360806f00d216c4023861729d60ee42638438a433257416880bd019a0b742d886c100da0bf490c89bd247e507430b908ca47f01bc03685a520454866356859723a74a5c47551158d92213c1b387a7246a2572438c3d310e13d9e325923e919f19244674db58d4a44525f5c1c123a52f6635b8db484af17849b4921904ad2f467b39230978b20243f9879f237a52cc1c04a158d46202248fc6a326f51f96aa98beb1e3a2f643f28a150a9a2f4428f8bef233624623f2c7e52aa62fac78e8bd917a2466c28f8bef0d4255a448f8bc517cf152c3f9491f999e05045f347e5aaa62fac78e8bd90a3e2fbc48f891d172e16445e8856d0ad652f42a5854d178a28543f2835706d2228e97480d70f1a029445147e597d6554c28e8bb70b2215b40a38f1d17b22f4427a851f17de1aac2ab86c7108a210c40787e10a2a1f94370864b2ac22f9c20288af16311f9636f87e5065e06cc7708dbea97b1b64a5e8b18aad31aac97b55678b4e464a962c6b525892fae5f58ba7098e5452ab2c4c722712fae5f58bc509c6136c48f891d2aa15586ab28beeaab7013403f4beb97d6193c5e884c72ac2489e33793430d8d2fae5f5858927792fae5e88bef0d421aac361884517d6489c3754beb898e2fbc5e886ab0d86212c37f86750586554c5f5955b2acb55945d3555b872e1b7c1ab955b14292faeab4891f123a2fac272955106652fae35d8beb098e2fbc5e886ab0d86212c3e18bb707ce559aab4c4c70ad612e426e86eb277a244c5db8bd10d4e2fbc5f583e70d86212c3e19567882201dc55154e7a9ce1b0a913c56717b2466c9135565a9d62a8aab1c56d0b21554eaa995618a3e2fbaaa9d553174e07841be87a1108e1b1c5e851bf8a964e9a3aac755237e48c2aafc1fd2aa15576350924123bd))) (q (ReplayFast.packedGroup 6 0x3c1a4cec5ed0d3d0fa61f4929c93231b8424590c892d3141c0c88195031624bc281851d0a3e2674980899107ae26a45a88cab12d244b24d4cf9b13521aac5a249a992d24e9a4c8c191135226440508bfd04122d0a4cec51d125e26740c88195031625a41b389a5274d26a60508c7c934b1ab43558bac933f02fc06984ea933b147c4b2848b1321266625990e0932b10ec29f4991814232224c3c14f27e626162048efe92cb078428385910322062c0c3892f12ca250c1b381dc92df007448e49699a3634d40a78e1b1a6525962b68f1d06c206024accf0b1e1e10246d9495185ce0cf24a6c93b1c363c224a4c2891b7525160ec817c83bb07740a3405f80be55046de49439de6053c6d9493b83c236fa497c0510a3a47ba496c08b01123aca491ce8905263a32490cf4108da3cfa48ec03107bd0ea60198031075124560a58e90922301448b9490d81f640aa484c04f047d241653481eb145d240e07d843509de3b8427384b3093123fe2ce9236856f087c15b825e91f7051c0a280bf003a01fa478c4bb075a1002477c00f002a2182022c6470089238622a854491bb159c2a048d5857e0992466c8cd11a31a04a2248cda95e1b0a465c559261d230635293da917b154444648a18d464df4340867f23110ed634c85410a8a0ed4a06487b897a117243bc54d101121b635085531cc51e5e02e94d08a671e5c29948698db24592433cad30ca22b5238ec5e121f91436153899c839b07340be44ed80c21c7219fc22104c50c1e07d806903be4a3216ac093056e035a0f6c4a7073e0faa09bc109038205a2067c3870dc103360e58eca80bf05440a78ef8808b167c31f4027808a1e7a00cc01911c2009c4d2805f0d9221143bd80cf024e033443640cfa46224b41b68e77121903361b3890d223e1ab4138801112da1b644bf85490a9e26544c283cf0199017e02f80cb86ce0cc202fc335004f0064008852112d90066013801900be148446c405f827a0b542ab82710ab21acc00882e1060e1e1c3c487910f4214844b784f90a82057448d892706c247544a64019804e1acc09e805f003223ec36388430f0a0d8446882e7060d009607280788033009c02f813d05fa032c00c806d00d601a419888cb1bb609ac7cc4019827a22841ab86e105fa033c0358019004a0cc47c785cb0489033e03583311f91032e01382e12365017e09e82fd04e2032c05e806b040e0cbc2768f7d05c207ac9c38964804f004413880cb017a01b40358069004e155c16a805f040e033c4668867065e240c490896927da07ac36386ab024e141c7be8e05202e07b47b29243205e04dc48a40cf8196033c01385730aae0b54138805f09f214941b6833f11aa259449186ab0db203341e7953b12a10cfe0f5850d11f60cfc363450d83d6436428689490db20b8c4348509024e50ea434c3cf1322153c446450d914a1b1a02fc0270aae0b54138805f119a23ec1b686c711a22114426880723c621ec1ab86e1101e1b6486c88090a9e2374324864b11ee23bc460939c80bf017c1b3836111fd017e06580cf004e15cc2ab82d509f21494138805f11960b8c36c90d9004600642868509024e04c49188357237a1b843f9854f1322192432589d127fa508c4e2450d8db20f3c1e98991138a153c11b88f080bf1b1c35580cd108a0f4c3bd88c1245d009e008802704e2008c012805f0ab21434375836106ce2334482891105e623fc2908011120a248427c86ab019a14fc34f83cf1335143602f82710ab2004403580690a1a21a42bd81eb27ee2564481836d124614844b286ab041203340a8814b084e378a434c05f017a032c103806f10d214449f683350da24122434c0bd0196081c0358f7d066a21763688f888a1b23540f5837d11b21e8442386c70a4223ea104c6ab2279033689e81272619017e16a90d9002209c406580bd00de01b4035806900be22f4104892110ee0d9c1b68965040e03344a481eb024e141c36c8bd11f0e383c80e9047208248c413680e50a1a04dc289803d07361de410988be841322f413886c70d5621144268791100e082442e836111fe1b649d3891b1d8a3dac2a4815d05022424488854308aa247242ec2d504e2032c05e832f1206081c42e4209908a1dec1388011019602f4037806d00d20d9c1b682070412049c283913d124621a40f581ed05ee0bec7b28e0f203a411c82082e5122b09bc1cd8914917b09c416a88fb119a1b1c1b3884f11262352104c06b280e0824792814f1e0908260a681511f0d033613880cb017a01ac1038965280e07ac792814d1f0d009e01388bd125e033416a893b0d7a082249fc6950dce26ba104c92104e2032c05e806b041124ee45e80cd05aa2692066c8bd019a1ad44d24209840e0cbc8ec40cd8d6a22f435e80270d76272c34a832d124209c42ac89b30aae0334065806f12760ddc4d79455041240c249dc06d00d61444a2d8f98925f1ad44b248bd804e22f446a86c10d4e1af4481832f05c232e443648bd8d4e09c436188a5909e224e3d391d4911f0b9c4a1487f8a9e20220f6c84f0f4e213440381ed0b0a03b41c0485d83d640da276c06b11aa476446641358c72117a022c7911235009e37386a709da09c445286bb0d7a1b0c4228791004e1a541b080450a7e15044cc843b02ba246c49f88ff1b2a251432393d71275011635386bd0d86) (q (ReplayFast.packedGroup 6 0x154c404485d90ba3df26ebc03109fe25162a289450a7d373e22685650a7d37362a78553143d372604980951d6d371e2a888089b8b468c1cb4255841a09ac12a4dc3951208d45bb4dbd847251aa6ddc68d05e91eae3da87aa9b731234972479784321e5a6dbc149005e099a6d9c281068136c62d2863e9a971ac4a824d438b3619446ee4d35a47a51a23cdc2e10d62093469885e70f361de268dc5a51a33197431f4bd98db2456a534c2b70c15274611a939c9397049c46249c5864e076ca1c81428f9715143e5853e937f08e446649bd8d3e182c4d8c221136126de32e86009367007c82749b1857a0c7412f4987857a0c4c8454985846e23324b4c59d12b3192c1eb85d0929b2f649de49498cba4ef24a1c4551bfd24ee26284bd255924be35d865d0c052486248937491d723aca008e2291d723ac136826b20d523ae82e826f2119221e030888691532cac1408b82910f018c0338dde83df15ec0f747f780c2039415280b88f1f1b7c0dc47539fd64ef23a7c6ab0ab246aa3a5c39d088a4e841e1404b809652321c2c05526250c963a5832507091d3632585d88233045408c85408e9706441c2472788a20eda318c08b01123fea2b0c4af1c05132606d807888e71ac412688ea887b12d41ff43e98f1e44da1f2d07321aa09a484d43e3804201fa1c2cebb03123ad2192c18f1fd10c6e7938e9d03163c4a164c191031e3fba13ecb0104722a42116c233046a2e020b5c23504662c5202fc50700bd059e01782d2826f47f40984133a30a4712088c10f02d103761ab81b8810b0894144405f810a03744978631007e15d41bc814b0222017c2c48df30266386c0ee8167038207bc3a687390e2204dc051852708ce05ac18a8e5708da39520b3c3151be104ce06e809703c20de42ba8de31bbe36fc25081330382373c1c183890122040caa081671bc211b46d287170fbe135c008866d1daa37a20b3d35f097a14f48694133807e03740f7874d0e721c44051846708da378425e90d30a4e14f485b8dce80bf140c28e808501ba24bc31880972a7e15d41bc814b022207842c883f9026637946ef8dbf038a12b40f7874d0e961ce43fb81671b9e08b402f8dd704f7075c1a68faa80bf0a541c4805e845b07148ae85270abd059e6f2815d026e4d741f141338a3a07842c883f90a06021406e892f0c6200fc2ba83790222021c70d935d026607040f7874d0e961ce43888137255e028c116827b00ce1f140b38e550a5e396213dce6b0a5e399a116c43d1ce612b47334167866e0a8c13e81671c7a14bc71d4167851200bc112831b028904ce06e892f1c360214088803f0c62021c1bc85751bf637d46fb81c500ce0e7c0f7874f0e961c9c9b382a313661bcc095820b04f608b46f78ded05120e3c2e7930082230544042c1e101ba24bc31883790aea04442c8851d0a3e37cc0428133006e0b240f7874d0e22028c0f085911be6025ca9f82c900ee059c2648f5f07ca2782164c1c10386256470d89851e05059e233806103c216446f980dd010e0de42ba81ef0e9a1d2c39c87c50546261c70d81dd24b625641ad802f020a059c144816904fa2484293816a826724bc31881e10222147428f80850b2215d416481331b610b266e38df31b86128403380dd010e0de470d81dd24b625641ad802f020a07040f7874d0e961ce43e28167054609f44a44133925e14740998dcb12761dbc2e485cd253a36dc14c8dbc810b07842c88df30aae025ca9f80dd010e0de42ba8887146e290c0428dc71b8612841928db11276070c0f7874b0f8a2774164805f07d2372a192cdf31b86128406e8e1b24b636cc08281c103de1d343a987390fbe05a426b852708ce11b46e2816b897a434a042c14f0d56078478e8a3909ea0212088c589022207040e2894d1c363c42088c0dd125e18c404b953f022205ac01b851d0a3e290c1bc84c70aea07bc3a7870b29be01e20b5c5891b92147428183f9146e370c2888db11c3636cc3e9935d136228e2088c0dd125e025ca9f863106f215d40888e1b0a0616240b5894d03de0e143a58db11b921fdc25685110ac105ae70d840307f23ba46e1411188060fe406e892f0c620de42ba88a9038207bc3a587f7022216243e98f6122ba3d74254894282230de406e86310aea24bc45481c103de1d343e38739064a162468c87d31b9245742568dc5073e14bc224816902d6110c0888473044d0c961bc80dd0c6215d449788a9038207bc3a587f70e9a1ce420185890fa645740a789b7064a076c4b48143020a05a24dbc1c11e0a3c042568942936704141b38144936314bc6e249699ede14bc7b44965843e17cc13049438a5e157a454c4031e260c944a146318c6225944b484030a0e062c0c885030b1222a47898325029e3bca192c06b03b63ce40a1831506420c7c192836300520074018943907de16fc1ef494d838a070c78248a9830e06441c2ce1b029e075c2018f07115214fc23f84b3074e0e147238ef905323bda454c18102fe4c0400e8031091622a2318c96512d2100c28383f901ba24bc0c581911b8636cc70d8db1038616246e485110c6225324d7c52702fd18c620183f91b8616246e484ad00ce021c2ba838307121b846de8631283e1c8a318c2a3054a0a9c1548dbb1b7237341a6821f0c620a424d6c22505a52646360861c870b0e144c849a9829e) (ReplayFast.packedGroup 6 0xaac745811b1d0a02dc01484b51f9e12dc74a8e9f1d3617840e48ef881c70aac745811b023e431c7d48e991d3e12dc25985471e7e46046c980e501c63a3c8968e86a3033a148638e9909663a5c25b8e9b0a5e12d474f8ecf1d0e03a4747926d23021812936ce8b218e3a6425a8e950bc22bc279fcef51d1e4b6c74841bf9e7e3a4418a81be9e7f127406182ab1d16019408d8e85011202dc00e80b90e421ee4391920523f6486c3e68f3f1d3e49b425d84b31d2a3a642f0923f002a004c940cef51d1e3cac16e523f893a030c1f6883f247d49b608d8e85011202dc24e82ab1d16019405c92050e461f3479f8e9f0f72486c0618105003a00bc74b923705220cdc7168e9b098212dc74a8e990bc20e7c93883ed247f364c201807ea46f3a5c74f849d011202dc03287230f9a1ee490d861f139a48dc2978e9b098212dc74a8e990bc20e7c1f684cf088948de24e8031003a1124223839f073a119c74a8e9307be106474e4f3f893a041401784c3098a12fc74a8e9b1d2e14bc716839f1e7d3ab6224839f1d5948ce9198e9b095a3ab67568e94a4673ab474a9233094e3a5a919c66b245718d4909c6e30d3d3ea60118029209e036486380d709723a627c3c4af09563ea2781c031004600a4827849d094a12bc22f8e991d2a136479842ab9e060aaa79fc449066e3e1a157d04f028d0aae017825e816f02dc151802f04be3c0405b416788123cfc6c940b7854600c400e80230052413c74582ad054e3a7c74792131c3e3df47438d9302ce05e405b866b0556047c84742ab9d963a7205bce8b055a3a7c7de8e8b05563a341568e9f0c723a5c30f8167069a3a1419b921300460abc74c80b7020a14bc716873f0f9a1124223839f269a48669738e9482cf3a2c15581671d19484e74582ad1d3e0aac74682a3005e198c14542af855a3a7c82784b9055d476637286370d3d3d760e581c91eb9475e0a18e82a3a7421c1fe51c5883e3cc28e1c2eb28f2525a8d9d04f028500961368024a35717c447848638bb63a7421b8862a3130b049695181886a04040415173856a48aa8b2c2691dee3a22896d2b51d21447e07d8082a18f039c07590c6a22b4b3c74e508788423a72827d087209d1c7e202871ea20f10dc74e508783a23a1c0a790871b250eb62568e95096212a474f8e97075a0e82875d26d1d0d43662d286390c0542ee1488465066e42ea864c0e901ca431e7438ecf1b2542de2fc8260a11f053c741508d8d761802843c0bf27a63a72827c1db1d05411e973919320830ebc284502b895e12942558e951d323a5c20e9182a05310c4936501d85fa097a7fdc0e709d93fde07e90de9fdf127c1ce84448e570afc261866a8017002c006872a9fd314447dec6e91d353ed608e94369f533a5c4788e949f43053c7924f9d8a223c927c8cf01226a17cc74e4f8d883e3a727c3c61f05213df603480f901ad3dce20485891d310abe15382ab1d1e0abc7464f6f86163da6250849f094a3a5474b8e9f1de623c27b0ce9106323a0a7afc6e91d3d3d767418e1b1d093d5e217954e92cb0a8c15282a705523a3474589651d3d3cfe2028e9300a2100c8f740ed854e128403380ed0186131425f8e9b1d2e02347678e87038a15ec3e287d71d3a3cfc20290871d253cfe25084d7210e4d32767c3011d390c8678280671d1e03b4137803b00f21c1c90183211d160a9c106899904a23a7c17e84c5097e3a6c74b93671b6f072c0e48ecf1d050c867828e8f01da09bc01d80790e0e1ed479f85db1e823a7c26284bf1d363a5c0f685111d060c846db4f418cda3a3a79fd2711d2e12fc7874f2b87123a42792c1491d053c4e2128e9c9e23464c061807e84ff12b413f8e9a9e1f19b474f4f0b8cda3a62783c0e700f13c1620484051b2645d47494f0386323a42780c3131d213bfe1cf839d1d2a3a4c20d8e169df3022c8eb4ef7a4263a7277ac26904da3a747448d930cda484c74c499981da0ab413684090ac10c1e23f899884ff129c2508e971d32025418340038006003413f4ef38be23a72774c35503793b3e9958e84837f06fc0a34d2d9a5a246a765c5ef27253ad620c83a09d4f48d49918d3098471b546114325864a4f12751cea3052e0a4c7534ea39d460a547c64c238dae1b646114eb3a88639423a5c4690e953ab626184009cff41cc84d826b1cb539ce48688ea9cd739ac0f581e513b539ae55f81e313c9399e090817c9c8f03ecaad4e4594fe08e4560415f83d6057c2c04e3d82523dca71dc409080a3992719c0f91c2f014403f4e1581f2020a013c02706f51d260508748931b153c9b949478db21b544a3496389a2161a4adc2cf07d1254e325898c924b44fc8e19136910b22144b1895b12a624941408095011e024c04880a11d9e3acc2208161128d383e047809101b9269e0948f9a92e34e7c4d3851d12e126361eb954a9313383c4c685491311383e2a5854f134d380e36083349bf70a5c14a8f2a93271a8c4c94df7812a024c9ca4df585020fa26f7c0a108f937b62a893369b430d4c03d4d9f819203149cf851f0ae522b62a886d903ce22b26cdcd9f1bda366c1498da09bdb0a5414b8e16818f031c062807b06ed34f634b8d3c9bcb21249408e2c9b3f367c70a82991c6526de35d85a5136d3786019803105e5377e32585d094d31674534407387ae01cc7b34ddd8daa)))) (q (q (ReplayFast.packedGroup 6 0x18c08d87230ffa1c6c3b580e31d220bf400a80131d3e1ba474d816d1d1a0954745821103823a540328e830a22004c74f81c7016e00c482785630a4e14bc74b84650c3e18bc141833706ee084e1c186e082db070474a80651d06004c74f8e8f0dd23a6c28890c9038e02dc044806302361c8c3fe80310ac6149c2978e970c72119208dc0131d3e070474a84ad1f79038e00a81c11d2a019474180230052413c08d849d094209fc07180d682373a3c86480131d3e019474181c70112070474a80b7020a3fa490640e3861602ca00ac11b0027095474580651d06071c04481c11d2a02dc2f084af0026005474780e30c46364a00ac2b30027070474a82551d1617840328e83020a008c014904f0426004c06c90c72192035c74c8e8f096e12cc7488e9b1d2e0e248078de48027070474a84af04aa3a2c2f080651d06071c0448063016e1c8439191fb0f7e09640b68e8f1dea004c00a813d07e105b60328e8304aa3a2c74881c11d2a12bc0e380b70112018c39187bf0e421fec38d8739042617840828031209e0e241bb83370cb605b430f852711ce364c16e92d101863a6423292711d2d09660e08e95095e019474181c7016e022403187230f7e1c848fd82551d16178442f82591dea00541068e8f07da3a24201807722d6364a109c1c11d2a12bc12a8e8b0bc201940ae8e83038e022403180b7020a348c69282fd05da049427985f70e421c8c906885f23f61efc2898ef504b20054106821307da1d84a8545f783823a540328e83020a008c014904f01b2431c06b8e99096e12cc74d87bb1d2d178e25b85890ae5095601782bd1e02097a0e0c25500ca3a0c09c85f71d163a440e082afa59a3a3a0e0c5e31b26070415785db016e00c4864826d0e7a130c8c9840300061c6239ece9d1d3e00c433691c51d31188e15982b91d1e3a34864826d1df117de15785f91d39178e7898031003a3c42285c0c3232507060e08f691d310706018849d0381112699d8e8c8673008c0148fea855f00c48e942558062474c15784c11d360194741849d039612d474c90c7016e12ec74b808d00c61c848fd80c3003a176c1fa807f1b263a742fc8e8b12f6095427e8e8d1d1221bc28442af8062421c8c942ab855601e2012c26d004a0aae002825083833e348c941bf81ae3df407e80b39e32364a032c0650166046e1608e9e8167019405982b31d1d02ce0598e8b1d220c6415740e58bee2672059cef50165038e86485e1020e3a243368ef71d3102ce01880b3094a12bc74c8e95238a3a72059d0c9003a02cc6c9866d1d3a387474c40b38166046c7428089016e019406a8031209e038c74a85e12536217a071c4012326176c20187188167019406a80c102363a1408f811d016e00c40118029016607240e08e9b1d0e3b547678e1f057a3a7c6c98e8f1d1609b42248e950ac226642018f7309de3a62032c0290046413c07180d700ca3a1c18581bf1d3e3fdc7a0406586723a542858e97037e3a7c155803100ca12947c38f031d3216948e2892e80cb046c74281c10bc6142c74b81bf1d3e03940148023209e038c06b80d905563a2c0328089016e0414018802f01721c8490287fb1df2196c746861f2175178e19c8e950a16143e74b85db11e10ce60df8e9f01ca00a4011904f01c6035c06c82ab1d16046c74280b70bc212bc19c450b837e3a7c07280290046413c07180d701b20aac745811b1d0a02dc255850b1d2a178419cc50f1d0e070419c450f81b23b3c1858f050ac2364a285c0e3023e0474018844988021aec34f85eb1d390ce6044885f05fa3ce20dfc0e50052008c82780e301ae03641558e8b00ca046c7428089023e047405b8105006200bc37286e90d3e3a6c0e481bf1d2e12a429780b90e4648143e68e2d066e0ce41488e8d1df2176c33543398c3e169475640e581c6047c08e80311d3a039474a842110b503960148023209e038c06b80d905563a2c032811b1d0a022405b81050062039474f85e11dea12bc7478f7d1c3e04046c98e871d32070474880b90e42216487392050ff63a5c19b816d0a4e196c30f846481cb038c74e80e51d1a047408f8ecb23b219aa072c0310236047408f80e30052008c82780d705563a2c74e8ecb246603640328e85011202dc08286e50d3e1ba474d81c901721c8c90287f90f9a039474b81bf8c6a1572072c1c91a4634941cf852f1c5a112422181690672188c2a9850f0ac5038e1558e8b00ca046c7428089016e041400e80291a463494061849d01c606fc74680e50e7a3a549408e9f1f9e131425f8e991d363a5c0e4852f02ce0e7c05c87b90e46481490d87cd1c5a05a491f81ed08860ce42ef85e30a151cf607282ab1d16038c0df8e8d04221274061806502363a1404480b7020a130425d84c31d363a5c74f81c90a5e1884391873d0f9a0cdc4288eff1b2609b474890e71d1d03961558e8b01c606fc746811b1d0a047c0728e95098212ec2618e9b0a8e3a5c74f81c90a5e188491b8af281cb039474c82ab1d16038c0df8e8d04221274032811b1d0a022405b81051a46349479f8e9f098a12fc74d8e97039214bc0b3839f01721ee43918861240a486c3e685df0bc638b40b481ed08860ce4285c50b24fd3cfe108849d02363a1405b801d002617843af8ef90f7e072491f8e9b073e12f474b40e581c606fc746849d0186) (q (ReplayFast.packedGroup 6 0x3a0c24e806b1d2a09fc6c980931d36128c74c841d029e43aa049d02b1d3e01ac74a8df31d26024c74c841d1de64d5a049c27f1b2600f405a806b1d2a0c8400a8e8b04da127c2058f071d2e1c1c0b688f080d7002c827806b016a024a035c00b209e070417e8f25033609fc6c98321002a3a2c13682a700d63a6407690c90dde413c0e581c31d363a1c7488f73285d04e617e800b209e04e479241c1833601ac74c827f1b260c8486480151d160a9c13680ed00263a7c37784071d263a740df82571d2e12cc19141bf8016413c09d91d68337002c82780938286024a076c5e101d9024e0358e99012603b60098e9e812709fc6c98321002a3a2c741806b1d320a9c13690c90ac212bc0df84030a223a6c2c4916c80d70f8419080151d160a9c13f8d9304da4324827899901da10242508e9f03363a3404982bb01ae01ac74181c110ca01843dc84ed1f261d64002813d04a1066e00a8e8b04fe364c190826d13323a7c1f080ed0582066c0e08e83258e024474281c91f7907060e58fbc8337005474582110116128413f8d9308120c84153826d21920184005904f0f723e4c3ac8251027a475a00ac2bd00da0c8413f8d93209e096474c920f1d2e066c74a801504de3a249038e908337096474c806d209e12d406b802d1d3a17e420f92d8802b096474c806d064209fc6c9904f03363a6c25b82d501ae3a340098e9f0c42070420180151d124dbc6fb88c8838312dc13f8d9309de3dcc45b419b84b23a64190800b209e095420180131d3e0704154839f094e0234864827f1b260184005904f0f72486c0cd884905560fc20cdc2a92192023413f8d9300c21c8c3e6800b209e0ce4743819b1f410ce62c7865109ce119c2224255894e023412c8e990642432413f8d9300263a7c15482550dea13b42ed803b26de3a220e0c1c103963c9212cce9d064209642f98f0e84b30c8412c826086430c847474323885225da190cf2b20050b5e2048f06855f088413042ab9ec23e7213fc27f1d390a4615487b884ff0a4474f827f1d2a10941d0802123dd09fe1488e9f04fe3a3c4b282671d32431c7678e87016e3a0c0e18063094210dc48a954f23423a4c744840505561ee490d886302cd0aae04588b51d1a09a474585f326ed0a4613f8e8f04ce3c2a13fd1071c29099e21a911e82cf128420292c281db3a5474581671d1203b47874167854e019c863849d0186002c827866d1d3e12fc2628e971d3602341cf81671eba1c843e287b923f61c1c90d8e9d07d63e7417e82ab05ae364a076c2a7058612fc74b84c51d36059c04690c7093a035482780ed1b2600ec19084ed038a3a1a12cc217043e248a12acdb70383072c7b0419b9d220c64847416d84da0a9c86480610bb6000c3e284a51d3a17c474f40cd8b3e175a00ac2a921921584745806d209e0aa414985611d1a0b547454013802603ec6c98e9d020e3a1c005904f029e475a009c4b91d3a413c0cd80cd1d1e0a9c74e816d1d22041c74390c90972002c82784310da213bc30d85890bb617c474d8e950026071400a851123ad05b625c904f02da3a2c13691651b25066e745816d857e17cc49e410781fe12e481440e3874a3ad2066c2b5206502de00591b280cb1e347424023838a4d9a009c4ad1d2a107c1d6400f820245ca005c03103823a540098e850242048c005849d095e12b42538e9f1d363a5c29e922b08c9002e0058e9b001e431c8648e9906723a3a007c1c11d2a019474182551d16002c74d80131d0a008c014800f03863a1c767858b0dd2364c74f80b725be3a644cc8e8f26b60e349bc40b78b16030406a917b06d205d473c400f84aa3a2c0e08e95001e0acc15c82c11d1e3a3474f808b0422178477a93ce801f02dc0b6800f1d3d02de12a8e8b1d22070474a800b1d36033405b82af020e09b40718e88816f095474580131d0a02dc0178ef902374c9c74640cd8bc23d7a007c1c11d2a095474585e10c9e002c74d80131d0a00c4045808d03363a3474b84bd0a7a119431d9022801700bc0058e8b057a40740058e8b057a019474181cb03823a5428880131d0a048c09080b7020a00bc066872d0f7e046c906808b011a003c7468e9707e20d342ed8ea104ce18ec191869e823700bc2fb85db04c1002e13f811b1d1e070474a82591d3e178415980651d06072c28880b7020a17dc005920c84ff046c74782590aae0bf47488389277a0cca12cc11b1d1e019474181cb03823a5428880131d0a02dc082904f056a3ea40b6920d04b20bf4743838d01fa0ddc0b981fe82db004c7428031005e022c0468e8d02da3a5a12cc11b1d1e0194741814f122a46246c9411b803a046c6c9910723dd06fe2f08ef50029046e86480651d06072c0e08e950a22004c74280b7006200bc13680150bc23a7c74e811b011602347468e97057605b625f8639052205ec232411b80ca3a0c05b81cb1d22070474a8511020a48340a782fd1d0e0e2c93140158f7a23bc1f8401380260052071cd9323423a72009c0131d3e019474180230052413c15a8fa9037e004c74f80651d06071c04481c11d2a018c05b849d097e131425c87231d2e3a6c74c87bf01c500560098e9f00ca3a0c0e3808903823a5403180b71d1e432408d87230f7e005425f84c509723a5c74d8e9901c70e7c288816707d5005674790c900ca3a0c0e380b70112) (ReplayFast.packedGroup 6 0x2cb2181cb6906ce0c0a1d0c421074134a635b8f7f27be515c15f8dae9a4b19b481d4b7f82ba151250ac611043923e682a86d1206908a612d8228914728545bf4303920e2c620aac30302aa159c5b9856b0ada23dc47c8d25167e34a42a5854d16ba280c1ab86e10c962dfc0a0836906ae07ec4514d2982aa2da43558567299934965b48d238d563ee260ad3450d852f7e09394fa97a316747b3415582aa0c0e28f8b8682ab2da428e8303098e164435581e1169e133c3618b5d108a210c426884f101e1f8438087a717a20d9c58c813d02aa0564093840908161464279868b0a1216d41eb8b7e97a30dfc59f430386062c6435e86eb0c9e489c5b443038606193c75e913e8607244c5c191df10861e143f08b690d5a0bf4360813d1e720c0c8e3868f05ce146459685e106c20cbc7e549c3897201ba4cec60d27d1266611c94248b6f16dc9da832692f712e427749658ae2075c2a1493daaa2248e2b7923a922b02842a99147054123be32e8e090c89239e35e94c891ab0d540bb8fde8e5f1cbc7518ea4919303f410345ad827a16b245ac28704510c9e17182f8855f0c9c15e82ae9113405c7cc814f1c4d21be2e4861890cb0b4486a486382524672430c6ff0e81217e324906e90b7153c428c4d1262921260f392828ffb093484440cd8c8e03323fdc2370f751f3636c82e710791ef637f877e8f771a94a8f47978472203c3bd95188ed702dc34c88e08ec3018c03081588ebf06f40da83552a711d7621884e68eb304bc2838bde8e530b8c394475789f211543e58508816b167c05b864b019a233c10c805501691cfe2f988d48e7b1aec2b586670dd51ce60be818303b214fa397c0971d463e2c14c8fa48e5b025c14a80988e474b748c94721857a419a38dc0c121b51c6607880ae8e2b300c0f58bf0895312a499f46f58372014c0db46ef80b201540dd465b8502532a311c7f30d0a16d219dc627271a0cea2fbc5d122ce1684757417f822a05fa055c0f100a602aa2d6c12902aa1cbc9d845698ad252922b1c6492869144e0198289051e0aec129450f8b5a02da227ce4121a2102c865404f809e47ba224c8f50ba9111e268866e84e71b0c9268272887f0f6428444358d0a4532214c1e302522f42190c27906750aae19086ab0d5a1a0c5e4836d06ce305462a82ab0852336c168837b0f3e1e4419d8279008a0a0466f44298d560aac4c28b60883f078c6b643f18d920554380884c875b5444338433982524722191c49b092e0e9c232432186421aac3568bc906ce3152190c64f0d92212c37f94ba86170b3c1bf94f10ce10b5635586a919b90aae3558ae4852300c401081308507025425e935884ff15649b84015802a3b5c76382931da1096626f849a84af3f147a7814d1cad09560ec94fc84a34fac31f424f8d4a39c2108c553274d08366938d29138507062ca866f087e16d20dfc10122d9066e1dc935082db4aa417a41638ca219ba09cc64f0089046e093913c81db461c4d040e985a2093a070c26f082502f601a85ad050e02de22a9294816b02a406080f5235a0a2a059c0352276529a049c6490139023607a80a880df0b049b0406b81d20a42003c4a301c211b429781690e7e48143e687150886001c0514015802a42bc14b906a802b0a6414a90628027075ca9a400d81d64b22005c44f000b19249564003816e3a0c13f8d931e32001400180fd1d1e0a9474682a91d3e0a9c7c88e8a800b000c0028f6f016e3a0c13f80b2800b001474580b71d0609fc6c9814f1d223a1c18992c0800b02dc74180051d120834009800b0e0e480c1288e910006036413f8d9300c2053c09c8e870f8a0e2c006400b800a3a2413f8d930076004c05b8e830006030c0a78e870616019416b92191d25001600980b71d06000c05e827f1b26002c0a78e870616005438380651d2600143af875923f61efc035808b011a3a343cb8e9680d709fc6c98003016e3a0c0a78e870616019474980d900c21ee47f981bf1d3637cc74a840923320b5a002c013000602dc741827f1b26053c743830b002a1c1c0328e9300ba0014748838b04a20bf49318e9c800b09fc6c980651d26000c05e80bb0016082c002803505ae0e9474a401584fe364c05b8e831d22053c743838b0026000c06c8061240600343e28139038e09448f98e850416046a006c08b011200347468e8511120942009c0b71d06000c13f8d9304da3a3c07e8f188007000c0098e9900d63a540378321016e3a0c0e381cb1d0a3a6c0488ed51e1d000e0098e99012601ac74a8321002a3a2c153827f1b2609b486480b51d2600f420584ed0006023428740b5812601ac74a8321002a3a2c153827f1b2609b48648061074a02d43dc808d1d2e03b42ed80030806460a076c06b1d2a023474b84bb222902d60358e95016a464c0098e9900d63a5419084c31e1d02d613f8d9306420054745826d00263a6438580651d2601ac20b8e9480cb00f42058f068027004c076806b1d2a05b405a8e971d3e01ac74a84b5209e01bc076819b26763a3431080151d1608440498321054e09fc6c9826d00161d743ab876b0f8e0a0c19b84eb08ce111c293816300c9066e0358e95096a024c0378321002a3a2c153827f1b2609b4864904f03363be4224419b80d63a54076816d8bb610f2076c06b1f1a3a5205ac06b1d2a3e348c14093816e))) (q (ReplayFast.packedGroup 6 0x160636d85811126202a23cc6d70db2300427c86d518121b6c44d89c908762ff479f84789f9f1b6428f8c0b0dae30042b386d518121b6c344867f09f2226c5ff89c908761b1c5fe8b19277621143d381270f9e14241dc8479098e41a42c84fcb8cba244a7ded53703793ed6325849a99db159c61e496d8dae4552493c34d0301096e12d90768c5b1b0c9a1862c80333ed40a140118032147c00848d9880e42822b0c59b19d909c61568560802309c4008476d87a60332008c01127f501a61ab9208802309c4886801104e20cc43b693d500d10046008827112da1b1c422877b06da2364a1e89269f53381472c857b1cad223e325888e9f4b1b5c9d34afb827a0b8457d4fa18c8e1b827cec65129753e4e293845c9f2354b489b4f8b8d523e2a7c6c651012536ee407877b1b7636b27c5c65118292f9e36b8be69167162c9ff406d827a3ec2034c06d00d222ca7c4c54d27113e1e32789129ee716947b4c65d204509c67b4851d04e13dbe2b1869913913da62ba80189ec30a1c1a84f5f80b653527aec4f922813d0634f834f010926062a893a6926324c473d898122412a8635486ad154138ee31e864305760212498c9311c7639b279fc4d309a22ff2795c6d120c93c9e12583089e4b19744a641af8c960f5c0d74f19aa0e194e41686708997194c265866e9e27370c1314f118b4247a41e685d69b87168c10b85d29b7b36f46e14f0f82c24b82785c621219d3c1682a814b1ed93b0e3bb94148a170a4c761441b874a106c28547ab88ee010c202839b02ce1eac1e145398a7212f41d940238af6008a781c2d11de93c0689d8508895f019c257921c9df33f1477c8fb09dff1a7c77bc5011ded3be63368fca9def13fc01a4d259a4a4092745c6991d15242610b89089deb0b3c5634d438d52350a779c0d308b93b562a794629da302fc060856705fd082661c8c4504122cc2767ce4d0cda39ea763c58909cd04d625f81349ccf02249324023893e03ac01192b88697075c1a58e668ac3036c2b04ec1817e034c2774ebda35a4e0c4e448c391861b0a75ccc830aa628f26fdc5ab08b619123dccdfb00050c5e9a783168117022c15287b89d6b040427744a7894e49f40f64eada47a09da3a1c6a50e86067a752c6970d36180a751cb51181632bc56b8237293a257a750ca730ff627b2394c2370e51001622a80049d3f1c8c3054d938d3213e427d8d9308c90f4669d83d10c353a7636b86d916493a6e351938888e749e423943238dbe0c8a74cc4d10ce93a5e32e92ac85930b2476081891d713a560948a249d2704a450c4e9187a20332747c4bf08b93a3601481308cc3198495645338a6625424bec37d0f3e1e843bd884712f93a2e09286f09d13303c2a88a1a9d0f30b42a88a229d0b3c9c4b98f889d071a6c1574e7985c608dca1149039206126a738c6df1c5b3b84aa78e1f921a126a70ec69b0c1531be2eb84190ba51ffe3ff8c6f03c629aa6f2ca2503d628ea6ebc99b0a7d36e608e81449b2719746904d4789a6133c65e48ef8b4a23ba4e1c0ff13852e1e42f809c970711446eb47f781161fda547c02f151d2dee2d88140894f129ca134b7388d23fba4bdc10112f51c7e250871e8e5717fc3954b6982024a2a5aec1cf244524be2d2892e899300dc26440ab835a02aa5a7c4331c8d24b6323916683ab021c496418583aa061259fc0f51b7118ae36b862a965b1a947e84b198d42420a102c55104092a3e00e918c94630baca4b4a03874a41021fcd18307f2125a4bbc6a10d4a2dd212ac53d04a91e7602c879c92c712cc4bb48f7857618e43ea486b90d643e2451c12f025a1bc2447c3d10925201615e82648fff07940f58a3089e313c48f1467b901e1a842a789010d0a2022298c57f239614c2049c09316d105562a78962812719ec5c386ab02aa2dec361884f0f4e024c8ea8b3e8cf705545bd8093167e07ac2908b4f09a6546a2c2c1e70aa2134c2c388050dfe44e2181d3090cd5024e04983611cc1024e6c98b870ffe0554049840309ce0d9c58c8b7b16ba13442a78b69151e20bc79c8809027a351a049cd93170e05545bd83030a9215445b98a030a420d5c5a786e109a6024c5968a8f105e20dc3c888070cf616142ab83670fa6223c58c467b83c223dc1b4836b06ce2c644a8815d29fe4ba2181cd93170e05545bd83030aae19ec400857f09a61ffe2908b4e8cf70c0c2ab8b6902aa2dec6c98b8711462024325867b0dc20d5c1eb852114060e8c5a791e30ffe2e0a181cde506ce0d8458c8b2d06061e444a8815d0fa50c0e1b08b2d0f0e0c0a411c80909a620049c788230afd37965b98e1d14060d5c370864b11461f8c0aa8b7b16d2156427a91b51bc938761b08b2d02aa2dec5b48b731b6f156418287eb1002478a6c9cdb709f2364a6dbcb690d5605545bd94c716e615246db8b5d0d861d3c42284c70fd644cc21d91b1114536de0aa8b7b16e615242688db69b27387470f8b690d5605545bd86c3108a21343c888070afe155c6c94e1d82aa2dec5b486ab09a22d74361884509a62d3c70f86a1079e14240938e1d03ca280c04e8e611011387670e8b689c3f2da4355815516f6153c5ae86c310961bfc54784d30afa2d3c1e78509024e38761f88de586ce2c621f8c13d07e12a3e33a82cd151d36de0aa8b7b16d21d3c5b94d9386ce2c641b08541111e) (q (ReplayFast.packedGroup 6 0x4439e95509aa71694aa64d198c9234626a0cb49159e46a46514d398c923a5a4a1c943273934ce3558c8c9a3b0b445684b1985a22b5a4a1cec31029248e00889130e7a193c1608ee7132d224e4db892f22be23ba3a1c16101420672381c695076614e491d46878b4a19743224677a232444c29790088a1f0f747668508816302c444a849780a614221b8c0b1112a0154066436f9392250c34c827a85e30044323906f1b92167c80d82f101690d1e41794ba861b327ca5c8bb084f7115405b827b0a850bc605b83db050e0d1c77f420d8ace1a64349853f0c6a16020e0cdff20de18cc6fc417b861a0db4008830d0a1e08341b884f90d0e14240bd83dd03820dbc9cf805705e20eac2b780d7092e147c101805107b2139c33b82c3020519de24b850f0d0e083428f830d09f214240bd805705e20f740e083ab0aae1b6c33b87031662057c5a44703892e1a1c186850f02f613e428483dd07b2015c178820d0a3e00741b88143025234cc44986c48cef1b6c512815f14750eae35a84f9277a1f4c44d863506961a7a178c355260d0836292830d0a1e05ec24b84f90d0e142402888dd06da386c1978d391a8a053468e417b8022143c27c86870a124e7c18686d502f60704a808179041a32c435a89230b7e1a7a106c1c10daa143c34386db0d1219fc58c86c30e061d0c35e8bb7238e32420e0c6d50a1e1a1c24b830d012607046ab812914820d540bb90b910e5070636a851f192232c433b86c682f7004428784f90d0e4e7c186817b0c8e167ca8081790d3e1ad429288dd068a1b820bdc30d0a1e13e49cf86870a120bc41dc84970db602f401983cb074e0eac46a889b0a8a159c70d815d0406149435a836f1e821914327838f02f6083469b81c1047204a461f8c9f29463aaa0e0c1c1169534de4fa82391479083669b8d53029635020e0cb4903822d0a0bdc4970406143c27c86870a1222546208a3f169a04a410640bd80220f7c470817b01790bc600886bb0b4a197434f82ef05e205e4a688dfb069e15126aec6530d3d34fe0f381548e874e7c27c830d0e86248a33bc6d51952143c27c86870a120ee436d8677108a211c40786229247004427c8509273e06bca8083dd214a05e401a869f02f60ed23a1c011108a203c423850907720c3436d86d50cee188c654950107ba16fc0bc869e8d0f143c491851f024e125c36d85071a7e080c343805900a6355c06688cf041a2cc45128c3d187e30dc05081e50e85083636d889313ea2d0c05081e30419224e36d868905ee1dec8f38a3b193e320405081e30e8708e43a14687892e143c491851f1a7e080c186812702624cc4089855706da1a1c33f889317362cc457d8c38912735745858b4513ea04f44494d5d8d121a1c33f943b19162bec5d84d57892e1b543448c43194650ec0494d3f8022248c287851f0d6a049c9cf84f9061a1b54343867f02ee21cc942812d025e2e1c1b685571a7e1a7c0bc845b1922024c57d8bb69a7f4e7c32983b49247049c28784f9092e0c3436d8923230614942b388dd06da386c1978d7d1b0635142888c931f362d12491c50f1136159c292465380223f0a2c0c5670dd5070626881c08a1f34fc36b84971876160436b850e8b031b5c2c08c95092e30ec1bd87a30dfe19d469586d51936194c2cf85a50c31194e49186d70b02194c9de830d0daa326c32483710c7a4c242b949238dae125c4918c3a9aab213c3d38cb49a7f1b5c24b8c3b059e4b2c6bd46538dae125c61d86d519360c34327865d19320db43294923993a19fc7dc45818dae160428f8c9c8ca72ebc566868505a2194c6a5489383c634fa2c0c6d7092e30ec33f86c3109e1e9c1bd850f85a22b3224bc361061911e613c8138861b0c3423c86d90daa302436b8c010a1e300c2b38fcb0c3511e636c850f0a3e300a186c6d90a1e300c186851f18150c3624b81e10dae1b64600850f18063c74263867f0d86212c37f94090cfe1b6423c8bf10dae30042878c030ace125c0f086d518121b0c42187851b1e3f2c603836717163c743448d9117fe10f46c385e10a220c32287c4970db211e45f886d51812143c80d835703ca2862287c6d908f22fc41b38b8b0a1e155c5ff8bfd0d0e4fe47b5450f8db23cfc2ba84e70db211e45f8836717160dac24b86d71802079450c8fbf0292352409e8bfe892f1b6423c8bf10daa302436b8c01092e0dac2878c030a02139c79f8581071636022c1d4d9088d140622a86491392150c8ac850102f9160636c84e71e7e3582287c0110db211e45f88367171624a436b8c010daa30242c08c0b0d6a248caa881fd17fe3ce409e8d3e892f1b5c36c8c0108f22fc436a8c090b02302c35a89231252159c601850f1d6a004436c9551071a03cc6b08f3f08aa192424b450f8db21b5c6008bff0ace300c2ab847917e21b5460486db0d0e1ba41b3850f1716192479f93f90b05143e36b86d91802159c23c8bf10daa30241b380cf1aae358c3368d6109ce115495686d70db2300436a8c090b02302c35a8923180e0ffc6ae85e11aaa44d428782628b031b6458f86d90b021a2433f8e932775160636c847917e21b5460483570b023e8460245818db22c7c33f8685252e2aa223cc6d9163e3f3c23c86d923ce300a23cc6d70db2300427c86890ef60bdc093850907721f3c36c8c0306f21c542c0855708f1) (ReplayFast.packedGroup 6 0xab489e89828387070c1158014916f07ec45b8c838dce370245bc99f262622963c680dc896307ec1ab953f0a124a7c9ba8dc11e3a030405f80c3096114a61ab86e10c9a14a4096812f116e14149d1865306d2021434f88a506ce378245bc5670b0218bc44d48a5a746194c452856b0dd23482452c1fb1b824c4ca6e80dc8efb30146558b4b134a44f2294d3a306ae0da43be856b0ace14a23bec6eb17d6198c83b45298ada12c2186c33100d101d603a8529061a30fc1b68b9b187a2e1c61b854f0d4605ec9888b30861b01d42948b8706da2294351817b1d460c349f38bab03d61df49c848a58a5201d45c384e702f6327c64182cf0a9e13449a492cb1aed18c6352817b26d914a628f8529187e31144df8b308a5301d4294809d114a38fc0bd86310d4622dc6528c9d03d615249394e3f88aa4a12318c631195522960bd8e3f0d46229464493e7194938fe0bd8cab193e320c35093e68a5314a46fd8df3a09e32aa294c8a70a5237cc35289bf191232745f391bd1d9914a645385289be705ec6558c8d192e320c35591be98ef0ee4460cc771181229e27c8f1680eb01d435a8df31ce2229c5988c3d04722fc4171894f02f6220c2a4854f187630dc27c91231d4a549462148a780ea37cc45382cf047209049658e3f20d53c0e1408651299640fca5d4ea591c2115432481750ca638ea453c17b1ce237cc3518b4903d626345a182cf00ea1ad41bf879f1012229c27c91231eb22a0496582351e5641aa181d3bd258a0c0c44d4ea382f62d249f38b429d3f08e41bf85b90f4139c628f80749c7f0b3c11c8f2a9be701d461f8b4b0a3e327c0f58c0506fe1e7c3bd943d15a12bee3598afa9b0f301461f8c9f1766323469cc1eb23a2241a64cc4551a71260e5c593d7163d1d3e2a4874e92532694361491d83d6477245bc17b0d92521c4228797114f2d242a48b46914b05eca4389bf112f2d242a78b428e4332842a48c988c63327c257c8a50d910b76466914b01250af60e188cd181632bc1719424855b08e45a8401380263baa03ac0750a4903166f0872280eb0af409380751252260c46288da80eb419c06282dd057a04b409781270c3a141403a41c396a2502c5a640758ada15ac1b980d701b207cc2b386e90dce1e340a189ad0c6201d418e830f1d4a3fcc81c909b1f92442c75f839903860ab438e84af21f901d634f85930ca6409c44b8529047201d2294c17b16a22d0c5a3854b290d0b7606282bd025e049c2b6832f0e420ddc06082b300fe18749a58aa91502231456b42bd818a15b483386e7066a14a430e858b20720af434c875f00323b8416e8fc8857b3d4c15e831f02963f22294c335018a15b42b590670e423ce41bb80c10a52020c7e48f53029a396a294c6e90dce18542868509057a37cc34d90228a1b1a6434e8e9e857b142434f83b90b2616d440a88130f06212c3648c0b057a2d42258c6e1275e24740f99539036d0af611c922e818b031415e81b30c3a0cd412092cb21aa3b8c14c9072857b187419a824120e6229c25886bd0dd60dcc30e83351ea60af44cb81f3121a40e40a88e5a8963187419a80c52596435479c80c71f9241a43628f031ce235b416ec14f1cb50af63279067097216440f08d86818b419c37080c50c3a0cd4841890f057a1af41b984b10176253c45b82dd10c912c63758335025a050c7e4890f1cb6442428390f5007a12c40f9814f207112c60bd873d097e12e47519101220a521c2948e3e857b396c8848eeb06ee1aec37280d5057a0acc1ff910b21364d2c86a90fd09621c7428650838c3a0cd488486e1018a419c0bd93af21061af41b986eb20ee1cf425f84b91d46226c8808591290e07842948d6d1875420e9d783350c3a1b840628eeb06ee41a435d86e501820af415986492216020c9a5886680eb01d460585b716a1361e1858d8717e141de4cb81f32512035a062c0c501a2034c0eb81d117d6265c247878ea0d33ce4197906912261bac30a86952212442c7e48509136647ac13190fd2136144438e8c8e923b14242c581bd036e124402b891d0f1941a637282c117d63baa833ccab187e413e64686c7109e1e9c68e837aa08303cc0574f0183c616b2008c0111e013bde0088ef69d170044745479d80221e7218bc011062d228e00888a2938700444e1493d802224f23acc0110eb1112600884488507004414149978022265a378c0110de1003e008800e80df004403740b3802202ca815c011294123d600888f48ea700443a950298022554280ec0112abd403e00894d0a0130044a67435d80220d721f7c01107dd3fce008934e89b3004426c4179802205e27f5c01126b53fa600892ee83e700440f94fd180224b7a7e7c011251d035e00880d69f8700448a14035802200d27dfc01122753e8611c93c106fd3cfe0f3837e9e3f079c9254eff85a23a62773c1e3070107062b381c09d9b4e44761c36d17713aae1bf913903c23c7a6ffc567139137ee42f8b7a922f159c46e89170a8537e68c1860a8a6f14dc2c046f783c604a437b4d9182f637b44fa4bcb8b2a1abc5e54d8f85020cea6c3cb3105c608e43cb9425105e248c6204d839f56150a6bec0111b82003c0344beb8022034c4cf89968e6f2d244c28ace82d305eca43410f85ce25449c38beb06fa043c0c681690e6e15526bdcf1f0cdd358e21d89929aaf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c28f809b026630fc5128c39187a1a8c0f288bd0aae15649de8c3b09f20eac3e9830306963b2a099c10f00ea04cc20f851f0e111bde0f385510335107e28f895e83371a8c939413380ea28f4087851f193e30145a591e702524efa087c07502f6107c0878a25188a30e44798c3c821f107c03a8c7d0d46260c0cd810f115a3292087c075083e31f438a819b021e04cc364884500ea066c4c186a302f6398c43b84a70aa225c464a8c8b09f22e0c3558b49118a049c0cb8193087e142475d90391eca3fcc59f86151d960b0c6929034821f260c0bd89a510da1b0c9d38845109e15442a689870f221e9c087419b93061a8c0bd8a43111628ec51b8e630d921aac2538549108a28e440784f91706066c35e89f5118a049c21f85091fe60ee434f85930b69066e2538a3b0d4628240cd8127227a364220fc133083e2bea362c64f0b01107e36286bd00ea2b44351817b083e2f0c62246c5883e2fc46228b9b0d8a0b9c9c3441f8dee01d420f4afb80ea3204568ccab174630fa38ac07515f6147c568895f02f61c5461e8b311a9e2ada38ac95f0e131c5435187090aa22d2468e8ace8e2b1a8c38a495f943228946f289f513ba50ac4af4ad1980a30fc51e8b4b15a23476168842895f701d40bd8afb18fa320468e8ca516a22b5c6a7c5510ff534760bd94870aa21cda640ca4313ea26144ee48ad963222b24c1c6a302f6302c4c18e6298fb05ec6558a3d193e2ec62a8948695f72bec35e8075026605ec5d88c3f144a31143518bc39cc61b242a6884b18761bfc78e8581098e50225d8c075083e2eac37bc1e31ada1bdc5a84bab94861b2442787a706f60b444ee452b89ea14ac28b437d83c60df220fca19083e302a5d1ca3d191a1aac0f18d1d1ec92bee09980750666147c6c38f3915f6289461e86c503ca217257dc6a30e2a1c244c38afb0aa2322c0f1813d1f3e217257dca3b1a7228da4dbc1e324e51c560bd89830e2a49ca0cdc6c9108a1e444a88d6d02ba063451d8549147213e44708509033629024c3ca090aa22ec24c1ca190aa2300a104c65d041120ee14092f28f5b049421f80348e3728242a68bae894f129c2a9855119011c260bd88090f3e0df48ad82d11cd5129e51d854f146904ce03a8133040508261299193136d04ce03a871b0b16070c327813303c2129c1858bf11d2a0822253cb311ada2d420ffc5f30bd227120e1c1d105fd06fe1ac86e08267147c10140ab8186034c0ff407580ea0d840e1807501561ad41ab851f026604bc28385051eb2129c38480dd02ba20ec12a8495037e0e5c36889871ce61eb241dc0750386129c38480dd1c3605740998357273602ac09786b50a0a3d6409692590dc212c412494dd0902114401a8221121e260c3d6888910762bec6d18e35052e386257dc14f04d6403241dcea91f1e0a5c7d347ad95a22a04554823910751c2603a8357094e02ac052870922fa0e5a384c07503863b840558133025e1ad42828f5924b21ad44c386d1071223ac5688a8115522b542d7c2e32a49129e09981c300ea02ac283925903ee07c47db91f1094e45bc6cf8495261240a2253d3bd258a1f4c5d1852909721252099c0ab00ea0d5c37093af026606f40db80a7092212240088509005e0af629d84b0826701d40e186b501560d5c23386e103ee07c41c681330d3213e427e8503003218cc1c58489091e3b8412b84a7234a1ba415e82411d490af615e8e71029a3d543368f42857b0af46ec866d1bd1129e03a81c30716026c0fb85af0a510f067a68f511e123d2c2978511094d0af672580e700f21c243d68bc3078250841ce8fd6826701d41c6807503860d5c9d781f701561b842848491037635dc70d83b9224601f435a8f5903e249641c5809b205209242b78633266a1a7c6cd872f237617b49168ad11502053482240ab80ea070c15e835701564e6c097812d0d6a1b8428f8505026603741b48afb04aa1ba432680850ca6191257dd3bd096218bc32649839aee0e240814133857a14140e1851f015604bc09380750d6a0d5c0bd8ee1264a0e5c1b483670da2422c09988eb15022aa45648acf05c6353a055c9830aae01d40fd84e703860af405581f7024e141c6cf838b20520d9c984856f08e231f463f8bab168613d457d447188e23a8e751846d08d23b62751d0ef08ee3b724c1c075038607dc1ab86e1277a1934331852888e33b7c87f847121e10af60e1807506ae0af427c84fd130653740db498380ea070c1ab82bd09fa13e43198699275e1b840fb8369071640a498489830dd23a8a752cea51ce20534796826f1e853a967d88f8f04de376a751c64d015a191400f82889ce339743368e409307026c2d7d52327790af635a83570a1216bc15e81bc8b5f14244b78357275e07dc4c181bb1aee54dc2b7902885e70ea417985ae9aef1ad49de90292612198c33384b123761cca4c1c6b5057b015c15e83de8a530d9c0639028838701d40e18529025a14941ab86e103f61df406e94dd116f159c78e848111351df69d180a5091e37042b590288a530d5c37085290a4918ce7de81ba8a530d5c0fd953f036e124424785090a7637020e1c1c30a4912c644d94dc857b0d9c1d441c380ea0d5c37081fb0c9a14a434a86a70d7a1aec8b084b1024e04b409788b70ace237478e817111363de4259863309d604043be81c3057a) (q (ReplayFast.packedGroup 6 0x1a945e248df8daa4bfa311c6a30c4521a62a88868917f018445f48838daa2f82396c60d1a5117de32585f68e4b1ab44dc42a785861cb2012c2a7004900360e2800c800f072400346ed8d4a50120f7c1c503dd1a4636c88828b33191ca1845618d5e1582107c2e10e4d04ae09386d510861f84422881f101e061c2cb890b273a20942cc83b9009214242798691041e042c09587250dda018c033851911bd3b76364884d0e02212c37f813d02ae102c89c4599877616642da4ed9945a07ac5334ed583d627f263bc6c9108a1dec40786d50b2e31dc4854ecd8a9a2d5275dd0f521fa10148824cc38d2a1432527ccc3149d2b4651e845f01a64c6c5684eb98d3a0d2c46e4ea98cce40a24c4c989290d3a961f785909d3f0f3c2924e9589de1252749c0a5037939c6508854d17ad332e6618a630a96293a661c54d0aa6330a535d14f14d6154c6654dc5a5223712731c1fb2a7e045406e4e4b8daa1f925cbc6d90daa2e5a393c785238d0f1e2d383f3078e13fc3934dffa8322a220b8c0bf02e137e6541854b150d37ce2b389978e7a244c3348996992f04f428c4a998d5a2a62645cc970aa6322a6eccdd928c137ae2a48a489bd3153456c4dd99bb227fc2a88b769bb30f3c6f48dd91cee04a45334de997ba15445084add93ce154c56e4de59782154c50844dd89ba13948144ddf896e12e43754dd98a92154452f89ff14224c340938e769baf1aac3568bcc9b9f0f3c24d4d91826200d41e480109b0f1a6434d81db02492f9635686a917c935de0498b23289a2c3a6b1c6d90daa2aca6abc6ad280532a63548ca89a9f1a64a6988f49a8334cc955945e9a6734cc2a88553177d34de76a8adb0aa2277a699ca0b0a9e283a535d14f14d533b6626855314592b7e570855313d527a64f4855315bd32ae2a9946e99531aac3568bce990b32842a78c8499031a4c6404ca784662b2a651cb430a962d1a64fc5530a9a2ef264bca5f0a96292a645c54d197d2496140892496ff2ce42a78b328b8f171c5bf4c818d32159c6eb858098fb1aac3548b66987f4c4c3c74c3d8ad6035a617c0451d6e198c22e4c0580aa01640de4bc38b3a4f7c1d28d0c889304b4097844893770f344dd49958aae26525d9cddf035e0abe349869b0d321b3415742b1856240ca4dbc9b70ba926ee2ce83dd13752eae1eb84e6974715342a98cc084a34ddc1284b8383c624125bfc5030d3d2d2e027954f0bb12bee00e80ac91671b644594ad18fa612f451e417183e20d5c0b88a598dea02b406e4a3d89f21f2a51bc239150d28d63608524944b07dc0db4a0989f21a7a4ddcfbf205526de484843893070dcc06b497987b2403a4b8cfc5029e395a302c6050c061304ab3495f8876226a494c4b50e45115e2b2853f1b9e370422b8459261523ce334866701ad22ce36a8c2e915b049c193488b9fe61a7a439c55116910eae0798068826704cc1d58a3890db328c2a78c86902f1e144dd4199916621ca02fc19900be067239bcc030a9e2ff20c6c18d1e291c2632f91ff09764ab237bcdf9255916e60b08dea821f1534140810e8b5b066c5654225844a0a3a1b7c96f00210d0652c8da8855b10ec5bf410f888213d40b090bf0a6901d608785ad0a9a154403a82ad06de1c241a084a7169232541708239284a328464c8d408b5b01d4156836f021e1c244fa8341094e28ec2a48a391a6e4e4427c85b90efe1dcc40989dd235236b45ce8a410b2609e405b419b83ca16b2087c07506de1bdc087873703361a8c0bd88550dba1e143c1890727662d12087c361021d066e0bd819b163d1cde0bd886316951bde03a8a3d13ea05ec3fd89dc8b6f1e1c483436f821e0ab403a836f0a3e0d9c4c3436f821e01d41b786a30b6e0d9c58586f706c22e2a37bc12902f64e022dbc36714110dbe087836717650d0628f82ad8e6e1bdc03a8c8106de1cdc03a810f0dee205c64085530a9a0d045a88c9d19120d8427c8dff18160ab46588597025216da1a0c6ad0aa6153417e886d09f224a44228791137223740ae836116862c7c6ff82e706820a04049486d8d5a26e45a34817821e01d41b38b0b14122ee41b089a52ab22e2a39bc6f70d4605ec39b86dd0f06205c5a881292681205e0bd86a31cc5203609e8fc88e6f1bdc351807502f6290c40488450d8e28da38ac80d102e4c7237bc10f00ea25e451e8cab0dee15442a68eb9193e325c27c85671bfe226c6a68ca90876355c6ca8ca68def1bdc6554709947a154428f8c9e8def05ec69993a686df154439b8ca483373a4c8ce41338a9a154c63f410f80ea043c0998c3f144a066c28f8c39187a07942a886a302f622344c685570ab230dc9de8c3b0c9e0dbc44d8d631885066e6228a25033630f42a889a71661066e62286c9108a207c512817b0aea30e435593a70a9a154c61d8c3709f233b444d89c90876310c6ca86251f0e3102099c1330e12147c0cd817b0dee078c38a854d192a13e474f8b4883371c2428f8075026628ec6f2819b0a9228e427c8e9f13e9066e0bd819a802f005c22147098a4a1c2409987150aa6153443686c9193a32240f1856709f237fc1858cb10c9e19444898cae90db213c3d3837c8e2b1a8c0bd89b68e1301d45d546319aaa1b2220fc29126150eae2a58a3486071aec378869e826701d451e8df30a3e327c2a886311695043e03a817b0e2a) (ReplayFast.packedGroup 6 0x39d62978e7493533a140a889a89bcf3f546f343fba62e0fec4e650a989a6133c56d42af8b3a0aba852c4c30dd5428e64484d1194925ce4b98de6a14304f43974fd59fca102c7ea509f8c921262847d18326ae2732843c2b70e7e011283bd0771c4d420e1408d42a0f721ac03a5077a126102484b5069a30617c44e6506785760a22827c63f0c8202543295045a0da10248384f799ef240d2785c5cd10d51886785826d0c413c2e8548f0b21ad40fe86690cb080e3902714d357076d236646c8e28a06732a49d34ecfa5ce403a2fac5f50e4538be06080d1040138ae37083ef0c9938a67178e29080a38aa46cc8d90816102484f48d991b2428a740c101224939467678e8090d721ac728943f1cad403e72d9105081243f2806cebf26ae4ef27ebcce903ca296a7c8c13d17c539469f884051ca13e0e047809509293de6205902e9ea3545ca454f1ba32a3f4a784c4d310d13b9e7c18e109a9f0f74097930c9893254c1eb8d4e948b32cc2a68a449747312403942bd89fa0af2526cba314993b362a7854b0aa62972624c3d70c96540475780550152030c07a8a1d88ca46c2492c9250aa63b3250dca1b0aa6152c50e4a1b981a153450d4a278d560aac2a6854b148927ae4f58c490a9a289a608cc110aa6288276ec3750d7a0db42b385811b0612fc22f89171c9f00c40be4e358d7a16026f5c54d0a9629222aac5550f52110a378d32f0de240aa6ecd2f3263a0e7425593ac9aef3a7c9864c9f8d5651b2505cc9f1416152c5064c7391e2124a507ca0f0a9a2f525d3cf1b18e52e26268913895c31b0c311c845108e203c3114a2f84564aaa503c817108527ae2a9854b1455278636f8e4e932f153c52e497f8d82186a310ce551cba188471a492593ee152c4fd46ed89ea1bb2439c87313e9230635d8eb90d3d21962a993a88ecf159c48946c58daa371a318c64b0a6343743a642db8ab214c2095c4f929521f4a036c06d02562a8c5d383f1012504ae03686ad0d8621143bd82db025601b46f589ea825718c435686c3109e1e9c42287910ef601b4049812b26ca26847c88ab282571ab436188450ef618c4036809326ca08ac36293b1024e01cc42787a7108e1b0419986a1013a06640958ae117ce2bca362c6ad0d8621143bd806d012626fc4d08afe8c631ab436188450ef601b456282db9342024a036c63105b601b45038a95161204a41198f7485b701b431882da87e31b2442787a710961d9c165924b046609dc0a88f7485b72a5458482330d922114425877b0ece50f45c4809d0a3a54c45cd4273a4960bec0a88276841f08ac093807280db01b410786ad0d86213c3d392350d5a1b0c42787a706fa1ab436189d51e122782107c06d201a1ab4361884b0dfe206c422877b1fae541c91089a1041e27cc166854d0ce22cdc35d86c4841f28bc9d98b3c82570b449d8924b0296054428e92cb1f6223ec720406d8dfa1b0419986ad0d86212c40d88430256083ca83827311ae2cf496594df059a131c4cb81dd00da2cd2139c6ad0d86210c422877b1342083e53f820f157504ae360812b0d5a1b0c42586ff10361f0c422877b0daa0b6ca83922107e22ce459e8b7f19a62f44598822b20f6134c03b82730c9e104412583e11c010fc69d89365024e08ac0398c4b28ea4c3216dc6ad0d8621143bd8a7f157e25fc9d893650a9e049c1158073157104ae16d812b124a3de435686c3108a1dec1f882d128810fc64f393b315150b6e492812b0d5a1b0c422880f12161b543bd82db11820ee49ce884f0f4e212c37f881b0d820ccc1f882d12a0e3b9c3388a0113f2193c489851d027a077443243f18d5a1b0c42386a113aa2a143f9854d07e10b6e35686c3108a1dec16d48658c3a3f2216dc6c106663b746ec8fd6825724947a8812b0d820ccc28e861d1e723f2409e8ae725962192095c9250d5a1b0c4228f5105b626143c8851d00ea2dec0958d7685b7249435686c3108a203c48588430f0a1dec36a88c1150a241c28e8a7d1bf60b6a491c56712453de656086c1066631646ecc51d027a01d430e8fc900ee23ec72d49258d820ccc49282030d5a1b547bc8ed9207218746ec93a69ef31ab43618845101e1b547bc939c9f3f020c770890f2a1931de2be924a924b31dc7a886ad285a249263bcf51201e31dc7cf500f8d5a1b0c5738f0915153d4635686c3108a1dec4078f50a01b1ab436188450ef61b547eb89a113e62ec459c4fd794fe4ecc4ed4fbd825e04b447a4fa780e63d9c097812d12a623d27cfd25515113e1e1268b3c924b1ab4361884f0f4e02744928ab1290a309a16dca8305b62a021f8c6ad0d86213c3d381e307021ab4361884d0e0204f41f88159024e09bc9868a869ef308545d88dbc9eab1b54a434f519ea22b044d08b3a9ea34e747a6c2351c8911f62a980a1099e11f244cc4d302c511ae44c846b02c5391e7238f4b880e396a78ac84b0dfe3e7276ac1e31da93b7659a93b3145104ae3618845101e1a844858c7702563b725f5c0d117d53c26107884282df05140a3811d02dd37ae3928092948f37ac52348c1a5560ee42d988c09db33b640f1916318d537ce9d28df2944b0d5c512452986c214a221ac67f086907be07581ee84b716a412d492783ae249a6dcc6d501252a3e0188a8e9a530c7c6dc4be189f6529a298c5490a611d662828758978b))) (q (ReplayFast.packedGroup 6 0x212c3e180cd0772111c2098b4293d327a45a4444790961bfc42287cf088d1eaea5f93a68e331cf432e86bb1d2e16048694271a34a2de2070c27101c20f4c06687190f55275e30790748f571a8436488450ef6275c3d58adf13de1b1404949d7953a275c3628aa28e3303841e980cd04e21ab436188450e321ab436188450ef62b7ca2f8d379eaa024a3d5c77b0d422b7c4fe8b571bba024a38cc77b0d5a1a8469b871927624e9c09386d70daa1eaa209c4d30826347c137826d20b5360635686c31096359e37f8e988c5b1ab490f40e181c218b41388d6681c309c4070862c9a671b0c422877b134234c46998689274d359e36488450ef62b7a64fc4cf0e622d2261bd4870662360256fc233134234cc59640e18d92517c42587c309ce4364a4389e90daa024c06683b90cfe1cc4a7380e11acd27a65ab84cf29bd1eae9868af28c5b09c43164719951236e438c462d8d820cc431647199b8e2752316c4e71a6e521c86c90a91b0111f65b0816113f109c628e86c10b620cc4316927720823a041618d1f0d92212c37f867104e21674327847d195630dc38c907525ce423238cc6c106621b241618d1f24ee210c3c2904111820d8464f846125ae172475194871436282c4838a4484e3186c6d38ee321360ffc87e871d0f5643d4aa78e5b1cfe403c138462d88fa1b244228cab0d820cc461b91cb0c5a30dc460836104923ce464f877b0d820cc4a439219024e36fc38c872e8c5b1b2442586ff108a207c360861b1b0a41cc86a8e5b04de40cc56f89e908d618b4564447d995636e4873847ca397553c041890f01ee46064f0839695a30a4456850e791822494a43447d9956024c36488450f9e1b04198861b297e11f416190411f163b8c50080a116b511f6360861b195636e40a985671902226c74492010772553c06a918108f932ae3608c371a76191c30d9301239511f65418a8108fa275264fc6d70cfe1a2436a955714c5265e4238be7108a1b546ee899710112eeea6d90e71011293e2358caa8c5b1944a658c9f0ce22d4c5dd82932555054e3618847274e04cc3168a4f149a054c522462d8d42154c5f3862d14c21944531463d8b22140c31e8084a41f25fc69d50d982f6129ca434c3780da30dc69d908721b13da62cf920f1ed122d617788b4a433282c9d88924a31319fc97b4c3780da20ae69d80cd0d824622223c82b088e0d2621d8c36850f0a1c1a481250069483e2f8915f139930de32789cc916b34ec84388b4881f313c623840f186d3b2e2a989da9d13186c2ea440f87ce103a6e6cdcd1d1117ee76585fb241b24c421c8074a413474c319805522253bd61668ef49c3f3bbc70f52078ca61924aa552038cba01128ffc3751305387e36f92a11c3d47ce1b983eea3c7034c22f51d993da028457146f78b4a1bda86cc59f0c8e1aec32e90d90ded475e14d950324691c5638a939c850b0a1406b51d38dde3f7a8e8c6650cc6035a8e5c6bb0c8e197474b90d92306354a6d9c2e71b6547168e28c2889bb4e8c26e8dc0a38b4694615504d9f96408c826517ba2f654aa8dfc43b1d6d46ee30d934a918313e464088c0a36b46d4532854b14a146d62a9854d19893a2e34d8e8a95331aac54c50d9808a273430782b721b1408e32e85a5204546ce3079068a0470fd425e88ef204534861f98d20a34b44fca07950690930b4442443d187a203328ccc4d10e9d465627a93ee8d631ac45e986af17d91ac635886b319e52e8e9818ba2a31b191c13190871b8546261e9861aa30f40547cb814f1c45460613288eaa2f715242a78ad8a2e70dac98d5167859a3052779cef30089160e2c18154a2cb0da48d3516385a23d928b0ca790aa2344275dca730aa2342a723d0fd21ea391c75d5155a58a19aa8a7c0bb00fd3f567ea8074a28f29dc2a98cd48c5711043155119a23234528a1c4bf0dd50ede1db80349493134c2678a4891a7234c3215141985e0e9c75b50c7a7e65042813c6d90daa30d2794d30d085614921eac3d526193bce994854085730b4c15c837700663bca2b8c57129493abe33f931481533abc029808d0152124c061902685af00ec16b487b8f723ca231ec6e310f618f21dbcef7076d1c5e32990c700691be605186f90e2d44ce35091408bcf4e7c89945938b26441a0b1c163239636522cac5950bcd450642387f30dae1b646aa8bf6a26f0dd42b38e3506e64bc46c1476b92a21dac89b513d8ace083413d513b8d76372a89ac6a11f7219fc9a4512d87721d5a3b5c27902ba1daa875d0eb225a07ac53651338ca62822896d0eb146515a62b480d69b97169499c8e090c05366e98b92490c791cbe397814d1b3526a63708589090214fa4b9c9a912e6372a895ca5507ce29ba892d32b03ba1f4a330c5a50cc2469c3215119850230c288ad2990931444e8898632987f163c61f5113815a02fc3c644ff82ee13fc22d8544a21b16ac863c513218d0ede22d83b6a20f192494a90670c79428e89590a2a1d707940f18c70a1cf153486ec55119793de67bc8e048be717cc31f50db8dae1b6461250cf8dae1b6460f50c990224f62803c1cb200d431e2299294a17f16ac32250bb9cb640e40a78fc89a430fd42d28d208897112c1db496b812a023c238896aa17301dc56c4e95811e025405d80c91d29188631087989d6b49dc75a4fd58c2a403a742c0a10541) (q (ReplayFast.packedGroup 6 0x15a436c8a7c8ad337fc2b448a5a67a1baa43cc237255521966eb8c148ad35574546443585022c9a108c3670ad208444df945f06c2228411a8a7d278e29ea108c569137e0d841088a7d14f62a0c4ea86d910c908461088569046a10d446094bf10f108462b489bf06c222945508a7d1506275436c8210914b1b0402586170ad208d4198907290f324949d3478f85c20b8c5494719846a22822b4c3670ad1188611986908ad3012c2b486a10c4219fc3568bc1153e28440b582cd12291886310871913ce26e454f47199a6618865458b5916ee2c541668d808ad30d9c02585690e320d844598621110a1e3c9d48a9e8f1f22cc43c878e910b23046454879a75205ac348478f98221d669d48b948c43012c5f2862115ba4e9a38cc04b06c21c645588add0db24e9c3558ae68e330d9c025856906c21b0431088c11126147430e462180961b0430b8be50d8621143bd8621287a3042310c2331ad24e9a2b4d45906c22ca436c93a70d5a0d9c58a446b955e3e046154457a746115c2b4444783ca104e364884d100e05521f8c61708710d76341882f0ef634c2175d3b5115d0ae616682a08453201473f41b588920d74286411b9bc23f82025c15313d21b24422877b0096167417586c102360cd41b682b904524b2c0da90750bae1b7c1f88c23226611ac1b983750e7a103c20993af0122006c016890f187e464c435896a882711840f984132a722292209c6bf0b3a14247ec8127121e47f43ac82df05ee17c485b80930c4237e2207cd5513d50fc60da815313d21b2442586ff00960bac360836d273e0c344918524836b054c4f4811b0096167417586c1066a0db496583dd079a111caa781730122023c28185071fb20fc40da81e1063a35b491688b087e3251ca4393b7110a24941f8887885d727a469d8dc9019a19744dd9069238505ce9cf84f92055054e0b983d3019a103c0a9809d0236012c20986c90c5a21142ea877b0d7a1c64364884f0f4e212c37f88450ef602742098a8f261a2824093842105be0bac17b87590126398421d94871b2a2dfc97a8b788c7b0f341ee939f1fe618f20b9c6c10c36483c2078153013a012c35e86c9082621140b9877b07ba0f347f9863d0e33308c235463d951e23d4504446ba90e53e4a3b943d22f5103e28e86a1023620ac0a9804b06da18f4364913308d6103c3608d6d03c21c64048808f0f1e43b238cc62d1d1111ae42586ff108a207c4238719116a2f9c2358c64916b2fcc32d8c4e914b1bd47df47ff8dd648a42c8440f87721b2442587c3108a1dec423804b02a620ac31e811b06da1b04350861b2a9e0cd42078e5b0a0e35b40a88f528c7b4e7c27c8e350ace18f429f8373097e07ca207c40f17ce2af45fb943d166d1c666288be718cd18f671a8f1d06e648a222cc565076b116444d41539056046c36086c902a60ed431e947506190ed60a986c91056046c02586c1076a18f631e8718876b0ba435e83b5141118f642586ff108a207c35087ff114a18f41e9809314d652d498648a5909a201c423899717ce33ec6338d3f14c5054e415804b1dba0db46119487144e14740a947ff8c7a436410184e714d61ffca4384cf1ac11c66a6d86a10d92521c38c88448c7b1b545279486881f103c55c43b5876a386c31e47199776291a31ec3350b8518b634c8fbd0a11170e34c8e828a1b537457d80e0889307ec1ab8a58888f16744dd82b90451104e9cf894713110c36568930c84530bac11442b98d7e0e541469151044a035428641739d121a64224850882370d9c02540e183f6398c452404b809605cc07082b9013a2e5c08d8ba7290d046e025817301c20ae404e8b97061a28d41e989d7290e4c34654811b171a153c5c942b9809605cc070806d06ae392c8ac81fb05722b7ca438413088e170c46281272a0206dc28484630579170e5c6854b1721111e0fd83570b860f74283850329ae54fc889931327923704373869e88272c342a58b10857305cc1b0806c82e703840258d3b019a0ae40b983d30772191c350915908261b6422386c90db21b0435088450ef620249188ba7024e3ca2223cb09161a2c4c64f82cf0a9e4c52209c6c9171a111c5c94173819a37241aa862d02e50c365868b0716262c3c36c953a857303341e6859f1b92191c07091590e3241bc65486c310961bfc18691410572273432786650cc619bc0f984c70c790c3632386e122b2159c27c841284e31b5c36c8b908097012c13880e1061a22d4356809d184645ec9d348b581c20c340258271013a1ab46b186c3274e21143bd88b5261a049c9d88dfe916b1b04a3a417387ba0f3401a850702e6535a025c6ad0d8621143bd80e1116a01b465581fb06ae1b049d881272a7e06dc025932b066236fa655c6ad116a2b7c1388cab012514ae6d9813d0a5532ae6fc922095bf038445a806d0d820aca45ac6c115bd18b62cf88b489bb09e4022441391ba3bcc0d2864f1af509c63168270861b03341e98caa85670c342b384dc84e3104c159809304e22d5ca6f91a50e622d6c4f4c3d313ad09c620982b3012627a41e989d729c209c24f4d4e113d10ace070806d06ae1b040fd851d066201a415982d901e6398c0dc836129ba0c360fd8f1d1d020c32209c6ad0d8603341e986c115be139c69d9087082627a256fcd3b019a0f4c30d86470e312a8e32391588827) (ReplayFast.packedGroup 6 0x19248d688cf2a96131c07a866f0c9e3dbc4b286410ade0a120c6c017045e01b410284350d5a1b0c422879109963a749d3854d164a2cdc0c6895089971ab436188450f2244f426585510ed62c9a265d12d116110d611786ad002e3ee44f9422f937e005c036820516120b3c117843516221b5c3d5422f93de44f41178b130db6079c2078380845f44f4a5f822e89571f0ca5f443593de153458843bb8cba44ea1c1d1ad119e13848284017937e0d84a5f8383002e0eec21a42ad855a4bca21ac6d5274e1b0c9a89481108a0ee427c881f0a124bcc21d87ca87771b541dd898108690eee14089f0845f27bc4c08b12802f26fc1b08383297e1b0c422881f104a212c37f85b1040a147403a93510776165c8a68049077215d436a84670d464e9c2c984ab0a9a15545928b6111ca132c14087cd045e4bcc27b80168aab13e4986917311b912ae40f85970d4627c44fc82810f9a13d431392f3095615522c9c9ef160e15341408b1125e6159c4af4383937e0e0c10280930c924c0410294bf0d862114407859329021c922c9c4f908aa1d5c4a283b9005e164c2da4383937e024c10286492602406c3648845227a44341c1865d0d763a5c6a98dcb0842460a1c1ce9d297e4e9c3e7854d16c22dc428e86c10b6201d41fe861507ce0e0c87e47cf9d3a1a8c4f889ef13f628044fc82e723291f0e11c88d08e4b1a8c404891f04723a7238eca0f0aa2152450644478c9e09e499c44138c924c02102c205008e08ac4664205840a517c023822b11410816023822b082608144504413808e08aca05871d11411036a2f93a6840b23044924047809608140238a4b081a331c0638c4d03ce35b2206c0470096104c64588850819104e0258047040a2d644d38a4a881b012c023820514962d643928bc0840b012c0638047081a518410284470d561b0c42586ff0f86104c0258047081a518444947c39712299a223c04b008e031c2069461040a29542078ce303ce492c5734205945a316463586ab12321b0c36b8845109a318c3e788071ed613e44ca8204881b1034023804b088e221464544478096011c462840d088e348c3e148858d7a23d23e1c9a716c9111e52a86ab274e1b641b68a20881b10343e18129088d1f0e20685530096011c4628dd7162a012c02393a90d86103c36b884b122a2dba206c04b008e23146eb89ff14aa248c645888514de1b0c223884b024e1f0c28e930d00ea0ee42064923808e012c5088dd7008e012c9d486c3081e1b5c4258a5f122b1bfc75548c5918a031c025804718b21aac67686bd11ea3e9463148c58096031c0238a2d16761c945d24447808e012c73b8de51f35104e0f3841282d70dd435e91d10dd615ac4c14047937e031c023816b166627dca2f8b5703ce0dfc207c6a10f3e1e848c4880882d705ac1b6804702d6103c4c289df0d7a23d422386d91bd2521a223ca1b290e1b5c606440f96421b6435e88f516a6249448c4047808e152c0b586bd018e103c4df945e881f23d4155840f0d85011e4df8d37018e012c0b588b1077e01d445080470d7a0ba428e8923088e24f446286d7274e08d448a48c596da0b3c462493d966a2cdc8cc8b38888f248c1dc8a09261a111c2d281271daa31f47248f650532067a491c6a113e627f416784d11d5e539a38cc5a52055011e0b58047130a1af438c945f124a23d664084599d722822023c9bf08b21a8447a86d9008e517c36e87a713aa3cfc5444047924622c4023892511821c72491c04b077e147403a49158d562a1247ac9f10aa644d2462c1e709a24a0a22cc0c708b226144f98b1d0aa61b649d388b58d562cd222cc0c7154e1b64765948682d722d4462898502d6517c49288c108b1231638c88b4901b149c8af416b916a26140b5945f124a230428e880c82d722d445883bf11422614025807502d64ea428e88c482d7012c0b548b5916a26fc54148b5937e031c02588b50aa6275245aca7f11620efc3608a7b00ea4ea428e88b4918b031c3608447116b080c1978ed51ab5111e59c844713e522ce7e6884c91631a8457086810cfe4e2a22cc04b0d82031c0368b5b124a011c27c84590772147428483ff00ea18541978e46901b152c2a980c700961b0403a8615077e011c5098a610ace1f4c52b832f2656203244ed30d1839224e53389a716ed1eb611c889c8e3b2d6c2a98a008d0f3b3452345698b4a34621f2c5491bd50eae1eb8bb284ab2f843d641ff8d7e07fa114c6a3179508461bc8b82836b393c98540c786ce031a0b8c4bf1135031e0258211056606d402582110566012c108817104aa1b04331865d0cca0d8406386e90a520eac1f2833104510f9655085690f1e1b0c9dd8845024e1e44512815d0f2e0cf455843ab866235f212ac04b04220acc12a81b580960844360836906c206d419883ab1126413430e43ab80961b0430b82291b0a45ec55093a68453201430b822923ca0f920dac361018e0dac07086871b8215ac19883ab03691a1e07a931308920074a6e42558096084412a82b38c9a456212ac04b042205c41ab86c105660da41b080c706623ce438e86e70ade24f40fb83971efa03cc0dc853b04aa1a1c30b90ba8d0f26b434342298c2e08a238ecf390d820cc4025821105663f2c3758617100a1a54839909b22163f24884853f1b7a23c487e871d0a2232dca708ae88ad3)))) (q (q (ReplayFast.packedGroup 6 0x8dc5ce8773237a2044698868d1b59281e5658a8d18720d9c5468c39140e01d435d8e010dd61304547c3610189281e5d68b45049601d44a68c93140e44fa546c2d106f201d44a68c9300da32445a28a6b14df0db45ff4a6b84665054954943c94cf253403a4a59859e0b345604a4f8e7a47fa525c01b229d2926187832e92bf0cc456b91d912bd24166de81eb0aab1554722823316750846482821103ca31b21c7c38f1ee5291e04e828c9477228c2844a37821601b2516ce551cb214bc6f84a278dae4522512cd0517b6093457a4a13813a53ba507c567099520f671f883c888f1eac22391489403192c799426b84d609a4729916921990316062919293f31a949b149f798923d9a468c49f19ce17f21bbc0c1017e0dda16cc5f126ad09ee81c827b05b21872433cf670b0708ac34842d984f60b644338aa906c2160a433c27b15022b5c2ce86c9108a1dec917822b10a73d9c025427b8136147c13d4583956e4b2c262c2cf204909ee13d8ace85b3186c81c427b84f60b6481d8075129a2b4c1ff8867206201142f09377202d0b66365827b0dd6035406184b7206a0b64692427b84f612fc26290371136234213dc6e90c9e40dc4688075258a183433585830b3e191c564827b22b20c2a24fc49f08d2214a4f8c145028e007405f917693df162c0e6854093d70b341678aba93cf0b2c8eb49bb8cba1bda4dcc08323de03049e8499781aa49d24cacfe12615262692f88c893073f8422e497ba6f23f4a185c30b156d25ae7918e0d029a3e121f1c3ff07fa030c1f149658c660ff24afcedb1b46102476f495d92f61d4a4a3cebf26ae1baa0a9c153128b0f5c3a6493d80e6054a305c6950c15248e2629178895b424c2569098923f14146df49158d4a51ca480c60d0da523968aa93bc91a32b2c2ac8acc918b088c19348b7949228ea454c61327d1224e7828fe488970fdc22547618d7a16fc3b0488791e210f48f58492910b138478e487f8dae15649a9483d8c96167c066845511a52096361884b0dfe058a3e7c45512891f3602a90608f7313e43dc47c387ae18c23dcd45311751eae9bf94e28ebf16fc3164251842e09422f9c75f0a110e3e2d28e090be5091e123838f289d1dae3528a8a8ec30f7428183cd11151d5e351887e8e4b19746a9436386c647da343c235146d19568f694c88c83445427345778c8215e42bb90108c83404c2be907e8bdb17b44ae400380061ee414c8f3c8c670a44501462785222f82231cfe108c5188e36f83968acb04bc7af8508889b15942268d828c2b343c2a78cd487ab04bc1ea460b8d321a744e243b7a61a04bc0968653076d16ee11c85ba8c03131c9f243f9a3060fe424c44ab89f612aa2b1cecd0ac516ce30586010d461fd4409860b264208e42d98b5f12022d42305c6a323163e545c24601995e0efc66a45bb8d46485a046c455235a233c883801f0119164e0c4924e8ac71a1c1f290dc8aab16c47a644f79dc24a4c07d849a89c30dd48f944ab8796094c2298e28845f1dec3c8822e8893029c797443588a600d20bac64909f238fc22a912311c227240ba86530ac61b8c71d43c189c24782105c60b0842180a0eac56f2aa901fe27b807e8217112400b91591bf6042c0fd877d099622dc0e3c56d01c1042e00b855503ee11246fd807b20520d5c80d90c507160da40f891590d82051c0e386bb1d5214346ef86090dd6308c26084ab02163a7c24a410b8d761b24422801708ce1b0405381ad03461244745850900221804279852504160c0420188870b76042c2c941c7802e11241ab901b1bf615543648845103e203c0f8814703ee01ec814849d049243141c583690d82149420183cf09b20f0434a86e70a1204b40d081ad0b2610d40ea81c7092a242c024843b0c4a4bcc04f8655086e18547c08d951151185614990d11ff639021e0c0170aaa07c422483691bf601ec360852509b20f3c0fb90290c1212542aa801703460f02304c28322850f0600b84491bf60d5c80d855503ee01ec81494ff184632a4364884d0e0221140f88147071607848ac84670d82029c0d684910912142400884f30a4a082c20186090dd2130c1e085930ec2042a1e0c3c11df5182600b85550d8211240d691590922149420180a71bf601ec008820b0a1213cc24483572036308c0fb902903e2377c65486c9108a051c12490c50716119c37584c10b76164c4aa810b086e221a085c6c9108a207c40786a30b2e452c4858825107a012408591af073a0e6c87b45bb9ef63d0a2aac449002e0d5c80d8dfb06d6155436488450f220da403d86c106620e5c16c80a5236e06f40ae9539024e04b4097843506060b7c11a8a99067a4eec53e4555802e11241ab86c9108a203c6fd901b0b764c8442285930ca215547c545bb90861e144228797162e2d9c4838b2a8b271e5c0494555903e1e5c149931d0125071e0e390071ee1071e0e381c91f8d14362b78667122513de07d91e089974e8c6e08d4d09b640a2224c5b1031910d6364914b108a024c40786090b76049c1dc930d0c6508be9188bdf123507660ec8bea840b1434224418d8482031a00bc9bf045e1ab400b86c3109e1e9c102806d031a10d426584f70a9a0df459b44f78d5a1b0c42286a310121b5c7dc8b368997212c37f8845101e192489e84551d2e0a141dc944b0c4615445bc428588aa) (q (ReplayFast.packedGroup 6 0x22240a8925d1e691fb605f8e270fda405a43ac0fb1c4e03fc80b8821817e1fb60a887cf9112464479a47ad8a0e3cd23add0171c4e22240a8875b1e691c9e6e191da855b08cc422884f0ef60ab2339c2cd046a0d0230ac8751b5116e6a0a93ab0ee516ce1668235128514d671f809c86a30bc41ac42f984824b2c83542ad85f60b2c3d38769055909ce11982cb105e20c441c877b0eca1e9c13942ad84ee054492541c18f3e20bc97a405f806225bc986845c804f070453b80271866017c63c8cf306da2e147808bec83832e140e083511a2507060138c330382027402f81c11a1e31e416782f9055a0114327853519aa1344a8886728a6b009c6678c3285f307046878027186618542a48e3f1a090ab613c805f18f20b3c0e08d0f055a33542689512855b2e14352805f18f2009c61982cf0b3e38fc7b38d050456289a0e0cb8500be31e435282ad05f234149a4802718661b540e08d1686a3009c619805f18f23cec1678f0d06da2fb217cc2ad0dae1a9402f934918f10ab60138c3305f20ab466a42f9804e30cc1aa901b160d0bbe19a860a855b152c4538d04804f2e1402f8c79004e344c79d922f0ef61e7c65a4027804e2c545c24027970a017c63c82cf055a335430a854b1a0a159c27c854102ba009a156c05f066e192c0df805f18f20b3c1eb8b85139e18b47b3822b245e1dfc3ba86ff054244e404b84c71f69043e27c87ce80bf1c9c53b836717da017c66a80a1170a0ae4581405f80be1c9c53b8d0f06ce2fb40878d13055a1b6436a8c330826345a156cb850d4615443f991bd2765043e02f872714ee343c2a8836717da192c5c293010d4a2d64619405f80be345c0878d1306ce2fb45c28cf305de34141568b5a85df1acc27a888280bf0d9c5f68b850e4e017c5868d0480bf1c9c53b8b8506ce2fb402f8cd50142451c17785b91865017e1778c33021e344c79d836717da2e14170872714ee0be4682816106a2524402f4351825229da17ccb850e4e0d9c5868bec80bf153417c87790f021fa43a38535033a017c21d8097213d0bbe1a982ef20363352177cb850e4e29dc094872714ee2e141b38bed05c2043c6898f3b0142154c233835305f21dfc3c087750e8e374c0ce827902ba0d4434e82ef0162091c28e87ad0b65043e0879301104234143938a770a9a0d9c5f68b85186605843f6949b19a91fb64108d050e4e29dc3f68d1719e615345958b848fdb2084682836717da2e143938a770fda30cc0b08db3168a1e4a15cc9a104661dfc3ba82b8821f20846828cf306ce2fb45c282e10e4e29dc323864b1a2e33540878b5a90431c9c1b38bed170a2084586ca7709f244f446e8cd5228e0574a4d4821970a1c9c53b836717da20846198cf327661de43c289069043345c3f6c6d5170a1a94393836717da0d4c959914716a51c9e5c287270fda1de491292591a2e2c1caa18c328fdb2c34689836727222fb2393c7ed19e6344c1b38bed05c24e4439387788fdb33541b38bed05c220840fd83571546345c5b287930fda550c6198b89024e0bdc3bc878519e60d9c5f682e1238d2e260db819919e605749cb8d0497071a943f94b6586ce2d145f6482190422d6e1b08c3290432e1435288210c2a0d9c5f68b598db22d4e3f98b45a37a2684581482190422d141b38bed170a1a945658d131e764e44348878318661b7471f86d71a092d164108d17170a1a941b38bed0daa1fcc8de8acb2722344a410cd0f139e152468281751a1e1524682836717da345c04e8c33055a2b2c68942ad85022e1417084f90b2e3cec6ea879310420ab46d94223a462088caa14b3b8ab2152442b888d0fe20784a994b15962a1a42595c3d714ee033405a822b1a0a48bc0b084f50ef23d143f48b2184f246fc29a4b1784662e7258ac23316052c365c283572036345c6678c3305c6550c3c991bd1a622c0a583cccf16f6344a57dc6a5271111fe23f851f09cd2b9e571823316bd049634c869b024921ee17e813d0da2100c43d83e323d60ff421e8031028a379a43dc87b217a48e447d90491ec60544736487b8da23f720c1d11303051cbe1678b388b0f07942a8858680071cbc001887a95c3007c95d4adf9f2e3ebc1498fba84fb07dc06b422d845a09f256ec23915a12b4e17182e714f52b461168b0095831a845604acb86ae4aca1edc3db019a3622560c6dd282e4e9a3f7c7ef24612a66115863092031adc48042bf8b3a183435b8d0d1b5e035415f91931efd2696323809c86872d141a18c39134a0d9c5d64755825207943aa49a5934a323c5658a6f859a093469a89a0940f0b2c535434386862b2a3cdc1e31c790d0e50383431922269464786510b361e6c1b68bac940f2a641a1cacb0686329ca5d882f0ef626849178a6f17590d0e5038c8d0c8e193c0228279059e0dec3cf86e10f220d0c7628bfe940f16c403a49a5934a01d21a3c797068d0d768b3835d29c526965a289a506da281c32e8a9999222ffc5658a8d859a29aa4d2cacb151a26946498a9918722d141668a070cba3244535836117fd2a6635b837923712696503864f134a459c5654a8d940e193c3068acb192626948b34a0794ce324c5a28a07137e3232503cb45140e191c0228279151a1afc37b8acb049608cc1668b9d28d21d943b94a8d968a2eb454688450ef626845654a8d94ce324c89f8bac9023) (ReplayFast.packedGroup 6 0x3c43ad40618836002402b8187024202fc0be834f00cd015e43a909700c642642518009144e036407c8ec900f2405c07b80fd1c4e42240a4811d1f32018408880571fe9018603080870e76481438580b9058a132208ec11d25a905260319099001207240e58ff51f320c7c995407981f23b2443a909700c642642518009144e03640f0857b1a523e6409a909102963cd403c8888826b11dc9228e20822f222408e814281f3002469480f101de2222031c875212e018c07c90890cda1ba484e4079885a243a031c7ed017e03040618fe91d9203dc71380bb1fd64224004869b0d2e1a7400c8f99029a162c79a9197022e0a6414a9059210a086c3ce919f051213fc509405780121a6c34b869d01820a547a0908480a3389c0a687ac804705fc7fa400980ae3b2400480f92112250c84d400980ae3b2401190930012289c06180c10176389c02890171fd6018c84d80e3026a01e48484135845602ec06180c1202e3fac8448875212e00dc513839b026a1c4c90d87af0e3e059c1e1866d0d5e165498f9320826b02ec06180c11fd642242c5803701b2028c14a8187210a080c1b091a681c74224045c29920b101e621585cd00e9018e00480bb0186030402890171fd6422423380571d9221d484b800908da425429c866d213a266c909405183c2014202bc00901de03c4028d0171106389a011c0090186426c21085f51d7d002606180090046424c84d842105b20ffc661918e804742640119095017e03040618875212e15ec80b8fe91d9203f48448299052a416484288f700ad008e43a90970af6405c07e9089017e03040618fe91d9203dc71384a3073e21d484b846d144e030414c829520b242143ea861f088a1f2438582cd0991002643a90972132128c51380092126008c7648051202e03dc07e8e27211200dc031909508da10941628e5e80c703dc713803701fa42240318875212e128c51380791cbe48b414a88a680f303f48448875212e038c033c29521090146031808700ce21d484b84a3144e0364045800d0fae01e426b8e2708ce11b423b80f9212a42448448051213610bc4e7408b80c621d484b84a3144e01e471380f921120a94842808b0fb61f6490d87c7026a42541cf846d03da12a422185111fea149c7cc834d030904d6060863905321f5482c40e388ce11dc09a83a72121022e5138875212e036426b846708da426c071909480f301c40f0882080c74274031841a80cb149c869406390ea19b484b40238012424c84c8875212e03cc84480630046015e336909c804742541cf80f1202e03cc84480ef1c4e019c43a90972132289c327802300ae4242011c4a3007a127c2348e5f0fb61f64011826f0f5e1f1c15283c30e2a2dca02bd09501e2405c0e280f3211203bc7138875212e289c06180c100ae421415288590bb619ac84d8eb7085601d202bc057212a03cc0778e2710ea425c060806500f21f5412185cd0b3101e6713922d05ae4162032c39f10ea425c2518a27018602fc06087070f6a49c41f585db0a2219ac7cc86e50c6e0062031c0f1202e0714079908900ce21d484b84a3144e036403187070e1a1c2c3da87df0116019426b866d210a0e6423381352139018e0789017038a03cc844806710ea425c2518a2701b2018c26b866d08ce426c84e80e3210a022c03c921b00c9038e09a898b0bde3f8203cc0f321120e6c84880570856273a032ca2710ea425c07990890cda427425180d909ae119c4cd80f1202e07140778e27018602fc1f5883f0a22176c7cc898b210a1fdc3fc855f0a4e0ecc22e869f00621af40a4406381e203bc0338875212e128c06c87d700f203cc84480c305520a9484e90850c72018c22f86e51fc1018e0799089054a4214154909d01de389c43a9097090e23dc848922d00c9002684c800901c64254031841ba11203f407c87ec81c721d484b84a3017e1f143ed87d90e161ebc3e3871101c6422407980fd01f23b2480b846d1b4a1f3a071ca2710ea425c15482a5213a421453b8ec90bfa42440718b030836389a2fec5fd1c42149c2978187124e3fd2581d347099129de0778e27213642745138875212e038c848803d08d201941ce8b73078609bc38a47c5944e21d484b80d909ae11b42348ec9212203cc84482a91605002643a90972132002476480ef01e603c471390890f8a19b4031909d21364254071849f21211f16713806110ea425c25180d90fae01e67338b071111018e43a90970cda42748d5909a801321d484b90990946289c06c80c3010e00247cc806303961f1453b400990ea425c84c84a301b2030c06080bb0012405c07b8ff71c4e422403080791cce2c1e70d8ff496074274071909a80f300dc5138875212e036438387d700f2135c336934708ee42740719090884b389c01b8061211221d484b84a3144e0364060846d09ae397c14a87d7245a421473391a7069a3fd2004c08710ea425c84c84a301822c0c3d4800d00c2002471380f92112109484a846d088a0a6414a861f20b21f54842442580c2389c8c1842521352c0e5138875212e03640618a778fae135c23b8b02944f426c513840305b2289c061909d14ee2c0e973909094ef21d484b840b1c4e03e43369088944f100c43a909720ee424c202954f2121273e1d3813507be42142e6829320b1250e14c91a120b1229e47b90849107))) (q (ReplayFast.packedGroup 6 0x19520b3c3e710f50526a7a85d2826b32245a18bfd0d56230a090c5a10bad04768f492511b2d045e916895e822308b4839410983fa07d41b4873d01ad041691c94e90a11040e91c94e902dd03f64ac83d712a618b207cc6eb040a1a5422b40858cba0da47e586bb010903be748804a816b20f405a40ed89c64782075c6ab0e9e4a94073c4c7087646c2071c053022a069c09840db849a000206cc59d0ba24b9c39640b995962e8c7b38059026d02162ce86472406354c49d8e09010a469c6378cc2814f017429083de8147397413690d6811724d472e40898d4a03b2043c6a504661eac23c914880e319441688f1880cf4c8440a878305ea1a243dd4049883247aa01dd2cb048201c4024803b137e019c03cc2cf059a29fa01dc555059e00ec0248071137e021a01dc079080601c402486ab29ce305425292cb066a435430b8437085610842ed8e412196433401d839b07da1efc38682351e0d01e6965861d00f1021e11a8a848093296496580490c2e01e619a90d48093296403c92cb0bb60cd486a861d0856108421884032196433486880490736059c1e287b680f3296412092cb00cd01c696582411dea08b4033c33520c9018e57e8c711a2230b45038b7c80c307cc028c2c10b0100e68ac84f90071010e3c782f680732b2c3248a0f0072010c8db815d06ae07dc05281bd024e55240608061048201441b38063051a15c4033853f277a10ec240864f00e201e45578ab3156208e42bb899280f3246c3c98795237a2074193823911c62bfa038ca8b012629f42cb8ad31b1d019e1ab81bd024e057429e932b092a3f3c0338a85214229ea033c78f05ee1de43c29225067a2a4c8e38aac80c7018c5828ab5045a2a4455288c51b65018e51b8a8b1cee2a7a030c36700af099435d908a80a3192402180c1236e02940fb95490ae20754565805102023df424a84510a7a015c9de88e50712026c50a83a120f5015e1b382c30c922b2c1c48e7f0c2e244c327932b278608b451b886480a3010c1ab81f7014a15c4565839706ce01447cf852106610146060954911d6040c26c876e808755240ea9028808320bca7140399e2e2e1a01bd02b2115008e8be8622801b163427440098a4e1192003c52722b9000600390970082002480b8001000e425c2c7800d1d820802006c009202e001c84b858f00463b240068e27006e036c0008187008613bc27380d5093a12d425984b908ce424c84a80a3073e1c3c3d484450c3e291c3cc4023800e425c0049017004600e4053805122fe389a028c007212e00e42478009202e008c0d68f35029a3e640678b5c807300e4003909709ce010e0039097008310c484d40398012405c003858f212d008e00390970012405c00080230b1e0802011d2a11c4e002480b81cf00823e62003c039000e002480b804300461bec0288e268047001c95080232126002480b81cf1f32074c84c8511098e41dc28e834280a347c48308f35003a05340a18f988087001c9508009202e000401c8201039e3e640038e27008305340204039800e002480b8001035a3cd40218e27029a3e640e78039040e01440a3860b0a1101460678001124100e60038009202e06c400086e1007224848484039800e002480b81a31fea06b479a80431c4e162c84c81c90aea05347cc81cf0072008c263907702120224849805100ae425429788d080af002480b800703621b8402181ad034612248e990c5245901461cd80e7094213b472f88bf054611a49438fe9212a12fc32c909c80874a840034023800e4a840038009202e008c020d1f11e69008e71380232122002480b814d1f32073c08e92d500620104210909a8083051c305840b07fa3f6403a4023800e002480b91f11e6a05347cc81cf023a105c0a3860b23d6463c84d40078082001c7cc802300a24242020c02321220004488400780823b2400490170002073c92b81470286386c79a8029020a3fd40c7805700c214942c59099000e425402192e280c3147c71c405780464244215909a80870ad425f90de80833b24844808b1d92008c848908900ba0a5492890848047000401184030816020c713402380460024862901680473b2484480410f5e00348448ec90046010623b87c9053219b414a9059213a421410c88f705760a2c84a861f1fdd008e8448e2708ee010c3858b032842424c210866d05b24272006d09b00024f4a004c0010012389c0068f990296482c79a400d9c3600247138001001a45c477790911fea3cd40c4925b2132008c20184330846425c25680eb0af604d49508ec880470004041400d8012389c00088288013002403881e102a23cd4444811311ce0512004c07103c222240ed81168003000407c8ec88003018c84c8009202e21d484b857b0946289c06c808700c2135c3ec87d70fba1c443a8802303de028c0008041006e003482c8e2723460b1c844402380ce3cd4004901700ae02fc0c3818b0045018643a909708ee0184848406790ea425c03190990012405c2bd84a3144e036401f8191026a424403092450145018602b8875212e030c233846d21a64252004c0611e6a03dc7138009029a04747cc406180120184033821b047d019e05f80c101863fa476480fd01c5018607e9089017e03040618fe91d920164045405780c6149c3e98057030e002405f812102fa0ba40308ec901de) (q (ReplayFast.packedGroup 6 0x4e9439e806127fe37cc02f856701f201bc2708483002501be07c80511be6159c7e586bb132901362b3889b00a201342ce85670a3e1d9c3348fcb0e7a1aec02f93a50a0e01bc6f98b4f16d202ac270837506da245c4ca92fd1f863544524831d1a7a1b842e58853245a3bd481f8ad681570144068806f80a201342ce86bb08b101362b3811900a21d9c037850701f2035c75c8131009a13e405585fa81af03e4037805101a337cc27c80ab80a21d9c33485671f961aec02f93a511ba075c77583ef1e2e107a037c56700a23f2c3b3866906ea4e941b6806f07de1cf448b8d511c5501be2b38f1d1f6e1f4a028c51f00de3c7407880ab00be4e9406883750d7a22140288c8101ae03ec27c8a091dda29246df40d180de3c74055856701a2147405f889b12c64c32068c05f065e01bc78e80f101564e9406880d701f644946df40d181a202ac0378f1d0ace01443328695022f14fc183850881a3159c02f93bd0076159c71a805f0b021a5446e93290a7e01bc78e80f10156011406840f18ace12cc25c8536815713e4078820d01563ae408b86b50d3d045e08b80f10ace14fc31780ab00be083408c81310a1e00ea08bc56700be03c49de8e350b021a5446e9329008a00ea078c0ab00de3c7408b84db01e21a5446e89a903ae0d1498d4117815601bc78e81170b0212e407841179e3a159c34a841f0a7d03c6028866b0b0102ae0378f1d00be159c0558695127e14fc46e84b3035226a428e86e51da213aa055c06f0ace01442c084f90a7e23740d487ff0c5e1b82037d3a50ace01bc05581f9034223742a1869500a2182403040ab8ace02ac34a853f11e21a4c03780f10a3e484402f858f065e141c28e81a310d63f54429834317722d445218f01188902ae037805f00a21604055850711ea062433540f18ace01bc1ba836d26361f4a037c06f1c6a1af49d280f102e20182078c06f06da3ae435e9137041a282203ecc8717fa2a345a1406f80de147c02f803a80df017c86185671136159c037805f0b021a5446e9329008a01f4068d201261901f606a80ab02ee070a037c1e1274a12fc03e81f30cd6116c200806f01fe03dc078851f227a193c02f832f01a2012c0d5805f0a3a186c9a5900f0615034689e805f065e147413291bb12bd01be9d2806e80fb12fc06080510d2a237433280d11c0e017ca2e92b280bf4e9403e901d00fa159c1b08f1d022e067c2c088a50d2a0dac294853f02fa4c6c6a684e5005e05fc993804500bd067e0cf81170ace353437288f4833f01f429441179e3a01f42b383670a5204040348117277a0cc208bc0f900fa159c2948d4d19020d9c1b086e522b22824317819e81f3159c44d407d8ace0d8406a80c301a601f478e84b309b612e407c8d8280fb143406980c301aa159c1b3836103f611346c180af096612ec98486090d2a27bc1c5838d005e0074131851d00fa4bac023811683db412482184071c21067e6f0845e82e315bc0b840e78a4214740738cfd16ea067c0f281eb14ca31a41ab81ed29322b2c0f741ed8a42039c28e8cfd033e07ac634852116ea07b4348820786c230920f6c52120bd067e29080e716ea147467e819f198a05544c688010d1247043bd82f5045608e43b68d00833f14840738b7519c214740cf81ed0ef61e7c1bf8c6915960d5c0f7cb871a02406c61285af1a0d07b62908b75265a48bc9b28c2506da2f6a0cfcb7519fa523c53281290336528c5ed819f03da1a2486d82f706b61dec8f38c6883db2dd45e2836718d1072e3bd879f24962bd2073c0e70dae148428e81ef039607b4638837f0f3e090c40441ed8dae152444688090ab21e7c1bf8c5e8397148428e80e703de1b5c0e5948f10121fcc40091bd03da4ecc1b38be304de2f4a0e5c5210a3a039c0f786d70512072c10394988397148428e87f3237a072c13642898a42147407381ef0dae15241b3826f17a61fcc4c691bd19764e445658cee84df152492341ef8dae07ba073c6d70a4214740738b7d16d607940f58559140a2d041ab826f16be2e1c565901b165e2e0404985b3152109be9a98b7c81cf09bc0f5854903ca078436b85210a3a0a247eb84f50ab221fc52880e71d410a26290828906aa0a2c1b085490dae317c3f9941316750a2e28e809d0a4208ac3b6822c8513152436b85210fe646f4144828b04560cc456e83d3052a4e6c081862d0baa10dc6df8127246246745cc42958dbe0d5c2eb89670c590a2e2a486d70fe646f49b2828b06ae2ea2145c5490dae1fcc8de936517a62e644568b3a851314841b38bfb287a2b1a137c6d70a42147412187f3237a072c5f1836d185a50f457e426d86ce2f8a121c51d0a425264a478207970e14742909499079e523c4e08207292a03f43168acb0c9610c47b38ef518e2522419a92eb045608fc10d82171e1a239c5f142078a42147461682e319d213d436b82390452009c35d82071a2219241dd84210e49081e11c82810b2e48bc7a2877f0a5a3fe20f7cb7d23ba2daa0f6ca6d1196296a0eacbc5033d072e170851d0a4234c457e41c9a98a530a0e2c81d107506d628e8521079e0e0c6bb40e78dae25b407391f483631b5ca43418f87a6063a0d3c4c12149068e27c8541261a514c88e418f8c1e24b20c5c0ed02d5062646784f9261a038c4704185905a541a0bfc1b51f5505be34a869d09fa) (ReplayFast.packedGroup 6 0xca45898da71c2a093403b8e1284a7100c06c80411cfe186432385d71b36090e8228e18847b0b3406c8b79016a2df482b824d162608c6194906481b3010405a8b7d1e4a036439780b516fa4b2c6de82411e561cbc9658dbd048241aa06cc0b516fa08c419480d8846302d45be8a89120228546de824116920b3403b90651c2a386206ccb1316c604f45448041016a2df416686d101b236f41208f9720d649a40a340d98da21adc323870901b107a61408fac81d31adc3068bc30ba90106118809d03d22ce41a98041016a2df40748a89059a024c36a8671105e203c4e88b770a424acc3068b4916ae139ca2f84cf1b163ff2118c041016a2df40f48b3915120b3404980f9050216cc5bb860d120209241c490ae808303a4544809316f208c407c865b103e0102118ca8916f207a459c80e901260d6c5899507103220c4a7141e981d22a24049823116f2166c7ce88311032352c0f48b128463024c0748a8911722ddc05a8b7d0c1a0de496582cd12d214845ab84e71692133c87440e99512024c05a8b7d0c9e19445bc894d16ee16cc07c89d106c220540748b3883d3024c781836d01f1067e2018077169638c20c9ca89059616c45448dbd068102d60c98b79033e08c40f489fd03262de435486a10d8621144238771047a02d45ab804b014208aca5b82a0816b0f5c05a423d96da520436b87f28463064c5bc86a9012608c459c8f150d8508c6118864b0126064c5bc8d4305024c0407c423181261b540f4819316f21aa420641e983262de40cf819316f21aa40f4859f0c8e214c8ac822b1672089e361884510961dc4106c6ff03f344bc23c94ba83d3064c5bc8093013a420c07c419f833e2dda0c9c19316ee07a40858b390dfa2c4a0f4c6c1032606561b3803a8327065404281e91626064c3238d1b04f207e49d4822b0dae012c64c8b6c810b0d8404241f996261ab459c912f1e6e1b0a0f4c19306ce2ce4544840f2469064e0ca86471a3609e435d859d03f2214c8ac822b0325065635d859d012636e40ca809d01f20a041068853045607a40c9cb39225e1dcc4238192841b1a849d38683044d065635d819503f31674a4081ef8f72214a0f4cacb0f7251da0cac0930daa06520d5c65d04a5064e0c986c2833f36f4a05419787ce2d8a0cad3a703271aac5b141918b3e191c01083dd185e03348d388d301aa11720bfc6a510ad05c60b88239059e0a84352817f05f606440cb927282ff1e0c3bd86dd0f3e06541bf417184721a943b987770eea46f43d182fb05ea0dfc34481930db9056e14188ef12450466a55930c822f0c544b940f1859e2ada06bcead245d034616682331d5a34c2030caaf00d6034461380f100c230b2068caaf164e01ac06b8c2d00de034461440f9955e03e408c8c2681f3013407c806b022e2c9a08cc04d01e203e62908c2c81e301ac5c98879164d01ae0358c2d0a420132035cb270d8204645fc80f101f201ac60b86ab0d8621143bd82fb045605c409dcf67066a0aba035c0f1164e01ac61394b1009501ae0788b2711d208f41188c0f130a03e47cd8dcd29f213e4096812f009a100c49989371272305c35586c727762114425884d109e1a3416f82e5101e1bfc38087a70b6a1bc40f483bd08ea30a437988bf0cde19d40ab815b0cae04ec03540f9964e3e6c60b86ab0d864eec422868d101e1dec17d822b01f253e4025930d12c2309a07cc07301f103c60bf812701f2305c35586c3108a1dc442380f1155d05fe5938129143d04665938119143e04a407c804d07a62c9c60b86ab0d862114425877b0dfe0bec11589e901de214c0638c2902a630ac2de816282e326fc6134119955e2c9c60b86c7108a211c40787710232049c0788c271b5a08dc85340f1809a24e41e9862d113a214c11580f08233013460b86c7108a1dec5578b2712723d6c61383d30c5a3bf4429411781ae2aba07dc6d11e9d0136026852481e31a845f38c0f0c960f5c16686011a3d013607d8bf9155e300c0788c1700ee01342ce860d133a25645c98c0f09ce04f42678e7b13e23f92026cb2718062abc03b8c1701e230a402683e727d20ca408b900d1ca5045e70a8f57009e243c180918081f7045c07d8aaf17260de4078806f185209341688c03181e133c33a88310eca01dc13a4117955e0b4460180f10d72305c03b80fb181e133c33a88310eca1f0413a841104960f841f39021185103ee6018aaf00ee0b44078864b07ae03ec08b8ee112062d2a08bce410da2393207dc379259503e661389bf164d03c65938c27180608e43cb87632a622aba055c23705a209dc6dd876280c302ac03040d78d82035c6148b930b3a28bc42940d7985a03c408580d7184d03c66168b93049a176c196806d2556000411b918d184d035e6168b930bb64714517882a81a32e4c12685db01a230b419891c5231a0002068c5db0a42300c026cc291726305c0b3804c815701bc6138bf9172652e4593406f8c1a5422030cc29164e40f4a14404da07a2e4c60b813d1e72471c3c3878b101e1f9c0268c1701364ef42908c0305b23f041f38c29120225242358c26809b2e4c60b86b30aae148428d851718061a2c1f38c291202309c6d68aae8027159c02f804d002601443e9889b261a4d7c1a2835880a3004c46080508027013402885671f9637cc009869d022d004e02680510d76))))) (q (q (q (ReplayFast.packedGroup 6 0x214a14bc099054e0a5c83244598c2e280430d4457942e29bc4f6445597b629bc57a43eb808240f41f544518d7a1ad4198444d848241ca225c027144a065c2ac8bd301b62baa223d22f171e036c55644459402012a221c0131a1510d60f28d59117907660fd80dd03b203820c1c1fb06ae1a5434e846303061bd41b082bc830713f40fd83570a0a06dc1b081828693134406683b9113e0d249c740b78b4a02da217c2cd088d10ae5af80a1140910967178fd088430e2c101441f9eea06ce4928d368353137c28f850507ae162432584e309b61b840d981a901fa068c2fb41a98c960f5c24c80590c3647a495e805912a604b40d492510f3a15742f7804488371af434f4179825a05e47b0803488331b5440442c1810a20aa142c10b047716c40d8c6c1007502364df82850d922114425884f101e207c37f87a7011a06c497a82850a92153c20c86c111ae2dfc59b853502ea2c7404982c10502242c11d91311bb106c61428419290e1b5c0d88235895e2cda0d8c285290e1b5404988b107721b244228e9b011a212c37f84190b6206c411a88d7163a2ccc27f893f0cf601d427c930d07aa04b40bc8d5c846b12bc14241b19c7e46b4ab28b1c811b0a14364884f0f4e2134403884b0dfe106411a89f303624bd4458948711420ee436a822b0126023402341b1a90206c44fd441986ce042a142c9bf008108d64df841b046a106445883b9083d023675e8699050a023220fc22b0832061c0238041083e2a1c36b89191509107e27c94870d921b544268093100e3af220dc9bf114210662a8804088233d0c7d8814d1c81006e00d8e8c868b36ac42d40bd868a010202dc05b28e202f422a87ca881b431c4b540178666080c81c90eb002e3b62200d17504ad0fee04a843487db18fc747864287d70bd402043e180823b540f289f287bf36f40f28214878b106404043bd8dae1bb2117c907045e1e1a175c2eb27210ece26985868757172c30c43a1979e01dc1cfc2e101a10e6e24584e6873338dca714383859a3a121c0c63323250d3e351876a869b2b040494345a46203e21a0c62701510cbe36c898c864f17c404093bc863f0744911430b859a017a183d22d10d6017a172c24d177d0b5e268854f1dfe20dc403898e858f0b3c55c4269a02a407c134902c858b01dc57642c3a45e03e2160d39d01250afe165807703d609dc8e6924a836706cc82842bb83664aca15ac59311950aa6984845e854b167c42942a3a37a211c46382f4852b094c47f40e98b3a03a2104c59f12b1002e005820885171cfc39342898d564a92143c5a708950a0e34985c284f7154c6f7400d81fe003213acca90d61002e32f800a84db05e4143426b92d20eaa0f4cf69125d017e13a8ab704d62b3c1368aa90686017c03a836722b22b2c2738a971e72191c56484d1027a2b5412481e884eb2a041358acf04da2aa41a1805f00a205ec69c8a970d7201d413a8acd1a9e1ee413d854f13ee2b2213dc26d155209ac5678a810d4a4e248f342758d4a2472137c64720dd09b6028851f00be01d44d2906e81e30d54959807480bf017c1358acf13ba0d845548a8105c615440bd833880bf2774135807500be014455b80f1040609b4368894484db2b3c0f3817b1592139c2688d5f1bd903c61358acf13ba2adc0f3820304f5017e4ee822b1502017c0788acf04d7147c02840f181e216b454b40f180a20ca455b812903c60bec3bd879f01e20e0202fc05100be1ae403a809b120217342e0816f0d3e467c284405f93ba2a0454b834300a2147c0cd8ace80a3017c56b80510456012c03a405195022b5c0bd8ac100be2b242a7854b159a0144567405f84d62b5c03a805f159e09b456589dc84db05ec2a889190685017e1358a8100ea192c9808aa91596017c4ee8acd0a9a1a441eb8a9884d72b5c55b8d550d8e0d0a129d1e9057d090e58c8c4484631a943f982331eed065e7ed8be28327230c07c40d9829a3f92020c243162603645bc8041032e167c5bb86930d322a240c9833f1b7a09041268b3920ba08c430c424381b22de402081970b3e2ddc54482cd1b520d9c8ab8b38832f065c5a480b50a422df20cbc19701b22de45b183e708061cbc05a8b7d0d6a251c12186d12596438a121d2cb2199065e0cb8a88847b3ce47e0419781b2065c5a48231100a08c412580d916f20b3405a8b7d11522ddc6de8614846308c41b38b12846308c406c80db16f108c606c8b79016a2df40208329162609343398b770c26463469d8b6325d604f40a28fa2832f010405a8b7d047a08c46de8d3b0da2010411e82311b7a033469d88ed032e1d8484341978002010411e82311b7a191c06c8403019a366c69d8b79032e09aa11ec40301b22de402080b516fa09048f4864707f6094411e8eb522d6090c000824d16263c2c9f44243880608f48b58eb501b2010412091e907f6191c5bc80b516fa0ca4589824d033e173446c423d88060b3406c8b79016a2df411e83291626013c12680771c4908f620180d9008209048f483fb059a2de405a8b7d047a1ff4589423da7d217348d0903e8463100c06c82cd008202d45be824320d608f430c8231210d090e20180d9008202d45be8eb504da094c9f486190c8e03346cd8e330485094e2018eb501b22de40208b131b4e0934129905d1c66033430c426d880603645bc80b516fa) (q (ReplayFast.packedGroup 6 0x1afc3dc91590169059601281750d9221143bd859d10a608ac35f86c102ca07bc1bc8fb305f61a0c167804f25960cd49378f6482cb282431e816483df1b24422877b02ea1674429822b245e211c0f78dd125d648220f7c6a106ae2fcc5f38bf682cb1a7416f81650a1107a650d8b2c804b0d9c701802482eb0d9c360803682731cf42d28013240604e49598e0b1ecd04e632e89cd03d20c744c140c78482011a05ad39907ae2e8c19a8d892011027e325952e80ff191c03f8e0b0dc101fe11582a31062011432794bb0ce201e459686bd007a01fc3dc83d7228101fe2cf86472406372411586c10ba2186c201811923d20fb4063854d06ce51f40c589da80f30d74151864f0ee609c201ec6c1007a372403c84d329e6537c167836700fe1b641b68aa680ff134c1b394f3059e537c5d8948713b6153c2a482c702ea539201ec6bd007a134ca7986c929be0b3c42586ff0cde0d9c56286d50ca2521c56185490b3a07bca72403d807a012c0398367027501e62cf8853007b1af41158b2d0a921ee4103403780761a8403c803d00fe0104364884510961dc437f867509a620246dc803702f609e4077822b053501fe03c807f081e0dea03fc0130d422cdc36b9241116a1b0a01ec03b007a02d4009807925961b2468f8d55098e2cdc2a6854b13e62ccc19a82a707ae192c28e844900fe113c598403d80f21af42a785490d92347c427857d09a61e9c1bf80c716661ee411a40378cfe36e409c8c14804b27a43078037004a00f42ce953d0562026c86a83671de900f62ce860f006e54f448483d3087100de0c7860f004a00dc66992fd2202107488285ff082e108c87a846912022b8c9a58367259500de012860f19a6167435f86031256096c12e8037007a105483a82b1070a0e5404f403787e61674307860319a6191c6e489cd029200dc77b915e807b183c882859d0c06334c97e84170c1e440466990f5072a11a44aa890119ad009622280250c9e1674307953d07a626dc2638ee4804b183c222864f19a60fd41f985ff083a000488284030b620bf420b8423125a43d472d845f007a44041ce84690d920f0c42587b10f661bfc8fd870d004a19c2222c59d088a183c66984030b621afc8858603125624241fa83f3083a396c88284a5082e24b487a839508be00f44aa874b220109c613880448917011430e4489a1ea3d2c87e44878a9a48943f4816116424be20b8c17119de0b3c0438aea82e31a9436e87a706fe07843fa8775059e05c411c8a5b0d2227e41508c1b024e025c7744481a5661862236c6a509a634221c1c233070506160c28898873f1b44435400f801e1d4a173c39f1c2a0b9a1cfc6d121c50b9e3688e6c85ab0b3c3cb8ef0815702ac16a851f16c2081c02086a30d6a0d8474e882328ee52041ab8361164a0d9c588890705ce1e1c3c8901b29ee024a16ac0ab0a3e2cdc1038267aa3a0102055c0ab0a3e099c1b382d501561a8c572851f15da3ce41cf813d15350e7e10384d30d6a0d8428f84031f8a351476085e3277a3f1c03d89c3104615e442e42d58156081c2d8840305aa0e7c28f8f390da22a6c5768ae5027a066c2698fe50852278c5c392590492090475a8ade8853100c6a384e71fc90e7e19582d581560ca428f8267957a081c57694e508b902ae28f82370b6202ac103807708060e7c16a809b048241c41338e1885ab1b4416a439f840e134c1cf8bd485ab0904840911f1c4502ae103807706ce0db4055823717ee539406b42ad9a5635249f34235827601ca103c46d12ee031c0738c9c82db05b489740c7818e0234103846d046a014411992ab06da2eba11ac03b29ca08d402591e90556012c11586c3108a1dc414d8279185e0db4036423599a608d4115823301de121a11accd325560b5411a836d174109c613c8b16846b089c36182ad090d081e236808d046a00ec1388481009603bca728cd3090e08cc1038428890f2bcc7c58af0890309c46128c69059e4cb42dc876d1a0d09c61158271184a31a491782cf0efe16e43ba86ff03f2341a138c27108532fdc1558fb884e308ac103423588da023464e8075187630041678235045616e464d82ab044d08d6046846d193a01d416782a7085228e2063c08d08da031c64e807506c2300411a82070456012c7b3864b07ae01cc313859f0151081e1718206846b0b8c03a8acb009608ac103c2f50f06213c15586c2818f08d44bb820706ce0d8428e80c719a62b2c138822b046603bc57689e31542358c4c0427189024aac3c1871d04e1031e063822b09024aac3c18ba704e309c436e4481a45e4aac5c8420786ce2bd41668455004e02146838a6b040d08d611a8af51a020b3440882790f2e1d8ca34824b06ce2f6c51291a91a0e19746908f72846b08d434388cc846b2bbc11992ab06ce2f5a046c46d168e02345ba82350a3a0102046cb7512ee121c28e86c9108a02345b7864b15964c04a408480890f2dd45438b550a3a53840204481a7122c92236c4630a4211b461d851f00be32542408367175d120603a8b4702f6066c51c8acb18fe153c044446d8a4211b451c8b470d4a05ec6f6851f192911b62908075168e11b463f8ccf180211d61718ea700bd11b62908b470d4a05ec28f93e7192911ae094867888c714841a1445d89a60f6e0f59282833f093417e8f13033d0a9e02583db1892) (ReplayFast.packedGroup 6 0x40a2063c0430cba0e2c1b08df7071a3f2c1b48fd10212155c1b381e10072060c0fb9465018e01045af8b2f09a21b646bf91ce818f5194063810b1975031e0f090bd03223be40638f908323306c2358a5a830719741b08df71f9640a48118524818f1a94063832f1731031e35280c71319042e5e38ccd03362942063c13d09a2352204cc099052e142c76940438086031c08581830072044612081108307031c02186168217031c06540d981b239ea063c0430716220404d40438c8e033a01cc0390086042c56580c70306192c5e88853127a0f5c1a04183818e010c0858acb02934bac9308ba2818f0d9c06384130215031e02180c7058104c636b8876818f010c098859f010a042c0639185003e192c56586c1203625641eb861b026e10c4a748e1f066236fc3e6849a8263042c02180851b92167c360813112b23efc02a861b0862027a098c0430b3e031c976869e8217031c021803900960d841b3810b0c8e167c4698703023646141698c2e82170d841b3807b0262010c02580c7007205241ab81fb180a060c8c2810a8293010c01c836118460d9c025822b02920c749d34149924a4aac505411d83220472098c03906c2010c025916523d230bc61181310ac6521a098c0390086012c1b092eb06ae031ca6e86ef23a6141445d410ba2b23efc2e785c50a1247f443e40c782620524021810b0096031c01c835706c230141b589ab2626320a098c0430216012c8f480430216031c35e86bb00721b0428e8361049630bc1b5861b0302051c34a804b0a3a08ac349841f024e551c28485cf169604c2125c0430216459402541498086042c02580c703f605242e78695257e14220dac2912a01052606386bd03ea051c021810b009607ec0fe86bb0d264bac953851d02631b04198861b02923f2472d8131029a3d4a085c043018e1aec3498acb02160f5c32586c10ba2175c3e682590c35042e35e80c700864acc6d0836906d61b9c75240c780861aec0638039105647a41b09165185e4bac08586950d821494a2890c08217010c55180c78d4e031c08593a6818f1a4c0218039018e214c093822b1eea5204565947682171af435d80390dae1b546dc919b1a0629bc57940c78d761a540218039127a14241eb85cf22b2158a021c0c7008600e41b3810b2a1e1b042928dd708061b0c9d38207108651fca4185490f0a0b848e38ce28087010c1ab901b0319031e02193a3007206341b5836906c20fbc0708dc1014a30f2021c0430a3a1b24422877b108e0d8401c8403040e1a8412e8dbd05860102021c3610d4200e41b3810b00862f943618847219e06d442187e1108a01d40638a5f14aa44ac27a8c96818f1dec9d980c6836b39c43f9404386ce0d8401c810b036a1974a87864f146a010c16e824b0eb10b769d487e484971a8414088df0d024e9a021c0390216543c73886ad0d862114421877b018e1f8402141b582161aec4c8803912260d843028dd7049606d473886c3108a210c40b80c6836b433c6eb93a68087499c02187911bae04a45088a5f14e229542959486818f1a845b789ff1f122ca2021cb952766288201cc03906c2010c0c680c70aae004c36086c9108a1dec0da8d77024e02f4278821505f60b744ff41b5802606d429240398086063401c80130a0e0d32063c361018e0d7405f8501008606321aec3b50ab640a2063c043018e0acc0639159018e13e429f84850071031e02180c709f20d841b585412636004c1a6c6c11aed0d16843861b0d7626ea18ec6a10d561ab4a5f834d28e62e3a021c0130d820c74025885307ae2b2c959807317a2192c4a285a306a6049c29284370862126c364949320a2038c42280c10fa61dec1308557017a0d9c10984f1245a010c4ea431d86c21b041a2831d26190d1627c835d0ae22b2c1ab86c1068a141c4969453232222ec8f486bd02560cc47db8dc521750d76a2992bc868b514c2e585cd22b24af4986431d802651d216acb0501b62fba165c041245e018211ac23514fd093658d824d15210b1e2cf8853045631f4113427189ea121a03fc07f16cd07063cb81c12a4101fe03f8ceb04e20b5462d407f80fe09c462d8ae905960b1c6728fe70f461bfc8a98462858f2ba45b3823304e2316c1658523068601dc06880d705c230641b68bce85630d144c6427184e22d9c03f8ceb0562009c03f8ceb02161b24422877b058d01fe013807f16cd0b1e917835b18310ac611b8ae884e314841a18ae916ce0d9c1d04199a856268203fc9a304e20a6c5e786c9033221143bd8153045648bc60c807f0139054e0a9875f10a50a6e17086ad255608ac0258cb900e509c652b8271196e012c2a9822b165909c61388bcf2556083c73b427187ae295c35286c90332211467286c519e201fc06641998d9221143bd88470d821a941388b2d245e0bec60c8127127a147403f829b033233745f38cb70c3606ba14dca571746154c65b427184662ba212ec6d721c9096e352936c846b3e1c58441ef8d060bd463e4121879a04820f4c059117505d627d92b082cb052492840b586aa05dc37788d4804b0db40ba859d0d7e1b24422877b10a608ac05a82f505f60b7c0938a0902ca00945d141658d9221143bd822b245e07a205ac0b5004b00942ce88530d7e191c33091830e4902d60ba86c9108a1dec2ce885304561b040b28dd10c96))) (q (ReplayFast.packedGroup 6 0xf4203ec36700f9056661282e316ea03a457a4157824e06ba03ec207007201f40ab8d0117b62dd4170949f27225494013877f0ef2341c4099225115e0efc1b08cc5184a0c842b4415780fa00e45ba8bdb05c2299457a84550572009c0508cc519a603a4028408d8536283203ec51f0a420144046807d0a4201440ab8b11141a07940948a9b1ea20eca0abc13d0a4201440ab89fb150e079403b81590e6a202c1d941578a420144170819b13c603a603b80d0811b14840288b611792336452993b303ca04a43c0870129162b9203ec04114ba2f5409493b3027a1e0438082c502ad01d69658ef5065a3b4a02fc61b12b1017615b8db080a3014428f8051011a01745a6805f01d22cc40b1807d00ea0e8c1eb82d7168503a6074808d00ba2d34028899d00e90176046805d01d205ec1b38c4080bb05ec074807d00a201d44ce88ff0c1a16741d1894f00ba5514281902a82f7058c028807500be0b447f387a30dfe05ec3a0894c82f7058c02f82d11fce1e7c046818b180e058c352817b1b8e202451f8c850a6a1c820e6c2d11b761fec3cf882f18ee19d20c5c18b0466017a0c5c05f245e1dec3cf948502c701440748975011a328435c807d00ea0e8c47f813387ba0f347f985c681d3014403a86b500fa03a41d1872d129a3c94306872b178503a61a18133011a01f46208bb5194203a469c906f180d04ce099834300fa4564074413380a201d403e829481d302345a68bb51942066c51f408d811a05ec03a80e900be04cc59886a50616021c3d58651188504ce02f82d101d202340bd92cb269201446b986d11af103a6028807500fa45641b38f3901d21b440998945026b4afc0d7413380ea01f40288b4b001a25cc2838ae1106a1762074c5db06ce201402f808d06c2036c58586211715023603e80e90dc20d5c02f808d14de0d9c09940e980ea03a4028807d0dc21ae409a8b31011a0d5458f8f030126167c0b180130f723d9c44b416391b601d403e8207194615241eb818b008102364fa88730a9a004c046413581d201d402f813502c60db45f8416380fa2a34a1e8c430efe167c3ba86ff162e5304a71413580be0db4139823300ea538c7ce864f295a279c26e8c0881d301f402f80e916162e6c03a82330dc204cc1aa8b8b151a50f45db877f0eea0832099c98700261c6a074c05f061629bc028807d0dc201d435a8b3100e211cc0498b1f06aa03a44fa83510a9a081a03ec133026a04cc028807500fa193c328894d169901f6099807d16620b3c099807d075a2cc2099c07d00ea191c1258c43026607345f8413380fa092c1b68b9b02c605ec099424b8d4a05ec9a4816380a201d4325864701d2147c436809d039a1cda099c08900bd03a602886b5094e23d4099407d80be01f41b3816300ea191c5db8a6f05c2268465687790f0a01441a18253027a1acc79380e882c701f409ac135012501f60b183370c3e014403a82490c96017c03e81cd05020b3428f817b09ce010444b8c9f1ae221420b4c51f0139058e1b3805f00ea192c0b1836117162c7c5fe8a1901420ae20b1c64b0c3e0d9c0bd8163013a1cdc5c58089163d058e28f8050826b191c03a41318e620102028c05102d201d4028824b0a4a1a84098805700261b24153820706860094423822b17ce0db411e81348263014412585250d42015c00986c90266081c01288451096192c1eb8131147e1bfc0b18a40849701d402886c910961bfc4228771054a08ac02f8243a9c611e45ce41f7846601e2078c8530456089a028cb5100a23114352817b269203c4644854f0a96092a078c1f71486090c0788c0a8487014423a8c44847b186c07e42358d4a08f20fbc1f705c605ec12c833883ef302c7618051188a090c3cd405180ea07dc2cf828f00a2302c5a8886700a2302c11a8a4316a2322402f943d25520e0a147c23504b2290a028c2351486014412cc54d0aa2092e64e8013194901465a8817b06b601445dc423d8b060d2211ac1f7154601d20fbccb106c2302c5a881cd951a017a028c08900a1064617e813d0479060e87c911f1ca505969d993e30765056e01c81b08257355c11382348217191c2cf86c11056186c0b240ff8d4220245968e9c814f2c3c591847d12a101ee3f0878505c20ef409e83090bbe146202bc03900d900361b085211c860e2c04d807b001a015c75f80a70b16074435a80ff06ce042c1d580ce821720141c6922c81ff017c854886b0a0e16fc00c8256814f01ec02b80430a423afc00680751c86029c1cf8930814f1ad44d9896f0a060d9c179407b8a424ef402b836700f60e2c04d8301014e40a426192c504ca041c9aa83870c321b842e5886f060d031e854805e814f4ef496280570086030c335405783a21ad4021836900ae4ef41b3866726aa0e2c7f485290136285448080f701fe17c403a886b1366141c1d4896f014e0a3c0a1800280af0da4063836704be00ac7e88057129a0e2c04d8a150bf20c0453389b310d5015e1b480c706ce097c01980570a76010c2c581d10cce04ac2b940c786ce162c1c580c71202074402182b30401031e1c58901142a1ba435a8043018607dc062926b0b4e162c8cb812b061a25bc0e6404380861aec1b485a51f960d9c32e83610716042c06180c7142a056c062926a82b723bc29c805682171aec32e83611bee3f2c2d2836902b6) (q (ReplayFast.packedGroup 6 0x58c03080d700810186055816500a21334070803f08ce058c273800d00c20d5c05681031f3e103428380e91cae1b4473d40e9829e3de4368905481c300fc055846702ca058c273806106ae02b408180511f8a1b4421440d782c602b45ea82e102ca01440748aec815700fc28f80aa81a321ac02840ab82ca01841ab80ad020602ac5c38bbd197a32cc273813d1a563e7c0b38de2815703440308acb24b200fc0558b6f183e2bbc5468cfe81a302b45de8b5505c22b640b380d0815b0594028803f00c2035c1ab93e906b60ca41b281830bb605ac95980e109ce45647cf85c90b9621ac1fe88f107fe00cc01080d5018649dc13080ad245a11c456c40e186ae4acc034815901c1060e030803f01ae4fa4194836506b60d5c0b592b30c1a33045b88c210d4a1b641588cf900d20d8c070416b82ca035c1ad805100fa2dbc60f8aef02d30b8c074416782ca42e4028415981e6081206bc0d7011a013455e816500a201dc632803f18aa0f9c368815929ca0b9a0acc04d157a0594028807726ae10f41f183ff132e394206bc04d007e035c28f8c6081af013455e816500a201dc0468c65007e1ae462a83e7128e134c0c1408d809a00fc03e8c6302ca014455e860d166e25a428f84e71a8e312c6308d8d08d9013601f818b009a058c133407d815600fa035c2370399013601f851f059e01ac103804d08ba2f52026c08d0c3e018404e803f01ae0b3c36a8207080637d40ac804d0c1a096c07e807c81af023430f803f015601ac0308bd702c633dc04e8c1f289a1c148ea408d807e01ac103808d059e117428f8bd4811b00fc055808d19fe00fc055806b040e100c35280611e72336c09e816319ee34e460f885f09ce0ab465f408d807e0b3c04680d71e4a0566103803f0a3e05640b38cf91a7230820b3c4030d6a251c1f381670321056622e8cd881af0b841bd87a10f12471c66f408d807e0184046816880d701ac167820702c61174576406b859e081c1bc8061046605640b18233059e0afc03b827701ae1d8c3b4806b0ee220e40fc809c82c7147c01f4159a59600fc12081019e560be203ec09d29f100fe0ac803b02d6058c0ac8101040e5394030807d0d9221140cc884b0dfe1a840c3867529e6133c26a877b0ee20a8420c82fb007e1be20ccc07d02b21b2442787a7196a319a080c07d020201820b5c07d02b21b2442787a7196a2cda0b1c07d02c605ac0cc8a9b05362a1a0ccc07d02c605640cc8ba1227e21143bd815913422cda0ccc07d02d6058c03082a70456066435682268333018403e82a704562c441518773106207e20b5c1590075058e0ac803b00fa1b2442586ff108a1dc40b58163009608ac0fc416380fa05640b1816b82b200ec03e8b3703ee2af20b1c03b0d92212c37f88450ee207e4115816282cb100c1034159807201f2080c22b054d01f65ba81011a0201f46628159040e0efc2678a7506c231a20acc20702b22dd2080c10118d201f46628207099e5452080c2070806040403e89b500c2059455181d902d6267c07a820482d73094683828100fa01840fd8cc5040e133cab18205018203cc1469019215905965ba82070202436c03e8cfd293211b457a410186c20db45ed807d198a081c267806106aa31a41678ce102060ccc09e8fc51f620404801408d84de018203ec07d02ca023467e8c2516ea081c4da806107ae192c565862d0bae31a411591530f7a48ba046cc2516ea26d4030816507ae192c565862d0bae03b4634822b011a0b3c5ed85b902d6341a0b2cc2516ea0b8c10384031a022664a9280271a0e18741dd408d859e37d41f494b906f6341c13c8d010f462184022407d80c237ec6678d0080e3133c0284061840e01840b281991a0201c403e8c6903c602340948fa0833301c4030807d02ca31a40f1808d0252066411581cb05f5066603e806102ca01c463481e3011a04a40cc91b50e9233120ccc4030f850596038808d025205940cc81e312f90666155807d18c6490c115804717a2214c1eb864b18ca167c4128c6682cb26fc046c06116ea01c403e8b3703c60aac03e8b3722c62a1a038c9e3011a018453282ab0d8621144fd8071004a05ec52f408d80c2100c03e8a6112ca294c1f3861b066a43f2038c9fb011a01c2030c51f00c101c603e81b080df272c039406180c201bc03e807117ee01f41038b370d4a3c24515407180c201c4030820713c60b4422e40718b0a081a030c07d18c201bc0308a5d00823474576406f833201bc5768041134201f4630877b0f3e48d2037c07d00e202ac0378c63157a2cdc0cc836d2a1218345378c6480df01bc0cc820702ca134c4248a86833301c4037836d00fa2e845ea8a9b1e3e1e8c37f852122a60142038c06f06da01f4106807117421c745ea8bdb081e3c7a038c20d00de066403e81b100e20a6c0204071a27e213c3d3807d00e23c7c59b407180fa01c20ccc20d00fa01bc6348b7519fa079c0cc420d80de0db403e820d166e31a40388ba0841b081c106871d17aa2f6c0f384d31e8d0836103807d049608340d8858519f9092e5ba804129021ab436181e709a622ca106c29b15e901be1b6807d13f628340378a6500e30a6c0d8406f86da28344f1806f13f602ac52f8f2514de2982037c07d1456278c5068a6300e22984055806f14bd062e290805082f708dc6dd4163804a) (ReplayFast.packedGroup 6 0x3b5a03dc04d00a7009411e401798be01ec02986c9108a1dec59a801712ae00940a9822b245e0db45fa405380a63164026806d0d82191c0778abb06662e7c438807d00fd01ee62c8053937e2cd200bca29002e15442a68c570057004c01f4017934e2cd2008c521011e01ec0088cd304ea1b0c42287910ef6192c28e802b01c2014c01f83cf0072015c00b8333019a4634249822b08760fac14480a7088e01fa047c15b00f7023c6698027002209d4029803f01c200ac28e80a9017a29b45f18ce9276613d403d8778817b023c029803f01c200ac28e80a9291e004409d8559017a10ec44784c7086205142bf81af045651ec40040bd839209fc0f28a16815301045028b2f1b6e2daa015c51d079e00ac284869901523d9c32580fd086200440828331086e334c6cc800108924944115827501c2014c01f8acb01c64b2c2088ef513d604ac075819281530f3c015850909e60384029803f0022023c01c828500ae375c32486c3108a210c42687eb0f0a201c05482db18b249545e640a981f2338c4838bdc811f36d4054402b81c20524324915900220ccc047802b024e014c01f80e7050a02f46698153231a08ac0008f75025502f63508dd70d862114423877b04ba02f2073c053029e36d4073414f8a0a05241e7864907824564047812f00220ccc082805319a603f4066918d22ee10c410c91850002373c022844b035a1b8c9e541498022014c02b814915960cb49658ef51ae6053a0a4c01100a60562047c12f025a0f3c0298011011e05246e7849908620fec2fb81588293014c008864b0c920562047c12f025a00440708053011e1c5c0a4864b02b336d40a7c05701cd0526070812f025a023c01a85130e2e038e07080530022456402b833301ce1a94a198d6a81c3038428e8b86802f015c01c801681c3004428e80e100ae00e41e781050666080c07186fb1b7e2b8401d88350199038e00880570c9200e41e78dcf002f10c4496801681c3014c0088361066643ac1018d5901cd02a6073805380a602a466980ab86c200ea054c0ab00a6334c00880570d760f1c1e7930d024e13e49cf80a907aa04b42b888a3006a0c0c11082df0416193c33488f309b2029424a843b01c20bdc5c08b2f2866024c2cb833a81c3015c3bf8779103a1e140708625223218a2070c05719ea471c5f740a98156004402b902700a6334c1e7930d024e147451e843b0152038c91880e10cf1038e5cc8e872339014e02980ab879e0622029c053086202ac04f861681570f3c98680e30fa6014c00883cf261a147430b82bb00ae009c198855715c2098c000824d032e0b5436a91f1086a115a029c4f9079e4c3402992a1029210e447880aa829313e41e7930d090602ae071854480a714740089125273e0f3c19880530c96027c0a280fd0156068c21290ba80a7004419880570221004602983670a420cd40084145879e10c43a64011802210c4135413b96d6296c3aa8c1a81c31dfc8b081c51d7502a60498b812866519c737401181520f3c0088521261a014c3258a010276084c15740a980221af43dc401181c2148400883cf00a6254c669864b111e119406a80a926de0514284860b04260cd20a2d2eb0a0a1af43ce40a98c96254c1e78a0100e618b405440e180a601563258f1080a714840ca40118a420d9c07083cf0c92124c2298dcf2a96004428480530e320154827863f02260cd4141405588a60f3c324954b028a18d420d40118a0a19246e783cf2a96052402a8011042e0bba0a4c699140200ea070c149029e0f3c28486950a421924249863b0c72373c950835b24a63824500820b01c20fc20a7c3cf0a121484324954b1b9e053c008803b00aa01ca0a7c21f05dd05261e78649092618ecaa58dcf08a64a8402985050a421c64070843924a611620a2c69d092e3fca085cb6b0252296a070c3cf083a31ca06dc0db1e06024a06dc2e31e06266468a40ada322050c27e8508815710cc6e7407d9b32036a026c07d009e00e40ad804d021606d403e86c1066602b400e83dd00b20514055858f1b7d02b60ad80570c8e01340df815b00fa038402b859f0c8e042c0a486c1066602b46e4859f0c8e053c2e682191f7e05640a3826d0dc1056602880d3133e3b3a0a7c011261a08641f64149809a4afc03e410b81c2013403e822b1a82139c03e822b0d822cb40988c3681d312d41c040e1809a01f40ad86c102920f5c496861b07ae24b419880512366149443581a90b1e04146df40d787f212d423740ab82b61b04028806d065a02ac496404d8d82013429240ab811a21aa026c15b00ae013403e80ab079a0f7411f815b00fa191c2cf8219015b004c1f640ab82b6015c323859f009a01f4360892d0156007c01780330432086c30d848b07da17bc2f340ab82b6015c496808d0c8e167c6e4804d076e02ac34a84fb07da042c53486e106aa419a055c07d28a208fa026c15b0d8208f40ad805701fa46cc0ad804d1ee502368d9908e80fb056c0258bd112fe2512030c22715290176a288f58809b191c145805c807f0184026808d18ca01f40568ba1007e035c63380ab210e036c55e40d780c201340468c6502c631840568ba102ca01440c28abc807f00fc36880ab80c201340468c6502c6318403e80ad174205940288abd030a067c3238c66811b0184046407d80c2013403e8c6280c3)))) (q (q (ReplayFast.packedGroup 6 0x2f8a06dc025182502d60128b98814f00944a540a5804a28ca049c025144501ee0128ab480f300945714073804a2baa037c025140901b60128a9080c30094563405f804a296a02bc025142d01360128b7b199e023a01ec03d06da013201ec02501262fbc01e8a7900ae34440cd8cf480af00945f78025002600fc01e8a790a9a47044318092809b00940268d11004a00f453c8013007e153461a816101260b8c81380a7244a0cf2026c025012630d41719027007a29e42a88338807b009401e8d1100ae335c2a7805f009a30d202bc0eb007b009402f8cf5007a31ec1ab8061186a024c1b3822f17dd00f6012803d002600fc049805f186a1a94167805717de3c345ec837b0456152c3cf8cd70ef642c40394061804a017c61a81e103f631ec1bf80570f422fbc3c4890719e900f6012805f186a024c0478239245e46f4009803d18f6456432684cb0efa071a01ec0250126017c81386a5059e1fcc786803d17dd017e012836118f6024c03091c1007e0d5402f92b300ae335c5f7854b01122c12030c0130139017e0128141011d015e1b68025186a00f4026c0930c422c1201ec02513a600f40268013007e152c66b8011014a08f2026c0251a22153c66b80112a3a014201ec025204e024c047803d0382344201ec025186a274c009803f0a96335c05280db004d00e627c803e806f0ba434f4025804a00dc3608039007620ac115803d00f21b0401c803b004a00dc02682c7167901363608025007200ec01b882b045600f48ef884510961dc437f82428097167c023c01100bd009602380250d82063401d40478022009401b86c10c3a002a012c025009a063c01bc15b00c2012c023822b006e015c35e87b9007e01b40d98057004a1b24422877b03de00fc425881b0a3a0144037854b148a332c2b08a4c80df00fc36b930480db01041f28b2c80c301bc02b40478d8201b4023404b80ae0184153804b17a24e7c0a940618d7a00e43608025066a05bc029d451117500f60308053006f056c360803900ae00f401b406182b601ec02986a10b3e018405a804c80c3056c077822b0b3e191c03d80530d42063c1288061016b1b2417486bd108e282408e406182b600e4360832d15420184000829b025501ee0ad80b500a601ec07f80510d922114426877b100e03c44ec85510072443c55340ff816a01ec029801107a6012c364822b108a21347ba81190ef61fac403803f245e276415a8aac80f702d4029807b009608ac36488450ef648bc555854f165901ee360801100f502d605a80ff00220134037c03900dd03fe5418a7d0db2014ca9d8a84816b0414545406d8c9600441eb853080a701b40ad803900a601be008864b0d820f5c87684f700a20094443861b066a1222029c0b50d92211c3508053008201bc541405380a6011c11586c9108a1dec09482fa816b014c36488470d42279405a806f13bd02d602989d502b601b4360864b00220f5c87680250456186c0ab8f7480a71b040298039007501be5f3802a80a701bc02980b5009608ac00986c9108a1dec42386a1007e03fc5f38df9245e2aaa05ac36d00d9014e03686c10022014a037c6c9108a1dec082804115ee00e405a8ccf01f20b2c115806e816b00e40828af700821b24422877b009608ac16582fb165a049c05a917a81e348bc115806f009501b601c814900da06c4323804d10e232a42cf80f0829306c453f829b15290516986803e827728ec34f411d84ba00fa082c0390475040629f803e81cf1f4c01f40a58e7a0dcc1ba8013149e07cc1f780a481c301447638930817b078c09481d481530de401d408f811e00ea052c0a5064626aa047c08f015229cc1ab86e101ce0d8405e81fb09961df42b689aa817b03ac04740a98152110c01f8361186205845c081291a5902a6047836118621b645c08db50aa205fc00887f100a2134c6778305007e47d427c855713921f4c68a815d049d023e0808a7306ae0de4054808f1862038468580bd17d233bc081813d06622b441208f8e820333445c080a106ce2fa415c8b0081cf04041bc80e682030d5c4e384f9020230c429a8177013a15947ef84ff02f1040668580e101d7004429240e7970202f45f482e1160226843bc8785238e33ba071c02f06dd02f605e8575088502f663a8357170202f480d8d1506da30c45468b00817b2e0401f8cd10a960d6c05e8c3081c333442a78b81017b2b4434840a9856631d2053c6a510a9023e5c0836118ea023c01f801306da2fa465a879f0ef60a7c9d8408f90be33442a586d71b6a0d849a48c7480ff43cc877852f1ffd01f60288619128e24c200bc07d18b22cd400b8abb046e27ac12092cb020101f60538c47166a1a9403e8c5d002e148402884cf011e005c36a854f271e193c328894d00fd029e59a807d18ba2aec0538ba3002e192c1eb83a300fe19440938abb04660e62053c64b18ba41bc5468bf480fb2cd400b807d011f147c62b407d814e005c352808f145201f42cf85510d222fd435a82f1007e1b5c2178aba811f191c8378b35011e029e1198aba811f2fd4917877f0eea1bfc1218aba80fb005c03e808f14522cd4623864720de2fd436c80a718ae153c11a40a78c8e167c469930900260472047cb35002e033469d8613157601447ab8077259627ac9fa407d830e311c1b880a1002e4b2c4f58ed30da2) (q (ReplayFast.packedGroup 6 0x7c407984950372193499390be819f0d8405f86110c1a043436886b7047e140c06780e30286095a072c9b101c9038e05d851f003a038c6ce822d20e226b41ef90b5206a095c71c829321a1033e30886b70a3e1b44306810d047e140c05f80bb02fa00740718d9d135a08b40a380cf032e49ec7f88002828f02fc1b38146845b030c06080bb06ae07c4749417d818608fc05f80c10176050c067817d03e2065a067c0c31fc6140c05d80cf01ce06c437489bd0d3616942d482551c0d033e0618fe3017e3c8411683a700123e4c32480cf032d08fe061904701a108ee0f7823980fe0714516410d8da24a84721810d009e47bc1cb801f06a60b4c04c42359c3a5322117c1ef045b28b40e38229a1f6400429790f681af035c27341e383c6396a01fc03f0361089e7f285071eda03640a5917520a9028680591290a5e449a02bc0a100ad088e08a873923c64c6a110c6510079087e0e089e4837f414c825852f1fd905c68788e57039243e2075c1c11cd102a607580690152009c0428223007903ae01584670c9e0cdc075803d088219440138913049204249658177050242aa075c4670056152c32782e30d4a0cdc36c89cd0c8e01140b8880d1c1203ac27a810f04ea009c19985dd000103ae35e86eb0a7226b2054c64f0ca200f4022827900560d9c551818d0a963c3a02ac5b10151012e02a855702c603ac7e5804a81d7004401e80eb004e1abc0df8f8d0cb6166c2f240eb80222f44036822b059a088202ac64b066e03ac10f802719a61cf45e8806d00aa08ac1669193021e00f4110d4150ee601dca94421f8bb603ac015801102c613d435781bf0a2a1f8c40f865b009600f210dc26f0155086635e888a816f02dc020421780f2054c54680da807f503401f421380e219d20bdc0ef01e20ae40bd82cd105e0bac23b8674841b02540d8417182e2005a026c649009907c60f8827c82e305c40b1420b81de29bc0784207897e06d2102c14905a201e20f7c1ef21fd07f608a89ae8223185c1b3833102210286050815683eb071c836418186ae07ec19880f2821312f40da40cb80ee3862049d06d1c32071c838406980d2024c2c880cb09c6136c29440cb80d2024c2c8851d133e01a40498591024e14740658367028e447c6df40938a3e049c28e80cb012607d40c080ad0b1e042409480711c86095a084c1270302142434c858f02124acc7b392b7013d04260c0858f1f06049c0c085090d2a163c0fe851d0212020c03e418183ea07f428f81270a3a032c0498e1706ce051c2c7850304ae01c409492fb03161874226412982a604a408e40f3872e1b840798022812754fc0fd83571dc206dc70d8dbe80d3032c09380932a7e47e4034409381961474093836703ba162c6df954f009e38541cb89e10125042e73e8e751bf9032e28f80ca8127147c01281270216188c980802b06d60d9c0c081470a3a36fc770832500de024c02b87970b6d07de76f90d1053241c20f9cfc5029640d20f7d1030a5e40120f6c3c90796139a0f3c3d31755078e0e3910483a7074c79041d9896e3c820eac5490a9605020e6c0390201072e39e8e970237046c7c94051880a01420e4c40700a1071e2048050838b102c028407780ee01420e0c4d300a106fe1f38050836b149c23041818a4e06020d9c5270f1900fe2a0803e8363151401f41ad8a8e00fa0d4c45b007d06262b7803e8307184419341758b5612aa0b9c3cd02e905a61d283c482cf147c5c341398dae2cea087c6bb0e49004e2a5854f007e004c02040b789a2054a052c54b0c55017e1bd811880b708cc0784005830606a4002803d00b6024c09c8025025639e4037405b835a059a002c05f0352001401f854d0c9204e4012806f002206c4052901b1c5a016c1c881b2800b043c00280b7005e419a02dc62703520044028805f00b605cc01f854d00de04ac0b4809282e716940c483d902e5016e00886491c5a189c02f8891066206cc2a6803f09f2062489283d700b636fa0d9c01100a204ac09c80770c3a396a0d8c239068e193c6d88279225e05b48648772835b153401541a9827202aa02fc183004e059c36d81a9002600fc2a6809300be01bc35784f505c604e42dd8024835304e4012802702ce1b6c009803f0a9a017c03784f5047208a4170836d00ad060e0b38013030504e609c81a8826b192c09a85d883530f5c00886310c3604d209cc1a90d7e2f440b38953036a1ee4527873d0272138c50e41a98c9600444b481a9068a00f20d4c61f1746192c00883d717a213dc4b4805102ce0cc48cf85050352463c435416781d6059a07bd2a10106243c07b81a3817e17ca0cfc3bf00a1066e3689030833307b402841978a0e3d5c6df41958d6a046c15440b585c60b8405a4193a35248bc05a4191850201ea092d15b0291023e0928652804b00940474075804a01d2085c025021504460128110831f00942154171804a05c20c6c02508ad018e0128062804f0094013418b804a08b20c3c02515cd06160129432830700948da417f804a428a0bcc025204d05de0128ef482d7009457c4167804a51920b2c0251381058e0128b6a82b700945fd4159804a31c20abc025178d054e0128b5e829f009465d4149804a314a0a0c025199904ae01289ec823b00945284119804a2d02082c025165d03fe0128b1a81e3009457e40ef804a) (ReplayFast.packedGroup 6 0xe44697405b8086015401180070aea1b6419b86a500b6049c268887f26a626340a2855702a2052c292842d084e039c90a8de280b7008c02180050cf10156002802302a604a433c40438046016c0a982e30086049c91887790f0a01548e3815680ab0d9c0224043800e15d4292802300b6054c352804506ae01541dc83d30085016e02f878700b6001c2a7804506ae008c36c80630d4a19e409380550772153c268815511fa22aa031c04500460d9c48380fe80bf011402b915880b701148ac880100af001c2a780230f221b643ab8809004a19f432394f7007901160038023008a153c02d8057000e01142a7802300be1a9457d879f10fe475400b405f80ae001c02281630ab23daa02bc007008a00e402b843b0202155c02f88011ed5017e01c8057087604042ab8007008a153c0118afb023205ac0af4057800e01142a7802300ae016e400880b15f61e9c08c816b1fcd015e268854f0db2015c44f83b9028a049c4c786790231015e352898f023101161028007008a15d40bf83db0291011601181530292001c36c8045004a01ac03c405582720512022c153000e008c022803d00460cdc10b404582921db4102822b2a4e48ba021c0250e5201e2009c6472366043a003c00700460cdc0218063002600f4022802300560cdc2a58216808b24540114013823200ac01e81530882008c19b818500261b644ad80ff06ea09249a48d6f040e04241b982fe8087001c01e80230086010454680f08087008c01e802b0502010c0a9804500de05840524045807a010c011828100560cdc0fd836b00da0b3402288270eee0a7404b80dc808b00ac01e804302a611040118281066e196c013873d049206d485983892155010e011828100d21fba019c0550231001e0038043008a0504019802506ce05ea019c007008601140b2859f0c8e0214013805722b200cc01c850f0432082a02bc0070086011402b8022808b008c03492310ef21e043a38045004e04441b38aa30056008c02d811d04e2053a02dc00500d200ac3a1818c808b01a401583370d76197439e85a506ce1fbc13c811b0c89010e0218023066e054c00980410056011408886bb0cba244c1b381630aae03fc0e584f50a661b7c0ae816100de06040dc404580d200ac0a9801300460cdc551806f031e05840ce87450fa21474022400780b6010408c8055004a008c19b80070c8e147430d808d071d016e02f815900760b3c032802300b6015e0ea805680b70334323859f02420b3c02d81651e1a03bc1ee803904310196323859f02ca050401183370456234c3488f0d0a9603bc01c81a90a1e0862003c6470b3e00ac69d892d11a6019400380d50ad6198c0e1859080bf00ac011805f0292152c310806080bf00ec35280230db2017c3488187015220ca02fc02b0046152ca56807880af1884078404580e209ec23d83b9033e10ec2208025007a3adc06693191399008e0228023030e054c03c80570d0a1a2436a8d31007a1dfc40987750dfe36b4121802480af008c0c3806700ae41bc055836125960db419690650b96435202bc02302a61a940338005024a008c03c815306ce02240ab402386c2019c96580570436008c1aa803d005601d403d805f066a35ca02fc0230056152c10d803d0daa1b743d3805e80f7152c36a86a5170608cc42b91bd05ea45243f8868f05be451203ac54b0daa01b403086a522b5015e9658067000a0db41968d751ae6215c3a3805700da018405e812a80af4b2c1968d75000a35cc36e87830fea1bfc01d821300f601d40c7823326ca015a03dc6fb015e22549dc80c113ae0994916406786c205da022c0db020a01ec16682330126011401380d704660b343528067004a021c11087aa81af1b5c344802b05ea03e46b3877e808b024c082807b04660b3435280d70cba041c022808504f2056c0b686892291041e049810500f608cc012803b04821fec1b383311ac9035e082807b0d4a024c0bc82cd0fea1bfc10980d709a2147407c40d782f2035a06ec0dd1cc606ca06bc093020a01ec3528d088127152c2a7802b01f100ce01c859f0a1e00cc0189545035205cc6c8808c8047086c04e400d8c1a184435b851f0da2003475a824100460e5c311835301ae024c8b680f5021e092404c40938a3e1844006875d1d6a1b4435b860d0482008c1cb83530126140c24689ad0131024e28f800d0eba184475a86d10d6e0434011839706ae189c1a986230126030c07a84990dd6252412485e90012364c34f834b01cd024e76080ad0c8241446df4023a2de041c375400d8046024c00640cf8a0a06840f7810081271844368810d012603448c18023092a47c45f081828127008c067851f0126074410040938c221adc049816905b21baa079ce191f1e0534796409386ae141c308860d0a3e1b44086802322b2024c0dd8e1b0482095c07181f51c31038e0e08dbc8127124400640238da2008c283809306ae03ca049c0230a0e033c308860d021a1b4435b813f012617ac07192e6812709040cb8e1b064a08540494023819e184408686d10d6e034416c85f90bd6008a079c0f3037900fe0ef8f208047034401191590dee00fc1c080e381a6006600c8dbe807f03448c184930a0a0a449808081044608ec01f40cf8c22183408686d10176030406180cf0a0e034416c918323260e04019835722b2))) (q (q (ReplayFast.packedGroup 6 0x243c02f80150a0e445a006c00d28f902be006890481570034108400583060012054c00d063d029e00683e0814b059c00240a188fe001204ec00d14b1026e006897a813300344c44097801a0dda049c8e5000902360068ed8811300347354087801a1552042cd9f000901fe006937880f74c240024079a77a001203ad449000901ce006835880df1b2c002406d8d720012035c6b7000901a60068a9480cf003410140658c1a0012031c00d065501860068abe80bf1b44002405b8da6001202bc00d2595014600280fb1ed9005e006801680931b7c24d4013801a004a022cf57007f026c002403b800a1adc16c81830dd60fdc01f402fa01a0012015c03b007a00ac12b802f2306141c0b8402f800a147c0068045206a00ac01d825704064de428280cf0342074c0d8402b801a00140229035039e00ec01e8143217a00bc0148031023e0bb435c869f0a3e080c9bc8f491192464c7f4802b0ebe091c0fb4045807a00ec72b815112e23d3c283811301a2496c8c18e1b03de039a01ec521000900ee00285210076243c8f780831e9e007405f814303e500ee72184372209007e00281990da2066c77381c9205d006eaa7890f02890066164831a801f001435a8dde801b001400d800d06523ce4290954f0da2141c007851f084225ca006c00500360064007889507ae2cfc2908ee10076003430c401980320036002800d04390066002801b0032003c290851f03ce3c6c30c824120720f7c8394019800a006c28185212a9e00ec365800d009218642df83cd07ba1a7c00c8ff3012202540238d9f045d0066002801b0a42553c01d800d0c3217341eb86cb0a0e140c28f833f003248b400f8adb00e207da00cc0050a42006caa7803b0d96003430c85bf10de141c9348393003100ee002801b0a4208748f5802a803f00140e0910501f6007c85e81dd11f623e40a88fa8803f001407d840103e5006e0028521003e043400285210036007c00686d1001e147c806836701a23ce478d8dbe8037001400f800d0d961b4400785210a3e0a44570801b0a0a0ff41b080d1004620d44d68ddf0a5200ce07a809880472574002401f800a4fa400785210a3e008c48791ef121a020c70a8e4301be013c0a2801f0182097c28486990baa1b5c01d834f004e0f7c0198dbc807709a41ef8027a0f24204028907c8047001401186cf0135008e002851f0a42003c9f486d3004e0d4c1c8803b01d2139c09a819904820f7c011403b80ae01540699183098207347d5804c804f0d8401340238046388a013c0271bbe0014007802701a6148401d8509263601548c184c1009a073201dc005001e034c29084fb00723d7401d8081241a4acc070403b800a4c240264027800a4fa42908057000a148400783810a3e1b8476084e71e36192c3d2819904820f7c01381d9007205140d881150089009e00285210a3e003c76083811f5607340858677039241f2007c0050a42147c1ab802700764fa401e86cf1f3e003c069835f1d82015e06280558096014e00a91168097012c73280511cd9005689081c91cf5003e00280531c1e00ec290851f22b2015402b800f09ce0d8492c848f0492090400a4057800a01542908357007a3e7c367803b27d2009c90681a7151d015600291591c1e00f4367803b27d2009c1ab851f2566191c31685d5013a065460288bb0a0a0af40db4053871600f2026c10b0cee0714050404b838a071c888403d800a026c01dc00506ae148428f800d00761204273403b800a14841ab8f9f0da2003401380d123060ffc75f83fd039a280c01d9277072d0046008807e8077001429080d12306068411c80ce80671524075402786ae1b840028033004e4fa429083571f3e040c283838b12e500ce0028521004e08748f583570a3e3e7c1cd802b83c643f2013c005001a1484437402592020012011d07d039241e2009c1a10405004651681c90451001e28f8005804a009c08c800702920014011815b002200f4546806080230094013803b000e052400280fd00460044009823c800b009c012803b000e05243258033004a009c003814900762e8c093802b0dae001408c823100c100ae0138025000e0524008802b0a49001e2338006804f009c003404781220832021d1ef00ee3902013c0110a4a009c015403380760044104808d0c360d141b6810e804f001c01980430dfe00ec1eb804704562f4406680271f3a00f2021c7a30046001436b87f50d4a0df403740338076010c00285490a9600cc053810501f2036c008864b07ae3e9c076822b008e1dfc17a80b5149e08f2023c2cf00761dd437f82a12272025c263809e8067001401d800700663e9c115922f0efe1dd437f803b059e07e4a0a803c8087001c01980430dae0b8c01d91c9041e1a42021c6d71d620412019c007004a00cc082403b807600960218007008e012c1b0802480971aec2ce80b8804b011c0038249007a0044120818b0c3a418c0c88047007a001c0c5802500224e7440a87830492090430e9063030a0d9c0c94047800e0044021800b010a1872021c111000e192c023801107ae1a64349805321d900ce019804b0049008e026906e800f008c36c80070086053c2a781630d4a1fcc8de943d00e5011639c81b08087011400385750046010c02a805b016e01bc6db858710d2079401c880100ae1b840c780b11a4e) (ReplayFast.packedGroup 6 0xc02f806d0a0a003c0f48e72800b0004004800300be01b4002802f002a464c391831123d2002e02b88ea80130004003800300be4a84721890d01be006c041890f1c2a47bc027805b017e00744d7814300320c4c13480a7004e224c11b8051013e0232001c00100be001c005803d0026000c9508e43121a020c48791ef00b602fc061801d004202244d78f210012006410f81be80070004001803d00da0044002802f002a0c3c39140158cce130403c40118002000c009800b007a017c003806d0152139c7608e9503b2004418783131252007c30380890d3204ea001ceef0a0e008c000800b0a0e140c777805f00da005c1b6831506e6005411289730a063bbc003807f01323fa400140158002017c01e8eef062a001c00a401783a2076c4b940138002002c01e805f000e01b400d803900260dd41b68373044a005c283802512e601fc04c8fe90006005606380d90029000e283806d087e22ec0014025802e141c01e801b0045005e000803900da0c3c34f8013008e00f400d805f000e051400b804b00a602a400f8089025e18b445d80af230d005e0a28039003601b404089290099004e18a80008017000402f8007007a005c324901b0016387c40181750026140c28383d90432000402f8315022e023c0d280668047000402f80a9022d004e0008017007a017c00581750026192444380071006406c70f806d00fa02a4760801f015a02244b98505025e04b49038316802f000400b803d000e031c27380150026017c036802300fa036418c892e8047000401e805f1c86016c0449054802f000401e8007018e139c009805f12de446c11340138002017c036892d1a763724099400f86260002006c06300010016000805f00a9000601e803f0002001400787610019004603c84b9012500360078005000e000403685030a0e011402e80b5146200340eb8e1b00c200dc03a81b30022005c0098035016607b40158dbf01e604c40638099046e027402140179f9607344bc90e08023075c0d9807b031212c2006c0050a0602d4003801101a601ec33381b100f207640064011800e001402285070a064b9c008803103da0e9c0d880411e42496c0e88dbe802300140008503001e02d451880070a0e004400980350432361c79081b101420036051800c80270004002850300da017400380450a0e00741ec925b09ce00ac07180f2802300149738001001e02d400380450a0600fc07380791f96157411785e909ce0f6410c400f800a001c048802d012a02ec06484ef0a0602140229193008100160028091005a02540648085149607348c98010800b00041b68007002e0014068800f09ce004c05a80732565004e0038017000a03440008375007e004c34e803903fe076403c4005807e00bc00284fb0025003e00b800106e6001c00780d103c2139c01180590169008e00b800106ea00a40a1891f0025005e003805b0091004e012800106ea00a40a1803f000e01b407280130042001411a88f31282033a009c00100da00a4518802506da001c01a91ef048a004c2738023050e06ac8ff82250065004e01f800701a200ec8c181450362004c00b4029800200a400e803109fa086403086cd0a11018601f8001050617b4000401780ca141c06885eb0056000477681c1002d01664a9800100da18b47d3936f23d205bc4e291231fe5010611781ac80033ce4000400f81a2026c00f4001807a0002006c057048236f400690648003001c0008059016202dc003800f0082016454e80611b7a003478640598002016402d8025000e003c1208dbd0195005e1208dbd2785003e003803d038200ac75a800f013607ac262400f800e003c01e8069038200ac75a8077121a0b34720400f80b200f400b800f027a01dc6ed805b9dde03da007c03d000201ac00380b1038202dc015890d013636fc282805d010e4f0a000c03d000e003c273802b00de2014000400f800e016402d8071011600fc05a8805012e003c015409780ae00349168e410b9a0714865408b80822a7403080b5001a3c341158fa680e301640528070801f02940074071800e0704015800f801e025c277406f80e202c40e082e51991016e03792a11dde016402d830103464f4a02dc06f1dde016c34a850880df00f44874059800e0124055800700ce00f404580c1018609941ff80b90a0e0334068801f1d6a0224916934b00b217040378136811702ac00380671b7e019c01e82910a0e02f41fe80d1003e3ad427784b901160222055c00700ce00f40628025009236fc1488507108203347599277245a022400f80ab1c09033e0248067018636fc066c04900ce00f414885071082464c068801f1d6a48b4044404980ce00f4770890f01063bbc8f7890d003602fc061801d004200ac4d7832500a21254024901b0011031601e89b9000e02e405ec03d15c2141c12f80c101aa0e0427780d08173001c0338dbe816f16740328958816b186401f40ab9e620714015408b811602aa051c1c10055022e00080a3011617849ee40b1818e139c0154081a3063afc080407582461cca028c1c1116d0056015803d00c601444878451002a017c283850500a60c3c026d183265e1c8c34f80810192034c0e688a303fa013200ac02b00a200f402f80151d7e0ff498b890f00620ec41d283af00c60ffc03a81cd01a606cc02640158056)) (q (ReplayFast.packedGroup 1 0x3bbc001805f00020c4c005400780020014036850300ba0c3c2e34005807a0004001805f000e00142738eb5001206bc18982411ce5002600080071d6a) (ReplayFast.packedGroup 0 0x340008005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42237 : (runProg 6 (evenMask 217) (s42237,get4 s42237 0) p42237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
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
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h22 h28 h30 h52 h56 h64 h76 h84 h86 h90 h95 h106 h107 h108 h110 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u54 := (R u62 (R u56 (R u22 Z2787 22) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R Z7355 u28 28),(R u1 Z3 1)⟩,⟨(R Z806 u76 76),(R Z4947 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1817 u107 107),Z5524,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2660,Z6780,Z2660,Z2660⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4064,(R Z7559 u52 52),(R (R Z191 u76 76) u84 84)⟩,⟨(R u22 Z1032 22),(R (R Z5076 u84 84) u90 90),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1953,Z5656,Z1953,Z1953⟩,⟨(R u57 Z2939 57),(R Z6883 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4316,(R (R Z7757 u28 28) u52 52),(R u71 Z370 71)⟩,⟨Z1361,(R Z5181 u84 84),Z1361,Z1361⟩,⟨(R u121 Z2128 121),Z5826,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,Z7047,Z3337,Z3337⟩⟩,⟨⟨Z649,Z4506,Z649,Z649⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5406 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6551 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3569,Z7195,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3805,Z7427,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4973,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1852 108),Z5561,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2735,Z6803,Z2735,Z2735⟩⟩,⟨⟨(R u22 Z267 22),Z4114,Z7607,(R u22 Z267 22)⟩,⟨(R (R (R u22 Z1102 22) u30 30) u54 54),(R Z5097 u84 84),(R (R (R u22 Z1102 22) u30 30) u54 54),(R (R (R u22 Z1102 22) u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5688,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6902,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4362,(R Z7825 u52 52),(R u65 Z430 65)⟩,⟨(R u95 Z1384 95),(R Z5329 u90 90),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6023 u52 52),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3388,Z7076,Z3388,Z3388⟩⟩,⟨⟨Z679,(R Z4603 u107 107),Z679,Z679⟩,⟨(R u1 Z1674 1),Z5435,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),Z6720,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,Z7222,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,Z7465,(R u1 Z41 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4998,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1879,Z5593,Z1879,Z1879⟩,⟨(R Z2769 u125 125),(R Z6829 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4166 u84 84),(R Z7671 u52 52),(R u71 Z321 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5121 u84 84),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u71 Z2021 71),Z5727,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,(R Z6944 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R Z540 u76 76),Z4403,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1472 u30 30),(R Z5350 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6179,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3452,Z7113,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z707 7),Z4668,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1734 u42 42),Z5458,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2590,Z6740,Z2590,Z2590⟩,⟨Z3654,(R Z7250 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,Z7506,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),Z5031,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1921,Z5625,Z1921,Z1921⟩,⟨Z2864,Z6858,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4278 u90 90) u107 107),Z7713,(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R Z5144 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2069,(R Z5794 u107 107),Z2069,Z2069⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R Z6998 u28 28),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z609,Z4451,Z609,Z609⟩,⟨(R u127 (R u95 Z1583 95) 127),(R (R Z5382 u90 90) u107 107),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R Z2426 u63 63),Z6331,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3508,Z7155,Z3508,Z3508⟩⟩,⟨⟨Z758,(R (R Z4912 u84 84) u107 107),Z758,Z758⟩,⟨Z1765,Z5490,Z1765,Z1765⟩,⟨Z2632,Z6758,Z2632,Z2632⟩,⟨Z3716,Z7280,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R Z7375 u52 52),(R u1 Z11 1)⟩,⟨(R Z810 u76 76),Z4954,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1825,Z5528,Z1825,Z1825⟩,⟨Z2664,Z6786,Z2664,Z2664⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4074,(R Z7578 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u86 86),(R (R Z5081 u84 84) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1960,Z5661,Z1960,Z1960⟩,⟨(R u57 Z2944 57),Z6887,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4326,(R (R Z7766 u28 28) u52 52),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R Z5314 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5839,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3352,(R Z7058 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z653,Z4524,Z653,Z653⟩,⟨(R u95 Z1637 95),Z5418,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u108 Z2485 108),Z6653,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3575,(R Z7200 u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7437,(R u65 Z28 65)⟩,⟨Z859,(R Z4982 u107 107),Z859,Z859⟩,⟨Z1856,Z5567,Z1856,Z1856⟩,⟨(R Z2743 u54 54),Z6810,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4130 u84 84),(R Z7633 u28 28),(R Z294 u86 86)⟩,⟨(R u7 Z1139 7),(R Z5103 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z5694,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6907 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z452 12),Z4376,(R Z7846 u52 52),(R u12 Z452 12)⟩,⟨Z1427,(R Z5334 u90 90),Z1427,Z1427⟩,⟨Z2297,Z6043,Z2297,Z2297⟩,⟨Z3425,Z7083,Z3425,Z3425⟩⟩,⟨⟨Z684,Z4626,Z684,Z684⟩,⟨(R u65 Z1694 65),Z5441,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6725,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,Z7231,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R Z7472 u52 52),(R u1 Z45 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z5005,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1897,Z5600,Z1897,Z1897⟩,⟨(R u126 Z2806 126),Z6834,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4176 u84 84),Z7677,(R u71 Z326 71)⟩,⟨(R u56 Z1189 56),(R Z5127 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2031,Z5733,Z2031,Z2031⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6961 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4414,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1481,(R Z5356 u90 90),Z1481,Z1481⟩,⟨(R u62 Z2351 62),Z6215,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3458,Z7123,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z720 7),Z4695,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u106 Z1740 106),(R Z5473 u107 107),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2598,Z6745,Z2598,Z2598⟩,⟨Z3665,(R (R Z7255 u28 28) u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3919,Z7517,(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,Z5037,Z971,Z971⟩,⟨Z1925,Z5630,Z1925,Z1925⟩,⟨(R u127 Z2869 127),Z6864,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4284 u90 90),(R Z7725 u52 52),(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),(R (R Z5160 u84 84) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2078,(R Z5800 u107 107),Z2078,Z2078⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7017,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z621,Z4470,Z621,Z621⟩,⟨(R u127 (R u95 Z1588 95) 127),(R (R Z5386 u90 90) u107 107),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2431,(R Z6395 u52 52),Z2431,Z2431⟩,⟨Z3515,(R Z7161 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R u12 Z775 12),(R Z4916 u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1779,Z5497,Z1779,Z1779⟩,⟨Z2640,Z6763,Z2640,Z2640⟩,⟨Z3733,(R Z7297 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,Z7406,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4960,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5536,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2700,(R Z6791 u52 52),Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4088 u107 107),(R Z7589 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,(R (R Z5086 u84 84) u90 90),Z1075,Z1075⟩,⟨Z1969,(R Z5676 u107 107),Z1969,Z1969⟩,⟨(R u57 Z2948 57),(R Z6891 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4338,(R Z7801 u52 52),(R u1 Z404 1)⟩,⟨Z1369,(R Z5319 u90 90),Z1369,Z1369⟩,⟨Z2207,Z5848,Z2207,Z2207⟩,⟨Z3373,Z7065,Z3373,Z3373⟩⟩,⟨⟨Z663,Z4546,Z663,Z663⟩,⟨Z1644,Z5423,Z1644,Z1644⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6711 u52 52),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3591,Z7208,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R Z7446 u28 28),(R u65 Z32 65)⟩,⟨Z873,Z4987,Z873,Z873⟩,⟨(R u108 Z1861 108),Z5575,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2749,(R Z6816 u52 52),Z2749,Z2749⟩⟩,⟨⟨(R Z298 u86 86),(R Z4140 u84 84),(R Z7645 u28 28),(R Z298 u86 86)⟩,⟨(R u71 Z1161 71),(R Z5109 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z5703,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6912,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4392,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5340 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2316,Z6083,Z2316,Z2316⟩,⟨Z3434,Z7089,Z3434,Z3434⟩⟩,⟨⟨Z692,Z4634,Z692,Z692⟩,⟨(R u65 Z1701 65),Z5447,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6731,Z2560,Z2560⟩,⟨Z3639,(R Z7238 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z7478,(R u65 Z65 65)⟩,⟨Z938,Z5010,Z938,Z938⟩,⟨Z1902,Z5604,Z1902,Z1902⟩,⟨(R u56 Z2826 56),(R Z6840 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4258 u90 90),(R Z7692 u28 28),(R u71 Z330 71)⟩,⟨(R u56 Z1200 56),(R Z5132 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u56 Z2044 56),Z5741,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u108 Z3117 108),(R Z6980 u52 52),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u12 Z557 12),Z4426,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1498 u125 125),(R Z5361 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2364 62),Z6281,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3472,(R Z7134 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4714,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1750,(R Z5477 u107 107),Z1750,Z1750⟩,⟨(R Z2607 u122 122),Z6749,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3675,Z7267,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,Z3942,(R Z7526 u28 28),Z141⟩,⟨(R (R Z992 u28 28) u52 52),Z5043,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1931,Z5636,Z1931,Z1931⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6869,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4292 u90 90),(R Z7743 u28 28),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),(R Z5167 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2082 u120 120),(R Z5807 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3319,Z7026,Z3319,Z3319⟩⟩,⟨⟨Z629,Z4484,Z629,Z629⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5392 u90 90),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u127 Z2443 127),Z6473,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3528,(R Z7178 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z787,(R Z4938 u90 90),Z787,Z787⟩,⟨Z1791,Z5509,Z1791,Z1791⟩,⟨Z2645,(R Z6769 u28 28),Z2645,Z2645⟩,⟨Z3739,(R Z7310 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,Z7416,(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z4967,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1847,(R Z5554 u107 107),Z1847,Z1847⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6796 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u22 Z261 22),Z4100,(R Z7594 u28 28),(R u22 Z261 22)⟩,⟨(R u22 Z1088 22),(R (R Z5093 u84 84) u107 107),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z1975 u110 110),Z5682,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2961 121),Z6896,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4346,(R Z7815 u52 52),(R u65 Z422 65)⟩,⟨Z1375,(R Z5323 u90 90),Z1375,Z1375⟩,⟨(R Z2213 u44 44),Z5957,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3382,Z7071,Z3382,Z3382⟩⟩,⟨⟨(R Z675 u30 30),(R Z4594 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1659,Z5429,Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z6716,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3596,(R Z7217 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R (R Z7451 u28 28) u52 52),(R u1 Z37 1)⟩,⟨(R u22 Z882 22),Z4994,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1867,(R Z5589 u107 107),Z1867,Z1867⟩,⟨Z2761,Z6822,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4154 u84 84) u107 107),(R (R Z7650 u28 28) u52 52),(R u7 Z317 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5116 u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u71 Z2013 71),(R Z5721 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3048 121),(R Z6930 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z499 12),Z4396,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1464,(R Z5345 u90 90),Z1464,Z1464⟩,⟨Z2332,(R Z6131 u28 28),Z2332,Z2332⟩,⟨Z3443,Z7101,Z3443,Z3443⟩⟩,⟨⟨(R Z702 u110 110),Z4654,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1712,Z5452,Z1712,Z1712⟩,⟨(R Z2585 u54 54),Z6735,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3645,Z7243,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R Z7491 u28 28),(R u65 Z69 65)⟩,⟨Z943,(R Z5025 u107 107),Z943,Z943⟩,⟨Z1911,(R Z5619 u107 107),Z1911,Z1911⟩,⟨(R u56 Z2832 56),(R Z6845 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z334,(R Z4266 u90 90),Z7705,Z334⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R Z5140 u84 84),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2057,(R Z5789 u107 107),Z2057,Z2057⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6993 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4438,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5367 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2402,(R Z6309 u28 28),Z2402,Z2402⟩,⟨Z3501,Z7146,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),(R Z4907 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1756 106),Z5484,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2612 u122 122),Z6753,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3690,Z7273,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z164,(R Z4052 u84 84),(R Z7544 u52 52),Z164⟩,⟨Z1023,Z5052,Z1023,Z1023⟩,⟨(R Z1945 u54 54),Z5645,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u57 Z2935 57),Z6875,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4300 u90 90),(R Z7749 u28 28),(R u71 Z366 71)⟩,⟨(R Z1312 u28 28),(R Z5173 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5818,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3327,Z7042,Z3327,Z3327⟩⟩,⟨⟨Z641,Z4492,Z641,Z641⟩,⟨Z1606,(R Z5398 u90 90),Z1606,Z1606⟩,⟨Z2458,(R Z6525 u52 52),Z2458,Z2458⟩,⟨Z3563,Z7190,Z3563,Z3563⟩⟩,⟨⟨Z799,(R (R Z4943 u90 90) u107 107),Z799,Z799⟩,⟨(R Z1813 u107 107),Z5514,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2649,Z6774,Z2649,Z2649⟩,⟨Z3754,Z7337,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R Z7356 u28 28),(R u1 Z4 1)⟩,⟨(R Z807 u76 76),(R Z4948 u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1818,Z5525,Z1818,Z1818⟩,⟨Z2661,Z6782,Z2661,Z2661⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4068,Z7567,(R (R Z192 u76 76) u84 84)⟩,⟨Z1049,(R (R Z5077 u84 84) u90 90),Z1049,Z1049⟩,⟨Z1954,Z5657,Z1954,Z1954⟩,⟨(R u57 Z2941 57),Z6884,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z386,Z4318,(R Z7760 u28 28),Z386⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5185 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5828,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3339,Z7048,Z3339,Z3339⟩⟩,⟨⟨Z650,Z4508,Z650,Z650⟩,⟨(R u95 Z1633 95),(R Z5408 u90 90),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R Z2478 u64 64),(R Z6559 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3570,Z7196,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,Z7428,(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z4977,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1853 108),Z5562,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2738,(R Z6804 u52 52),Z2738,Z2738⟩⟩,⟨⟨Z269,Z4116,Z7613,Z269⟩,⟨Z1129,(R Z5098 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z5689,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6903,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4370,(R Z7830 u52 52),(R u65 Z431 65)⟩,⟨(R u95 Z1385 95),(R (R Z5331 u90 90) u107 107),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u108 Z2285 108),Z6029,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3390,Z7077,Z3390,Z3390⟩⟩,⟨⟨Z680,(R Z4604 u107 107),Z680,Z680⟩,⟨(R u1 Z1675 1),Z5436,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),(R Z6721 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3617,(R Z7225 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R Z7466 u52 52),(R u1 Z42 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z5000,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1893,Z5594,Z1893,Z1893⟩,⟨(R Z2770 u125 125),Z6831,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4168 u84 84),Z7673,(R u71 Z322 71)⟩,⟨Z1182,(R Z5122 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z5728,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6949 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4404,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u95 Z1475 95),(R Z5352 u90 90),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6183,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3454,(R Z7118 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z710 7),Z4675,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,Z5459,Z1735,Z1735⟩,⟨Z2592,Z6741,Z2592,Z2592⟩,⟨Z3656,(R Z7251 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R Z7510 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),Z5032,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1922,Z5626,Z1922,Z1922⟩,⟨(R u127 Z2865 127),Z6860,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4280 u90 90) u107 107),(R Z7716 u52 52),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R Z5146 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2071,(R Z5796 u107 107),Z2071,Z2071⟩,⟨(R u127 Z3254 127),(R (R Z6999 u28 28) u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z615,Z4456,Z615,Z615⟩,⟨(R u95 Z1584 95),(R (R Z5383 u90 90) u107 107),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R Z2427 u63 63),Z6347,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3509,(R Z7156 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R u12 Z770 12),(R Z4913 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1767,Z5492,Z1767,Z1767⟩,⟨Z2633,Z6759,Z2633,Z2633⟩,⟨Z3718,(R Z7281 u52 52),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R Z7390 u52 52),(R u1 Z12 1)⟩,⟨Z811,Z4955,Z811,Z811⟩,⟨Z1831,Z5530,Z1831,Z1831⟩,⟨Z2665,Z6787,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4076,Z7582,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u86 86),(R (R Z5082 u84 84) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1962,(R Z5673 u107 107),Z1962,Z1962⟩,⟨(R u57 Z2945 57),Z6888,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4328,(R (R Z7768 u28 28) u52 52),(R u1 Z395 1)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5315 u90 90),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2200,Z5841,Z2200,Z2200⟩,⟨Z3353,Z7061,Z3353,Z3353⟩⟩,⟨⟨Z654,Z4526,Z654,Z654⟩,⟨(R u95 Z1638 95),Z5419,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u108 Z2487 108),(R Z6681 u52 52),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3578,Z7203,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,Z7438,(R u65 Z29 65)⟩,⟨Z864,Z4983,Z864,Z864⟩,⟨(R u108 Z1858 108),Z5568,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2744 u54 54),Z6811,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z295,(R Z4132 u84 84),Z7637,Z295⟩,⟨(R u7 Z1141 7),(R Z5104 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z5696,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z6909,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z465 u42 42),Z4378,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5335 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2299,Z6047,Z2299,Z2299⟩,⟨Z3427,Z7084,Z3427,Z3427⟩⟩,⟨⟨Z686,Z4628,Z686,Z686⟩,⟨(R u65 Z1695 65),Z5443,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z6726,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3632,Z7232,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,Z7474,(R u65 Z62 65)⟩,⟨Z917,Z5006,Z917,Z917⟩,⟨Z1898,Z5601,Z1898,Z1898⟩,⟨(R u126 Z2815 126),Z6836,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4182 u84 84),(R Z7689 u28 28),(R u71 Z327 71)⟩,⟨(R u22 Z1193 22),(R (R Z5129 u84 84) u107 107),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u56 Z2036 56),Z5734,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u108 Z3105 108),Z6965,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u12 Z547 12),Z4416,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u95 Z1485 95),(R Z5357 u90 90),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u62 Z2356 62),Z6231,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3469,(R Z7130 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),Z4702,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 Z1743 106),(R Z5474 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2599,(R Z6746 u52 52),Z2599,Z2599⟩,⟨Z3666,(R Z7256 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3927,(R Z7520 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z5038,Z973,Z973⟩,⟨Z1926,Z5632,Z1926,Z1926⟩,⟨(R Z2874 u120 120),Z6866,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4286 u90 90),(R Z7732 u52 52),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),(R (R Z5163 u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2079 u120 120),(R Z5802 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7022,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z623,Z4472,Z623,Z623⟩,⟨(R u127 (R u95 Z1589 95) 127),(R (R Z5388 u90 90) u107 107),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u127 Z2435 127),(R Z6453 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3519,Z7164,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z777 12),(R Z4917 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1787,Z5499,Z1787,Z1787⟩,⟨Z2642,Z6764,Z2642,Z2642⟩,⟨Z3735,Z7301,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,Z7408,(R u1 Z16 1)⟩,⟨(R u1 Z825 1),Z4961,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5540,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2706,Z6793,Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4090,(R Z7590 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u22 Z1077 22),(R Z5088 u84 84),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z1971 u110 110),(R Z5678 u107 107),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2955 121),Z6893,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4340,(R Z7806 u52 52),(R u65 Z415 65)⟩,⟨(R u95 Z1372 95),(R Z5320 u90 90),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2209,Z5855,Z2209,Z2209⟩,⟨Z3375,(R Z7066 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z665,Z4548,Z665,Z665⟩,⟨Z1646,Z5424,Z1646,Z1646⟩,⟨Z2507,Z6713,Z2507,Z2507⟩,⟨Z3593,Z7209,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R Z7447 u28 28),(R u65 Z33 65)⟩,⟨(R u22 Z875 22),Z4989,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u108 Z1862 108),Z5579,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2755,Z6818,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z304 7),(R Z4142 u84 84),(R Z7646 u28 28),(R u7 Z304 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5111 u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u71 Z2007 71),(R Z5717 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),Z6920,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,Z4393,Z493,Z493⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5341 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2318,Z6103,Z2318,Z2318⟩,⟨Z3437,Z7090,Z3437,Z3437⟩⟩,⟨⟨Z695,Z4642,Z695,Z695⟩,⟨(R u65 Z1703 65),Z5448,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2570,Z6732,Z2570,Z2570⟩,⟨Z3641,Z7240,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7480,(R u65 Z66 65)⟩,⟨Z940,(R Z5021 u107 107),Z940,Z940⟩,⟨Z1903,Z5606,Z1903,Z1903⟩,⟨(R u56 Z2828 56),(R Z6841 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4260 u90 90),(R Z7694 u28 28),(R u71 Z331 71)⟩,⟨(R u56 Z1202 56),(R Z5133 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u56 Z2047 56),Z5743,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z6982 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R (R u12 Z568 12) u44 44),Z4428,(R (R u12 Z568 12) u44 44),(R (R u12 Z568 12) u44 44)⟩,⟨(R u126 Z1530 126),(R (R Z5364 u90 90) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2368 62),Z6295,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3475,(R (R Z7135 u28 28) u52 52),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z740 71),Z4716,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u106 Z1752 106),(R Z5479 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2608 u122 122),Z6750,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3677,Z7269,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3955,(R (R Z7529 u28 28) u52 52),(R u12 Z156 12)⟩,⟨(R (R Z994 u28 28) u52 52),Z5045,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1933,Z5639,Z1933,Z1933⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6871,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4294 u90 90),(R Z7745 u28 28),(R u71 Z363 71)⟩,⟨(R Z1282 u90 90),(R Z5168 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2083,(R Z5809 u107 107),Z2083,Z2083⟩,⟨Z3321,Z7037,Z3321,Z3321⟩⟩,⟨⟨Z631,Z4486,Z631,Z631⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5393 u90 90),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R Z2449 u107 107),(R Z6493 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3530,Z7180,Z3530,Z3530⟩⟩,⟨⟨Z788,(R Z4939 u90 90),Z788,Z788⟩,⟨Z1794,Z5510,Z1794,Z1794⟩,⟨Z2646,Z6771,Z2646,Z2646⟩,⟨Z3742,(R Z7318 u52 52),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,Z7417,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z4968,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,(R Z5557 u107 107),Z1848,Z1848⟩,⟨(R (R Z2717 u84 84) u120 120),Z6798,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u22 Z263 22),Z4103,(R (R Z7595 u28 28) u52 52),(R u22 Z263 22)⟩,⟨(R (R (R u22 Z1098 22) u30 30) u54 54),(R Z5094 u84 84),(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R (R u22 Z1098 22) u30 30) u54 54)⟩,⟨(R Z1976 u110 110),Z5683,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2962 121),Z6898,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4350,Z7818,(R u65 Z424 65)⟩,⟨Z1377,(R Z5325 u90 90),Z1377,Z1377⟩,⟨(R Z2214 u44 44),Z5959,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3384,(R Z7072 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z676 u30 30),(R Z4596 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1663 1),Z5431,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6717,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z7219,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R Z7452 u28 28),(R u1 Z38 1)⟩,⟨(R u22 Z883 22),Z4995,(R u22 Z883 22),(R u22 Z883 22)⟩,⟨Z1871,Z5590,Z1871,Z1871⟩,⟨Z2764,Z6823,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4156 u84 84) u107 107),Z7661,(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z5118 u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),(R Z5723 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6936 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u12 Z500 12),Z4398,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5346 u90 90),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2334,Z6149,Z2334,Z2334⟩,⟨Z3445,Z7102,Z3445,Z3445⟩⟩,⟨⟨(R Z703 u110 110),Z4655,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1715,(R Z5455 u107 107),Z1715,Z1715⟩,⟨(R (R Z2586 u52 52) u54 54),Z6736,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3647,(R Z7246 u52 52),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,Z7496,(R u65 Z70 65)⟩,⟨Z958,(R Z5027 u107 107),Z958,Z958⟩,⟨Z1914,(R Z5620 u107 107),Z1914,Z1914⟩,⟨(R Z2851 u63 63),(R (R Z6846 u28 28) u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4268 u90 90),Z7706,(R u7 Z335 7)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z5141 u84 84),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2058,(R Z5790 u107 107),Z2058,Z2058⟩,⟨(R u62 Z3182 62),(R Z6994 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4440,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u95 Z1580 95),(R Z5368 u90 90),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2406,(R Z6311 u28 28),Z2406,Z2406⟩,⟨Z3503,Z7147,Z3503,Z3503⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4908 u84 84),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1757,Z5486,Z1757,Z1757⟩,⟨Z2613,(R Z6754 u28 28),Z2613,Z2613⟩,⟨Z3691,Z7275,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4058 u90 90),Z7547,(R (R Z188 u76 76) u84 84)⟩,⟨(R u22 Z1024 22),(R (R Z5073 u84 84) u90 90),(R u22 Z1024 22),(R u22 Z1024 22)⟩,⟨(R Z1948 u54 54),Z5648,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u57 Z2936 57),(R Z6876 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4306 u90 90),(R Z7751 u28 28),(R u71 Z367 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5174 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5819,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3328,(R Z7043 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z644,Z4494,Z644,Z644⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5399 u90 90),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2463,(R Z6527 u52 52),Z2463,Z2463⟩,⟨Z3564,Z7191,Z3564,Z3564⟩⟩,⟨⟨Z800,(R Z4944 u90 90),Z800,Z800⟩,⟨Z1814,Z5519,Z1814,Z1814⟩,⟨Z2651,Z6776,Z2651,Z2651⟩,⟨Z3756,(R Z7341 u52 52),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,(R Z7357 u28 28),(R u1 Z6 1)⟩,⟨Z808,(R Z4950 u90 90),Z808,Z808⟩,⟨Z1819,Z5526,Z1819,Z1819⟩,⟨Z2662,(R Z6783 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z194,Z4072,(R Z7568 u28 28),Z194⟩,⟨Z1064,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1064,Z1064⟩,⟨Z1956,Z5658,Z1956,Z1956⟩,⟨(R u57 Z2942 57),Z6885,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,Z4322,(R (R Z7761 u28 28) u52 52),Z387⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5188 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5830,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3341,Z7050,Z3341,Z3341⟩⟩,⟨⟨Z651,(R Z4518 u107 107),Z651,Z651⟩,⟨(R u95 Z1634 95),(R Z5410 u90 90),(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6563 u28 28) u52 52),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3572,Z7197,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,(R Z7434 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z4979,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1854,Z5564,Z1854,Z1854⟩,⟨(R Z2740 u54 54),Z6807,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z288,(R (R Z4126 u84 84) u90 90),(R Z7616 u52 52),Z288⟩,⟨(R u7 Z1132 7),(R Z5100 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z5691,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6905,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z436,Z4372,Z7834,Z436⟩,⟨(R u95 Z1386 95),(R Z5332 u90 90),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z6031,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3412,Z7079,Z3412,Z3412⟩⟩,⟨⟨Z681,(R Z4614 u107 107),Z681,Z681⟩,⟨(R u65 Z1689 65),Z5437,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),Z6723,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3618,Z7227,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,Z7469,(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5003 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1894,Z5596,Z1894,Z1894⟩,⟨(R Z2771 u125 125),Z6832,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4170 u84 84),Z7675,(R u71 Z324 71)⟩,⟨(R u22 Z1183 22),(R Z5123 u84 84),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u71 Z2023 71),Z5730,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6953,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4406,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u95 Z1476 95),(R (R Z5354 u90 90) u107 107),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6195 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3455,Z7121,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z714 7),Z4686,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1736 u42 42),Z5460,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2593,Z6742,Z2593,Z2593⟩,⟨Z3661,(R Z7252 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3903 u84 84),(R Z7512 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),Z5034,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1923,Z5627,Z1923,Z1923⟩,⟨(R u127 Z2866 127),(R Z6861 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4281 u90 90),Z7718,(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),(R (R Z5157 u84 84) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2074,(R Z5797 u107 107),Z2074,Z2074⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7009,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨Z618,Z4462,Z618,Z618⟩,⟨(R u95 Z1585 95),(R (R Z5384 u90 90) u107 107),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2429,(R Z6363 u28 28),Z2429,Z2429⟩,⟨Z3510,Z7158,Z3510,Z3510⟩⟩,⟨⟨(R u12 Z771 12),(R Z4914 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1770,Z5494,Z1770,Z1770⟩,⟨(R Z2634 u52 52),Z6761,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3719,(R Z7285 u52 52),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R Z7401 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z4958,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5534,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2694,Z6788,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4080,(R Z7586 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1073 u86 86),(R (R Z5083 u84 84) u90 90),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨Z1963,(R Z5674 u107 107),Z1963,Z1963⟩,⟨(R u57 Z2946 57),Z6889,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4334 u107 107),Z7798,(R u1 Z396 1)⟩,⟨(R Z1367 u31 31),(R Z5316 u90 90),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2204,Z5843,Z2204,Z2204⟩,⟨Z3359,Z7062,Z3359,Z3359⟩⟩,⟨⟨Z656,Z4528,Z656,Z656⟩,⟨(R u95 Z1640 95),Z5420,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2489,(R Z6683 u52 52),Z2489,Z2489⟩,⟨Z3579,Z7204,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R Z7442 u52 52),(R u65 Z30 65)⟩,⟨(R u22 Z869 22),Z4985,(R u22 Z869 22),(R u22 Z869 22)⟩,⟨(R u108 Z1859 108),Z5570,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2746,Z6812,Z2746,Z2746⟩⟩,⟨⟨(R Z296 u86 86),(R Z4136 u84 84),Z7638,(R Z296 u86 86)⟩,⟨(R u7 Z1148 7),(R (R Z5106 u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z5698,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),Z6910,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4386 u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5336 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2304,Z6053,Z2304,Z2304⟩,⟨Z3430,(R Z7085 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z689,Z4630,Z689,Z689⟩,⟨(R u65 Z1698 65),(R Z5445 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z6728,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3633,Z7233,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,Z7476,(R u65 Z63 65)⟩,⟨Z926,Z5007,Z926,Z926⟩,⟨Z1899,Z5602,Z1899,Z1899⟩,⟨(R (R Z2821 u86 86) u120 120),(R Z6837 u52 52),(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4254 u90 90),(R Z7690 u28 28),(R u71 Z328 71)⟩,⟨(R u56 (R u22 Z1195 22) 56),(R Z5130 u84 84),(R u56 (R u22 Z1195 22) 56),(R u56 (R u22 Z1195 22) 56)⟩,⟨Z2041,Z5736,Z2041,Z2041⟩,⟨Z3106,(R Z6972 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u12 Z548 12),Z4422,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u95 Z1487 95),(R Z5358 u90 90),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u62 Z2358 62),Z6245,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3470,(R Z7131 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z733 71),Z4703,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 Z1746 106),(R Z5475 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2602,Z6747,Z2602,Z2602⟩,⟨Z3670,Z7265,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3931,(R Z7524 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z5040,Z976,Z976⟩,⟨Z1928,Z5633,Z1928,Z1928⟩,⟨(R u56 Z2888 56),(R Z6867 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4288 u90 90),(R Z7741 u28 28),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R Z5165 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2080 u120 120),(R Z5803 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3317,Z7024,Z3317,Z3317⟩⟩,⟨⟨Z625,(R Z4478 u107 107),Z625,Z625⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5390 u90 90),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u127 Z2437 127),(R Z6455 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3522,(R Z7165 u52 52),Z3522,Z3522⟩⟩,⟨⟨Z778,(R Z4919 u84 84),Z778,Z778⟩,⟨Z1788,Z5501,Z1788,Z1788⟩,⟨Z2643,Z6765,Z2643,Z2643⟩,⟨Z3737,Z7302,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R Z7409 u52 52),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),Z4962,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1845,(R Z5551 u107 107),Z1845,Z1845⟩,⟨(R Z2713 u120 120),Z6794,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4092,(R Z7591 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u22 Z1079 22),(R Z5089 u84 84),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z1972 u110 110),Z5680,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2956 121),Z6894,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4342,Z7809,(R u65 Z418 65)⟩,⟨(R u95 Z1373 95),(R Z5321 u90 90),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R Z2210 u44 44),Z5858,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3376,Z7068,Z3376,Z3376⟩⟩,⟨⟨Z667,(R Z4590 u107 107),Z667,Z667⟩,⟨Z1649,Z5425,Z1649,Z1649⟩,⟨(R u57 Z2509 57),Z6714,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,Z7210,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R Z7448 u28 28),(R u65 Z34 65)⟩,⟨(R u22 Z877 22),Z4991,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1863,Z5582,Z1863,Z1863⟩,⟨Z2757,(R Z6819 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z315 7),(R Z4143 u84 84),(R Z7647 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z5113 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),(R Z5718 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6922 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u12 Z496 12),Z4394,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5343 u90 90) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2320,Z6107,Z2320,Z2320⟩,⟨Z3439,(R Z7097 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z700 u110 110),Z4644,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1704 65),Z5449,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6733,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3642,Z7241,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R Z7481 u52 52),(R u65 Z67 65)⟩,⟨Z941,(R Z5023 u107 107),Z941,Z941⟩,⟨Z1905,(R Z5617 u107 107),Z1905,Z1905⟩,⟨(R u56 Z2829 56),(R Z6842 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4262 u90 90),(R (R Z7695 u28 28) u52 52),(R u71 Z332 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5134 u84 84),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u56 Z2049 56),Z5745,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6986,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4434 u107 107),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u126 Z1536 126),(R Z5365 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2370 u42 42),Z6299,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3498,(R Z7136 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4905 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1753 106),Z5481,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2610 u122 122),Z6751,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3679,(R Z7270 u52 52),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3966,Z7539,(R u12 Z159 12)⟩,⟨(R (R Z995 u28 28) u52 52),Z5047,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1935,Z5641,Z1935,Z1935⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z6872 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4295 u90 90),(R (R Z7746 u28 28) u52 52),(R u71 Z364 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5170 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2095 57),(R Z5812 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,Z7038,Z3322,Z3322⟩⟩,⟨⟨Z632,Z4488,Z632,Z632⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5395 u90 90),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2454,(R Z6495 u28 28),Z2454,Z2454⟩,⟨Z3531,Z7182,Z3531,Z3531⟩⟩,⟨⟨Z794,(R Z4940 u90 90),Z794,Z794⟩,⟨Z1797,(R Z5512 u107 107),Z1797,Z1797⟩,⟨Z2647,Z6772,Z2647,Z2647⟩,⟨Z3749,(R Z7322 u28 28),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,Z7420,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z4971,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1849 108),Z5559,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6800,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u22 Z264 22),Z4106,(R Z7596 u28 28),(R u22 Z264 22)⟩,⟨(R (R (R u22 Z1100 22) u30 30) u54 54),(R Z5095 u84 84),(R (R (R u22 Z1100 22) u30 30) u54 54),(R (R (R u22 Z1100 22) u30 30) u54 54)⟩,⟨Z1977,Z5685,Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z6899 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4354,Z7820,(R u65 Z427 65)⟩,⟨(R u95 Z1378 95),(R Z5327 u90 90),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5991 u28 28),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3385,Z7074,Z3385,Z3385⟩⟩,⟨⟨(R Z677 u30 30),(R Z4598 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1666 1),Z5432,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6718,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,Z7220,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,Z7461,(R u1 Z39 1)⟩,⟨Z884,Z4996,Z884,Z884⟩,⟨Z1873,Z5591,Z1873,Z1873⟩,⟨(R Z2766 u125 125),Z6826,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4158 u84 84),Z7667,(R u71 Z319 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5119 u84 84),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u71 Z2018 71),Z5725,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6939,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u12 Z503 12),Z4400,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5347 u90 90),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2336,Z6151,Z2336,Z2336⟩,⟨Z3446,Z7107,Z3446,Z3446⟩⟩,⟨⟨(R Z704 u110 110),Z4658,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1718,Z5456,Z1718,Z1718⟩,⟨Z2587,Z6737,Z2587,Z2587⟩,⟨Z3649,Z7247,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R Z7499 u52 52),(R u65 Z71 65)⟩,⟨Z961,Z5029,Z961,Z961⟩,⟨Z1919,(R Z5621 u107 107),Z1919,Z1919⟩,⟨(R u127 Z2862 127),(R Z6847 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4270 u90 90),Z7707,(R u7 Z336 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5142 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2061,(R Z5791 u107 107),Z2061,Z2061⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z6995 u28 28),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨Z599,Z4442,Z599,Z599⟩,⟨(R u95 Z1581 95),(R Z5369 u90 90),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2423,Z6323,Z2423,Z2423⟩,⟨Z3505,Z7152,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z749 71),(R Z4909 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 Z1758 106),Z5488,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2626,Z6756,Z2626,Z2626⟩,⟨Z3692,(R Z7276 u52 52),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4060 u90 90),(R Z7550 u52 52),(R Z189 u76 76)⟩,⟨(R u22 Z1025 22),(R (R Z5074 u84 84) u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1950 u54 54),(R Z5654 u107 107),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u57 Z2937 57),(R Z6881 u52 52),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4308 u90 90),(R (R Z7752 u28 28) u52 52),(R u71 Z368 71)⟩,⟨Z1341,(R Z5176 u84 84),Z1341,Z1341⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5821,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3333,Z7045,Z3333,Z3333⟩⟩,⟨⟨Z646,Z4495,Z646,Z646⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5401 u90 90),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2469,(R Z6543 u28 28),Z2469,Z2469⟩,⟨Z3566,(R Z7192 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z804,(R Z4945 u90 90),Z804,Z804⟩,⟨(R Z1815 u107 107),Z5521,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2656,(R Z6777 u52 52),Z2656,Z2656⟩,⟨Z3757,Z7347,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R Z7359 u28 28),(R u1 Z7 1)⟩,⟨(R Z809 u76 76),Z4953,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1822,Z5527,Z1822,Z1822⟩,⟨Z2663,Z6785,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4073,Z7572,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,(R (R Z5080 u84 84) u90 90),Z1067,Z1067⟩,⟨Z1957,Z5659,Z1957,Z1957⟩,⟨(R u57 Z2943 57),Z6886,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4324,(R Z7762 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5313 u90 90),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5833,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3351,(R Z7051 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z652,Z4522,Z652,Z652⟩,⟨(R u95 Z1635 95),(R Z5413 u90 90),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6647 u52 52),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3574,Z7199,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3809,Z7436,(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z4980,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1855 108),Z5566,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2741 u54 54),(R Z6808 u28 28),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z291,(R (R Z4128 u84 84) u90 90),(R Z7625 u52 52),Z291⟩,⟨(R u7 Z1135 7),(R Z5102 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5693,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z6906,Z3018,Z3018⟩⟩,⟨⟨Z440,Z4374,(R Z7835 u52 52),Z440⟩,⟨Z1391,(R Z5333 u90 90),Z1391,Z1391⟩,⟨Z2295,Z6041,Z2295,Z2295⟩,⟨Z3415,(R Z7080 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z683,Z4624,Z683,Z683⟩,⟨(R u65 Z1692 65),Z5439,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6724,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z7228 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,Z7471,(R u1 Z44 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z5004,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1895,(R Z5599 u107 107),Z1895,Z1895⟩,⟨(R u126 Z2803 126),Z6833,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4171 u84 84),(R Z7676 u52 52),(R u71 Z325 71)⟩,⟨(R u22 Z1184 22),(R Z5125 u84 84),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2030,Z5732,Z2030,Z2030⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6957 u52 52),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4408,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1478,(R Z5355 u90 90),Z1478,Z1478⟩,⟨(R Z2347 u125 125),Z6213,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3456,Z7122,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),Z4688,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1739,Z5462,Z1739,Z1739⟩,⟨Z2596,Z6743,Z2596,Z2596⟩,⟨Z3663,(R Z7254 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3915,Z7516,(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z5036,Z969,Z969⟩,⟨Z1924,Z5628,Z1924,Z1924⟩,⟨(R u127 Z2868 127),Z6863,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4282 u90 90),(R Z7721 u52 52),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R (R Z5159 u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2077 u120 120),(R Z5798 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u127 (R u95 Z3256 95) 127),Z7011,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨Z620,Z4464,Z620,Z620⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R Z5385 u90 90) u107 107),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u127 Z2430 127),Z6383,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3512,Z7160,Z3512,Z3512⟩⟩,⟨⟨Z774,(R Z4915 u84 84),Z774,Z774⟩,⟨Z1773,Z5495,Z1773,Z1773⟩,⟨(R Z2635 u52 52),(R Z6762 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3722,Z7286,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,Z7405,(R u1 Z14 1)⟩,⟨(R u1 Z819 1),Z4959,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5535,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2695,Z6790,Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4086 u107 107),Z7587,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1074 u86 86),(R (R Z5084 u84 84) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1966,(R Z5675 u107 107),Z1966,Z1966⟩,⟨(R u57 Z2947 57),Z6890,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4336 u107 107),Z7800,(R u1 Z398 1)⟩,⟨(R u95 Z1368 95),(R (R Z5318 u90 90) u107 107),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2206,Z5845,Z2206,Z2206⟩,⟨Z3372,Z7063,Z3372,Z3372⟩⟩,⟨⟨Z657,Z4535,Z657,Z657⟩,⟨Z1643,(R Z5422 u107 107),Z1643,Z1643⟩,⟨(R u108 Z2498 108),(R Z6703 u52 52),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3589,(R Z7205 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R Z7445 u28 28),(R u65 Z31 65)⟩,⟨(R u22 Z871 22),Z4986,(R u22 Z871 22),(R u22 Z871 22)⟩,⟨Z1860,Z5573,Z1860,Z1860⟩,⟨Z2748,Z6813,Z2748,Z2748⟩⟩,⟨⟨(R Z297 u86 86),(R Z4138 u84 84),(R Z7641 u52 52),(R Z297 u86 86)⟩,⟨(R u71 Z1158 71),(R Z5108 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),Z5700,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z6911,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u106 Z484 106),Z4390,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5338 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2310,(R Z6061 u28 28),Z2310,Z2310⟩,⟨Z3433,Z7088,Z3433,Z3433⟩⟩,⟨⟨Z690,Z4631,Z690,Z690⟩,⟨(R u65 Z1700 65),Z5446,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,(R Z6729 u52 52),Z2556,Z2556⟩,⟨Z3635,(R Z7236 u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R Z7477 u52 52),(R u65 Z64 65)⟩,⟨Z932,Z5008,Z932,Z932⟩,⟨Z1900,Z5603,Z1900,Z1900⟩,⟨Z2825,Z6838,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),(R Z4256 u90 90),(R Z7691 u28 28),(R u71 Z329 71)⟩,⟨(R u56 (R u22 Z1197 22) 56),(R Z5131 u84 84),(R u56 (R u22 Z1197 22) 56),(R u56 (R u22 Z1197 22) 56)⟩,⟨(R u56 Z2042 56),Z5739,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u108 Z3107 108),Z6976,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u12 Z551 12),Z4424,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1490,(R Z5359 u90 90),Z1490,Z1490⟩,⟨(R u62 Z2362 62),(R Z6255 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3471,(R Z7132 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),Z4704,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 Z1749 106),(R Z5476 u107 107),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2605,Z6748,Z2605,Z2605⟩,⟨Z3672,Z7266,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3939 u107 107),(R Z7525 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z5042,Z982,Z982⟩,⟨Z1929,Z5634,Z1929,Z1929⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6868,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4290 u90 90),(R Z7742 u28 28),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R Z5166 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2081 u120 120),(R Z5805 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3318,(R Z7025 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z626,Z4482,Z626,Z626⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5391 u90 90),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u127 Z2441 127),Z6469,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3524,(R Z7170 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z782,(R Z4937 u90 90),Z782,Z782⟩,⟨Z1790,Z5504,Z1790,Z1790⟩,⟨Z2644,Z6767,Z2644,Z2644⟩,⟨Z3738,(R Z7305 u52 52),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R Z7413 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z4964,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1846 108),(R Z5552 u107 107),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6795,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z247,Z4096,(R Z7592 u28 28),Z247⟩,⟨(R u22 Z1082 22),(R Z5090 u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z1974 u110 110),Z5681,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2957 121),Z6895,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4344,(R Z7810 u52 52),(R u65 Z421 65)⟩,⟨(R u95 Z1374 95),(R Z5322 u90 90),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R Z2212 u44 44),Z5864,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3380,Z7069,Z3380,Z3380⟩⟩,⟨⟨Z670,(R Z4592 u107 107),Z670,Z670⟩,⟨(R Z1658 u128 128),Z5427,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2512 57),Z6715,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3595,(R Z7213 u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R Z7450 u28 28),(R u1 Z36 1)⟩,⟨Z879,(R Z4993 u107 107),Z879,Z879⟩,⟨(R u108 Z1864 108),Z5587,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2758,Z6821,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z316 7),(R Z4144 u84 84),(R Z7649 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z5115 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),(R Z5720 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),Z6926,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z497 12),Z4395,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1447,(R Z5344 u90 90),Z1447,Z1447⟩,⟨Z2321,Z6115,Z2321,Z2321⟩,⟨Z3441,Z7100,Z3441,Z3441⟩⟩,⟨⟨(R Z701 u110 110),Z4650,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1706,Z5450,Z1706,Z1706⟩,⟨(R (R Z2582 u52 52) u54 54),Z6734,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3644,Z7242,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,Z7490,(R u65 Z68 65)⟩,⟨Z942,(R Z5024 u107 107),Z942,Z942⟩,⟨Z1908,(R Z5618 u107 107),Z1908,Z1908⟩,⟨(R u56 Z2831 56),(R Z6843 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4264 u90 90),(R Z7696 u28 28),(R u71 Z333 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R Z5136 u84 84),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2052,Z5748,Z2052,Z2052⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6990 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z4436 u107 107),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R u126 Z1542 126),(R Z5366 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,Z6307,Z2401,Z2401⟩,⟨Z3500,Z7145,Z3500,Z3500⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4906 u84 84),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u106 Z1755 106),Z5482,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2611 u122 122),Z6752,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3689,Z7272,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3967,Z7541,(R u12 Z161 12)⟩,⟨(R (R Z996 u28 28) u52 52),Z5049,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1937,Z5643,Z1937,Z1937⟩,⟨(R u57 Z2934 57),Z6873,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4298 u90 90),(R Z7748 u28 28),(R u71 Z365 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5172 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2099 57),Z5817,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,Z7039,Z3326,Z3326⟩⟩,⟨⟨Z635,Z4490,Z635,Z635⟩,⟨(R u95 Z1600 95),(R Z5397 u90 90),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2456,Z6513,Z2456,Z2456⟩,⟨Z3534,Z7188,Z3534,Z3534⟩⟩,⟨⟨Z798,(R Z4941 u90 90),Z798,Z798⟩,⟨Z1803,Z5513,Z1803,Z1803⟩,⟨Z2648,Z6773,Z2648,Z2648⟩,⟨Z3750,(R Z7333 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R Z7421 u52 52),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4972,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1850,Z5560,Z1850,Z1850⟩,⟨Z2719,Z6801,Z2719,Z2719⟩⟩,⟨⟨(R u22 Z266 22),Z4108,Z7605,(R u22 Z266 22)⟩,⟨(R (R (R u22 Z1101 22) u30 30) u54 54),(R Z5096 u84 84),(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z5687,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6900,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4356,Z7824,(R u65 Z428 65)⟩,⟨(R u95 Z1379 95),(R Z5328 u90 90),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6021 u52 52),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3386,Z7075,Z3386,Z3386⟩⟩,⟨⟨(R Z678 u30 30),(R Z4602 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1672 1),(R Z5434 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),Z6719,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3615,Z7221,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,Z7463,(R u1 Z40 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4997,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1876,Z5592,Z1876,Z1876⟩,⟨(R Z2767 u125 125),(R Z6827 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4162 u84 84),Z7668,(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5120 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z5726,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z6940,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z519,Z4402,Z519,Z519⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5348 u90 90),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6175,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3449,Z7112,Z3449,Z3449⟩⟩,⟨⟨Z705,Z4666,Z705,Z705⟩,⟨Z1724,Z5457,Z1724,Z1724⟩,⟨Z2589,(R Z6738 u28 28),Z2589,Z2589⟩,⟨Z3651,(R Z7249 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3878,(R Z7502 u28 28),Z88⟩,⟨(R Z964 u84 84),Z5030,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1920,(R Z5623 u107 107),Z1920,Z1920⟩,⟨Z2863,Z6857,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4277 u90 90) u107 107),Z7712,(R u7 Z337 7)⟩,⟨Z1235,(R Z5143 u84 84),Z1235,Z1235⟩,⟨Z2067,(R Z5792 u107 107),Z2067,Z2067⟩,⟨(R u126 Z3208 126),(R Z6996 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z605,Z4450,Z605,Z605⟩,⟨(R u95 Z1582 95),(R Z5371 u90 90),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R Z2425 u63 63),Z6329,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3506,Z7153,Z3506,Z3506⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4910 u84 84),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1761,Z5489,Z1761,Z1761⟩,⟨Z2629,Z6757,Z2629,Z2629⟩,⟨Z3696,Z7278,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4062,Z7558,(R Z190 u84 84)⟩,⟨(R u22 Z1028 22),(R (R Z5075 u84 84) u90 90),(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨Z1951,Z5655,Z1951,Z1951⟩,⟨(R u57 Z2938 57),Z6882,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4314,(R Z7754 u28 28),(R u71 Z369 71)⟩,⟨Z1355,(R Z5179 u84 84),Z1355,Z1355⟩,⟨(R u121 Z2126 121),Z5824,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,Z7046,Z3335,Z3335⟩⟩,⟨⟨Z647,Z4498,Z647,Z647⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5404 u90 90),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6549 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3568,Z7194,Z3568,Z3568⟩⟩,⟨⟨(R Z805 u76 76),(R Z4946 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1816 u107 107),(R Z5523 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2658,Z6779,Z2658,Z2658⟩,⟨Z3758,(R Z7354 u28 28),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42237 ok42237)
