import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s38838 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 101165002129428) (lf 90117)) (node (lf 88859811120685952419553286) (lf 125359358771296) (lf 972888576092618800) (lf 88859811120685952419553286)) (node (lf 5302214727) (lf 1026926274868330560) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 138000118693930) (lf 2023635) (lf 2023635))) (node (node (lf 79174032212100) (lf 94567328481320) (lf 882787994900365334) (lf 79174032212100)) (node (lf 104465350082726) (lf 1008892084881113116) (lf 104465350082726) (lf 104465350082726)) (node (lf 47834326425623) (lf 9371981933915436531796) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 666607513789169672) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 1144030862913814612) (lf 891813891624452122) (lf 1812127763)) (node (lf 69823350956063) (lf 1117009263874179112) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305051) (lf 134699301601288) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 972852292208689160) (lf 3244331) (lf 3244331))) (node (node (lf 990895282651824268) (lf 16643981352) (lf 999900283352629284) (lf 990895282651824268)) (node (lf 1630279) (lf 8412697176895033917484) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1130496975293464602) (lf 15369543845) (lf 15369543845)) (node (lf 3342681) (lf 882782497342226444) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597573) (lf 12885426187) (lf 7453232284685629177876) (lf 1597573)) (node (lf 25841543503907) (lf 819740897712603164) (lf 999907981276201030) (lf 25841543503907)) (node (lf 1843401) (lf 1035933474525855808) (lf 1843401) (lf 1843401)) (node (lf 8121147447) (lf 134703463465030) (lf 8121147447) (lf 8121147447))) (node (node (lf 24740957921293) (lf 136348502523944) (lf 891795194289455126) (lf 24740957921293)) (node (lf 65425170161687) (lf 9371954881531346681884) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426865737) (lf 1144039658134208598) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 828744803935240200) (lf 3260681) (lf 3260681))) (node (node (lf 117108525670533) (lf 1008926172627337306) (lf 891803990382395424) (lf 117108525670533)) (node (lf 1144019871287591070) (lf 1144037459110920232) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 105784551419033653416149022) (lf 1130484879725854732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506485) (lf 8191237149027105013768) (lf 3506485) (lf 3506485))) (node (node (lf 14966579351) (lf 12214517814) (lf 909818389160394790) (lf 14966579351)) (node (lf 1035937878814244998) (lf 9371981911925203976236) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16711999717) (lf 138001997414432) (lf 16711999717) (lf 16711999717)) (node (lf 3375461) (lf 828755799320117260) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 15301927012) (lf 855785094202769428) (lf 4630585349)) (node (lf 24741897609229) (lf 8264916049926136627228) (lf 8191327250706466537534) (lf 24741897609229)) (node (lf 14698569875) (lf 8265123239698251857992) (lf 14698569875) (lf 14698569875)) (node (lf 25233924214) (lf 1103492972534120516) (lf 25233924214) (lf 25233924214))) (node (node (lf 647199) (lf 1116987273641295883) (lf 7969876227838769135638) (lf 647199)) (node (lf 135802505322663) (lf 1035922479140667432) (lf 135802505322663) (lf 135802505322663)) (node (lf 52233044189259) (lf 9150621008329054142554) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227925) (lf 882780298318970888) (lf 3227925) (lf 3227925))) (node (node (lf 100066162565254) (lf 1117018059967332363) (lf 909831583300042784) (lf 100066162565254)) (node (lf 5033730115) (lf 7822284272944942678060) (lf 5033730115) (lf 5033730115)) (node (lf 53332690051161) (lf 1130485979774369812) (lf 53332690051161) (lf 53332690051161)) (node (lf 3506497) (lf 666609713886167052) (lf 3506497) (lf 3506497))) (node (node (lf 6644129827) (lf 136352327729216) (lf 8191264187117543702566) (lf 6644129827)) (node (lf 13490512009) (lf 8412670160794827784246) (lf 13490512009) (lf 13490512009)) (node (lf 58830516477995) (lf 1130514568150859812) (lf 58830516477995) (lf 58830516477995)) (node (lf 3285391) (lf 7453367388276404027404) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 954848888546885639) (lf 7969903248337021779988) (lf 7231862348606289805445)) (node (lf 846771849111306380) (lf 9371810766343270563868) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 117112149942421) (lf 1144030862041071700) (lf 117112149942421) (lf 117112149942421)) (node (lf 137455329837244) (lf 5460866824533992112136) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1695919) (lf 1116998268757737483) (lf 738675004505620506) (lf 1695919)) (node (lf 4228210715) (lf 1026926274868150312) (lf 4228210715) (lf 4228210715)) (node (lf 120410684874907) (lf 1144039658134257764) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211553) (lf 747672308155727880) (lf 3211553) (lf 3211553))) (node (node (lf 15944730714125) (lf 125354795368476) (lf 7010528450110397169700) (lf 15944730714125)) (node (lf 46734143692867) (lf 954857684774584364) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181492323) (lf 1130494776001740822) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 6125012663782550487052) (lf 3457357) (lf 3457357))) (node (node (lf 88255274378863047984037892) (lf 14227947604) (lf 104465953177648) (lf 88255274378863047984037892)) (node (lf 58829979639883) (lf 1116992771199942710) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503584176538450182222) (lf 1130514568285077542) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3539321) (lf 8191029990041315360788) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286727) (lf 10470088732) (lf 909808493555613716) (lf 286727)) (node (lf 819750800901554310) (lf 139653010145376) (lf 882809992917844030) (lf 819750800901554310)) (node (lf 7449731143) (lf 8265123235300205346880) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 138001460478000) (lf 2056371) (lf 2056371))) (node (node (lf 109960827576454) (lf 9060401192) (lf 738672805482364950) (lf 109960827576454)) (node (lf 11215841098488869093392) (lf 1116978477548617756) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 1008926169741606998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3252619) (lf 7010429355525432049672) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 123151745466379) (lf 7453340374375221149722) (lf 14161191059)) (node (lf 8523341871) (lf 125351037157416) (lf 8523341871) (lf 8523341871)) (node (lf 15101304989) (lf 1130507969201946632) (lf 15101304989) (lf 15101304989)) (node (lf 3375405) (lf 891813890416492552) (lf 3375405) (lf 3375405))) (node (node (lf 4228128799) (lf 109962706092076) (lf 8191237164420267802660) (lf 4228128799)) (node (lf 47834058006599) (lf 9371927868729675431980) (lf 47834058006599) (lf 47834058006599)) (node (lf 56631493189671) (lf 1130511268944838682) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473755) (lf 6125057699778824273932) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597575) (lf 14228185172) (lf 765693303735009300) (lf 1597575)) (node (lf 7181033515) (lf 981870486713860124) (lf 111063023337546) (lf 7181033515)) (node (lf 123159128375440) (lf 1144019866924957760) (lf 123159128375440) (lf 123159128375440)) (node (lf 7986798679) (lf 138003206307928) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293049477) (lf 819749699509993516) (lf 82470754451478) (lf 95118293049477)) (node (lf 1396180759362191382) (lf 9371981903129110954012) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 12691900407449987498056) (lf 136347495776342) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195149) (lf 7969669054559328321544) (lf 3195149) (lf 3195149))) (node (node (lf 116558232961156) (lf 1117012563684425818) (lf 891806189405683744) (lf 116558232961156)) (node (lf 35738356162593) (lf 126450951569448) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195727) (lf 1130493675819008012) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424567) (lf 8191246156226359771144) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293661) (lf 126456051843126) (lf 891813892429758502) (lf 53330676293661)) (node (lf 48933166964805) (lf 8043645207327418089526) (lf 48933166964805) (lf 48933166964805)) (node (lf 16711999689) (lf 16845226016) (lf 16711999689) (lf 16711999689)) (node (lf 3506533) (lf 101164465389580) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483200005) (lf 15436177510) (lf 972878684514615316) (lf 2483200005)) (node (lf 59926672416805) (lf 7822239228152575868956) (lf 8191246189211708604484) (lf 59926672416805)) (node (lf 51132995625029) (lf 1008916274808094792) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130745) (lf 138001863524420) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187975) (lf 1144008872681259052) (lf 8191327228716233981974) (lf 1187975)) (node (lf 9076653869361651925158) (lf 864791188308672552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 9372063002007264231514) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 999873890375434248) (lf 3277079) (lf 3277079))) (node (node (lf 6107160603) (lf 136347495776267) (lf 972885277557686304) (lf 6107160603)) (node (lf 6644392003) (lf 8412580083304722071596) (lf 6644392003) (lf 6644392003)) (node (lf 1585320401457348696) (lf 1130494775867523092) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211591) (lf 7305577262904345001996) (lf 3211591) (lf 3211591))) (node (node (lf 15235063971) (lf 119860189937736) (lf 891806189405732906) (lf 15235063971)) (node (lf 13490495625) (lf 1026920777310191670) (lf 13490495625) (lf 13490495625)) (node (lf 13355929156955920744490) (lf 137999716040740) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3359091) (lf 909804097925365772) (lf 3359091) (lf 3359091)))) (node (node (node (lf 319495) (lf 981870486713761803) (lf 693636808134836246) (lf 319495)) (node (lf 3288719399) (lf 8265042150715703230492) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 9150566961834990714964) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975096895) (lf 6051162634893771505672) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 2214731789) (lf 109960491778120) (lf 828753601236353050) (lf 2214731789)) (node (lf 21072527386) (lf 1144019866924613672) (lf 21072527386) (lf 21072527386)) (node (lf 9224362949183415074970) (lf 1144050653250650218) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195173) (lf 7453232278088559411208) (lf 3195173) (lf 3195173))) (node (node (lf 10478164980977407000588) (lf 139648446742556) (lf 7969759141945038684196) (lf 10478164980977407000588)) (node (lf 55531042054213) (lf 8486457131592242069548) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 1103486372377247766) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 7010456379322219577356) (lf 3391829) (lf 3391829))) (node (node (lf 125355869642914) (lf 15033172054) (lf 118759604551728) (lf 125355869642914)) (node (lf 119860593516682) (lf 900825484362317888) (lf 119860593516682) (lf 119860593516682)) (node (lf 13503584176538181550126) (lf 1130525563401519142) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3391869) (lf 6272586620770541846548) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 327691) (lf 7305649324896429572116) (lf 286739)) (node (lf 8486322024707295297670) (lf 139653278580836) (lf 999903583229689918) (lf 8486322024707295297670)) (node (lf 1695943) (lf 9150566950839874437184) (lf 1695943) (lf 1695943)) (node (lf 9224480056518695862450) (lf 134703730999344) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 221195) (lf 123151745089547) (lf 828753600967917590) (lf 221195)) (node (lf 12282388627) (lf 8486484144393913319452) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 1144034160575987798) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 7969660047360073564168) (lf 3449251) (lf 3449251))) (node (node (lf 12013756563) (lf 126450683002891) (lf 747687700647411744) (lf 12013756563)) (node (lf 140200686117047) (lf 1008926169741606952) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690034767) (lf 1130512367248523272) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211569) (lf 101164197462024) (lf 3211569) (lf 3211569))) (node (node (lf 6375596059) (lf 125355869110316) (lf 7969903257133114802212) (lf 6375596059)) (node (lf 56630151012419) (lf 9150593961442522431532) (lf 56630151012419) (lf 56630151012419)) (node (lf 13208400242012121219110) (lf 137999044952090) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277151) (lf 7305649320498383061004) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335443) (lf 704523) (lf 7969759133148945661972) (lf 1335443)) (node (lf 783720904639398026) (lf 1116978477548240924) (lf 7305793463174249873470) (lf 783720904639398026)) (node (lf 5704933443) (lf 954873079279550536) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 1103490773108179006) (lf 16712130791) (lf 16712130791))) (node (node (lf 774704907479523466) (lf 94567060389932) (lf 972878684648833046) (lf 774704907479523466)) (node (lf 105015777091751) (lf 819749693805658152) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930377) (lf 1008926170412744794) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162383) (lf 828747002958528520) (lf 3162383) (lf 3162383))) (node (node (lf 47832447049751) (lf 1026943867054456843) (lf 108856349163552) (lf 47832447049751)) (node (lf 106115691421881) (lf 139646433312808) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202699612367) (lf 134699570036748) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440955) (lf 8191327221019652587528) (lf 3440955) (lf 3440955))) (node (node (lf 87046201075363972919820304) (lf 109964048269376) (lf 101166210727974) (lf 87046201075363972919820304)) (node (lf 1477229061188665412) (lf 9150449851752004452406) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2040009) (lf 134701180649508) (lf 2040009) (lf 2040009)) (node (lf 3424615) (lf 972854491231944716) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11074084997) (lf 16644104312) (lf 7969849205141493235732) (lf 11074084997)) (node (lf 11068532857727317475340) (lf 9150404801462079504412) (lf 909835983762571334) (lf 11068532857727317475340)) (node (lf 12544200349672429731908) (lf 1117002666804592712) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056411) (lf 138001997742150) (lf 2056411) (lf 2056411))) (node (node (lf 1302667) (lf 981884783653765174) (lf 765696601867157530) (lf 1302667)) (node (lf 9076653868811560468630) (lf 1035927976698888232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955624935450) (lf 9371972933313251541088) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195163) (lf 738665108900970504) (lf 3195163) (lf 3195163))) (node (node (lf 8043492070650799079562) (lf 94568469331996) (lf 999917870841004064) (lf 8043492070650799079562)) (node (lf 15235326147) (lf 9371810775139363586092) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401323098144) (lf 1103489670777962516) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3342663) (lf 666609718046916620) (lf 3342663) (lf 3342663))) (node (node (lf 1351717) (lf 13422641224) (lf 882806693443436586) (lf 1351717)) (node (lf 1777865) (lf 9371927874227233570870) (lf 1777865) (lf 1777865)) (node (lf 7315742765) (lf 138001058676774) (lf 7315742765) (lf 7315742765)) (node (lf 3539315) (lf 6051207677487115059220) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1368199) (lf 85769020735495) (lf 7010456384819777716246) (lf 1368199)) (node (lf 4228243499) (lf 8043735265026314502172) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 1008922871877861460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563509310) (lf 828739306377019400) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3288604689) (lf 981901273039798283) (lf 7305676349792728727578) (lf 3288604689)) (node (lf 105565801250972) (lf 1117002666804314152) (lf 105565801250972) (lf 105565801250972)) (node (lf 761947) (lf 1103464381204840456) (lf 761947) (lf 761947)) (node (lf 3227943) (lf 828755799051681800) (lf 3227943) (lf 3227943))) (node (node (lf 121506572230797) (lf 13422362664) (lf 891802890870849572) (lf 121506572230797)) (node (lf 125908377215173) (lf 981879282807259180) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162274341) (lf 1130512368188047382) (lf 59930162274341) (lf 59930162274341)) (node (lf 3539285) (lf 7969687071156861091852) (lf 3539285) (lf 3539285))) (node (node (lf 1368103) (lf 16643981398) (lf 972881979022753840) (lf 1368103)) (node (lf 7315480645) (lf 9371846814931498893376) (lf 7315480645) (lf 7315480645)) (node (lf 203417570787410) (lf 138001058709546) (lf 203417570787410) (lf 203417570787410)) (node (lf 3506557) (lf 7231817312605183361044) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 11543863340) (lf 828753600833699860) (lf 1106053)) (node (lf 26940786647049) (lf 16643981418) (lf 999906881764573252) (lf 26940786647049)) (node (lf 14966972615) (lf 1008911876761583680) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 138003608223792) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 126452897726504) (lf 8191102048734865047574) (lf 1269899)) (node (lf 20669825044) (lf 8412724189696705167388) (lf 20669825044) (lf 20669825044)) (node (lf 66526963769431) (lf 1144037459110920278) (lf 66526963769431) (lf 66526963769431)) (node (lf 3383707) (lf 675614713043927048) (lf 3383707) (lf 3383707))) (node (node (lf 5704491029) (lf 136347495612427) (lf 909817289648668704) (lf 5704491029)) (node (lf 140200551833759) (lf 1117012562409111592) (lf 140200551833759) (lf 140200551833759)) (node (lf 52232909938767) (lf 1130522262853320712) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375413) (lf 7969849198544423469064) (lf 3375413) (lf 3375413))) (node (node (lf 10671579287) (lf 139649520484396) (lf 7453250308979743342630) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 9150611975841031946284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 16844718112) (lf 16577781959) (lf 16577781959)) (node (lf 3408225) (lf 828753600296828940) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 14630871130) (lf 891794094777827348) (lf 1089541)) (node (lf 1417261) (lf 7379472334386467536924) (lf 7969885257028256448574) (lf 1417261)) (node (lf 14698586323) (lf 1008916274136924232) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 1130522266477199422) (lf 16577781943) (lf 16577781943))) (node (node (lf 385041) (lf 1026915282369413164) (lf 7453340372176197894166) (lf 385041)) (node (lf 135802102669479) (lf 94563771711528) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354006204616) (lf 1026940568922259546) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293455) (lf 738665108095631368) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279781031942) (lf 1117015861950873696) (lf 108863999754272) (lf 84023517546408279781031942)) (node (lf 12953567416) (lf 8264961094718503436332) (lf 12953567416) (lf 12953567416)) (node (lf 9371954918371161129118) (lf 1103492968776024076) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277119) (lf 666609712812425228) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 123158187999296) (lf 7453367402570055188518) (lf 2617548835)) (node (lf 13490512069) (lf 8486403093894271664182) (lf 13490512069) (lf 13490512069)) (node (lf 59930565173291) (lf 1103486373316771876) (lf 59930565173291) (lf 59930565173291)) (node (lf 3441003) (lf 999900281742016524) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221601413) (lf 17046790270) (lf 8191237155624174780436) (lf 13221601413)) (node (lf 103915460010125) (lf 8043645193033766928412) (lf 8191327257303536304202) (lf 103915460010125)) (node (lf 119311307530437) (lf 1008922871206690900) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056381) (lf 1103503968992739416) (lf 2056381) (lf 2056381))) (node (node (lf 1433735) (lf 105558888153099) (lf 891797393312579610) (lf 1433735)) (node (lf 136352328261814) (lf 954868679756480552) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 1117015860944126048) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440925) (lf 7453223270889304653832) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 116558702215196) (lf 7453232293481722200100) (lf 1286173)) (node (lf 14161633475) (lf 8486403088396713525292) (lf 14161633475) (lf 14161633475)) (node (lf 123709958095064) (lf 137998642298900) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490121) (lf 7231799293808627335180) (lf 3490121) (lf 3490121))) (node (node (lf 3020234789) (lf 119860995244116) (lf 7453340383171314171946) (lf 3020234789)) (node (lf 1663051) (lf 8486529194683838267446) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 1130511269750145062) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424633) (lf 7231799298206673846292) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740061023700435124228) (lf 1144000076588236828) (lf 738672804677025814) (lf 9740061023700435124228)) (node (lf 7449600047) (lf 954848890023739420) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 9150611997831264501844) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204511772862) (lf 7969624018563054534664) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1204243) (lf 116557561544788) (lf 891797393312710682) (lf 1204243)) (node (lf 4362592287) (lf 1008922871206674472) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 1130493675550572552) (lf 6510321693) (lf 6510321693)) (node (lf 3408169) (lf 101164196954120) (lf 3408169) (lf 3408169))) (node (node (lf 990878240020267148) (lf 15033172008) (lf 882806693040783396) (lf 990878240020267148)) (node (lf 1026930679425286276) (lf 94565114232876) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13134568224772871192612) (lf 137998776516630) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3490135) (lf 747674506507845644) (lf 3490135) (lf 3490135))) (node (node (lf 30239724199971) (lf 126458467762266) (lf 909835981346619440) (lf 30239724199971)) (node (lf 1495254456089526340) (lf 9150539929242110165056) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 2007251) (lf 1130512369530224682) (lf 2007251) (lf 2007251)) (node (lf 3408255) (lf 8191048004439824875540) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 1105931) (lf 855765297221861396) (lf 155653)) (node (lf 88859811120685952352403462) (lf 126458870415456) (lf 111058056986672) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 105560230510656) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 16443179056) (lf 2023603) (lf 2023603))) (node (node (lf 900799099506311300) (lf 100059182333963) (lf 891795194289324054) (lf 900799099506311300)) (node (lf 35737416622121) (lf 1026906483659030556) (lf 35737416622121) (lf 35737416622121)) (node (lf 65427317907527) (lf 1117009263874359380) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195139) (lf 6124985639985762959368) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 119855827861590) (lf 909828290133966874) (lf 10134659219)) (node (lf 4228309039) (lf 1144030862041055272) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 137997836484616) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 74774173057032) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 17046683688) (lf 101166076510244) (lf 1302559)) (node (lf 43435608825923) (lf 8486484153190006341676) (lf 43435608825923) (lf 43435608825923)) (node (lf 1099004218327990436) (lf 137999044444186) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359067) (lf 891789696731185164) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138823) (lf 13422878792) (lf 7969741118750436147220) (lf 1138823)) (node (lf 3154485291) (lf 900805692213231644) (lf 108864000081990) (lf 3154485291)) (node (lf 15101141137) (lf 9150620994035402981440) (lf 15101141137) (lf 15101141137)) (node (lf 8523800679) (lf 138001998348358) (lf 8523800679) (lf 8523800679))) (node (node (lf 3020136461) (lf 136347495235595) (lf 909809593067372566) (lf 3020136461)) (node (lf 65424633159703) (lf 1026906484061798428) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769417) (lf 126450951569494) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 7231799291609604079624) (lf 3293449) (lf 3293449))) (node (node (lf 85771907383428) (lf 1026940568519524363) (lf 909818389160312864) (lf 85771907383428)) (node (lf 9371810785588483047582) (lf 1035953265466703912) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 105785658228184424664121374) (lf 1130488178260787212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522869) (lf 882780301137838088) (lf 3522869) (lf 3522869))) (node (node (lf 14966841503) (lf 119858981978166) (lf 972868784883105830) (lf 14966841503)) (node (lf 1035941177416278150) (lf 1116987273641803820) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15504023753) (lf 134703730999328) (lf 15504023753) (lf 15504023753)) (node (lf 3391845) (lf 7305676342096147333132) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 15301640203) (lf 882806691967041556) (lf 1409392645)) (node (lf 59926403964965) (lf 8412490002516081475612) (lf 972881980499361854) (lf 59926403964965)) (node (lf 981901281160872082) (lf 981894677043822664) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 206716307161176) (lf 1103500669115629636) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647215) (lf 1116987274916986924) (lf 8191237156723686408214) (lf 647215)) (node (lf 135802505322647) (lf 94565113888808) (lf 135802505322647) (lf 135802505322647)) (node (lf 52233044189211) (lf 9371981937213971415130) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277077) (lf 891787497707929608) (lf 3277077) (lf 3277077))) (node (node (lf 819742003734659206) (lf 1117018061242564708) (lf 972881979022753824) (lf 819742003734659206)) (node (lf 5570601027) (lf 864785692227010604) (lf 5570601027) (lf 5570601027)) (node (lf 53332690051105) (lf 1130488178797658132) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522881) (lf 828743704692031500) (lf 3522881) (lf 3522881))) (node (node (lf 11208532131) (lf 139650862661696) (lf 8191327237512327004198) (lf 11208532131)) (node (lf 13490512009) (lf 8486457137089800208438) (lf 13490512009) (lf 13490512009)) (node (lf 13355938164705535475786) (lf 1103500666968145956) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3309935) (lf 7453376395475658784780) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1105927) (lf 954848888546885643) (lf 8191264177221939052564) (lf 1105927)) (node (lf 103365704188044) (lf 7822320292945868685340) (lf 103365704188044) (lf 103365704188044)) (node (lf 121510599237829) (lf 8265123246295321624660) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089087) (lf 5534653800828964536328) (lf 2089087) (lf 2089087))) (node (node (lf 7600842271574581133446) (lf 1144019866924613643) (lf 7305649328194964455450) (lf 7600842271574581133446)) (node (lf 21072691242) (lf 1035933474257109032) (lf 21072691242) (lf 21072691242)) (node (lf 9224371956933029675210) (lf 1117019159479009382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244321) (lf 828753600028393480) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 126454307012636) (lf 7231889378995314442276) (lf 18143888187405)) (node (lf 5704818755) (lf 8043735273822407524396) (lf 5704818755) (lf 5704818755)) (node (lf 6913024067) (lf 1130496975025029142) (lf 6913024067) (lf 6913024067)) (node (lf 3490125) (lf 6272586616372495335436) (lf 3490125) (lf 3490125))) (node (node (lf 125905692565667) (lf 136353669906516) (lf 107764488110128) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 1144014369366818870) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538450182190) (lf 1103500667102363686) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3187075) (lf 675621315348185108) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 10469212171) (lf 972858889278324756) (lf 155659)) (node (lf 1035923583015338118) (lf 126459138850916) (lf 891817192172601406) (lf 1035923583015338118)) (node (lf 7449862223) (lf 8412697187890150195264) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 134703328297008) (lf 1859795) (lf 1859795))) (node (node (lf 109960827576452) (lf 5771689995) (lf 7969732112650693017622) (lf 109960827576452)) (node (lf 11215908654132681342992) (lf 1144000075715493916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151126) (lf 1026940568519524438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 7231790284410349322248) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 125351037157387) (lf 7969849208440028119066) (lf 10403111059)) (node (lf 96114251527134608588390430) (lf 7114244136) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832803997) (lf 1103489669972656136) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 909828288926007304) (lf 3457325) (lf 3457325))) (node (node (lf 6375612447) (lf 116559775957036) (lf 7453376408669798318116) (lf 6375612447)) (node (lf 56630151028807) (lf 8412724198492798189612) (lf 56630151028807) (lf 56630151028807)) (node (lf 65428391780391) (lf 1130512368456482842) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490139) (lf 6272631652368769122316) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204363) (lf 14227767307) (lf 828755799856988180) (lf 1204363)) (node (lf 7181000739) (lf 1008892084880736284) (lf 999917876880851032) (lf 7181000739)) (node (lf 1728595) (lf 9372062987713613070400) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 138003608961118) (lf 7986798647) (lf 7986798647))) (node (node (lf 6346382602072256233604) (lf 864785690750451723) (lf 855785094336987158) (lf 6346382602072256233604)) (node (lf 105015777091763) (lf 1116978477548781596) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622493385) (lf 139646433312854) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244301) (lf 8191029983444245594120) (lf 3244301) (lf 3244301))) (node (node (lf 954848892909928580) (lf 1144034160575987723) (lf 909820588183601184) (lf 954848892909928580)) (node (lf 175926223028272) (lf 1117019159478976552) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862875) (lf 1130494775330652172) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522871) (lf 891787500392595464) (lf 3522871) (lf 3522871))) (node (node (lf 53330676293649) (lf 12214681654) (lf 909828290939273254) (lf 53330676293649)) (node (lf 40136939708425) (lf 8412580088802280210486) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040037) (lf 1130494776941264932) (lf 2040037) (lf 2040037)) (node (lf 3539301) (lf 855760899175481356) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630683653) (lf 868363) (lf 999900282278887444) (lf 4630683653)) (node (lf 59926672416781) (lf 8264961085922410414108) (lf 8191327254005001420868) (lf 59926672416781)) (node (lf 51132995624981) (lf 9150593976835685220424) (lf 51132995624981) (lf 51132995624981)) (node (lf 16711884985) (lf 1130514570432561222) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302673) (lf 864791188308672523) (lf 972859990266806294) (lf 1302673)) (node (lf 9076653869361651925142) (lf 100061329932328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 8486529217773582450784) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 74774172925960) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 136348770959466) (lf 909835981346619424) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 8486367059599694495788) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517664) (lf 1130496974890811412) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227975) (lf 7453151215494289850380) (lf 3227975) (lf 3227975))) (node (node (lf 11476983971) (lf 123158724870216) (lf 909820588183650346) (lf 11476983971)) (node (lf 14564270277) (lf 1035927976699150390) (lf 14564270277) (lf 14564270277)) (node (lf 13355938164155175485482) (lf 1130496976098770982) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391859) (lf 8191327223218675843084) (lf 3391859) (lf 3391859)))) (node (node (node (lf 581639) (lf 981870490002604060) (lf 6051225692985136201750) (lf 581639)) (node (lf 4228259887) (lf 900805694495195164) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 9371927890719907987540) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438225983) (lf 6124949611188743929864) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288473613) (lf 1117002667811340360) (lf 7453232287984164061210) (lf 3288473613)) (node (lf 12953559213) (lf 954873077803057192) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 1130480481410842632) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 7969741112153366380552) (lf 3227941) (lf 3227941))) (node (node (lf 86322065875085) (lf 11543085096) (lf 101166076002340) (lf 86322065875085)) (node (lf 6778691653) (lf 954857686116761644) (lf 6778691653) (lf 6778691653)) (node (lf 15504007331) (lf 1130507970141470742) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 7231817308207136849932) (lf 3424597) (lf 3424597))) (node (node (lf 1026915284114751620) (lf 15301640278) (lf 12348932144) (lf 1026915284114751620)) (node (lf 119860392116362) (lf 8265042170506912530496) (lf 119860392116362) (lf 119860392116362)) (node (lf 974947) (lf 137999850258470) (lf 974947) (lf 974947)) (node (lf 3416479) (lf 693635709696950292) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 1138728) (lf 7969732111551181389844) (lf 548883)) (node (lf 26940786663461) (lf 15435907174) (lf 891820490707484740) (lf 26940786663461)) (node (lf 1827023) (lf 9371927879724791709760) (lf 1827023) (lf 1827023)) (node (lf 2040053) (lf 138002265882672) (lf 2040053) (lf 2040053))) (node (node (lf 352267) (lf 125351036780551) (lf 7305658333195195957270) (lf 352267)) (node (lf 100067571941522) (lf 981870487788011548) (lf 100067571941522) (lf 100067571941522)) (node (lf 48934106603593) (lf 1026943867054456918) (lf 48934106603593) (lf 48934106603593)) (node (lf 3482023) (lf 8191020976244990836744) (lf 3482023) (lf 3482023))) (node (node (lf 14161240211) (lf 126453166162006) (lf 90163174998048) (lf 14161240211)) (node (lf 140200686117039) (lf 1026940568519524392) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701915) (lf 1103492968507588616) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 7231979435594699227144) (lf 3244337) (lf 3244337))) (node (node (lf 4228112407) (lf 126455380754476) (lf 8191327236412815376420) (lf 4228112407)) (node (lf 56630687883331) (lf 9371954890327439704108) (lf 56630687883331) (lf 56630687883331)) (node (lf 13208400238163494748198) (lf 137999715434528) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3318163) (lf 7453223273088327909388) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 1138774) (lf 101165002260500) (lf 1597587)) (node (lf 95669055742090) (lf 1144000075715117084) (lf 7453367415764194721854) (lf 95669055742090)) (node (lf 6107619411) (lf 9150539933640156676168) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 1130512370872401982) (lf 16712130743) (lf 16712130743))) (node (node (lf 774704907278172292) (lf 981879282806915079) (lf 999900282413105174) (lf 774704907278172292)) (node (lf 105015777091735) (lf 864785690750451752) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454554312) (lf 9150593986731289870426) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211535) (lf 7305604282303086018568) (lf 3211535) (lf 3211535))) (node (node (lf 10256632915856606773254) (lf 1035951068658057312) (lf 111055640854560) (lf 10256632915856606773254)) (node (lf 106115624304824) (lf 1144050653250650152) (lf 106115624304824) (lf 106115624304824)) (node (lf 1144037465621479630) (lf 137998104920076) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3473723) (lf 972852293685411848) (lf 3473723) (lf 3473723))) (node (node (lf 10625756967207516225552) (lf 116561118134336) (lf 7453340380972290916390) (lf 10625756967207516225552)) (node (lf 1477229061188665352) (lf 9371810780636921724982) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 136354878750920) (lf 137999715532836) (lf 136354878750920) (lf 136354878750920)) (node (lf 3457383) (lf 891813890684928012) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221568645) (lf 16644137080) (lf 8191210134026410508308) (lf 13221568645)) (node (lf 11068532859376786243596) (lf 7379562406379015110684) (lf 8191327255104513048646) (lf 11068532859376786243596)) (node (lf 12544200349672429731860) (lf 1144024264971468872) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 893021) (lf 1130522267282505802) (lf 893021) (lf 893021))) (node (node (lf 1433739) (lf 1008906381418037302) (lf 101165404782618) (lf 1433739)) (node (lf 136902151184567) (lf 1116992771199516712) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765561280206010400794) (lf 1035951066711900256) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244315) (lf 828752500516749320) (lf 3244315) (lf 3244315))) (node (node (lf 981871590655615114) (lf 100066027552796) (lf 118754638495776) (lf 981871590655615114)) (node (lf 13624729795) (lf 7822320301741961707564) (lf 13624729795) (lf 13624729795)) (node (lf 15101321437) (lf 1103490770289606676) (lf 15101321437) (lf 15101321437)) (node (lf 3408201) (lf 5682272791614206427148) (lf 3408201) (lf 3408201))) (node (node (lf 2751766563) (lf 136352864600136) (lf 891813892698193962) (lf 2751766563)) (node (lf 14564270217) (lf 8412724203990356328502) (lf 14564270217) (lf 14564270217)) (node (lf 893029) (lf 1103486373450989606) (lf 893029) (lf 893029)) (node (lf 3252619) (lf 675621311187435540) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 85771235967004) (lf 7305604289999667413014) (lf 1630343)) (node (lf 7449468971) (lf 8265096193911231774748) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 9150593983432754987092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1720444884026638398) (lf 7231754255613330292744) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 9731940489) (lf 981901276328181844) (lf 7453250302382673575962) (lf 9731940489)) (node (lf 1564735) (lf 1144024264971190312) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 1130485978969063432) (lf 6241869853) (lf 6241869853)) (node (lf 3260711) (lf 7305676339897124077576) (lf 3260711) (lf 3260711))) (node (node (lf 103914386137229) (lf 14227767336) (lf 909817289648767012) (lf 103914386137229)) (node (lf 125908377182341) (lf 1008900880974135340) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603340847750594628) (lf 1130514567211335702) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3359063) (lf 8191048000041778364428) (lf 3359063) (lf 3359063))) (node (node (lf 30239321546787) (lf 17046683734) (lf 891820483057057840) (lf 30239321546787)) (node (lf 5033730061) (lf 954868679890862144) (lf 5033730061) (lf 5033730061)) (node (lf 2023669) (lf 1130507971483648042) (lf 2023669) (lf 2023669)) (node (lf 3539325) (lf 7305604288900155785236) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 12214919222) (lf 7010510426915794632724) (lf 1138821)) (node (lf 1333091880732508196) (lf 17046683754) (lf 107764488454212) (lf 1333091880732508196)) (node (lf 15101190345) (lf 9150593972437638709312) (lf 15101190345) (lf 15101190345)) (node (lf 8523817079) (lf 16442572848) (lf 8523817079) (lf 8523817079))) (node (node (lf 1400971) (lf 126450682626059) (lf 828755799991205910) (lf 1400971)) (node (lf 20669825044) (lf 8486511165991677591580) (lf 20669825044) (lf 20669825044)) (node (lf 66526426882121) (lf 1035953265466703958) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 6051207670890045292552) (lf 3178761) (lf 3178761))) (node (node (lf 5704425477) (lf 136348770959446) (lf 972867685371379744) (lf 5704425477)) (node (lf 864796144030826654) (lf 1144034160575987752) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364451415) (lf 1130525561388253192) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391797) (lf 8191210127429340741640) (lf 3391797) (lf 3391797))) (node (node (lf 12819095707) (lf 105565330604086) (lf 7969759143044550311974) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 9371972904725949218860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 16845832224) (lf 15503777959) (lf 15503777959)) (node (lf 3440993) (lf 7305658327697637818380) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 15033491552) (lf 909808493555744788) (lf 872488965)) (node (lf 26941055131685) (lf 7822194192156302082076) (lf 8191246185913173721150) (lf 26941055131685)) (node (lf 14295916739) (lf 109958277021768) (lf 14295916739) (lf 14295916739)) (node (lf 1144050661371723958) (lf 1130525565012131902) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 647185) (lf 1035922481624170540) (lf 7969849206241004863510) (lf 647185)) (node (lf 105015642841239) (lf 981879282806915112) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007624) (lf 9150612001129799385178) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326223) (lf 747672307484590088) (lf 3326223) (lf 3326223))) (node (node (lf 819742003734659206) (lf 1117015860944044043) (lf 111063023042592) (lf 819742003734659206)) (node (lf 12953551032) (lf 8412535047308448284716) (lf 12953551032) (lf 12953551032)) (node (lf 1144037465621381278) (lf 1130514566540247052) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3350935) (lf 6051198665889813790732) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 125357211287616) (lf 7969876236634862157862) (lf 2885984291)) (node (lf 110514274869385) (lf 9150485880549023481910) (lf 110514274869385) (lf 110514274869385)) (node (lf 59930564976683) (lf 1130507971080994852) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457387) (lf 7453340366678639755276) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074183301) (lf 85770966990876) (lf 7453376399873705295892) (lf 11074183301)) (node (lf 103365704237220) (lf 8265006121918684200988) (lf 972888577569128522) (lf 103365704237220)) (node (lf 119311307530389) (lf 1035944469373567060) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007261) (lf 134704670818392) (lf 2007261) (lf 2007261))) (node (node (lf 1695879) (lf 981890277923356683) (lf 909811792090497050) (lf 1695879)) (node (lf 16644513974) (lf 105558888153128) (lf 16644513974) (lf 16644513974)) (node (lf 122610245066955) (lf 1144037459111002208) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 7969732104954111623176) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236565) (lf 10469687324) (lf 7969741127546529169444) (lf 18143888236565)) (node (lf 15235375299) (lf 900814490588217388) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 1130488178931875862) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 7453160222693544607756) (lf 3162443) (lf 3162443))) (node (node (lf 55528357437477) (lf 123159530176596) (lf 7453376411968333201450) (lf 55528357437477)) (node (lf 6107553867) (lf 9371972910223507357750) (lf 6107553867) (lf 6107553867)) (node (lf 61030076833871) (lf 1103490771497566246) (lf 61030076833871) (lf 61030076833871)) (node (lf 3449251) (lf 7305586274501646270484) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205138888510980100) (lf 94560953106439) (lf 747680004065984534) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 9150539909450900865052) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 9371972926716181774420) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148555360443547838) (lf 630578722004631560) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1543675923) (lf 1117009263874179083) (lf 909811792090628122) (lf 1543675923)) (node (lf 8523358271) (lf 1026937269984591912) (lf 8523358271) (lf 8523358271)) (node (lf 761941) (lf 1103473177297993736) (lf 761941) (lf 761941)) (node (lf 3424553) (lf 882780298319101960) (lf 3424553) (lf 3424553))) (node (node (lf 990895282651873428) (lf 15301640232) (lf 891813892295540772) (lf 990895282651873428)) (node (lf 8412670170696942895236) (lf 1116987273641639980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603340847750348836) (lf 137999044313114) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3178841) (lf 765688905285763084) (lf 3178841) (lf 3178841))) (node (node (lf 56628540203047) (lf 14630600794) (lf 972886377069330480) (lf 56628540203047)) (node (lf 12249124504285399777292) (lf 9371900858127027437632) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2007219) (lf 1103492970789290026) (lf 2007219) (lf 2007219)) (node (lf 3441023) (lf 738671705165398036) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 9060024331) (lf 882786895388737556) (lf 286725)) (node (lf 127005338427555) (lf 15033253984) (lf 999917870841004080) (lf 127005338427555)) (node (lf 7449731147) (lf 1116998268757917760) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 16845832240) (lf 2056419) (lf 2056419))) (node (node (lf 900799099506311300) (lf 105557411561483) (lf 999881586956828694) (lf 900799099506311300)) (node (lf 35737416605737) (lf 1035913683047989276) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 1144030862041235540) (lf 52232641372183) (lf 52232641372183)) (node (lf 3219847) (lf 666607514862911496) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 119856096297046) (lf 972878684917268506) (lf 10403094675)) (node (lf 4228309023) (lf 119852807929896) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 134702523547656) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 855785093397463048) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 100067101294636) (lf 7453340379872779288612) (lf 2214846491)) (node (lf 47833655337027) (lf 981879283881033772) (lf 47833655337027) (lf 47833655337027)) (node (lf 1892455) (lf 138001058578458) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 909804095509102604) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204359) (lf 13422362635) (lf 8191102047635353419796) (lf 1204359)) (node (lf 3020251171) (lf 954848888546983964) (lf 972888582535184458) (lf 3020251171)) (node (lf 1646737) (lf 9371981922920320254016) (lf 1646737) (lf 1646737)) (node (lf 8523800663) (lf 138002266783818) (lf 8523800663) (lf 8523800663))) (node (node (lf 80999653353768227677749252) (lf 136348770959400) (lf 972859988790083606) (lf 80999653353768227677749252)) (node (lf 1396180759832092710) (lf 9371972895929856196636) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 12691792317210438565960) (lf 1117019159478976598) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326217) (lf 7305586267904576503816) (lf 3326217) (lf 3326217))) (node (node (lf 954848892909928580) (lf 119856096428122) (lf 972868784883023904) (lf 954848892909928580)) (node (lf 1144019320927797406) (lf 125351439925288) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105785658228184424395685918) (lf 137998104789004) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359031) (lf 7453376393276635529224) (lf 3359031) (lf 3359031))) (node (node (lf 999903581552459926) (lf 123157516910646) (lf 855785095410728998) (lf 999903581552459926)) (node (lf 1035941177349128326) (lf 1144008871808679980) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040039) (lf 138002265882656) (lf 2040039) (lf 2040039)) (node (lf 3424613) (lf 7453250294686092181516) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 15436144742) (lf 891813891221798932) (lf 2483134469)) (node (lf 59926403964941) (lf 774704904928591900) (lf 7453376426261984362564) (lf 59926403964941)) (node (lf 1744981) (lf 9150566955237920948296) (lf 1744981) (lf 1744981)) (node (lf 25233924184) (lf 1130525565414785092) (lf 25233924184) (lf 25233924184))) (node (node (lf 81605370723245044590002182) (lf 1144008872412823596) (lf 7969885235038023893014) (lf 81605370723245044590002182)) (node (lf 135801968320663) (lf 1116987273641295912) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398212635) (lf 1117012562409242714) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162391) (lf 909801896485847048) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 1117019160485757030) (lf 891820483057057824) (lf 1269787)) (node (lf 5033746499) (lf 8043645201829859950636) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 137998641659924) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 7010429357724455305228) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 116561655005256) (lf 972868786359828518) (lf 11476967587)) (node (lf 14564270277) (lf 981884780365398070) (lf 14564270277) (lf 14564270277)) (node (lf 13355938164705535475754) (lf 1103503965503078436) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3342703) (lf 7969885229540465754124) (lf 3342703) (lf 3342703)))) (node (node (node (lf 73735) (lf 954848892238331932) (lf 8191327227616722354196) (lf 73735)) (node (lf 1433647) (lf 900805693153017884) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 8412697198885266473044) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826975227999) (lf 5682227753418909384712) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1187857) (lf 954873077803057159) (lf 7453223280784909303834) (lf 1187857)) (node (lf 21072691226) (lf 105560230330408) (lf 21072691226) (lf 21072691226)) (node (lf 9224371956933029675162) (lf 1144040757645885542) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277089) (lf 7231871349203642138632) (lf 3277089) (lf 3277089))) (node (node (lf 51129505521677) (lf 10469851164) (lf 7305676355290286866468) (lf 51129505521677)) (node (lf 5704851525) (lf 8265096202707324796972) (lf 5704851525) (lf 5704851525)) (node (lf 15369789635) (lf 137998776008726) (lf 15369789635) (lf 15369789635)) (node (lf 3457359) (lf 693631311650439180) (lf 3457359) (lf 3457359))) (node (node (lf 125905692565637) (lf 139652204838996) (lf 108863999754288) (lf 125905692565637)) (node (lf 981897982089117834) (lf 9372062982216054931510) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503516619794991923246) (lf 1130522264866586662) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3219847) (lf 6051225691885624573972) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 10470121500) (lf 828752501322055700) (lf 286731)) (node (lf 1035927981061849222) (lf 15301689444) (lf 909831590682116158) (lf 1035927981061849222)) (node (lf 12322920488879339946054) (lf 8486484164185122619456) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1859763) (lf 134703462531120) (lf 1859763) (lf 1859763))) (node (node (lf 1138699) (lf 119852807553035) (lf 8191093041535610290198) (lf 1138699)) (node (lf 11215908654132681310224) (lf 8265123215508996046876) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511405016791359471638) (lf 119853881704534) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3285391) (lf 7305577260705321746440) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 125353654517846) (lf 7969876230037792391194) (lf 12013723795)) (node (lf 106115691372719) (lf 136347495612456) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 1130511267736879112) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 972878683709308936) (lf 3522861) (lf 3522861))) (node (node (lf 2080595991) (lf 11543429164) (lf 7969885242734605287460) (lf 2080595991)) (node (lf 56630687899719) (lf 8486511174787770613804) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 1130514567479771162) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539291) (lf 828752500785184780) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335435) (lf 14228217940) (lf 7305676346494193844244) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1026906483658653724) (lf 118759604731992) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 8043735289215570313288) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 16845832302) (lf 7986667575) (lf 7986667575))) (node (node (lf 702640716170477700) (lf 900814492802809900) (lf 882806692101259286) (lf 702640716170477700)) (node (lf 101717107957927) (lf 1144000075715657756) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930389) (lf 1144050653250650198) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260685) (lf 675614718278418440) (lf 3260685) (lf 3260685))) (node (node (lf 116558702747780) (lf 1144034161448697946) (lf 972870983906312224) (lf 116558702747780)) (node (lf 175926223028256) (lf 1144040757645852712) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862863) (lf 1103475376589717516) (lf 140202833862863) (lf 140202833862863)) (node (lf 3359035) (lf 7969903241739952013320) (lf 3359035) (lf 3359035))) (node (node (lf 10625612834976808796176) (lf 136351656640566) (lf 972878685722574886) (lf 10625612834976808796176)) (node (lf 48933166964745) (lf 8486367065097252634678) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876169) (lf 1103475378200330276) (lf 1876169) (lf 1876169)) (node (lf 3359079) (lf 891789696731316236) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9463472261) (lf 1138794) (lf 7305766418486741418004) (lf 9463472261)) (node (lf 59926403915789) (lf 8412535038512355262492) (lf 7969903275824812474438) (lf 59926403915789)) (node (lf 51133264076821) (lf 9371954905720602493000) (lf 51133264076821) (lf 51133264076821)) (node (lf 1121531563521802424) (lf 1103500669249847366) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433745) (lf 954863185889493046) (lf 738675003700281370) (lf 1433745)) (node (lf 9076626847213796245654) (lf 1008906378532012072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955625001034) (lf 1026943867457142880) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326231) (lf 6125057697579801018376) (lf 3326231) (lf 3326231))) (node (node (lf 120407060603027) (lf 139647305891946) (lf 972886377069330464) (lf 120407060603027)) (node (lf 13624713411) (lf 864785693569187884) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457348640) (lf 137998641790996) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260743) (lf 7969660049559096819724) (lf 3260743) (lf 3260743))) (node (node (lf 12013854883) (lf 125357748158536) (lf 972870983906361386) (lf 12013854883)) (node (lf 119310502109321) (lf 1116992771199778870) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742821) (lf 137999849750566) (lf 7315742821) (lf 7315742821)) (node (lf 3424627) (lf 5682272796012252938260) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122439) (lf 1008892084880637963) (lf 6125012669280108625942) (lf 1122439)) (node (lf 7449485359) (lf 9150485866255372320796) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 8412724220483030745172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884563640414) (lf 6272523563778688778248) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214731785) (lf 1117002666804314123) (lf 7969741122048971030554) (lf 2214731785)) (node (lf 12953559197) (lf 1026930672914726952) (lf 12953559197) (lf 12953559197)) (node (lf 6510321755) (lf 1103463281693196296) (lf 6510321755) (lf 6510321755)) (node (lf 3162407) (lf 747672312316477448) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186389) (lf 12214255656) (lf 855774093315014692) (lf 103914386186389)) (node (lf 117111478853827) (lf 9150539918246993887276) (lf 117111478853827) (lf 117111478853827)) (node (lf 1035953273856082082) (lf 1103489670912180246) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473749) (lf 7305604284502109274124) (lf 3473749) (lf 3473749))) (node (node (lf 125355399856260) (lf 15435874390) (lf 891817184522125360) (lf 125355399856260)) (node (lf 981897982089117834) (lf 900825485704495168) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974931) (lf 134701583302698) (lf 974931) (lf 974931)) (node (lf 3441021) (lf 828747003763834900) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 11543830572) (lf 8191093040436098662420) (lf 548899)) (node (lf 22542605918217) (lf 136354877866086) (lf 909834889216999492) (lf 22542605918217)) (node (lf 13893198023) (lf 8412724209487914467392) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 134704670638128) (lf 2007269) (lf 2007269))) (node (node (lf 614411) (lf 125351036780555) (lf 7453232285785140805654) (lf 614411)) (node (lf 2523172) (lf 9150566931048665137180) (lf 2523172) (lf 2523172)) (node (lf 66526426882133) (lf 123152416637014) (lf 66526426882133) (lf 66526426882133)) (node (lf 3514795) (lf 666607519023661064) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 9329000534) (lf 882795691481792544) (lf 1220629)) (node (lf 140200686117023) (lf 1035947767908483112) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701911) (lf 1130514566271811592) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260721) (lf 7305766411889671651336) (lf 3260721) (lf 3260721))) (node (node (lf 6375596055) (lf 11543593004) (lf 972867686848200740) (lf 6375596055)) (node (lf 56630687948871) (lf 8486529189186280128556) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007367) (lf 137999849668640) (lf 15504007367) (lf 15504007367)) (node (lf 3342687) (lf 7969732107153134878732) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597603) (lf 14630838362) (lf 855765297221992468) (lf 1597603)) (node (lf 94569476931722) (lf 6715389547731715719196) (lf 7969876249829001691198) (lf 94569476931722)) (node (lf 5839151123) (lf 9371900862525073948744) (lf 5839151123) (lf 5839151123)) (node (lf 17114783975) (lf 1130514569895690302) (lf 17114783975) (lf 17114783975))) (node (node (lf 139271) (lf 981879286095626284) (lf 101165136986134) (lf 139271)) (node (lf 135802505339063) (lf 900814488306286632) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866671304) (lf 9371954915616207143002) (lf 123159866671304) (lf 123159866671304)) (node (lf 3244303) (lf 7453178234893030866952) (lf 3244303) (lf 3244303))) (node (node (lf 10256777031044682629126) (lf 123152416636939) (lf 118753161773088) (lf 10256777031044682629126)) (node (lf 106115624304824) (lf 7379517379178834346028) (lf 106115624304824) (lf 106115624304824)) (node (lf 1008928926708908190) (lf 1130507969470382092) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506491) (lf 5534689831825006821388) (lf 3506491) (lf 3506491))) (node (node (lf 10625756967207516209168) (lf 12885606464) (lf 7969849215037097885734) (lf 10625756967207516209168)) (node (lf 1477229061188648968) (lf 900819986804178998) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 61030211084363) (lf 134702523777060) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359083) (lf 909828289194442764) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000375941) (lf 17046757502) (lf 7305793440084505690132) (lf 10000375941)) (node (lf 103915460059301) (lf 7822284264148849655836) (lf 972886378545872966) (lf 103915460059301)) (node (lf 12544200348022960848916) (lf 9372062992111659581512) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 25502253148) (lf 1130525565817438282) (lf 25502253148) (lf 25502253148))) (node (node (lf 1695883) (lf 100064887128118) (lf 855768595756744730) (lf 1695883)) (node (lf 12886417590) (lf 1144014369366392872) (lf 12886417590) (lf 12886417590)) (node (lf 12765570287405265141786) (lf 9150621011627589025888) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 7231862342004387381256) (lf 3277083) (lf 3277083))) (node (node (lf 981870491076804746) (lf 105563585773596) (lf 828753601907441700) (lf 981870491076804746)) (node (lf 14161600707) (lf 900814489246040108) (lf 14161600707) (lf 14161600707)) (node (lf 15101321433) (lf 1130514567077117972) (lf 15101321433) (lf 15101321433)) (node (lf 3424585) (lf 675616912067182604) (lf 3424585) (lf 3424585))) (node (node (lf 3020202019) (lf 139651399532616) (lf 909828291207708714) (lf 3020202019)) (node (lf 1646729) (lf 8486511180285328752694) (lf 1646729) (lf 1646729)) (node (lf 7315693613) (lf 1130507971215212582) (lf 7315693613) (lf 7315693613)) (node (lf 3375481) (lf 828744804740546580) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122313) (lf 1116978477548142603) (lf 7453178242589612261398) (lf 1122313)) (node (lf 4228243495) (lf 8412670146501176623132) (lf 4228243495) (lf 4228243495)) (node (lf 48934106587159) (lf 9371954912317672259668) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310257855) (lf 7305541231908302716936) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1187981) (lf 1008922874092453972) (lf 7969759136447480545306) (lf 1187981)) (node (lf 4362592311) (lf 116554004594728) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 1130488177992351752) (lf 6510321749) (lf 6510321749)) (node (lf 3309863) (lf 7453250292487068925960) (lf 3309863) (lf 3309863))) (node (node (lf 121506572181645) (lf 704552) (lf 972867685371478052) (lf 121506572181645)) (node (lf 1026937276696404162) (lf 1026915279752052780) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1603340847750594596) (lf 1103500666028621846) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3408215) (lf 693631315811188748) (lf 3408215) (lf 3408215))) (node (node (lf 30239724216359) (lf 123159932829786) (lf 909834881834975280) (lf 30239724216359)) (node (lf 6241738765) (lf 8265096213702441074752) (lf 6241738765) (lf 6241738765)) (node (lf 2056437) (lf 1103489672254357546) (lf 2056437) (lf 2056437)) (node (lf 3359103) (lf 7453178241490100633620) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 12214951990) (lf 7231871355800711905300) (lf 1204357)) (node (lf 1333091880732491784) (lf 139654620758136) (lf 909835988728627270) (lf 1333091880732491784)) (node (lf 1695945) (lf 1026926275271098432) (lf 1695945) (lf 1695945)) (node (lf 8121147495) (lf 16845226032) (lf 8121147495) (lf 8121147495))) (node (node (lf 1663115) (lf 9060565032) (lf 7453250300183650320406) (lf 1663115)) (node (lf 1499191) (lf 1008892085552283676) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 125351439925334) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 6124994647185017716744) (lf 3211529) (lf 3211529))) (node (node (lf 10182981046450943836164) (lf 139646433148939) (lf 91262686642208) (lf 10182981046450943836164)) (node (lf 1144019871287656622) (lf 1026943867054456872) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825364451359) (lf 137997836992520) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424565) (lf 7305793433487435923464) (lf 3424565) (lf 3424565))) (node (node (lf 14966579355) (lf 109963377180726) (lf 101166210220070) (lf 14966579355)) (node (lf 927851487757353094) (lf 1035922479409578028) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1108012517094375590) (lf 138001460477984) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490145) (lf 7453232280287582666764) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409359877) (lf 15033171979) (lf 972858889278455828) (lf 1409359877)) (node (lf 26941055131661) (lf 774704903586414620) (lf 891817187206545470) (lf 26941055131661)) (node (lf 14295916691) (lf 1117002666804428872) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 138001460871230) (lf 2039929) (lf 2039929))) (node (node (lf 253963) (lf 94567328989228) (lf 8191210135125922136086) (lf 253963)) (node (lf 100617327796375) (lf 1008900880973791272) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454554312) (lf 9371972930014716657754) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178773) (lf 74770012176392) (lf 3178773) (lf 3178773))) (node (node (lf 86871553228934) (lf 1144037459110920203) (lf 118759604551712) (lf 86871553228934)) (node (lf 1597507) (lf 819749697295401004) (lf 1597507) (lf 1597507)) (node (lf 1144036915530023070) (lf 1130525561656688652) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3408193) (lf 6124985642184786214924) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 126456722931776) (lf 7969885243834116915238) (lf 2886000675)) (node (lf 14564270279) (lf 954863182332723254) (lf 14564270279) (lf 14564270279)) (node (lf 61030076801099) (lf 1103489671851704356) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506539) (lf 7969849200743446724620) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13221666949) (lf 819740903416971292) (lf 7969885233938512265236) (lf 13221666949)) (node (lf 95119165653132) (lf 8486367050803601473564) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510330785989) (lf 116555346788436) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007229) (lf 138003205701720) (lf 2007229) (lf 2007229))) (node (node (lf 1433759) (lf 1008911876090232843) (lf 972862187813208090) (lf 1433759)) (node (lf 136352328261814) (lf 981890277923356712) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066907) (lf 9372063005305799114848) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 8191093033839028895752) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236557) (lf 119857237147676) (lf 765702099828031524) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 9150485875051465343020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 137998775877654) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 7969669056758351577100) (lf 3195211) (lf 3195211))) (node (node (lf 6778331173) (lf 125358553464916) (lf 7969903260431649685546) (lf 6778331173)) (node (lf 6107521091) (lf 9150620988537844842550) (lf 6107521091) (lf 6107521091)) (node (lf 61030076833839) (lf 1130512369261789222) (lf 61030076833839) (lf 61030076833839)) (node (lf 3473785) (lf 7453160227091591118868) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760605864921497911300) (lf 94567060045864) (lf 82466593570838) (lf 79791760605864921497911300)) (node (lf 12819226795) (lf 9371900838335818137628) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470535) (lf 1035944469642133588) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204511576254) (lf 5534689829625983565832) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1812111379) (lf 1117009265149542484) (lf 972862187813339162) (lf 1812111379)) (node (lf 69823350956087) (lf 1035944469373550632) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820701) (lf 1130494775062216712) (lf 6241820701) (lf 6241820701)) (node (lf 3162411) (lf 891787497708060680) (lf 3162411) (lf 3162411))) (node (node (lf 990895282651873420) (lf 15435874344) (lf 909828290805055524) (lf 990895282651873420)) (node (lf 1026937276495052932) (lf 1144008871808516140) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789637) (lf 1130493676758532122) (lf 15369789637) (lf 15369789637)) (node (lf 3227993) (lf 101164465258508) (lf 3227993) (lf 3227993))) (node (node (lf 88858040197222780681601030) (lf 136354072559706) (lf 999907975236206640) (lf 88858040197222780681601030)) (node (lf 1495254456089477132) (lf 981890277923536960) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 2056439) (lf 1130514568553513002) (lf 2056439) (lf 2056439)) (node (lf 3473791) (lf 747678904554356756) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 548869) (lf 9060401163) (lf 891794094777696276) (lf 548869)) (node (lf 127005875298467) (lf 136354475212896) (lf 118754638495792) (lf 127005875298467)) (node (lf 6375989319) (lf 1144019866924793920) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 134702925594672) (lf 2056403) (lf 2056403))) (node (node (lf 109960357789828) (lf 109960223064104) (lf 6125057705276382412822) (lf 109960357789828)) (node (lf 91880723694654925561987088) (lf 85769021210652) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 65427317907479) (lf 9372062998708729348180) (lf 65427317907479) (lf 65427317907479)) (node (lf 3227907) (lf 828743704423596040) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 123154362794070) (lf 999900282681540634) (lf 12013707411)) (node (lf 8523341879) (lf 123151745466408) (lf 8523341879) (lf 8523341879)) (node (lf 15101305045) (lf 138001058430984) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 882806691161735176) (lf 3326251) (lf 3326251))) (node (node (lf 2214846487) (lf 105564659515436) (lf 7305793448880598712356) (lf 2214846487)) (node (lf 56629748359235) (lf 9150566939844758159404) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808365607) (lf 1130507970409906202) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440987) (lf 972854491231813644) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335431) (lf 13422911560) (lf 747678909386244116) (lf 1335431)) (node (lf 7181017131) (lf 85767678656540) (lf 999910180299456586) (lf 7181017131)) (node (lf 1843345) (lf 1116998268758081600) (lf 1843345) (lf 1843345)) (node (lf 8523800631) (lf 134704671424600) (lf 8523800631) (lf 8523800631))) (node (node (lf 95118293082253) (lf 139646432772107) (lf 999881586956959766) (lf 95118293082253)) (node (lf 1396180759832092694) (lf 1035913683316555804) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 12691900407449987498068) (lf 1144040757645852758) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3178765) (lf 7453160220494521352200) (lf 3178765) (lf 3178765))) (node (node (lf 116558702747794) (lf 1117012562409111563) (lf 101166478606368) (lf 116558702747794)) (node (lf 1581121) (lf 1144039658134208552) (lf 1581121) (lf 1581121)) (node (lf 105785658223678075989245982) (lf 1103472078054785036) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408183) (lf 7969885227341442498568) (lf 3408183) (lf 3408183))) (node (node (lf 35736342749213) (lf 125356540198966) (lf 882806693175001126) (lf 35736342749213)) (node (lf 1646665) (lf 9372062976718496792620) (lf 1646665) (lf 1646665)) (node (lf 1892553) (lf 138003608223776) (lf 1892553) (lf 1892553)) (node (lf 3457381) (lf 7969759128750899150860) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 15435874315) (lf 909828289731313684) (lf 4630618117)) (node (lf 26941055082509) (lf 7379517370382741323804) (lf 7969885260326791331908) (lf 26941055082509)) (node (lf 48933972369429) (lf 9371927884122838220872) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130777) (lf 134703328641092) (lf 16712130777) (lf 16712130777))) (node (node (lf 1187979) (lf 1144008871808172043) (lf 8191246163922941165590) (lf 1187979)) (node (lf 7010591510958326464662) (lf 1144008871808172072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905995) (lf 1144034160576118874) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227927) (lf 972852292208558088) (lf 3227927) (lf 3227927))) (node (node (lf 6107144219) (lf 1117019160754192486) (lf 909834881834975264) (lf 6107144219)) (node (lf 5570650179) (lf 8265006130714777223212) (lf 5570650179) (lf 5570650179)) (node (lf 53332555800609) (lf 1130493676355878932) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162439) (lf 7231790286609372577804) (lf 3162439) (lf 3162439))) (node (node (lf 12013838499) (lf 13422477384) (lf 101166478655530) (lf 12013838499)) (node (lf 1646789) (lf 1008906378532274230) (lf 1646789) (lf 1646789)) (node (lf 13355938164705535279146) (lf 1130525563267301412) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3482023) (lf 8191264172823892541452) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 85767678558219) (lf 972858890755178516) (lf 188423)) (node (lf 3288719403) (lf 8043681221830785957916) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 981901274113589332) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975227967) (lf 630578716770140168) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1140957193) (lf 1008916276754251848) (lf 6272640667264605274138) (lf 1140957193)) (node (lf 172627486654490) (lf 1116998268757737512) (lf 172627486654490) (lf 172627486654490)) (node (lf 9224371956933029609626) (lf 9372063008604333998182) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293473) (lf 7305658325498614562824) (lf 3293473) (lf 3293473))) (node (node (lf 10478164982626875817996) (lf 136349911810076) (lf 7453250307880231714852) (lf 10478164982626875817996)) (node (lf 6778593349) (lf 8412670155297269645356) (lf 6778593349) (lf 6778593349)) (node (lf 15369789603) (lf 138001058545686) (lf 15369789603) (lf 15369789603)) (node (lf 3375445) (lf 828747003226963980) (lf 3375445) (lf 3375445))) (node (node (lf 94569074278532) (lf 14630469718) (lf 111063023042608) (lf 94569074278532)) (node (lf 113263322349706) (lf 7822320312737077985344) (lf 113263322349706) (lf 113263322349706)) (node (lf 13503584176538449985582) (lf 1103503965637296166) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3375485) (lf 6125012668180596998164) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548875) (lf 1105960) (lf 7231862348601457147924) (lf 548875)) (node (lf 1035927981531652230) (lf 136354743648356) (lf 972881985465417790) (lf 1035927981531652230)) (node (lf 1695947) (lf 981890278997311552) (lf 1695947) (lf 1695947)) (node (lf 1728691) (lf 138001997414448) (lf 1728691) (lf 1728691))) (node (node (lf 106507) (lf 123154362794024) (lf 747680004737122326) (lf 106507)) (node (lf 12282388643) (lf 8412697168098940895260) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 1117012562409111638) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 7453151213295266594824) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 126452897726550) (lf 8191264180520473935898) (lf 14161207443)) (node (lf 106115691372703) (lf 139646433148968) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034775) (lf 1103490769484300296) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 999900281473581064) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 119858310889516) (lf 8191246171619522560036) (lf 4228112411)) (node (lf 47834057990211) (lf 1008900881645305900) (lf 47834057990211) (lf 47834057990211)) (node (lf 13208400242012121219142) (lf 1130525562596212762) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162463) (lf 7010501415318493364236) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597579) (lf 1106006) (lf 7453250299084138692628) (lf 1597579)) (node (lf 783720904639398026) (lf 85769020833820) (lf 122058139615326) (lf 783720904639398026)) (node (lf 6107603027) (lf 8265096218100487585864) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 1130511271360757822) (lf 17114800375) (lf 17114800375))) (node (node (lf 774698310208405636) (lf 954857688331354156) (lf 891813891356016662) (lf 774698310208405636)) (node (lf 101717107957911) (lf 9372062967922403770396) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762026697) (lf 8412724223781565628506) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293453) (lf 693629111553441800) (lf 3293453) (lf 3293453))) (node (node (lf 1237015) (lf 1026943869403299936) (lf 12348424224) (lf 1237015)) (node (lf 175926222913568) (lf 136347495776296) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862815) (lf 1130496974353940492) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391803) (lf 8191264170624869285896) (lf 3391803) (lf 3391803))) (node (node (lf 10625756950164884652048) (lf 139650191573046) (lf 999900283486847014) (lf 10625756950164884652048)) (node (lf 48933166948361) (lf 864791191127326774) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711983305) (lf 1130496975964553252) (lf 16711983305) (lf 16711983305)) (node (lf 3408231) (lf 909804095509233676) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10000343173) (lf 16643981319) (lf 7453340371076686266388) (lf 10000343173)) (node (lf 11068532859376786292772) (lf 8486322014807327686684) (lf 8191264204709729747014) (lf 11068532859376786292772)) (node (lf 48933972254741) (lf 9150620998433449492552) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089211) (lf 1130525565549002822) (lf 2089211) (lf 2089211))) (node (node (lf 1695889) (lf 100064886964278) (lf 747682203089240090) (lf 1695889)) (node (lf 9076653869361651826838) (lf 1026920777309929512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955625000986) (lf 9150612004428334268512) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162395) (lf 6272631650169745866760) (lf 3162395) (lf 3162395))) (node (node (lf 711654513434574986) (lf 10469310492) (lf 108859033698336) (lf 711654513434574986)) (node (lf 14161584323) (lf 9150449846254446313516) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 1130507970007253012) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293511) (lf 8191020978444014092300) (lf 3293511) (lf 3293511))) (node (node (lf 15235080355) (lf 126457259802696) (lf 855785095679164458) (lf 15235080355)) (node (lf 13490495625) (lf 9150566945342316298294) (lf 13490495625) (lf 13490495625)) (node (lf 893035) (lf 134702523793446) (lf 893035) (lf 893035)) (node (lf 3506547) (lf 675621310113693716) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1237127) (lf 1008892087766876188) (lf 828747003898052630) (lf 1237127)) (node (lf 3154468903) (lf 954848888681562140) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 8486511196778003169364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720444884563640382) (lf 630578717843881992) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3288473609) (lf 1117002668079775816) (lf 828755800259641370) (lf 3288473609)) (node (lf 12684992669) (lf 109958276907048) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 1130484879457419272) (lf 6241869909) (lf 6241869909)) (node (lf 3211559) (lf 765686706665242632) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186381) (lf 12885426216) (lf 882795691481890852) (lf 103914386186381)) (node (lf 125908377182403) (lf 9371900847131911159852) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 1103490770423824406) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 7453178237092054122508) (lf 3490133) (lf 3490133))) (node (node (lf 125355869642884) (lf 868438) (lf 909831583300042800) (lf 125355869642884)) (node (lf 6241738821) (lf 9150485886046581620800) (lf 6241738821) (lf 6241738821)) (node (lf 811091) (lf 138000118186026) (lf 811091) (lf 811091)) (node (lf 3473789) (lf 7010456383720266088468) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543085067) (lf 747678905225494548) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 139653412798566) (lf 972885284000301124) (lf 26940786663433)) (node (lf 14966972619) (lf 8486511185782886891584) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 134705073340464) (lf 2007253) (lf 2007253))) (node (node (lf 1155211) (lf 125353654517800) (lf 7969741119849947774998) (lf 1155211)) (node (lf 2523156) (lf 9371927859933582409756) (lf 2523156) (lf 2523156)) (node (lf 53332287348809) (lf 1117015860944044118) (lf 53332287348809) (lf 53332287348809)) (node (lf 3547567) (lf 5682272789415183171592) (lf 3547567) (lf 3547567))) (node (node (lf 5704425491) (lf 136348502523990) (lf 891802890870751264) (lf 5704425491)) (node (lf 140200551833775) (lf 119853881704488) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701903) (lf 1103500665089097736) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309873) (lf 7453340364479616499720) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 136350985551916) (lf 828755801064947750) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 1026915280154820652) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007335) (lf 138000118136864) (lf 15504007335) (lf 15504007335)) (node (lf 3375457) (lf 738667312084975628) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 14630469643) (lf 882786895388868628) (lf 7158066364012550996100)) (node (lf 95668988559498) (lf 7084324429206577840156) (lf 7453376422963449479230) (lf 95668988559498)) (node (lf 6107586627) (lf 981894675970048072) (lf 6107586627) (lf 6107586627)) (node (lf 17114783927) (lf 1103500668712976446) (lf 17114783927) (lf 17114783927))) (node (node (lf 253969) (lf 1026915279751708679) (lf 7305766419586253045782) (lf 253969)) (node (lf 101717107859607) (lf 954857684640038952) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007636) (lf 8486529214475047567450) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260687) (lf 7969687068957837836296) (lf 3260687) (lf 3260687))) (node (node (lf 10256777044239291965446) (lf 123154631311456) (lf 104465953177632) (lf 10256777044239291965446)) (node (lf 12953567420) (lf 819749695953223724) (lf 12953567420) (lf 12953567420)) (node (lf 1144037465621479582) (lf 1103490769752735756) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522875) (lf 5682263784414951669772) (lf 3522875) (lf 3522875))) (node (node (lf 1335331) (lf 119859653066816) (lf 7305793449980110340134) (lf 1335331)) (node (lf 13490512069) (lf 8265042165009354391606) (lf 13490512069) (lf 13490512069)) (node (lf 61030211084331) (lf 138001058660388) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391851) (lf 972878683977744396) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074117765) (lf 17046683659) (lf 7969876226739257507860) (lf 11074117765)) (node (lf 95119232770189) (lf 864776896133988380) (lf 999907976310145094) (lf 95119232770189)) (node (lf 12544200349672429617172) (lf 981901273039814740) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2056413) (lf 138002266177610) (lf 2056413) (lf 2056413))) (node (node (lf 1302663) (lf 954868679756480523) (lf 882790193923620890) (lf 1302663)) (node (lf 136352328261814) (lf 900825483422728232) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350171) (lf 9371981940512506298464) (lf 122610379350171) (lf 122610379350171)) (node (lf 3375389) (lf 7305649318299359805448) (lf 3375389) (lf 3375389))) (node (node (lf 981871590588432522) (lf 109961632350236) (lf 7305658340891777351716) (lf 981871590588432522)) (node (lf 15235342531) (lf 8265042159511796252716) (lf 15235342531) (lf 15235342531)) (node (lf 15101305049) (lf 1130525562193559572) (lf 15101305049) (lf 15101305049)) (node (lf 3457353) (lf 828744804203675660) (lf 3457353) (lf 3457353))) (node (node (lf 6778298403) (lf 14227783764) (lf 972878685991010346) (lf 6778298403)) (node (lf 14564270217) (lf 9150593966940080570422) (lf 14564270217) (lf 14564270217)) (node (lf 892973) (lf 1103489671985922086) (lf 892973) (lf 892973)) (node (lf 3408249) (lf 7010438369321756573716) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40134926016521) (lf 1144000075715018763) (lf 7969687076654419230742) (lf 40134926016521)) (node (lf 7449468967) (lf 8486457122796149047324) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 8486529211176512684116) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204511772894) (lf 7453115184498247565320) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1187977) (lf 1026937269984591883) (lf 765696606430642202) (lf 1187977)) (node (lf 4362592303) (lf 981901273039798312) (lf 4362592303) (lf 4362592303)) (node (lf 794717) (lf 137997836353544) (lf 794717) (lf 794717)) (node (lf 3326247) (lf 7969759126551875895304) (lf 3326247) (lf 3326247))) (node (node (lf 846763051944411276) (lf 14630469672) (lf 855785095276511268) (lf 846763051944411276)) (node (lf 954873085387358340) (lf 1035922479141011500) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1603336999258325028) (lf 1130525562327777302) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424599) (lf 738667307118886924) (lf 3424599) (lf 3424599))) (node (node (lf 56628540153895) (lf 125358956118106) (lf 972885277557686320) (lf 56628540153895)) (node (lf 7315480589) (lf 954868681233039424) (lf 7315480589) (lf 7315480589)) (node (lf 2007267) (lf 1130511270018580522) (lf 2007267) (lf 2007267)) (node (lf 3383707) (lf 7969687075554907602964) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 12886007872) (lf 7305658332095684329492) (lf 1335429)) (node (lf 1400875) (lf 774704900767809564) (lf 972886383511928902) (lf 1400875)) (node (lf 1843407) (lf 9371972915721065496640) (lf 1843407) (lf 1843407)) (node (lf 8121147479) (lf 138001461477438) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 9329000488) (lf 882787994900496406) (lf 1155085)) (node (lf 34638307581975) (lf 9150593952646429409308) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 1117018059967332438) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 675614714117668872) (lf 3227913) (lf 3227913))) (node (node (lf 117108525670547) (lf 1008926169741606923) (lf 101166210138144) (lf 117108525670547)) (node (lf 1144019871287656606) (lf 1117015860944044072) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825364418639) (lf 1103463281961631756) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473717) (lf 7969876220142187741192) (lf 3473717) (lf 3473717))) (node (node (lf 12819095703) (lf 116560447045686) (lf 891803990382477350) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 9150620983040286703660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 134703462531104) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 7969741114352389636108) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 15033524320) (lf 999880487445331988) (lf 2483101701)) (node (lf 59926672416811) (lf 8043555121041219354652) (lf 7969903271426765963326) (lf 59926672416811)) (node (lf 14698569923) (lf 1144024264971305032) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 1103490773510832196) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 385055) (lf 1116987274648551468) (lf 7305793441184017317910) (lf 385055)) (node (lf 105015642742935) (lf 1026915279751708712) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 1035947768177016922) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 101164196823048) (lf 3195157) (lf 3195157))) (node (node (lf 100065692762246) (lf 1144037459983581280) (lf 122058139484192) (lf 100065692762246)) (node (lf 4765294659) (lf 7379562415175108132908) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 137998105427980) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 6272559594774731063308) (lf 3440961) (lf 3440961))) (node (node (lf 6644097059) (lf 12885770304) (lf 7969903258232626429990) (lf 6644097059)) (node (lf 1646791) (lf 8265096208204882935862) (lf 1646791) (lf 1646791)) (node (lf 61030076604459) (lf 1103490771363348516) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539307) (lf 7305793435686459179020) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221798021) (lf 864776894657298443) (lf 8191246162823429537812) (lf 13221798021)) (node (lf 103365704237196) (lf 864776897476165660) (lf 103365704237196) (lf 103365704237196)) (node (lf 121510330785941) (lf 1117009263874195540) (lf 121510330785941) (lf 121510330785941)) (node (lf 1810621) (lf 138003608354910) (lf 1810621) (lf 1810621))) (node (node (lf 1695903) (lf 1026926274868150283) (lf 6272631660065350516762) (lf 1695903)) (node (lf 16644571321) (lf 1008911876090232872) (lf 16644571321) (lf 16644571321)) (node (lf 122610245001371) (lf 9371981942711529554020) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 738665113061720072) (lf 3178785) (lf 3178785))) (node (node (lf 51129505521691) (lf 123155772080156) (lf 828755800930730020) (lf 51129505521691)) (node (lf 1613893) (lf 9371846803936382615596) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 1130493676490096662) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 6051225687487578062860) (lf 3342667) (lf 3342667))) (node (node (lf 6778363941) (lf 126458065109076) (lf 8191327239711350259754) (lf 6778363941)) (node (lf 7181393995) (lf 9371981917422762115126) (lf 7181393995) (lf 7181393995)) (node (lf 69826438324303) (lf 1103492970520854566) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506553) (lf 7969669061156398088212) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9740205152083120300038) (lf 94560953106443) (lf 101165136347158) (lf 9740205152083120300038)) (node (lf 12819226791) (lf 981870486714236956) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470487) (lf 9150621005030519259220) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162371) (lf 5682263782215928414216) (lf 3162371) (lf 3162371))) (node (node (lf 5570207763) (lf 1144030862041055243) (lf 882806692369694746) (lf 5570207763)) (node (lf 69823350956079) (lf 116555346772008) (lf 69823350956079) (lf 69823350956079)) (node (lf 761885) (lf 1130496974085505032) (lf 761885) (lf 761885)) (node (lf 3195179) (lf 909801896485978120) (lf 3195179) (lf 3195179))) (node (node (lf 8117414155484147122316) (lf 868392) (lf 972878685588357156) (lf 8117414155484147122316)) (node (lf 1026937276696404100) (lf 8265123224305089069100) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15369789605) (lf 1130494776270176282) (lf 15369789605) (lf 15369789605)) (node (lf 3277145) (lf 855760899175350284) (lf 3277145) (lf 3277145))) (node (node (lf 88859811084653856798556166) (lf 139652607492186) (lf 108859033698352) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1008911876090413120) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1130525563669954602) (lf 2023651) (lf 2023651)) (node (lf 3506559) (lf 765693303332274196) (lf 3506559) (lf 3506559)))))))
set_option maxRecDepth 524288 in
private def p38838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193c06680d304ca09fc6f58e1d047608f46e48d3f00ae02ac0ac935b063a0c9c6d4868d26b14d7e081813a8d1b085c0789345035a1b94346871505194d6e06693471c0208ac70e823b1b9208f469f827f1bd606f413280dd053a0acc9ad8d78a6bb01a40fe86ed0d021a6c077934526ae000c03c535b80ae079c01893151b220634080935726b3020468e535780d2085c09981fd26a71b243e086f2a69f04cc03c93378d8a4cbe3f1869a916b1b84348c7e50d7d08ae7168e1d116a08ac348864f03d237241098deb266e0ac419248b5a65e22d299bc22b0d2209fc6f58e1d042607a46e448b58ca222d406581a3033e066c72f8d79266e395c9608e51090a2dc29a3c09b268d4d3634786f4a65f194406880df0346066c72f8d9109924d32115c6510c9e2b1c55d822b03464cbc72f422b958622049a38e01045208ac34889910b9a157c43d887d10fe194455d864f158e07bc179934f063a0c8414e80cd04fe37ac70e81fd0de21a2435a9353018a03ac0778d3f1a3a4d560268080a6a74cc41f086730b864d463fc87b78fd61eda9a7c327158622049a38e01045221ec43f8651157607bc6d48e1d01e24cf41ff83e1269b0fa472b534b856604ea9a4c6f5018a1a3c35c533f8ca24cfa9a3c27d046507be9a28da883d307a400f81ee879b0f347245345830619440c281871b2235e49a1c099267d4d060de81fc8d3314f472f431f863e35e2348c69126461a6299fc10b02ad4cf6143933b818a1c3c99cc7e30d614cde6c88da9266a196432b8651099228fc0be817b00aa02ba99ac15902b605746ac8d3f2667015405553318ca2101c2018e512582395a991c64f01ae03641924699a6461a44996864f05e64cc413f8deb1c3a1a645629273158d1a6610b86991a394cc6348932d0c9e0c940d18e5f0d3234749988e1d042e08646f593271b914cc6328864f158e2aec997c51b15711a6634c8080a65b193c995c0cb019a0c92994c07104fe4c9e0e18208a6471a442d093230032007c34c820d1a3a37ac70e821712d54c8e2d7932303ce387401381c312d6021c6f582171a394c8e6e48e1d12d6086468e8e4980da021a45fc46702511a463488e490c9638b2349c07104fe070c10546918b5a1a4c3278ba717460bcc45f8d1d158a167c5cf85610c464c8c3d886910ff619ba991d3230b2122fe45f8699010d1a4e724848f0c9e0bcc98786930c3e2df2992c0cd118b0cec19046998c0a17d402880530b051a4e1798e49091e4c3c32785ad16be2e94462863f0faa1f7434c86930f5a1d5c2cf8ac7174215842c893231a3a18142fa83b501ee0d7c04280510b054c8e10b8e1ca61f186c3379271a4e218fa724d30f0b5639245d1532180e60d2c1d0531d8042397601a81e69c934c3c2d68e5d0c9e2d745d3859f173e188c2b0931d0ff61a443d8858f075a0ea468e8e49263f014c946531d8c9e2e9c179866ea63719bc98cc7f50d321f9e3f38654a61f0c7c9875317931a126c4c453158ca24c4e04c8156a61f0bcc9875311883214f2987cd791cba193c9398ba5261e2d7c2d18ba10ac2187432087d50d321eb42c7847b16f94c3e3278e5d261b126c5be52738c3649ca985c2b11c590c7e1598e2c863b0c7c06e831c8e57037c19046978d2e1caa984c2e50e5a1a643ea8640a5c74b8c39641cf839a073c308469588a61dbc32186950fbd4c1e27b8548a60b185c33053038c3619c296bd2d70e594c0614b92ff8fae4bf63f5871aa5f71f5c32152f98d221f6431f52f78fb21a4439f832aa5eb18a41c68488a5e7068c19092f181c214ea977c6330c260b4c32652ed838e00da975c6270ce11c963fb8724a5d315243b487eb0f314b9e0d4832c8e3b1c7419686910e7d4b963fa92e38fee1c62970c297254b1954952871ca5bf07dc15247cd8f9a17c23b5c7db0ed51e0e3c187f70dad4b76327862f0cf14b6e3c5879f0e694b663fb8782a5af1fdc3ea47738fee1dca2b6c56d0c211b6636c92d58fb61c722b6c031006615b2969c2ed0cc108be13e822ea5a318fc2a487d90fb61e6a967c62705fa0a92966c493259710b422852c9803a00cc1bb52c7838a095411752c580da0f5c04352c3820e048a960c09d082a0d4c1f652bf8206048a95ec123006207b295dc28925731bb495bc7e30e1d4ad606580cf0a694ace32792b185d61982957c07307394ab63a692ab8f821b222cac39f0b2a166430852a981aa036c01b52a78caa1e94952c7db0fd9071e0e381c90c214a8e039841507394a8604e8d1b082e0fb294fc62f0a654a761e98082a0cb41947f0847b20bd1e3e3f1878ea537040c092529980da0f5404252978c2618bc32652958aa61982949cd150992346a948c09d069a0f92947c4110a6f01cc1db834b073d14ce29b80df0a654a3603680f70792020a1f2c40f07c94a2e20883c107394a2632a832b0fd21fac39e528789e20f7c2e79285899a4a0e32a878325031fdc3f3527f839608ba93ec6410aea49ee3eb87a38fd61e8a93cc4f10bae093c93bc6550e161f1c3f7527589e20f7c269441b8836108c07152738c8219bc938c7d524df1fdc3fa526d82260542935c6210c8549a621d843d006d499e17a82e2a4cb072c13d8210a4c713b428784330999498624b925c97ff2ffc24c849b17d52ffe5f484a317fd497e6028c1b092e2fba92ec38d0761) (ReplayFast.packedGroup 6 0x195494087c8a7a71ac40a480c4a77f4c6433853bda6324c0a041c095010601a40cf93c51bfe193c0c893bd018a4cf435a83270d120c74378829d0401020e03780e501de03ac67f80831a5d4ef60cf93c51bfe13240c8809500d2359c11c93d1018a039407780eb19fe34bc9df83c127794f4611c809500d2193c35986b50d0a1a2436886f1040207fc14e8011265a0c940a580d302b2028c0588d2ea79f024c03481bd275a4f3611693cb8dde4f263f286fe810701341e08082a73b4e7437853c780d24eb29e2c41927494f0e6f08d15275a03bc95d53c181d6091c14453bf812e013405553bd80de020c9ddc6590cae0134027817ea757103c9d5468f880a102472540078dda1bd4340868f0d361d3c00353b98d6a03129dbc0c50d621ad434086890d361d2c003c00700f94ed63e9874aa7671bb49d653b180d201ac6ee53af836e08da9d6c1bd03fd4eae04b93a98ca20fa29d3c345090a0e6a9d2c6510c9e14f29d1d31504fa4e860188236a73709f411b538f8ca21014204933f9c264b047074d6781324cfa18fd2c11c9d02d605a9371268e008c18f8d671be1381607c810126c236026b3c023016a0c7c13f86590c9e024c702833b063a0c8414e82bf0306068c0cd8d66a71701e40018132a713014494c5385814a0a1c35493838fca1c42702c023016a0c7c7024d9b809e0202462c09d081e038a18fd371268e09fc03886590cae194432782b1063a4cb41928209064e034406f81830346066c00f8035036e070c0be83ed118a0c7c6cc8d831a6636cc6f78e191c2605742648241147d0c7e0338d9b063e4e2411d823d1a510c7e0338dc127160c7a6cdc6590cae05f43288d2f1b5e36046cb8dfd1bfe091c0ae84c9147d23160cf80d1268e4e146b140b584fe01c405a81c3271e02d413f80230cb2193c9c188c50306068c0cf819b06760c7414e8d9aa72b4e7c062538da71a03129b6c7d30d8d366e04b936d1c0a4e6c02b80710101359e1368d671b363614033810101e204cc9ca939f8d8e4e763e986b4a7374e046b38d0700ce09b40778d85272a04049c6c6b7255604ca462c27f0cb2193c4625387818a1ae414587178d1e1c5a003c00707314e0604880931b0102d613f86590c9e02d4190832505620cea9b4cd81031a358a6a3c7e30d8902d69c0865904fe025c9b6825b00e2008c06581830346067c0cd938d012609cc6a380b504120ac49aa93869a8f36cc6af8d7d1b26371c078840b26d2025c0ac815b015601546a340b5804609fc04b936d27024e341398093033e068c0c180cb0cb2096c05a8d991aca386420593991a060134057536980ce4da29ccc067007e03b49c9c0792673031499c869a816b008c13f809726da4e049c681bb0336067c0d1818301be196412d807104764e3c9c980970ca202d4078938907d236929cbc48502714e4e139809327261c3c34086b1272b359c7158067081603129c9c27305114e4613f8071271f0ac4104538d84fe01c410482b11be11b563e086d4a717086411d9389010234529c4c2730126194420285bf170a08b437f86850d6603140788d7b0992369a9c3ce050432341a9c2c03126c200d432880df0346067c1f68d651abe356c6b98d77047616fc2648b84a703196413f809726da096c9c053838cb2193c06588c4a703007c9bfc09726fb03d405753758c9e2b0c56385d915810c7e13980931c2637046d28e55047603c4205933c804719640119375012e0c7c0f7827f04b64db60e58236a6cf0edc1bc535983ba324a0f7c31f1b924dd49b68deb03de08549b341ef83de4d629bdc29d064e4de29acd3591c394d9e68e804d25314d6618f8dc91bd606e49ba8097004608e432c825b04fa08dc01893611b2202449ac930b01e236a29acc27d26ea025c11b802726da0ffc99880e30346397a985c26900d2193c062933d0d6a0c9c344831d0de20a740fe431fa6ea4db401182390c9e095c02b8e011c3a024c133831f01ae060c0d1819f1cbe35e46d4933100ce03c406286b50d121bc49858deb26b24cf49a08327053a0c729acc21726b10c7e9ba831f02b2015c9b6935d812e02b2997d32f0dd94c2e038827f03864c2c104468d831a04ca18fcda926ce036418f937b1a390c7e9ba802304ae38049b3827f1bd63874133864f063e0c74193868c863f4dd40118e1d042e095c70081bd04ce0a749ae831ea6f74dd402b936d01014de614392b903f94dde3f186eca6cf4dd40118e1d04ae380402b936d0cb2193c190833b26ce4a6468e5375a6e2008a9b9c7e50da14dc632c936f84be098c04d827d26b54db60118659018e033407a825f26d7098c9adc1c5046d4d5e20b853c8e8f1f8c3a34e2d8fca1aca011c0231c594d1636f81aea64b19643279324a66b1944991c09902a508ae30485fd00de01c4166932280474d1c700822b0046009403680c901ae036498a8d1d1b2236a499a93671c3908ae70e93471c0208ac11d8dc9047a34fc02b809704ce4d6c3288da9268a4d9468e936702b202ac065932d02a60a7415982b11b2235e46f58101037a4d5a9b3c06501e24d14133809326ce068c0cf819b1cbe35e46c8933126d3040406286b10d661ad434086850d121b7c36886c7035e052c2878134a6cf099c327832506420ac4193868d1bd54d9602b936381e602029b0c19b26294d6e11593471c02)) (q (ReplayFast.packedGroup 6 0x14fc299543f8c8250f632a87d70fd61fa2a1dc01d009a06040aa54378f821ada396d4370e5950e632582daa86f193c4d58307143550d606580d71b3550ce0379431820604faa17c1d927e11cb639689aaa85b186c3205355a6aa3732984c7f90f0b1fac3c2472da85e189c4bf930905ca1cb439887370fee1f6c3a287190e52200414a82a503ba07dca18942d0ce150c697594310b42194465f851b194550c63288cb90a363272984c627261150be3278a1aa85b193c6748651198a146c654542b943627ec28d89ee8fb31f6c3ec54298d720312a13cd8710fe35aaa12c7f928471fac39782e48ed31fac3b45421846e37caa05c327175d4ade37e92b7050d4f363278ba505f62d325f1c1bd279a4d025d7c64f175e0bd41838c28975f193c5f182fb175d4dd631285150ce136de71a84051c79359e04c8235046600c406e931490ff06646b347f5813219443fa487b8132194401d803d1a6a353c3fac10502d605521f2c7f70fea4c0a115c6bf0fca1a720a4c2f30ca2193c1f2802304da36dc5638abb158621fc43d93752816177c562861b0b4e167c55f85cd0abe08ac984814927ca4ceaa0fcd810b7e3632115c651157608ac32c86570bea181c9928085003a013c026805326c211c40bf8ab7143e13f421792809b6f02d41f28dd10426085c6db8d0727124c960659324a5274a4c67a451d829214746c7539784ce09a46e54e0580ce37fc6fc8e05032a4e5a1f2c3e526a94fde203840327ed506e327819f05660c92a0bc2191b554d2e0829360a667032c06893329a474d2ca0b8d2102b6348aa0bc16302ba350a9a5cd451af6058469252a180de067c9a543e58d024a84a0b8183262a00cc04c86511ace506c0119347280e16fc1f2941d9b4a061c6b9541780da060ca0b801d26964f72a0bc06d282d506e3408651170a2b0c109814926f9505e9ee82b3265a02029bec2f327e14a8634080bd030609a403493470ca2193c9be8b8515862e9410b94090292147467f8cf5037a4c541168031003a00cc07c81050e0207ac9508cef0fa6160468a86871a1a0d040258016a6fb1a040c1802304d207c403493470ca218142fe94070b7e505c9ee9315006200740f3940926f94f769ee8d5b030a3572a0bc023268e1a04a0385bf0306194432782b31ace0c9407094170322061429e8da6a82f07c432886050bfa33d46c68217258216749ba54078306365c0c281871b02359c6b1537da6ea1614985c59d25824f0a716c22d018a38b437f52c58fc61bf2694d4071a5234ba340c6890d01368602892c48d1301b407b83d501111a160d1853c8d03368401193550d021a14202840927b51a1601193551b421a04078806904da4c2c67f8093018a4ff435986850dfe505c344823d19d6025c9be468980d2008c1368093018a1ad434486f10d661a1437f81bd0c9e08b42df93db0b1a080c14e9387064e0c729bed40900ae4df2a0bc1bd012609b411c9371045a16fc9d58d14a617026c13e8233046e08e49b88257006206dca0493612616024467a4681842e193c40886811306177c4bf54038ca237f49608df88d03085c078806904da193c06286b10d6a1a04344869b0de201e44c1897f000a17640ff53fd80d209b406286b50d121bc435886810e1e4ff26d0d35500d2008c13680b50ca218142fe940327ca33dc10b94171b4a4b042ce8da10812163444d8b292832365c113933aa82f01a41368095080a031435886b50d021a2438786f1282e365ca0cc09b04fa08cc11b8239036e4c2aa0bc06904da4ff632793fd268150560de858d0405504e0349341040216346fc54118fa61bc2a07c1331ac5503607780eb19d5502e2d29374a813084c10b8cf8a80f091c11e8daea80701b4a01940581ee0202a01c6590cae00740268051009e4d849b88d2502fa364c6a28d7b02c2091c1098a1ea803067c1598140a7ff1b8c9fdc7d30d3d05060378140a7b7194468a92c11a214e8e034821727b54d56011826d016a193c9aa93a327f601bc0cf82b3063a0c9419380d301c209f46e5813b1ace35fc6ca818527f2196432b86510c9e00cc08183ed1a9205ec6f0815b0b7e21c454980c509921ac46f486810a721b7c29f81b0a7f702d49f6d3a326aa35849f681871b294e8e0468091012635fc6e5819b27454d5607280ef19fa01b49aa53eda7f602d46b0806700464fe413680c50d621ad434086890dbe1b1c9ff8dcb1b2a4fb403386510c9e04cc09a829d063a0c9c0d9853f0a6637a4242850f0a2a377466392c10b7e37829ffc09b04fa08cc11b9371003e009c0e28dab04324d8c67e53fb816a3584033802327f209b49fd8dcb013609f41198237047200c46ca936101e2061c6bf809126754fee05a8d6127da019c01193f904da193c0498d9501e2061c06286b10d021c3c9fd93fd853a0c74193828ca7f7019c0498187271a4fe6328840508124fde6f092c11bb94fd603380c5273e04e29aac0ef01d633f49aa8d2aa7db03e408093eca7e7194432784850a7a37a29f8c29525c60b929f7c7f70e594fb69b08d7ea7d7037c19253e98ca24f9e04e83e8a7cb03c40778cf6a7c70a549f0d2ff0c814f7e04b80aea7bb061c0c68d7aa7071bfc9c182889a5308ec69453db807a01e29eccde10b1a392a9ebc7e50d514cee99d8288a7ab19446bf8d8d0b1a4b046c552818be2) (q (ReplayFast.packedGroup 6 0x1b1ca4683291bdd1aa6692948b275e066c0c180650d52000c43d813304e24e52354cd2529164ebc0cd818301a2019432886a902aa03e409986c90f821adca534d2580ea521a354c075290e066ca508159294a05140a9818300ca031469282270d513496a4593af03060194328864f0d621ad435b87e30fa61f0436f86c7026604dc07d8d25293206bc6a2c51513fd349669287f51a891aa6073819b0306019405286a90fca1acca53c0c5294309c4a5054a5a8d2522c9d7819d0336060c0328e3b1b4e37fc076809304e2529406286b10d6a1f8c3e986df0d8e52341948e18a94b067432894a51caa4b0472784091cbd52962028e5ea917522c0ce829d119637a4a348dff028a054c06f80dd01ae03443288209006a0fb472f85bf1ca9522e465819b0306037c06e80d100ca1944a45946f1baa36549fb94951b96359c11b8239006a07141f68dab1bc202546e6832904d6086499e549591964fdc0cd8dd528de05140a9818300ca024c13880c50d6a1f4c3a594951bc216fc6f5549d807600f469587f51a91525646593f7275e037c06880650ca24b041f68ddd067a0d342428397075637629fbc65127ed522ea4b9469275e066ca4a874b0e9a1f4c3e086b50d9252746f9948b294309cc71e549da92a1d2c3e986b528d2060c03294a11b2e03b4a4e8095018a528e13c8e00a94352543a587d30d6a060c0328075012609c4a4380c4a93f0ca41465495a92a5276a34829d0336060c06f80dd01ae03440328651041200c401a815507da05646d28e351bfa03b40498271018a1ac43f186df05ea06b2a4ad469053a4ebc0a2815301ba035c03294950b7e083c2c2859b274e37e2993c0dd01ae4c9aa4ac29d275e037406b8065041e16149d3859b1ca1523e1d58398a75f21fc4658d6128d2358c0a2815301be03443288d790b7e0fa46b94bd181ba03449a081fd275e358a465c87f03362f446b582751aba03b4a4786090bfa07c416880650cb20cdc6b282170652232ca4a4bd180ea2f44a43c0ed27ca36625e8d48f10fe066c30485fd03e20b440a28153033a060c06e806517a2085c10a8e091c3236646d994870f821b243729499293652325e8d48f03062f4413a934ea7170374068934103fa4ebc6cb534f80ca1b2c3c986f503fa0044002934e8d97019435186cb2715525e2059330a73b4e741004bd1a91e21fc0cd86090bfa07c4168819d0306034403286510c9e21ec6ce8e3b01da01e434d869f0d421f8c3e987c10d8a1b8ca4c8133026e2f4407c8515292d526e328864f05f62f42a4cc6e50d92060c06880650ca204cc09b80f90a1e525e0aa8159035d1ce63e08738a91b060c06880650ca204cc0d680f92919523e0cd9497053e523c10b8e08a92f066c43f80650cb2193c6ae8d6b01da09d419b9489042e0ca4a4a830711c5525643f8d5d033635ac194819d1aee52440c19493818a1ac43f1870f051952463288403080e35cc9608d70a91f066c032829f10f6367407680790d361f8c35886c5291609a4704548d82b20552a45c19b1b3a03b40ce8e3b03060194328948b1a9e03ec09a84851c664b0471a809508060312a45c19b1b3a03b40ce8e3b0306037c06880650fea34d404780c508064ea471a54899c120a7c6b2548784de06f404986b70de6031410185db2662397aa42c7930e0936ce6d98def26b7026c9ad54838206520209fc06f027d520603781a1027951fe1708e00a8fb0fb4709547b838a097a950c10325411d4639d8750a8f30f2c25c5477a85a51d697f8294a8e7015c12b81c503cd51c635980c4a8df03b46ca546d81fa03ec6bf887f1ac151ae6f782e11c1151a604d9448a8cf4ffc0d6546583864e42a2ec06501ce029403d93fb0d5550de0808132a6fb13b4219850f099d212e2878cd08e3750dc06245f5a62a04140c0432f850a0cba184c2fb0655054e0438153033a066c0c180df0e5a17d4a2e82d3064e21fc3278a1b14321c6c18494271aee19ac6bc43098c9e286c18480fb28b10c26076865113f6212c3278a1b00ca021c04c872d053a04cc36286c90fc61f0436f86b728c206cc0ac851302aa38ec019830907da03141ed8e548e37193c50d8d9d1b4e19ac6d441538e5a17d4a2e82d3064e01940438099053a25fc328864f02a64c540ac80f9020a286c42589fb14324df4a308d4528ca1c6c0995465832a064ca129302a8c71fe4397c7eb0e5d1c6e01e86c50d921f8c3e086bd0e060474277942d0fae1fac3f4871b0e5e195414a82e505d2090c0e983090459518603280ed030e06b4099945fa6da1b8a9bec5f5010e21fc4bf86591aca0cdc10c937ca8bb17d4a26c659067517d64bf85f5137e3614195821928993616a11873c810f1cb44bf86591b06021c67a82171b0a35fc1588d87066e17d2043c0871a86516e036804f2809516614b87230e8a1f84a1645f58c9e17d2a2bc073082251561a5839ca8a71c14a28c7930d5d513e1df83a2a88f1f6439f4087810e511ca26c64f143626fca25c2fb27e1021ea23897f1b0a0b7c0438cf50432360a2faca1b05f626fa043c1150cae17d4303806d2896510c2368471095e014c043544b80da196432b817f27764d8aa23d44b1afe51349f882f3288d51364bf82131b05512e6c2872d0562511aa24c1cb04f608daa23c659066d51163eb942ca887278408c8964a883) (ReplayFast.packedGroup 6 0x2f44a4883471ac608dc01a81c51abe08546bc82771a660d240778d649a67037c06b85850b1a0e946b84349a69207fa1a3c1f31af207cc6b0826f175235dca488bd10d52356c048818300ca194432793a91ae613242df8cc70cca357407680c50d661f9436886ff0eba08b41f1815f8bae004c1a383492502057c0a54ba983e606846b08ba9042e35925d4c1f3034235840d18d6b1aba18242fe82d11752502c4658bd10d52356c048827501da060c06f80651a661bd43c986b9018a0f849f48d729a6709d417a81fc975307cc0d08d6117a2068c6b582750c1217f41688065175207fc6b286a91ab602446b581830cb20cdc5d78d790bb64eba5e8c0dd01a206dc0de82371ac52ea603281f30342068c6b586a91ab635846ae80ed175209d437687e30e1e0a34a444ba984ea03740688bd10dda1f8c38782e11ac608cc11c82871ac907ce0f98ba91a8634caa37c2e11b2d514611c82329a6707cc6998d9ca7db16fc6f953af84ee01940779492a5734ae41464d3383e64ebc6d38ba91a661aa46bd8091030636640778da91b32102ca0c93fd1b2d4ebe0d18d9ca7170e7c1d3807c8f971fac3e585f09a871aa46a18d7a9c730294a2886f49aaf193c17d8ad49a8b0b846ff4d43853e09d40c18065286e1b243e086f3271634ce10b8d98975307cc6ca48cb85ea526a38ac6510c9e2ea41838c1283e738e446581f3025e4fb46e646c58696119c1bb41f3834603b4354818301be03440328651290e355c36286e30dca1f4c3e086870d3e1b1c37886b70e2a34cc03c821703ea07cc6c18e1901220404062801708060cf4a3e4d3381da060c06f80650002000c09a8d33042e07d470c80c508064fa47094d3381da037c06e80d700ca01fc1d38d331b66386413793ad090a16141d18e0e9a6703b49d746c5a90e03b40c18065035a05646a186c50d921f8c3e0869b0e1e1adc6a28079007200ec69993af84d20a32699c0cb01a202b46994d4581da1aa40c18065042e07d46c18091275d350e0c180ed0366193c0d186a900ca19446a182171b06386408081350a1e35126a1c18301da06b40ac81b31aae068c35480cb01a201946a1810102ba04d4a378d3d1b8e015c0564d439afa363ca37813501f203ec6a1933380b6048a6abc0ed0d52060c06e80d100ca08549fb869b0d3e1f8c3e986c50dc61c4c0d981ad1aae360c1348287047208ec1198d809aaf05640d181830202056c0ae813528de386469e8d5704d20a1c11c9332a8df1944327850f0a2a2c6a9fbc065042a00fc03c4e39a7ee38e4a4353f79c721aa446580ed1afe375408093f728c252646954e398d52232c0768e391afe37549fb8d2b28de52660ac815b1a924ccca4c82e11b95526611c806504ae37346d5826b043200fc1438079292b4fec389546f8d5235fc46580ed0306037406881ad0dca0c0c17087c11b961c5411b8233038a08e46e68dab04320a1a9fbc6a91afe024446580ed03060374068815d035a1b9417087c11b961ab411982390076029271cc6591c720cdca4a4e39853e38e2465c64f064e232c14e831d28de0a7ca4a8e399c721aa409781a50ca2193ca4c85330a7e4fdaa4cc0cb01a200e401d80ad1a694fde3548d8701da060c032807b0d3e1f4c37193f7035d508606e80d1036e06f4a104e39825e1aa40d286510c9e0e9ca4c8e2f075e38e42aa8532a9331aa46c38101025e0694076818301be032c0329499026a1b143f186df27ee06bca52c53f08514fde06580d102b605746a793f71a69526606f80d70ca2193c29985551c7211eca2a8e32a92b1aa4327829d063a0a7c6c38101025e0694076818301be035c032865102b252640d786e30fa61a7c3639495026a0e9c29985551c7211ec1d78e3328aa38baa4cc6a90c9e0a7418e812f034a1944a2054958c9e0a7418e812f01da019403f8217291151be193864f11960a7418e82f51ba94fde02a80ac919703b4354818300ca232ca438d7f012250dc36286c90fc61f0434d86b727ee0314a378dab007e01e410c8dcca8df03b406580d100ca51bc03c8039007634ac0558dcd04ae4e5aa37c2831b994fde9fb8de9034651bc6ea548d81da085c134934ea90f03b40c18065290e0244a1b86c50d921f8c3e0869b0d6e523410b8215030603746d9826f275f03149c7d38f1c39232e4659487012201940c19487286e1b143f1869b291a085410b86c70fa61b4c080815901ba4ebc0a584c91b66386410f81a328d55236076818301ba01949a7807904d209bc01f8db2a90f03b43548183290e4d3ca45c2691b05521e35482171b054ebe06f80d10ca20fa49d7946d842e384a9d7c0ed03064d3c13a827703de38d29d4c0df01a24ea2465c6a902b203b4097818301be034403286511afe024408094370d921b1c3e087d30d6e1b4c0a588cb07d23782465c091030618242fe84c91bd2068c1688dd528160bdc1f080c48d53060c06f80dd01a219440cd819d11964ebca4586a91baa37a46ca94951b96359c11b8239006200d40aa83ed02b2378404a946d28df0ca46e6546da93a51bc0d694610dca51b43e08d490d5a1fd40528d2a8d5351a4a52887b292e1aa243dc093011e025469793ab1bf91aa6a34819b030601943548df31b2e03b4a43887b0189521ea3494a290f74ebca348d9701da066c6f9948b0d621ad43f187d30dbe)))) (q (q (ReplayFast.packedGroup 6 0xf4462354af8e9252b63f2875ca957019406286b10fc61a6c03e8005069152a602f8378a94f19ac29354a380660faaa4dc14710195266062939f0269524e328948f813a0fb29fec26d04ee373228ec18f012214729d4c6672501376602b80b29b57057c9d2413b9c9e04ea6a4c15f0ca2193c9888ddc917f026c35987e50d061ac43f1869b0122019411b801f006206dc0e28dab007e086400b807d01fa0eb41d58d491bca22fc6ec4e4f82be3916328864f1b8f104c29e4d33853e4d3a2c5c26b04ea373228ec101053e4fd209dc651027614749608e4f0b1634cc1708e3b291e397c6e382730812024403281bd0b1a4ff41a44d3381ce4ea22c5c13b1cbe194428e92c11c9e102404e80911bfe51246f482770b1a162c37a8e3b031e34ca2c5c13b0b1534ce04e94491bd2391432892c11c9e34cc9fec2171c31391632892c11c9e0eac9488e448a3b04ec28e858b81de386228ec13b1cbe3954202858b1c761bd46ff85bf0a3a371e05a8de88a3b04ec72f86f51bfe02440a2864f1c32085c598851d27f91bd6048815f00ca193c04d944904fa37a411b832504ee06dc0e2829d1b8e08540fe86f50f261ae4a4780c48b1704ec2c594691a89162e09d8d45027637a472f84050122063c03284c50996386410b858aa8db16f4940458b813609e499d8239046a06dc0e283491b8e162c2c3824925010fa604e865107d104ee328813b289f02741f4c40f07d14d569aa8dd09c7b008c71e4e058d8e057c3278325053a38146b1941b1be104ee26494970322024472b813b289e37f4a368e3504fe5264a49546d89921994a27d4970122064409d826500ca132470980ef01a6512472b827d1c6a19ac07080d91b821614a2793d89b83031435c87930f8617a2332c2e11bf904ee2648e57027637f4139949703220244032866529320312332c4c91cae04ec6fe82730322057c032864f0d6a1f4c36386f105c238d4192829d28da37046f0413b8992395ca4b81910122526409d8664a93303bc70954939bc2384c9a4c21727f9370615f943726911996032809b289208dc6f08027006a06dc0e282771b82031410a803f0d620d243f185850cca4f62a36c06528da4d0209dc0db01aa132472b9497032202440af80650c9e512411b8de1006206dc0e282771b82031410a86b50fa61bc40fe829d02760c949a4829f1c6952469fd8700a91f06146d352b9842e4ae49a0541fa83e0312a43c2170691508604d8237004e196404d8233046e038c0e29420a8fb08ec0a4542181ea098aa0fc6b527f601f29f4c59b07454ede72f84851af14ebe328864f1be6358c6ff8e01090a19ac64853a9a75634f20afcd2502bd4e2e33589fe8d771aec06253499aee13246b95331834a37ca993d403080a38026fbc467097936be03281349ad7054c6afd41f1b21350e2df83e28d531944327866b09922a5a0d2c2712945057e0af81a50d5202d470446a98d5206946c1815f28d20b846f74d3380ca4eda0d2c6a902be069405a94691b3a365c1708d7a85430a8494041a58d52057ca3493810306037406b80650cb2069405a8bd11a6608e412d825f03864eac10582090b360a7434780c5270e1ad419487d31b0e350c36394368d1f1a3c72884011cad350e71d81a11ad534ce0af94691a66019401f821900f21a7c3e987130512527c11d8df29a67057ca3486a91a66357c6dd4d3382be037406b8d4297531ac406241a5a92e1434354815f28d24e040c180dd01ae019405a81a517a22ea410c8d3306524e1c11c8d431abf35f41708dae9a87070c105859f03d134ce6998dba9753031435887e30e1e51a45d4949f0386082415b8e1e9a67387c15b932697a352841358df29753031499d86b10fc61c3ca4f8df3047636ea0f9d3811b0206f41a4415f83e6067c0af8347868e09dc13c8dd4868f37ac13a8e3c82bf34940f9819f17521aa40c180dd01a201940af8deb1b2238f472f93310122031435887e30d360d1c7008237038a4fdc6e443478d520b846c8415f9a4a07cc0cf8ba90d52057c6f48e3b1b1e0d1c6a2431f863e39521a3c6a91b1e02440c180df01ba035c06880650ca208dc01a81b7038a0fb46e38e55042a00fc2028349018a16142c686b11c9e1f8c332415f9a4a07cc0cf818300ca1964328864f08160cdc0af8bd10122031435a87d30e960d1c6998d951baa37846e6866b1a8534ce06e8d5f1a66085c10a8db29abf19640cf833701ba0344328864f036e06e4a1082371b6619ac6cb8dfd1a870ca42648c129a67102c0c180650122031435a87d30de219640cf8337069207f42c6829d1abe19ac6998d431b4a13244654d5f8b0a037c06e80d701a238cc6f98237006a0e92699c66b1a860ca469988ca9a87024420586510c9e304c9d78d338992384a5e8c65903e6067c19b840b0d52060c3278d7f1b0e35ec6c1866b042e0ca447193ae82bf07cc0cf840b0d52060c049815f1afe361c6bd8d83042e0ca49d746658d364e2a1a3c0df01ba0344032865107b20fb401a833d069a08dc6fb8dcb068e500a0afc40b1a4a060c0328091018a1acc3f2875d0dfe1b440f9819f01be034432883e902bd0d1e2c6948e82bf024420581830ca2193c1a382e11baa508471a84c90b7e08b466383e30cca057a1a3c2e11b3907ce5d481f30d52060c06e80d100ca356c6b08d770122) (q (ReplayFast.packedGroup 6 0x55c07c887f07021a3c041815300ca350404a80c50d6a1f4c3638cc31a9a16fc9db81349a9b0194a5b8dfe9987330c6bc4d4180ca37f46b98e5501261214a4c49119c2637bc2df8e1c8deb020c37a80c3082636ca37ac3471c0a194404c815f02ae03e4018887f1a4a193c09d853d068e381404c887f1a4a19440af8157006203e409d83810d1e019448880c50d6a1f4c3638d4d068e381443f89110ca202640af815701f218242fe82d11a4a0e0434786f51a82359c707c2391c1d24462fe83810c0a167404a8e571ae639549ec84851221383e10b80652675350670994891aca4ff404a93f48deb381404c887f1a4a19440af8157006203e409d83810d1e01946a086f51a8a384c04981bd27b2521a09dc0e1046e04ea702c3810bfa18142ce80831b2235fc2c680831b06085c3278e4f1b1e19ac5964de99bd235c2263c4c709824a026f8cde11ae637a610b8d329b67020c0af86510c9e14f40614d41868a100404a858b0ca202640af815701f221fc03280c50d621acc35a87e30fca1f4c34d86830d8e1bc46b58d411a9b35849f981349a83194404c815f02ae041407c887f00ca06f400b803d1a9a350410b829f268135ae328809902be055c0828def1a964e8c6e54d63a9424cc2364c6510132057c0ab80f910fe020c0a98065012a10142df8dcb1ac60a7c09986c90f821adc06280ed1b2d351604180c30ca202640af815701f221fc0328e011cbe351404994970d921f0435b80c501da36a26a4c0831ad5232e6b194611b2d1bd62fe8605070216746ff88cb0de904ee1ff808302a6019409d8093018a1ad43e986c71a8a16fc6f08bd11ae535160328d7917a237aa09dc3ff01c20354032813b1b96358c04a829f018a4e7ca074cc7832635e46b98cc38b7e358a5e8c29f0265232e700858d1b951bd63278e011b96358c335829f17bd0c7e3a3869a8277020c0af86511b1a37f49d081568187064c0cb8d7710fe363a041cd250276057c04183ff01860c7c01180b5271e10249fc9421264e085c37a431f863e0b8404186511b6e4b04a5948bf8a7a38ea38ac8cb0e290c7e041813b02be525c9c7847d08121014a608651063d11f632c86511c7a380404d94491bd60cdc6d4821706522b72041c13b1b6611f401180b503de020c9aa86f580ca01d432886050bfa193c58d8b170bb2089c2df930b1629020e23e80b503de008c6d9813b012205140af80650ca218142fe864f0dea50846e5821716362c5c2ec8b150b3a0e04a01808326d203149e8933a8deb11f405a81ef004602440328413117e03140c886f4917f057c327847d01c20c9414e8321064e36cc2088413016a07bc35a87d31c0a1d7445f8ddc8ebb019410b93788d73019495c447d9b6604ec04880650ca2383c35c946917a2031435987e50da21bfc3ae847d19860b8471e8e33258238d49f685bf1a86004c00a814b045a056411c823d1a6a03d40584cc388fa383c04880651b661ae4a348bd1018a1acc3f2875d027619446618e3d2972513c71a4cc385c211f635c94691be211f4a5e8df9090701c41df93e888fb11f435c94691be604ec0af86590906232c19b8714890751a4328864f056e14f49d7447d8d7251a46f98e011c1e02440328db317a2031435b87c10f2204ec328864f0826103c6a28dfd294e19ac241847d198e52ec29146b99c1e36cc09d809100ca19441a380c50d661ad43f287d30eba1bc466186b905c238cc6ea8e3d2582085c71a93ad1a8616141a0928f1c5d1ae66618e0f012201941a380c50d621f8c34d8db30d7238cca5f8dd51be601cc10b8d49251e38bc02094c29a93026c2c294128d73330c707809100ca0d1c06286b90f261f0ca638deb1bba35240398411298a37a2a63ce0f012201941a380c50d621f8c3878db302761944327821716360bec14654c380fa0e9c1d14cc39c1e02440328347018a1ad43e986f11b66330c1708dd51c7a085c2c693ac99870d1c7078db3012201946618dd51be638f410b809b0b1a504e1a48de5836e08d411c933a998704ec2fe860507021674707809100ca0d1c06286b70f821e446d986510c9e330c6f58dcb117e36ac6f28de8917f038420788bf068a3782661c13b0bfa18141c0859d1c1e02440328347018a1ad43e986f10d621f8c3878db3042e330c04d933b051a08e44658235053a06dc0fe4cc3870219443278e01282616341838cc29c1f063c0c28d9c9b6704ec0af8651298638746d98e0f267e1044a108def0b7e27eaa10c27d284136ce05a8dcd1c3a196432886050bfa0e042c6859d197e2c5410a8db3043e16fc1138e1317064eac12f4db39bde09f46d954c381220194704818f1c3a09e406286b90f261f0ca618e0f082201cc7048e1d04f236ac70c94c58cd617a41df85850745530e09d94c51c9e530aa62d46928d54cfe328933ea6ab085c9aa54c3870217f4302859d0ca2193c7048dcd1c3a3864335858d19854ff670c84851ac902b60ac80ac83df0d1c9fe81eea6f3038406a8237046606dc11c9378a72f4e5c1378dcca9834f14a5954bda97a0b84a5fc4111c6552f62088df8a97716f42da84f7250152e61a28d42991b331c6588515191952de24281348deb1bd46ff539da73a0312a5ac26f26814fb6328809b27da2492a59c65107fe4f9c34754b182ba1aa26f2c66b294e330c23b838d1bca) (ReplayFast.packedGroup 6 0x193c3618bae87db18242fe82d10cb20cdc2c5946b28de1c5426284cb0c9e0ca40788baf07c2330ca3f85bf0b7a16d46e5829f0a3a2ecc3129280868f0fb41a38e1d0cd23862333c659066e162c328864f0cce37847098da500d20ca407886991b8e395234cc0231a2a01b46d28e57031e024432c86570ca2193ca4b866b018a304c35881470fc6298436f93bb02fa06c40798545253a394a333c6670d3239141a346c38b7a16d49d48bb2815b14fc079804d015a06c21a3c659066e0d1c1ce80230ca2193c68e8cf72526346c19486a98cd6304a1a3c659066e195c0be868f01b2033436186590cae05f41a38da91b4e1aa46cd8d228d87194432783290d8619a469e815382ba2964530815314bd1b0e3288e5f1a7e13240ae8a58868f008c68e8cf7068e346a34cc6510c9e38743348dc71c311a3e04d865926d608ca334c6510c9e13249c5466785020fb40f9806d0cce025c07981a48ccf196419b946b0cae05f4170865904be162c328864f1c02372c6cb8d2f00d20ca40ae84c714b228dc5308a5f09da132c2e8866728d9131e0c780910ca237bc6978d9702ba03ac19481b114be296437283e10e3511f635b80c487db196419b81f3073a196432b817d05c219446f78d2f1b2e37fc0ae8329099229621cec04d00da4d8a1a3d4b119d507ce01182e119fd069620980e282bf009c00f808082af013404241538996131433385bd0b6a4a0209dc669098d021e6af80868117014c045408381c600ac09e402382760e7409d815f0ca2193c0f9809d0046055c01983ed01c2105c1908325064e0a741a3402383e602740d280b7017e04ec041815f0ca2193c6bf8d830046360413e8321064a08dc193829d006a1d741f640238106360c6bf82170ca207cc96083d90276054c30285fd004616749ea822715824eac9b841f38276057c32881f30132055c018939b03e621fc09d847d0045176e3e086c288fb06940418153280e16fca0e43478ca202640af815701f24cd40ac887f034a0d1ca3081951b4d0d1e6ae818b1aed07ce0d280b7017e04ec041815f00ca193c6bf8d83042e352404d934704fa08dc11c8321064a06dc9bd41a58276349405a81a5013a057c32881f302ae00cc1f680e107fe07bc1a341f3834a1944960813b0106019430285fd1afe362c6c1821704d2008c2ce84090b1a07cc44d9418834b04ec0d2839d82be193c13f83250562513419041a59a4a04ec0af86510c9e06941328321064a0c9c14e839d013221fc99a815702b200c407c8237272e232a1cec083291635fa0d2c13b02be19440d2809902ae00c49cd839d0276020c0a9806500ea008c4888409080a4fe42ed9403042e089c9e1439d834a04ec1a3827d073a024c04a8dfc873b020c0a9813b034a0d1c13e89110046019406286b10fc61a6c6b585bf269237821a3c6510132057c0ab80f900624cd40ac887f027601943278321064a08dc193829d1196024c06286b10d6a1f8c3e986df0d8e06b40998d5c834b04ec17980831b0636346bf81a5080a38f20d2c2170106363404a813b2832352209dc08302be194409d8d870132055c01981a507d638d20d2c0830276054c0d28dd528d237cc2df8e3c834b020c09d9427034a061c6ce41a5827638240418d870ca202640af8157020a353c69293a30d361f8c3588269012a019432780c507fe100c45f413b8106057c328864f0276069403894691ac60e7432892c1013a020c0af847d068e362a23ec651013a057c23e83470106057c03286510c9e360c6ad93811b2203bc20480c50d6a1f4c3a5840f29260cf41a68d8907560e5c242853d1b1d11f60af840f292600cc09e41a58ca204ec041815f0c9e06941ced357018506962c5865102764b041ec8083034a4cfc6c58ddd01de21fc6f441a58276194404e815f034a0d1ea518156834b162c1ec808300ca36446c18d7f27aa10240778217081e524c1a68d89075652ac003800d03fd04ee0418153027651a46a4887f198e04eca348d490ca202640af8157020a03e401980311a4a21fc0d2868f00ca193c1a38e4b1ae635546fe803d01260e7406283ff292e14f472a439d80e2019435886b50fc61f4c34d86c700f604cc1d3829d07390d1e09d94691a92194404c815f02ae041407c80330062349443f81a50d1e01943278095068e03141ff8403080a1a621a3c08302a651a403880650d621ad43f187d30d361b1c1a385bf1bf2352ca07803d053a01ec1d3839d841203841ce43478d621f8c34d807100ca3564728803d00f60e9c2cd83a082771a3c041815f0ca2193c1a386f510fe04ec0c980c3262235c209dc68f068e1bd4692887f027637c499f413b868e1a3c37a809910fe3494328815f02ae00c407c813b0106054c364821f17a24e3c20283e108f92f466b38239012a194404c815f02ae03e499a81591a4a21fc03280c50d621ad43f187d30d4e1a6c3638bd11a8a52740528d2b00f2095ca0b4d45812a383a5e8c0651aca2f446e646c98d9236ac6a246f58106057c6c88d491b0636346c58d7f012a101437a93c501851bd610b80ef0136020c03280c50d621ad43f187d30e1e1bc437a8d5b053e37940fe46f5842e03bc04d86f5006208d46a6c23905111bd60af807302791a3e04181530dea51a46a4887f1a4a331c0d28e4f0d1d350619481ac8d1f3524328809902be))) (q (ReplayFast.packedGroup 6 0x4a8a3a5c0f727111cb603892648e37008c68e47158046346a389c0231a311c2e0118d148e0b008c68846ff8046343237ec0231a051bd60118cfe8de3008c67e46ed804633e2368c02319ed1b3e0118cf28d7f008c67745c1804633aa1c8c02319e905e60118d08818b03140bc91b323de44248ec8269012206f48a080f107223eec11e815d045a1c143c986af014a00e401d80470b823c5a1c8d1ef228244248ec83911e2e10dca19904e8d3f4adc1164437842e03c40c281bd012209a403480fd02b600f49d1869b0d3a1a7c3f187e50fa619fc36786ed0dfa1afc371801702964eb49a0822d023a06bc2b184370c5608fc27a92808d93519c03c46a980de4d7a0bcc51d02f2031435490f323323bd40c7912b06521b24a19902e8d9303bc0ad946727451b1e38f86c38f8e1c2a354c179018a01bc35482e11d6a436c35a94311fe91ad610b80ef04d64e8c34f87d30e26527a358c0ef274519a6175825a82f31474062826b0d6219a48798091225603c419483911f4a057435b86b482ef05e432f81768d6f00e402891670426091c9c246b580de5012334c26b00de024c0de839105c23dbc86d823d045a1bfc3f287110cd2084c872805128091ace359815d02b63d2a359cf8502c24022334c26b01e20ca41434391809a01bc9b140c5818a0e448d991ef221247641348091037a4504078839d1f7608f40ae822d0e0a1e4c35780a50072182602385c1a51a48ca1c8c3910a3b19a487d4391873a1ac428e90f3213a3e94075912b065205740c7839128be06b22ddc5df050d14760de809304d60b847b790db01d608f4194822d0dfe1f94388828a874b0b5489d4391831e01a414f9436818b16ec28e91b323de44248ec8f17217203141c8904f00aa06f4048821704d203d41d245bd869616041bc43a581de1704057c097047202ba1c8c10101de06f4048821704d201a401e93a30d361f8c33f86ed27a6005c0ff83ff067a0e4491b80730749031607781bd0122085c13480c502b2170404b8239047637648c243a580d216f41d2869b0b0a1f8c9d945bd80f201fc02083a728aa48ca062c101031a0244034814b0da61b443e987e50d3e1b1c37886b300f201fc6d781ff018a01041c485850b79147628e86b08b171c0437f87d30fca1b1c35986090269147628e858b1d6a43ec83a8193291a436a2efc32705a916ee2ef85bb0a3a1ac68cc86a985c243aa28ec29f0a3a41d22ddc5df0b76177c2c5869985c246622c5c58b0cd30b848e54667867a0e442c283ff23f2199603983a48b170b840c7909d0b163bd2304c5190189177e8d991ef2212476478b8fbb04d202440de821701de08f42e0d383045916f6919928f246d16ee8758eb521f63dbc879806904ea085c047823d17c516d632584ba8b175234895451d853e0b8484e44cb8cbe0cca0f9c51516e1055e39d875e810f1f8c36740818102389404380811c3d054e13480eb268208f471c4087810e051430485fd10fe0204165872d0cb20ccc0f9413b811e03ac12380450149020604380230996021c011815702a651a46b18659066e021c040809510fe008c68193e519e633dc0338193065204ec67780fb0a3a067468d8403018a1ac435a87e30fa61b7c36381b3026604d414e850f0e291476011887f19e6019c04a86510c9e4cd40ac81ad0dca1f0435b80c507fe100c29e8d1a8277008c67f8d030cb2194432787f5020a33ac12f9315047a4f345a2819d16a216ec2e0813b1a35132e0408d0882af020468a4153810e21fc30485fd05a2196419b82d48103132c0ab806d0cb2195c04093630196054a265c105286a4c52263c0fb02650a860118d0683e70f7c38a4157809e026432c86570ca250ea0a9c181266902b60ee927c810f0a84a348087054251a403880230cb202b46848e351c1237cc71e85bf01ee054c042804f00a201349dd825b1a52348c522415380460f5468440ad854251a433282a103e60b8407b8659066e51a46b180711bde38046cb8329015a0f040ab8d970cb2195c328864f02fa054c69740ada8d237bc6cb8329099637fc0788405031e4e04328864f1bf201ac06286b10fc61b7c2638097015a14ca263cdef1b2e01ac19484cb1bfe196432b86510c9e05f4a2084c68997194432784c90d51131606580cf0a7907cea3481f285430a846bf80691b1a02546c3858b1b0635ec0c480f11b22101406286b10fc61c3ca4f802319ea03dc10993891af90a861508e35012236740c28db71c1236740788dd500d209a406286b30fca1bfc71e80231a1201b407b83d5099602146f9801b0989132e13480231a1201b40de85bf045a08ec11e8dbb26ca34d2262c0f700da19641ea9389010a007c026826304690f8603683e087db037429e43e180a202121a3c24701d64cf2150c58b031e024432c86090bfa193c19b866701a203741508de11c26395c6d28069065203c434c8e5503420b446b98baf053e2ecc17085df1bfa51449c342a18cce03740688659066e18242fe83470a1a068416883ed04661a3c12b82a11b2a36646d48d5d1b260a7c1098d570a390a8611c86090bfa0b4438a84c50996162c0c780910cd20ca40788baf07c21b0c2de85b50d923584150851c8d9301a49c346c39bd637240348213267919a630485fd05a21c542658dcd1c3a522428e92872815147638a84c50996) (q (ReplayFast.packedGroup 6 0x46e41e3842899e703d41d384288a33456466185188ef31de43b24cefa5b21332675c32705ad14668d585192802425239cc19f028114661798519007a46ac179807b0d36351c0e08739287246fa28cc03d01fa46ac032818501260e9c67591bf0c9633bc6a380870eb61f4c0a58519097615548e04cef8d7a1b7c08e81af088a14fc25e4ceb807a03f40c281c10d7a1b7c08e849d035d330e02b91ab1bc2377c0ac815b0bbe40820e0cd4703821a32365c0570be303d49ae45df8fc62444091857f0212184415a864905b516ee13380f1073a3e7411e815d17c61d2c8ac451781ee4a62004c26701e23e7411e815d17c60614049902101fa010c05286ab0d4e1ab43608087258a1b9408e814b045a06bc21784ef052a002438c875b25b21444266423fa24603c40628cc31dd208fc7ce823d02ba00ec05285170d5508fe11f91aa8a2f4fec03c423f847e40849508517212911d62c081e8838304046a392c50fa608b4316847503820a9434b85f08a2f015428b8267030a03c4365829d012616ec03c80050bbe1a7a2ddc267030a03c4365829d0d461c5c2dd4cc7837600fc116949100f108fe03280f1030a099c049815b01fa00f403c869b0d3a1a8435180870eb61a443728717029604740d7842f09de144426692d90fce08fc1444cc3a2460e747ce815d1f3a08f4609c94f12d62ffe177825e97c701140dd8bd1814a514c1164bb3823a124c09a4739853a0acc346909486a319543a1832c869f0d441a786108d971b2c3469485255608b4350800500f11bce03c93370d191bae15287250e311a66133823b037618269c1822c86171bac38040c5818a0c2a167c04f253103161678699018a18248ec46b78fd21e742a446099f4a44ac19490f302ba063c3048ef5042e00ec36446099f4a44ac19490f302ba03ac048826900da1adca02451d81d601141238bb2818b1a6413482cf037a14749e48711018a442486d8f6f065203a411e828a818b1a64062829d037a09a4167851d0e0250440fe821704265214357860905c23c5a304c6f301d608f41709141230a0574028860901491bce1708fba8a3b08b428e823d1edd1ad6081813c8c071f2496a82948a3b08b4170823d1f750b3e167830b8a3a47ba167c39d0d32031418590f323b23bd40c7912b06522ebc817829d0fa242748ec8329042e09a430181fd000a06e416786c88c070a743e8909d23b20ca407786f3269a1b9435181ad27ee0b3e0ac82cf22cd0c2e34c8269073a031414e81bd06163c5c8849141042e10dc51b904f0dde4f2411680550a2f03d4057430b8616085c1708eb4861706f4049826900d20a7451b86ef0de64d349e486e50e7208b4170823b1d6a436c87280ef0d6a0ca43e881891fea0c2c83a942902060b3c0ac81b10a2e520488742cf8206015c09142c7858e180c1674699a1d61a648d9458b832a162a34fc2670d3d2ece047938482a7023c0a94347811e0d1a1a4c06906912ea6034939c8b2b01cc2ca46b984d21ae2003c06b000d1fde0c393988fe709aca4f47f1812a350a3f7c09529711fb603594148fd7100c9d347e5811e51723f1c05b25791f6e5ff925e898f061c26347d3830e36ba3e8c18729191f3613793ce8f8f008c94947c580b6079a03ec06500f901e6032807880f7019403d407f80ca01fa0fec06903f908b6049822c829702440a5439980d60e62052c08f01490e5e0358396873701ac1cd420380d2080a0ffc06903fd080603482008273019c09c413580ce04d209bc067026d04ce033813287c702541f147c380de366a3e0c7db0f991ec63ed87b08eef1f6c3bb47558fb61d52394c7db0e511bee3ed86fa8f4b1f6c3d2479f8fd61f42343c7d30d0d1df63e9877c8dd71f4c37546c18fa61b023adc7e3175119fe3f1867e8e8b1f8c3ad47438e8a1d0a39bc7450e6d1c8e3a287228e1b1d1438646dd8e8a1b723cec79f0f391e2e3cf878a8ef31e7c3bc476f8f3e1dba3b1c79f0ec51d663cf87588db71e7c36d440d8f8e10323ddc7c70f751ece3e387b28ec31f1c3b047578f8e1d5a3d3c7c70f4d1a2e3fb868a8f6b1fdc3da47ad8fee1eb239dc73b0f891e5639d87948f031cec3c047938f261f0a3c8c7c10f211dfe3e0877e8dcb1f0437246838fca1a0a374c7e50dd119563f986548fd31fc432a47d18fd219523e7c7ef0ca91f263f686548be31f442f847658f9e17c2345c7c90be110363b2840c802f1a2c00b46878d0e005a341c683002d19fe33f80168d9303b403286c8975f01940c280ef042e00f40ad86c8946f01a4a5a468d8202019c34644838822120a117c09b045d244602d92c29197026c96348bf80e64a2a059c09701650826038820887cf02741f343eb813a0faa108c07104210836038820c841701c4105420f80e2083a11bc09b046d08c604d82308467026c119489b813649fa11ac09b046919f6327867c8cf3193c33c46778c9e19da33dc64f0cf511b630b846c89cb194427244e78ca2139a274c65109d1138e32884e2873f01cc1cf414380de050a044c06d011102ae04b80aa8163025c058413d80de04f22c1c6150b0511ce30b847288df185c237446b8c2e11aa238c61708e1021603680848c9b184c32647f5813249b20a8c09902a1053e04c814e82ab02640aa43a180e60e821d1c0730745030e0c780c28ebf008c9ed475d86a6) (ReplayFast.packedGroup 6 0x4ee2356c0e10851199e00c935c8c13068c18d45e380aa4d722dec2ef04c10c2e0dd822d06160782062c33f072d0026062800923cd10369eb86e08013031400491d48383106433240af88320e8a004c0c5220600240de8269015e08f406281c102ba1b1420680471e164c7c90a40af818a440c0628fb503820024062839d015e3c2a21bc19f0d69092e9ff81ae815f03d41258055042e02ba1c7c34b07071064957424b886e411a062c0c505e60e3c12591a121f6472c7098e111f5e09bc0de9133030a057407485bd22e6178c77f803b081a08e4122838320764a8402d90a3020207a42c0866723ea48041d7807b0d361824043814a870709bc0de815d081a091401d80e90b7a0614048806905e603f468380870cfe1d6c0a5833d07fe182403d83a707063432304c0e90d421b940d684f12511178e7d791a104de43ec899815d01d216f43a591728b7b09045f14431a7f61b049b68bb300f5103601d80e717a1092e1c780c5001209a421880f1049643cc7b781bd047a08b438093fb081a3ad410b803b00f1103613490f31ede06f41ca945b1fe90e560788163008616f2125c40d072a3e9401d815d042e061407882f300f21a7435093d70dca02940d7824b09ee177e32a873705c50e5613481bd072a00ec362439584d203c40488185042e10dc7a592a11eb604041ca80411f821ab47c9805b1a72008c2ef858102b207a411c8c12872b06f403480790d36351c9bb875b0cfe1f4c9e383ff067a0e54663440d881a3bd44bf82130e96459a2c5d2e305c510360de826912fe084c68a8039081a145c688440d80d209a40de82131a2a000c0c2809101e21824689823d02ba08b438087030e0e4f249b686d50dca1ceca38868d026a052c0d781ad053a07dc2c5843309e21334193878925b20c743cb86630a92178c23d840c9a2b1b1473b8d138e963e4a688ce771d4e010c9508e8e8c13040404880f11cee08f40ae860904591b16078815d0b7b08f45e84431a1b60704895439380ba1b12004d0eb001246621c7c0c505e60e743858393234243ec8e58eff00d206f41378091226606140768431042a45cc2de838f21464a8481d80fd02b6341c3ad867f07fe0cf4901840923f21abe1df92ae8b7b015c02091f50b020f1c1bc803503d90e3e08080ed030a024435785bd00f61a6c6a3875b0cfe04d41ff833d071e343695791f88b7b02440c281010d5e45cc02b80ed1c220bcc2de92010cce40ec0ad8d070eb619fc19e8d09070647e2684c411255d341e36f81ad0f9b0a5497e873d065516f61d783ad23ea16f48fc46678c960b7c16d85df064e0a740ac94608b7b015c2de443181da0614048826f037a01a417987cd00f21a6c34e808726ee1d6c3488a37278e18ac33390a3054e4a84393903b0f0a03f40ad811d240619fc0a58431081613bc26646678122040433347cd81ea09bc0de8069007201048fa93df047208b43e68701279216149fd9471251e01fc1c591f88ccf09bc0de806900f21a6c9bb875b0cfe199c9e34cf5a6a6080a357c3bf07a20f1c8fc920123ea11ec19f81352556005a288c41108510e4e1ce870b018a1abc8cc8dfb21e63bd41348091042e03bc288902f00aa4a8484e818d020244ac07a8cff0726459c12c8d0301550e4e03481b927ee00fc3fb869b0d3a1a0c1ff8d4726ee0cf409a81ff0726161433291da8a2303bc879809104d201a417980fd007a44ac0c2815b0d621a6c34e86a1010e1d6c34886e5029604740d782e3085e13bc28887350f161332357c39d0e16031467a8069037a25fc10982171db2344c75a805703821abc67f85df1a0705cc330425984b2198267fc0f502ea4d72357c2671d6a1abc7474cfd8b5607a2357c15b01fa03c476c805701ea024c3574cf9806a0de267bc6130cc133d600490ea99e7121409c42258eb64d12057c0af04491ace227811c844b03c411246af8d6618260c2870327921b543729471029606bc1ff84bf0a2214fc79781a30a69158e08e823f8bb6005a0e0c009037a099c06281c10426085c2b18da51b463e147629119227608f40758051045a5214357823f0bbe39240ac83cf014a011c8a34563842e18221d2c02703cd070600481bd074a03bc2b181c11f09331e2c286651f85158e1d285630d5a446401180f51b4633cc34fc05726b9158e1d286ad2232015c00481bd00d2099c049900901fa1ac401e869b0d3a4ddc962867f0d2207f49e3822d0ac618ac11c869f02b202ca34fc69f02391ace057822c8d5b03bc133823b198d1a7e14a84310d161c621d2c009037a099c04986091f0a08f407583a48c130e7476245bb809a4d721d2c22d0d3e1c04193941103fa0a741d2423f9f0a1acc11f90088a331d0c32a41c1847a070211fc043014908960de81c184ce1822004c0c5224608fc2dd8ee9235603c40c2826705e608947ce8009047a057401d87e5254202941d390950d4e1ab40e086e5237e06bc325853f097508962dd8ee9043245640788de11bbe099c02b851904720a141129021016633ce0b981750cc1089603281850126056c07e803d035a089437186df0cfe4fec360833d00f604741d38361088a46e4661c58106f514668d5915905e6330c28c9021254242540808cf3237e192c16d82df053a0c9ca304cf3830a070434d86df035e14fc2a291c101ea104c679807b0082))))) (q (q (q (ReplayFast.packedGroup 6 0x23481d88cd0fce436c96c88d1028e4df446743058a1a4ef2046d0d11026023440c40a18a6a19f2046c62109f2027404b808d013602642eb87e90f3e1e743eb86430932245427c82270bbe43bc84d8fa123aa0c1418180a102ba3c5c201854c849b206440984f9093e45043b7844502b2025c015801b023204ac22985ed0c863d0c12687d6a2831f7c3f4926b20753fb68008fed02ba3d0a881c09d012e00bc00d80991ece440c1f990ff08420dda89dd2fd052d400e14b87230fc2190a45ec5cf1179098604b801b013600b40f682609ea73dec80182e11ea544ce255846aa25715d4891c7a70e3d446604b809b04bd3436176809701323432884c11502fd43ee88790db1071437e7fd815d1e7542e618392729bfb37f432a4f53812e02647a99002a05f13ac46a90090c42140c280902f213b175c6bb4fab848208ec7d5506da5fa0a527c7cf8f047a45b244bc1d903be225a492cf7b044e2492409c81305b53ffe04e80990a56139a492c0d301a2027404c892509ce14ac192909520053dee04d909d1ef605740b08ffe9ef7427404b809b1e7e056c7bd4f6581a6034404e864f064a02027b1c097013602640a380a321be3d9411d8f62a01340244394d0d8a1205f2409c81305da3432835c3df0999212621784529027034c016820921a243ec884880d103a436c015801b0246204c41c81472172204c063801b253200b404c906d1d2e07dc10a884920d616840f650b9818e006c94c911921720a7c10a93f0a233025c04c8e6502c63aba884c80d21f6436c015801b0246034c016820921a2442440e50db813a026428190daa1f7443c87d881ca21f203408c882ca1f720b427d880d0056006c09180d3005a082486890fb22113f3e7e68f3502ba3f3a884c09910720a5c0a387191f9a3f9c9f7829f05c943ee015801b0246034c068809d0132442427390fb0a560c9442c83072005442628090fb907e0a5c390876f1c2620ca875c45321cb0a5c870c7230ee1343604b802b003602646868176a1bf025c04d80991ebe437c11e90e0a1b710e427450d5803600b40f34f53a1720a7c7e6906902c63d4a868c0d10056050a85cc0970132433c7f381631ec1428e3e787a70ae5427604b809b01323d8c86881631fd1425646a83071299408600d802d03d940260a38924a007025c04c8f7fa042402480181611efd408681090d4a0eb025c04c90d31ece058c7f646978d2e1f82823d0dd02c63dc281dc5d111a940be47c849f126d37c66f88450a04f197c19d50219fde058c7b4500982b605747a24fc982c23e1a7e0c27b0396082a7ddd33702652bae57d836715d5093697e879f049a0a6a2efc5d1044e177a7dac09304ce50a27d7c1c304153e169bf82ef26b93d6e2008345073652bc1f1467f80d206e433f4f2f880a0d142c6839a9e2f040471e4eff812a100c3ad4ef581d603c47334ee98336053a76cc6230cdd3b1694884e508c6155c25e4eb5838a08c21f2c3e50fa93a9e93d86408af3157c2bc4e77a87a49aa72fd309099d395e16a864c9cab09a413690269ca7016c0944e518f3a1fa2359c04b0d65179e2df85e69c9f026c13e80e284570ebc227822b00f5392e07d81011e6d08ae115811c9c8b04449894e3d80ce526271dc05f0b0207b271cc05f006d38d613381bb047608b2719c1990216050a1cfc415073d38be0c39395026d38960cd827d0635387696a873e9c3315742ba4e13885a12442294e118f3a1ffa707c5070cc13826283846a825b04140a74127825a00740934de98ba637a2702c52907cd380621c846a9bff12b46f7439f86a60e7a6fec6dd02d137ee32886609bf3184c1bfc2ef0cc10dd61ba802106fd37ce02c834d06ed37c63b787e89bdf140c21c846c9af317346bc4deb8ed21e8c2b985ef08a137a61b583fa9bcb146c26a4de1887211c26efc2fb05cd37760e882948b8f17443f387b50b8d37661b884729bab1f3c3dd85c89b9b04546e5cd990e624b5414b4dc98fb2190234ac4950d2936ee3978d989b6f144c2684db3812202546b2842f0f0e1dac2294daf8c36190a6d5c27d064136a62b38565006d35ce27c8d729b4f10e42714da58c02138a6d1c5ff0b0536763c68d9b8e6e3666048809305d135962778d649b2f511c1964d95823205a26c9c4951aed363e179832c9b134fbc36b4d878122024c6c1c7e727de0ba26bec7610f1135ee17986789af302540498d6a9aef50f43214d738122023c0d481669ae3104c21380e29ad7157c2e44d65885e134a3a7c0690e9e4ed49a693b9001a07fa6b1c095080a1d6a6b0c01d03cd10360d6840d0149357e02c935c9abb016c0f64d5b87320c7c03e4d5980ce12143f592ad0271355e021806701d235542638d470d4d35560b180a49a9f18540f64d4b8a1206026a4c04107560e6418f807a9a8b350c8fd83af23e5350e1d583ad23ed34fe7e4858d1f8534f604c852d0a56038c01281509a730664085814e9a6b13743fa4d2f814a10340d74d2b8b020de41be83cb0a0611b2694c14f2646044c2714d2580b24f7a691c3d3011134760cf813c9a3712fc29a4d19882614ea68ac50b0cc1344e31b86769a230d5c1aa86109a1b04a4683c50b02f9331e21784cc98271d8c3904be383724fdc99781fc97a31b1c1274bb3a54a0a623cbc03102451c0e6a393448e0315742bc46c584e6) (ReplayFast.packedGroup 6 0x11b49a4c6010c1616728f7c0d7004a4c4a661c071198647bc4075059a0b24d16014801906f24d062cf8844a67f0574404533580da3a4c1d3933521f620ec25d8e90a66b01b40378e7d264e155474841bf837e1a2a998c63f265f1a2c3ea532788f620ba988c74d276a4aac9dc800b02694c2e29f92a4a613157c2e68574876b0ed4982c7590fbd4c0e26f9312a603009400c92c78cc2048c961c2ed05bd4af613a8d329abb16046ae52b9842e45d295bd2fd05354a961d38ffe9aa300a400c86170c2a0dec6a84cc38052006466150eba1a243aa86cc173015540be0398071205e46a2804c5812011199e06486669edb3db486c81611f053db60b1815b1ed94a8e92f8850a5431854330529d8c3619b2949c29f04ea38ba946c2fb26054a2e22c84b2a4ff036406b927ea50701c40368eeb00c63ccc8dc82771b814a0619882d6a4ff0cc4191526d85da0b62932c1dd0529497e98086449d5f399c7408e6102ba39fa733d25f1cce0584757525f82c6056c7325237a1f612ea919c2771e21480e00a80051ab547d6175833aa3df408c10a9012a3b716c441151d988f6421a6a4c33f1a914756039807100da3b9c8e5d1570432467a8e0c213042a3c028dcc07300da3ccc2c68f26a3675254144483b9076208c24b882e9d5b01cc037806d1d4a3a6c7568e9f234316348ccc21311314616039806f00da3cc4755847b1e513afe0368ebe8273080c9a98138a2b3009400c8128a28f0bf4975910f8656441e3a188008f374b543cd51038a0a198287dc5b11ffd21164228823071a20ba875c07100da3b8c8ce821922a9434610b821522d5425610b880ea0eb01cc0368f09207708548bd502f80e601b4784902b842e4792804c019004e07b23bcc6290ef24bd27ffc0db019210a2443c49b0932221c210888e9f434a6400f82089ef709a41a44007800e07fa7b2c19902793d4e19f83a9072d394613b81fe9b27142c2354901809a24021e6c053079934360108029005e00d4934846e9a0f166c7d7494d8c6e19e24a5c26d01d64ee24a1c4dd262524fe1ad8610926f137c9604925821e050a480c0f30109179637b873b0bc923f61b9805b0b0523d66cb864491ab05b409647898f761e223dac7b50e31234e4b0811913b92346014801908420de2467c809023220a2041c06f01051e0e3eb87a30ae5059e3c18166919b18d433b483f8ba620fa461c04f1c9122ee236847308760de245cd123052d1dc63b888af8e460a6244bc55f0ae521762f690ea909b18dc188867a907f0d9c2b948398b864d4433648198f9e1d841fe44cb8baa076c142825286fb01640594305a4363c441d59222849b3b8c8d383ab235109168cb91ab0b7e46c2046c245011a2064686880d1026132c4098d0d21a20c14126822710990936015801b049a141c0928f7a860b0bcc42e8d0d107d093606980d10136473c1928fff107102360468813013a026c18288c306fa436c494824d1295216631a867886fb0234182881310b216b41be486f848e3e821bec8a511fa230c017801b005a250c1be81eb06d6076c8bc485981aa031c214430590660c1442c850d112e21bc456c62f0ced225e04e80990a0a139a42cc305048a035406888590c5e225c454c5350ced225e17680970056006c04c90db0a0a3d9242cc81301aa034c06883250a764844183885890df21bc4908515125921be287851b127d20fe015801b02463d4a182c0d501a20c1429a881310de20e4287883e90df0264883949b10712176069802d04110c16122881321b60c1406a80c7085200ac00d802d0b5e07ac092910f112e403240ec3651be10c1606a80d3005e006c01688af0b5616942d888b906fa082444088bb0cca22b41b581f7071a46da122c813013a0264454903b048a234c18288d121b6233427a87e90ede233c40e8e130a1a139c282811910b9207681d84f50fd21dbc04b8099092210b44378453022a05dc42e815b20e90c1604b8099060a21741768d07103921be728854a903b234c467850f119a10bc94388d4860b051c46984ed115240ec467928326f909164548813048a343442e8147060a22a2122cd0d10ba00ac00d88d121b614040928924811b204c40c808d228e091481d885d103a233427e88cf10d7187c6c9481da1b62344265c147060b025c04c80a31ecd09168688813103202348a38305099609142eb84ff0caa1c8c87d8296848b034c04b809b005a0264279814721de3d9c83782450caa1cdc172829f041243a2265d0db10d6207431084f1287d0c1640c808d1026451c265886f060a24dc47a84ff044e17442ef8d83060e051c4808fff11e524de11385d1012e00ac00d809b09fa360c7d08161024a40aa182c08d060a24da47cc5d50caa1c8c8a0430591f220640468813228e132c437809d012e026427e85d701463d9c8048fff09ce253484a830490df21bc43284fb10e6177c179830710f23ffc435842f250e143433e44cb9026206481784eb0bbe0bcc265502f903202344099147205e14048049102a05f204c43780a3012e026c04c8fa11ece089c81751479a1a20fa3b2c76521371dbc2284f65825205fa126c22707be4752046c8191eca023484d824ca283077c14a509b8a9a203240ec5d110e5153628582ed2609093640e824d09ea20b2126c82d093e49ac3eb85d70f3d023640c84f9049a)) (q (ReplayFast.packedGroup 6 0x3ab619890391e064132699c07300de3f6c7568d5301da008c06c80d7256240e410b87d11a660a7418d904c9e43192c011802500324d5c9634d9f804603640398063004a006401390072272367c3258eed0cc2445c4688215024643640ac926d1f0644c4118829d02a644a2781c29f0fa1092e125807888cb009400c8465024a142425e4eed8c96009400c802702520b7c3e2846525613b2e735880700e62354909848f0762192c3ab88511aa31f7432248078756008c73588d504ee0e9c6a89357100e192c25c8465260135460378fd9090a3542403c3ab1cd609dc038806f215a469c40391e29aa3101c011807100de018c6a88fd9203a3ffc0ca8557267e40dc7a3808f121d39ae1d3802900320de473583a726813b06037806d0316065474c4ead80e201cc80f8269207139ee11392669cd739ac46a83a7254a4d4c2ab807300da1c141bd866101ae0324014802500323e141bb84ad266a4b0c0a74e73a60a0ec2735c3a7005200641bb88d504ee01cc0378467208a3f54675c485105d330e6618f09075e484a661c3ad07523c1a46ac8d5074e00a40128019254a1424283837719d604ac6614d5d8c3e190a675c025003204ac039806d19d63a341d7905499d70eb41d48e8a998701cc0368e9120ba0eac82b4807880e018c0ca8485100e243e077821704d21d6c71e869b000601e246ad2a5100a09da443c06d0e0a1982402c50d0ab109de1d38cc3254a4564487827707560eb440293630aa6492a402d159121e09dc44383ad0756036406b807100de20148a49217218246ec6a180ed030e1f4410b82691a660a7491a8331063521f60de8348900b330c8ac890f04ee0eb4443807100de009c40290a5212e357410b908b11a243647ae824710f92346012801905de048a402ccc322b2243c13b83ad26160e9c03880290032009c40291a3226a3574076818722ea00fc10a81b927ee1a7435086e90dca06bc0d98327114208e40f0856f06f122860ac82f0900b330c8ac890f04ee0eb49858071004e03bc40291251aba061c8ad803f043201e435086e503660c9c19491b501b2035c03888d5063643b414e86f2900b45644878277042e09a440248998baa077c14d857ba24615ea402c3ad074e00a400c83790b3e160444c8805071616348a987f72329221e1d383ab075a221c44ec37b1c85221e011866084df09bc9e34277921e45640398277254a330c675914d01da01c48de930b110e491c020889d00f2085c6a2489d80de01cc862914d030e03b403891bd01b6036406b806300521a6c35086e503660c9c8fd82690fa20ca414e9239064614ac92a8d63291e4932443c27706be0ec489d875284ef09dc817880e90b708545f14277921e0ebc9528cc322b233ac2a983a7004e09dc42d889d1aba234468585ab1142221c444489d81b2035c039807100de451485f91b70fa20a7c14e831b2461216e011807300e201bc42d9145217e46dc71f87d1053e1984198923090b7008c06c8073004e0dec6ae933f0cc24ac468582ed046221f442d80a3113a089c7d14277804601cc038806f004e38346a2919f214244c48ff86611aba2344076818704ee45c42d5821517c634cc14e928123d9342e10b91d499d70e9c0399253075e4d9492443e587ca50b2487d15900e601bc036890f1e123a849938f0c921f4a9466191591e424c2c8cc83a70aa64e04039806d121e33ac685933f1cea0ea47394ceb80e601c403680290032009c1bd8379267e39d47358d5d0b3e39bc73d91a11cd1243e8cc83a700e601c4037806d00c600a400c8027011e243c7738e9d1d760ea423d818701d23b947708eed06f2357413684090b563b347178247053a33ac9c3490fa3320e9c039806d005200640138ec106f215bc4878ec301d2357476b8efd03720114109824704d2078414486e90e21243e1d3801900520de40138d5d0b3e3ab423d890f011e01b4031838b0b1a3b2c7818edf030e03a41348213048e4cea760c07300da3b048dc8f1d0b1a3c8a8dcc07300da0ea48dc8efc9d8301cc0368ec11df64e0e1d48efc9d83027c047807300de01b403182691dea46e478e8ea31d823c8c23d8187081238f49888013073546e6036809f1dea01cc03780270752011c7528ec3030e46e46978239048e1f1476b51b981ae01cc0368025003205640ae812b1d6634d4704519981b6154c9c0806d0052345c99f8e7923323c7c1f383f31e59466603683a700e23bac0148019004e0de46ae859f1db63c048dc9198a67f032400c933ea1b3032400c90d89a1701cc0368d171a1e0ea46854f7b84263dea9c0c0db01ae4e929bdc18703654dae06c806d004e08e4118936b1cd208ec7365379a7c20a5a9b5c23d048e3b3a9b4c2411ddd0dee01480190c2e18541bd4f21874e01cc0368f311e520ea479093658ab24d8e014801908d20dda9afd47d0de94d5e01280190c2e04a2951c4ef1091456666192a5091e456425692a2a6ab187c801535388ce456282cc02900320dda483d30b21f624e424d8906998701b40398cc31aa6417c35f80c9003241642aa855320ba20bc24d849310a220a46ff91ef266a4cfe7c28660a66b01cc7f9900702ee4cfc7a45059a616330c03680731d1a01c480f90592071330e1d38cc31ffd416610b888e99870e9c99a83ab075a416403980710aa6155482b88451986) (q (ReplayFast.packedGroup 6 0xe6a100c37b054504c604780951f39008e41781530d0602ac40183ab075a01c40318389004646ec8a48d4301da061c458402381560e241c692a502a603ec3418ceb0cfe200c1d383ad07562274011807100c60a8c94a8887103e092c7c3912501ce44d4358821704d21a6c9bb875b02620802125c53f007a23548f7852b10aa05140c380ed01ae00940a7815905de092c40a82fb285d235608a8177101223460b1815b1ee1221e08a80d7004a0bb40a78809119e37bc41a8147208d19fe1d380ab075a0eac44e802302a604549258887054602ac0a9803d075a01c48e18fcb24b2481404783450d621a6c33f9009232520ee87d88508d071a0c99380aa8d0702ac3418389105d1a0e036815310063b1c0388eeb01561a0c14e829f1e32061c038806d1dd603ec06d80d700c63c0413480f108fa38f43728485230a20ec29d8663250520ee06c80d7019201b429f81b3035e0c9c0ac815b064634f475b46839006061c03680fb00c61a0c9c680f11e011a0e038806d1dd609a478043858c02183c1684305854219820fcc3a701b60324214806d00de07e475080ab264e20bc78684850aaa3c3a151c0db019200642148f85054619820fcc1f901da03bc89741f982a607e405583ab00e20c148d386b123c50c160a9803d03f201e480490ea83f30c1434d8d470d3a054c01e80ab075a04541d3807100de018c4018385227a42c48d68887098e061c07d922508020d140fc8682870b0e9c1bd80db019210a435086e500da0a840a9806f0a7e155c2aa8661070a41fc859818b035e058c0ad8f57107641ba1c2c15310061a6c6a380ab01f60e1489f88bb832a121409a438582a603ec34d8d470d3a00f4055807100c61f4c2638187070a12141c48683235e07e60fc875a860b02ac1d58071234e1a8c38b869b26ee0364039806d004e0c148f1858d04da085c14493c7047208c48e8488780520064355c587252114760dc82690a3a10c419386ab282207f414e82d88863091c0524277832a04ca055c073086244c40a98073086209dc06b802511760564443815304ee10c403988bb02b201c489086b10d461c5c134821701de032400c8d4d015522ee039806f210603ec03891210d621a74348803d074e0474222905906ca4512458c6b104d24ce2450c2fb07c920ee06b802502de053a218c3a701b6036406b80c900e601bc2188187030a06240c590af20e642dc863883b23de0cc4190852b085120ee218818700de01cc0c590c71ade054c0368705022a4a942a9883b267e06044044431874e036c06484310851199e10a9170886309dc0a988a10dc622c433393fb01da00f4039806d0e0a01c403788bb2126376c07d843111a246f245dc66701da01cc036870527ee22ec4048509267d23462ab933e917701cc00c80271a9e36fa458c27702a603b401e86e327f601e437093d700e622c46aa8239074a342c8ea93f722e10e9600c83a4916301cc0388f9b0d623eb2450c53f04ee054c07680d700e600940d781590cce221e0a78f6c9077035c0ac802500e6054c3338f6d02a214040b180731a6e221a333c1590ccd09de13b882e900f024c0de86828b0f37bc1bb447f8086058408e43b38d821b4a151c0290032141c1bb427782a601b4039806f1d4a09dc761853f00e23b9c7848d0f0e0a045477e8f2b100e0a7414f82a31e2a20ec24785550aae192c1d98f290cc21d4c3ab847f24fe1f2c3ee88cd0b0e18fc4a2483b80da01cc0378ea5074e006479384790936124c79488511052154c2d588ba900f01b4039806f1d4a03240318019030e03c4263936d0dc606bc0ac816326ba39d22dac60b08e109de036807304ee3c22232d0fb127109de0368073074e20ec2da8f2682a70e9c06d80c90852119446a827700e601b4403815311623b0c0368ebd00da01bc74c84851d023b0467d84070aae33b413486611dda34cc9b58ef5114122c60a984651d7d054e40384651cd6235413b807300da062c0a982a11a0a3c247838407067e155c45888d1267e39c2468c06d00c6023c07492330d7522c603680731e1201bc7508485080e1d441cd858d1e21054e40384651cd6235406c807300da018c0138ced0aae22c43828f1d1d1a192c6cf8e75008e38844688eed1aa63b5c0ac926d1dfa08c414e821302a63bca710c073110d367e03680730e0a4cfa699c8d121b122c646a855708ca2354676827719f6201c458866099f7143406d80d700de01b401480250ca21b3ca499315090a1f1c4814ced80da009400c8617025233b2458c06f00da22c473e8d530c964b0a458c8b10cbe197432c8019004e192c0f392b105bd22c624284070316032400c8f8519f6036403680271d0a3b4473788d1116208c49b44cfb81e209a49b588a181ae01b401288b105de354c0a78e611cfe023c78b480788ca235413b807300e201bc03686f119f63b9c7718e9d1d0612142ab880711a23bb486c88b126d63b82403c06d00e233ec378866088cb23541d3807300e2008c40388a12352407c6ed864b08ca198403880731bb6234477690d9102a455c7cd8247233d22867658041100e008c46a827700e64a9429f85571b3e062c45090451c4219846998d53804a00640914d3381da0064013815905de092c0f39074914303b42ab853f004601cc0378f211aa63f6c3308d331d5a40e410b88a10495) (ReplayFast.packedGroup 6 0x15e64578578a3a3077456351cb8a2a19b28dcc62b0d153b2e2b085d91d952ade0ee8ab6a34343946c5519f892a128461c519983be4566a3a926aa2af455c38f8294a2af157c3d38574a28b43ac841513f8abe3a9249fc359127d44ee0ef8bb2a2671f3c3dd912ea263173c75f50eb806a0084875512f8ac217642e151298abe428a1fdc0a307f5445e08c85cf25c12e5e2e985d7172d43b693b8250a1d70d6c1a686b0a1bb160c2d68376a1b3127c863c11910b929ce27d84ff09ee29ca862c4ff14f5295627f8a54a18706a41a848af915e1eaa860c55f217f0dac06c485d90ba400a859c02126b942b6109832aa14b186c30f8a8aa13f046497050998b9e39c284bc61f180d425630e8640a117077470c50878ba650fa842c11926f1420e20783e6a10318dc33d507f82320a5a6b7c5cf1add3dee7bd8ccea0fb173c6bb507b86d6174c6f8507986a610541f350758b9e1e7a834c55f0b9a417695385749b1336246cc4d7f823235fa82cc1a91401411e78b86429e571764795503783522592817c51519154076398861b25f140261758cf69fff041409148eb804623aa7ecc2fd1b2d3f2e96d82e89f93051c1744e658c3e39927d5c031006608dc070948e9eb3037406f8f589f47066c1904f8f8bb232da0bfce53262605fa7c2c115052d35ae2e68d6a9ef7124464f40ab8ac218740554f718942311a3e0c5610c461f027b2c2fb285a4b5c1714f59846e00d4a474ec19d821fea61dc495094230ea7abc199021605427aad4750c89372630d8dc90f713cae28d838d24ad3ca638c82949e47144c28a8c569e4304644b44f17a56e1f5a4aac11912a93bd628983e48d2b10b434a4ef3804207b2776c5f30cc13b8617492e305291f063e085ca9d970e342c745cb8ac217642e54ec38b3a16a495746958232187c34a4d979b2e49aa760c7d928591f063e087b89d7f1e7ca224e2f80ce38ba756c49d093e3142752c61b24f93a8e317867a987b127424f849118793a6624e8491138d3a1624c89d69bfb04646fe4e818c3635da738d43d0c8939ae16b8e269ccb12646bb4d2b80be34aa697c0e91a5d0e9607683a480c703c40314e639f563e3a4a5c08f1295384e07681ae9ab306546ac439584ce0e5235cc0ef0d71250e2e6894288ff03f423f480780d2201a6aac0431aa937962198de49b6f13b46db47f381e21fca3f8c4050fe11fbe20087ee8fdb09cc3f647eb80d61faa3f2c03b0fc936ce28391329a170734685489d833a22722bcc5cd0af136460858f649b1b0bf49754d8b89ea384a6c0c0f51f0935fe2778db2898f019c2634d6d8122194404a8d8d2582362c0498d8128d235fc6c886050bfa35b2728c65102aa00cc99180df291e066c0404cfb81ae01b403987050ca2036c3278cfb0a7a1c5246ac19d11a9232e13e88ca9a6b067469a4cff80aa33fa44dc27b113538869f383e708720d342384dd58b1a001a6cfd3ef1b3135be2b08dd49adb16342ce88468db31b6414b4d5383be09426a7c4711a9b045414d4d438386082269ec4ad0c9934de188894c9a67076c2ea8e189a1f00c400e81ec9a170ab41064cf183860832676d33700f533ae07a80b0800f480c0034be380b604aa4a1c36b0af124e64ac89570942259a468c8d11f924372429c50708d920b6429882d092a20ca483c6290c3e189467348d58226250a444c3d3120121160dc827503f916ee07985ba8f07013c94d47038a021bbe21c84e48dd3067409646678ad600da28ec61b127110c68e582170ccd0e960c687030d190dfe1908d1306350dee1bd81d903ba290a1bdca1f03be28b2100c50906fd07e637486ee82a7022472480cf00424aba06cc5d30ae502fe30e855d0f06190205bc55d01574cbc32040278b1a3942011c06f004e01c401180ab02a602dc1d69097212a429205bc06f00da1b3c1d380711d523a741d48ea30402398c74f8907016e3aac23b90091d36084c44440b780de01b467886cf252a3a6480481631d36202412382ef1029009e01392a480c7058c2184027804607e40558153074e009c1d58063016e155c037806d0d9e198205bc06f06f635b2031c3ab007a15541d380d901ae01c40378063017e02dc1d281890316430c85e909920120cc418d90a7211a0a7410b8be2874b02dc037806d0d9e035c0388025210241ec84282010c9640240c88f5520fa41e48348217029e056428e4063875600f42aa806f00da1b3c1d3807100c60e94840907b210a08042038f5520fa023c073867f842e09a49c943a587560e9c1d280c900de00647c293451eb10e96076803d0a7e01bc0388163035e34bc371823927f601e41d2867f042e0864843467f87560e9c0379345213d009e037806d00461b3c67888870cfe009c731806f00da008c05585551d563b042038e9902a6010c074816300da01bc0388e9d00c63a7c134947127ae10c40528e9b04720e92011c023074e48dc01181f9108a192c428484591aa008c0558153022a0e9c03980710c7a211425c8507269211c24a2c4ef085e114249cd2710cd923561d39345015522c60dc8f7a913b137c0a842b5856a0aac30848878aae1982401c18701e238f2358c1e70b051a0e30b86130965009e048808f0126036406b806d004a009c33f8e651cda08c4177814e8cff032400c8f84881b0a7471242a382c603a4206424ba55a)))) (q (q (ReplayFast.packedGroup 6 0x142c17789010c2a0b7c182455189ee1542a5cc30717614e8602c82ef0c2a0ddc01a825b274208dc94e827d01014e8602c8377006a0bbc12d8fc1046e037413e84bd2592240461e813d05be4e82791d2f7192e14546474c639e46318aa5bd1ad22fe0854786546384b61ab411b4c179832176460b42e785f619c4a3182e6a63352d46138c1b184648cc27b85cf263152d6a1687d70e5e0ba240cc5cf10311db62e7876ca96708641098ee2a96351fc4e054a78866146c97a54a38a1649a401b811f08d952469e2949118354eb6a5394a3275952ae7aa94aaa95f19cc76c8cc10a263352a55cc5506ca321a9d2d3a517de2fe424e8c1aa74b4e94250849f17d5529e62a8c87093a3372a51c4a1093e3132a4ec2fb0cdd5246a4e9490a84f0bec1714c6398b2146c63153f7a84e27d428d89e89d333a649fb54a1a33a434477c549f80ba04a2a4ecc110a26306a394c7290ff5526e2848cf6a933041c0848610a92f1414271458b852a0bec2c54fb98a1e3ee238ec71d052952466088bf925d22fba961c2950e461f84961548d963e07dc66a548b8c3e2c3a9cfc2df273d4b0e320942d2585329e30e8ca6a9130bec93947cd85ea1f3294ec5090cc13b06760929c9ee33dc46355487814e097aa42c9e513aa124c4f9526d89f649b2a3fc9b3092a26d2a3ec9d9092a279a603c43f07cd2fc65f8849b180d51be4f0849513dd4c36a3789e299574c345af4c5398a6126c6554c3b8942275a5b0c98b092a26325a9cb53094212545aa4b5396c2126c5a94bf3987630c424d8c5c97cf2f9c24d8bf2985b30b42508495186d30b662b849b185951be4e9849313e115ee2bd8294a8db13c43e4546b8abe20faa33c1df28ed518620f853ca8bb13c44fe545b8c463292702ce0509d1465616f82c6a32345a48c885bf2329460e8af91830b7e45f2a2ac4f11aed2ff6217842d17f92ade0ef8ab6a1c343844a25419a832094a72fc6250a3610cc72f866ca8a713c427d8c68a49710bc925545189f631b2a26c50b08d9512624c89eaa88b0454236457983be15e29c2c1df22af17348ab466789e24e122b4c5690ccd4d061af93409aa335442ba544189f621aa6a8c7a71aa14cc63109330a87712544f44455a1c211529fed3fd0e3135f66be83f899df33bc3d04cb5996a31d2a1cc6250866146c72f8670962313c458851d183be4742963c1dd258d50de27a84ed18d550d64ff94318a1e27ca3d4c7590f5149e60ec828524f107ce28981f2a85f3634972d2e50529509e289851513cd4d162899344a84317645a5541d83ba455a128c25128331c343d554179c3a0a5aa0ac1f70b211e2620b85348b871e242e1512ba2560a526c7c50d1b1e3a8aa09c3df07f1503e3178e56972f173c5cb540b9a221992a03c17b02fa015409453f7a7ee27129fcd3f91395501606f8428814303840505403821e04fa3a4c41727cd13062608dc88d231a443a453fda5b2133a9fcc49313d14fde24b89d6a5d30d9424e92e91289397602f8e5d06ed4fce018803508854fb620b83e6a7d30d9496653db83b23d529ecc50d0ced4f560a2817aa6934d2474053d38a1a19ea9e2c4fb27891db621783df093a0d9422883f90ec21db29e8c621287d4f3e2eb85cf16794f362eb85cf16d54f1e00f803506ed4f1627b84f118c54f0e6bb85ed1be14d262e79348a77b173c2eb8b8ea777173c63853b78a262d128cfc49f233d4ece310861d17854ebe0ec8602a75b31d42518c34a757188415253a5a74a2fd29d4c28506554e9e659842f18e54e962518be6a4ab281c4e9849d13c5325e6258cdd19b2325c66a838d0bb249529d1c023104530f69d18c3d2732278a9d1d3a5233e4e8a9d2cc5918e6126c61753a39896124c64b53a1a16246b478691e9227a3c0c907539f827a0b1a358c03500421594358539d882e22b29cdc4bb08d54e6624c84a3138d4e5e4e5849b13d14e561ef89eea71f038429a538b823a22d40d753858fce4b6493a53818e464dae27b8654a6d30d341f353658c36400a9b1c5cf0bae2e929abc499094630fa9a9c4f71d014d462e785d717453ee6913921907e63ee29a4c5d717094cde2159336a68b14545fe510fa21e19ba9a0c42b08d51306a168ebf0faa49bc2609232a67f045480153379f0a11c299ac1c703cd442604f9108a65f076414a4787817e2e723bbc4890eee1e1a993c38d23194c2e8918e18a05f144c817530583be077455e530189e213dc65952f98b5a12ea97bc51b0a26325a971c11525c1302627b84f118114b6e2788cae9923186c64852c783be2aea648c61f19214b0e30e861f194d1b6636c8168a4f749ec31f52ad8a0610e42358def069a4a9602e83789b9337248974fd9972607645904b1d96ae126c5b94a9f83b22c722a3c4ff09ee2a7a2a0c2fd1fb2151c2a0832d220e4baa7ecc2fd24d63f643ea854324de4baa54cc4f71531296e27b84ff14b54a6e27f8a2a953313fc54c4aa189ee13fc550528389ee3342940c7b90f62164293fc503087249f602f805b08e149c62ec912f26a23b62936c4f118d549660ec824ea4af4bdc3204ea78b9a3a9c44b524b8866317a84dd09b0f5149262168c8e9567077c0ee8ab28e7f1e9439f52378c3a35da919c5d90c4619b2901c42f1be147be28d8c92996b13bc27a8cb49933125464c51ed8ba61e7a8ead0e508ad) (q (ReplayFast.packedGroup 6 0x38406f820b064a0a742598ef70b6e1ae49fb8ae929651ae68ba8edb0d72456a3bccb8716da53043bc4df39602535c5974d1d9722076458f4807a77a3a020f7c59f05da0c9c48081590c2a198430286ed0b0637cc04086fd0da24f94403817b0722061468e853f03621b9c38b8df70472096c1458fc103dd37de9a3935e9a3b37dc68e48079be602049649360856b05cc17689010c2a0ad4284929d0b021b44150880702d60e440c286fd0d020cda15ac58102e60bb44808615056a05d433084bd1a3b30f438942b582e60bb448086151a3a201c32b8dfb23ea0cdc2bf82b505b548366398c4b19660d948708294900f51cc02b82ed064e185433086510dfe0a8437a86bf009648340f38239289e1bf4040870b04ce51941a086f102f64f949b0828b01f2201c388520d85da05ec8b1c03500621944989936101be524c0404d1d82e60bb430a86070cc214146fd80a723ea51cc19b82f3064e240416d84bd053a519468e93ad14124d14a1a85b69e470d64a474d1d897a167c1938d1d24aa4d142888f230b6d34769fb83e497fb11c4300860f087a49a40e1822d859a3474164417397fa08b428593a1120218540b9847122c6182c2c1417382e652f28b1c0570c2a08b428593a108e2181c12c937e9ee3142c9cd4bfd8c2a4e841168bfd0976142c2358e058c0e1982616c43927352ff6116850b274205cc25d847296a74bdc647851519651de69748b5c84af3c348f48217235908b612b93a1045a1de4247937f00ae007c11a859f15be14345fe8b5326c6458c9368f710f3e1f5c32085ed0c3a4a1c6724b538ef24c349d0822d04ae1de42478adf17fa167ca1687d524de14346168bf316a648cc2e88ebf09de277a5fec5090c2a1944294929d02de4dfc010805707ce160c30584e895bf14242ac477984ae08b49d0859f0c2a2b7c2c186050aca159c94e823502de38143bc8bfca3bf2e142ec8b8297fb2ff48b1cba71666321c62a8c6303b20d948b14bfda6c649b473847799c0a156c8ef8bfd26a244b49068c1117de308c5fc8c05085e1de2906d45305f64efa8efc5090a1a46d625c8558a25b241ca2d4bfd8c3650b41f287ff0fae0bec7aa81d90f962ff456c50f5a85a1f843a1909d865608ec7b24e058c16142470284e4a06309fc1054257845a37ec12b4ef7a39a3bdc87a903123362ebc89646b1a36a19b212bd3a104ae1ac430a909d0b0546d698c8243044e309a8a1cc172895427630590830a0a1944a6184e89bf7015c9bf4c63a98e2e9a5f2c2f517c9095e12b8adf80ae08b49bf4257845a167c6fd825710334e949e294912956186c40c909d0cd9206656f81d906174edc5a34257a78a15bc9d0859f045a1ac42c185671bf60fac11a890101ea4dfc21493450072038406f8321041630f440c830b0966095a185c66b05be48348e790d1273245dc2df82730615206640c93510fce49bc17d94ae9033228498784b318c620648a4832923ed37ee116859f196b4eb465a8b9326c639c493c4dc985f60cb2424d4d927511ac611693a10d611fb68da91f11e32450c3e890ba8b6f3cc48ef92050d72470a220c5d11b91095e8a8924106524812116d3a10b3e240430a823905de2124220929d0c0a19442c183eb04ae1c2c04086f50dfa1c6c18e80b504ce0e842df829d0de21c140de87ed279608b2220c4410afe11042b380a705de518a0a6c5050299110661e93a10b06078c42480a90b3e025c22083a10b6d23ae907922b0cd648b2220c1d10a0a3d544758037029b11040a68dfb24934fb427445b783a216da6fdc505292e13941f3814d25512fae925924918d1212617789010c2a52f461e85652742160c0e882ef0b3e027c5f58dfb06a60d54a6d88489bf718549d0859f0aca160c0e88beb05de37ec2db4c97a2a6481c19492728b6f4f1404f85b697d7029c04f84eb0a0a14442db481986ca2faa2dbc4b3103252ac7aa82950e321c8c937865529aa325c17d858b26ea16dc65454db815e525aa6bcb190eda2bc2424d3c5103252aca6b944b028a05ec08a8f55052a162c97087210b6e1dbc641884919895366836873ca9af3d54a6ac29505f61c6493794aea95751dca484819a9563d5440c4adf95be144c56e53a18b3e4e82a69c2270b15534631c94210c2152e617d94b8a99f173c6424beb85f62faa574c1d913052b5656a82f515d152860ec8ee095930c1c17d8ac8a733473c8bb823b23c14346a508ed321a2455293cd4c718562ccc93c8cc8a72f4e649cb54cd8872525aa65cb21161e2bcc9308b2ca86f4cbc56c421b83b2086a65ad4371969532616694b5821e18429a9c0cd01960c8260bc1d9044e2cba121d42d1d8222843eb8c17296a4bf414a824326a5531e1138ce8a98b08e432287df0f3a4c1c7ec54c382de1982a5fcb7b0a2a2e423ffc7ff0a39508614794bea7434e8491bc05926fd1ffe45087fe995732ac5d3466d972619b43ff88a1174617645cf47ffa8422d32336c51d0cda1ffc5c84b9397262e9c5d0936309ee48daa60cb910a262e1aa59cb931712143c5be54a1a96652829d0c581274152fe1488036a68b104c21449cb938a127c4e54beba68a2faa339c5cf0c0519b633686730c460bec611490f80d2243a3ffc7ff0f3a4c1a40cc81919d14e861778615274237cc1a6850b1bf60faaa5ed29d29770b7c15053a1a742) (ReplayFast.packedGroup 6 0x30c5a1859117f32fe45a0c2fb10922c0427d8fa28b831bf40a485c0967f2d041b28b3e961f18540bf80c3253a2c3c04094bd26a60f825a1c5b7018605cc8a28c2d0c36190c3f087430fae4bf460d861b0c861f5c3b4872f0ffe2d0c28684e718eb05143e24b0f8c2a4a743028b0f0b0530b630d86430fc21d0c3eb92fd1836186c32187d70ed21cbc6168b2da8b2325c3e24b0f98ea4a72579c9990c8a1f743ab87d725fa0a540ec8b2d15e649745874fa7871a32b2731c6450fae4bf42eb8e7109f64cbc58146a797de308c35382950e3e1d5c92e8c049b0b0a5438c926f27e219c40a2850d0e052b5e30d86430fba1d5c3eb92fd052a07645718ad724ba2b6a68ecb6d06ca2d72616cb41128a2d12424c1d910912fe65fc86a70bae13ec3014c1b82f2302617d909d052905e66d787d725fa05e427d943696872d0459f84fb259a2d0a0bfc17f26c6302460d8ba698134d8c6044c1b99ba2ccc0ec830a9813191473887d709ee4bf457448079aee18749d78b2c8f63337459981d91f4d0c2e27b860284870dbc21d847082ff167c0bf80c30b6e090c1858591169e1ac460d843908e20454a0b87b08617090c0bf80c30b6e30b41858fd9181205e2185c80706161ffa121c17f018616dc0b982430b222d3c60d82490d633474358424985f610e412484e9028a36143d8c4f70f6109262c0936901c2037c1908e630491306e9a893010a321ec617d93a91f45090e0bf835f018616dc2c58c1b08725334274850d028a22846d787dd0eae090c3d84c1b98363f6440350ad86560a5411d82e29fb336bc3eb92fd05f643d414a48078ffe0bec98791df0a2613c44034c1b9b5e1f743ab8c0902f21ec22c5c40f26d1092617d858b0492495439e424986560b8c124873726d52d3e5a78c1b0d4e3e9e14a85d727012e7e10f8f64968f19ac8bb47fb8bae1f223d8cb3f16962d1c9308b428cdf0bec4244591969e2b145cf8ba305f6188c2b085d90cde1fe43fd880125fa1ec43a18295215a16427d1cb2f05f6177a358d4d319b11a9e0ec8ae682ff1a9c06193511f2a1954386817f18562e9c5998c63050a4962336c2fb275105fe8a286a701864d447ca859f0b6e05fc336860b0d62160c72ec1d10c051ac672e8fa28cdb19b49a88f950fce4fbca4b84e90a1a051435891431bbd3e8e06186a70b3e19b40b9857d229208d425988ea9f2b13ec27b8c729bef3e4c8b9823d22cd19b6a5f866c992f051408a817690df471c437915e98eb4c7c3564b9389ee13ec63a4779813a1de2475c8eb239a3ec4120917491d723ac11d82471f4d23ae7ca823d22d11f1617d82e488832b942208ae28d5b1bf40408df70dd91a9e2cf86a717261f1428686ac8f8b19143eb92fd0f891ab62cf80c30c8a1a9c5c9914502fe1f743ab87d725fa525c30586ad0ebf0744a3a46ad8ebe160a353d145018605fc2cf85b702e6056447588a10a1a525c27384b3087e0e8445086450fc21d0c64b86ad0cd60cb47ec91f11f7a48e40c580f104da01ac77f86a7027651da475d145018605fc2db81ef11d6346427348eb8186167c0a286b111d61ab69a986ad1f4523ae28684b305be23aa7ecd25b0cd648fa65ac1d11ea92ba67ec829480a30144724481980b606023e2d4c505291d7e1af932f299517d633085f502f91c6e87583e682ff4f140bf45b78a16142461e85090186142c28284eb02ff167c0bf453980a639220f7c0cb280905fe65a881905f607ba0bcc5d71d01030e0b9861505da030c284929d02fa06049a5833681870bb419381730c2a05fc28586610ca216dc11c826326e2097c0f281e3010251a411b8fab1c920f649608f59081e4ec4132871b26261bf40bc875f0a7210246b6940d01864e1a2dbc50b0b6d05269a38149047a1bd22dbc61505da19843028cd50f8a160a0bfc2ed02e618542db8ae90cc219443e2937104be02047ac8fab02fd46fe0e282348f8b0bb40be818122c61f12574c5b705da05cc8df81e315d2097a906c0cd0d5948060cd9312a37f16dc6b08e530b6e358428282ed02e605dc989819b066d44361138ee09ac300c46b04f2d991e0f7c6544df3a37e3cb410b92008b6f0bb40b986150b6e1984302858319ab33ec0be81810132458c082934b00ba02043bcc34d006d0ad61f58565069a160a0f7c1ef277a3a0466c82b5172107be90681ef0ef116de61e85b6856b4e9c66a8cb3044e0ad22dbc1731be60bb4131850509d64d8c7388c870b6e33726f9c17305da098c28284eb221a49b49a88779275e37ca936d20d05e60cda906c3e50a264d228a4c01f006a4372886c8071a3a48320f7c1ef0bbe33125d7c0fb02691f068a491bb1e3e47dc82b8baf221916de6748c550eda332215ac3df0f8105d616d91f482e705cc17689010c2a05d428586610c0a194415a858300b2513c040926d0dda0bb437e8df704b63bdc13e9163283616da936d1f5264a4f7a2dbd3dd0d010ad60b9861505da05d4285866112020a8415a86fd0da216dc1c881850d0116de303850b02d6160423842b58c2a0bb428586610ca2513c04041efa6a21de428993bf0c46177c671417582e60bb415a81ef0a0a14240ba81710b6e01641bb80351dee48da92ac72f05c5492e972866e8b6f167c2c185670b6e3bde12d8ae9866e1ae613e82368b6f0cdc61e8235064e240407a8429268a))) (q (ReplayFast.packedGroup 6 0x206e739863e902b0bac19b480f89fe39c2404c065283d1e160e7820c8ea7026c04b825d110114de2cd85368ddf00f407e815b01da052c358807a8d7b342c332940b006a0ae410645db880e3d4a036c0f700da068c0d24589813609ec071457188020d141cb454f876e0e3a2a1c0fd030a052a263c5450316384a21ac10b113908ae01e822a85ef065467941bf87a603dc0d5c5552689036e07a840f26ba0084a4740d78a061bba056c7690ea5006600c882e8053141467b4019a1f602b401488510032131c2a740c9a35a0a7c90740298932214200cd0fb091e0bdc316829d015a036c06b80c90052006425b84bb10a235743eb92fd037e0b6440f8295086a06ac281850b0a6a20d4a47935d1f7106ae0569003022a35743ea87730fae1e1497e80db01ae01c4036933708e210e429a88350a1e498c3e581ab2432122478791af080216246a4443586e221040ee880e837f123c42884bb096e0bdc31681bf0a9e140c2a184348a9f02b46ae87df0f3a2f9441a84ed0a91150e247861706e221048cc92b3102913d617993d285ef0bdc06b80db0a6a13d487d80ad098f131c42844f585ee43ec06b80db0a6a123c25b84bb0a06214430f8d5d101e1f5c21a92fd052a0dc40ee8840890313dc0ee85d30c050bde05682f70a1e008c41188350902131c2d88850898f126430f8d5d20061f5c08a92fd0ed237bc14a882903a213d4216886b25961f2c2b8835f0ab6160c4204481815a06fc40d82f70a1e20d42a184c7096e140c27b8480898f213440f802310463a8c25782f3065a1cf497e8297119e141426345439036213440f80ad0a1e20d401185430352202428291db0901131e3098cfb0cc20bbc40a8849101d120605680231046214425b861f1cca10d41b885d3108110d6247863d200612dc08a8de085ef008c0df80ad00de01b487d88511036126430f8d5d109a1f5c3ea87df0fc2207c97e87730f3a1d0c0d59003052a152c21a804905ee12dc222811d0d7a176c6a386a100f63b242638eaa85ef01c40379185238643248a887d110b60bdc19541bf837e20ec31e83d1097506fe2a780db01ae14ec056807300e201bc42a883b0c362fe46d787d524de20bc28a937524a6470c864906517e209d42408bd101f6064c09981bf19e9153e42a854f21f602b4428862509324cfa2a7d0fb022a245c5f393648917441c6e441ab8fbe1e740d5854e886b03ec21a848a97f320ec5f3cbe701592fc6038806f23860a7c8644be989ee1e7a5f3c499105d2f96287883497a3163428e493381da06b4497d3ff00f5115e27e8456911f4bf4345879f09d64cda232cee30b1a3c22056c88f015a1192473c2f5054902b601188e70b5a24bc5e889330aba18742e980ac97a3008c2d388e68b6b16d42c140638086018a5c4c64f2541225e2e68896969f03a46aa4b4b8a0638025a1c06925252d06033938c967f0f147624b2d80ce4c42587c187175d2bce2a48e110ce1049602e92c902492ba6255855895cb087c12e4add89f64fa21bbc05d06ed2b5e296867693330c5418980e2920f505c6e4454b835213e42a548a18a264baa403c0a704c51ffe04c809d09d103ce07993de8f6b32b462a8493190d1ec627792028d634dcc34e46a78942271a2e3c61b22590c161768d4a85cf13dc7324179887210f4989417385ea1c72061c0c305be05e417781730c2a0b9c13181e51c920c122dbc18102fa041472942e782f20bbc0b985090b6e078c17345b785de098a2c8cbe5185513069f380808883159c8a442e784be483411b4249920e329a0bcc59f02f105fe17d924a82f3185406185b702f2123c124844102fe0b9c9a891450d4e164426085c688830b9c986817885cf030c1248179091e16dc30a844102fe451417384c1887237bc0b684e885cf030c0bc82e717e216dc247824918a632ac2ac841f05be089c29e80dd034608cc8e391cf0652449a220c2e7290a05e2173c24902f2123c2db80c30c2a0b9c0bf8441087237bc700816d06de49243814441818616dc0bc848f04921ac4220424f844e093a0bfd29d02fe181c7044441898211040ec947685cf09240bc848f0b6e030c17386b1900a2282173cbe7092a12845f4424982f2092465587b126ae335c574861d27c109260bc848f0b6e0b9c1248e011879092617380c30b6e05cc3da8b4f0b221ac41248b4085cf030c17381788f6b4e5c0bc42e7a72e1ed20bfc539297505e62cf817926c6030c35389991cc6030c0bc93630d4e05fc8a28b0f0b6e0b9c1af8af28d4f30ac5d38b3318c60a140ec8bd1265d05fe0bf880709e24f6c58d417f97422e2430e945482f305e42db80c302e64514587817f06be0b9c35387b5a6a2171c2c846a795ba1ffa173c43909d205b4238417f818605fc8a281790b6e2b5c9a885910b8e10e4a6684e90a1a44b40a286a70b8e0bec6c28c1705cd1716113932f0f6a17122e3c5c705f621245958b2f16320f7c93845c7984e308c60882270bb20f7c27885c695af030c8a2817902e6186c6d787d524de1ffc56e94cd0a1a19c417d8ad695bb36bc3f087430fae4bf46048adc916b22d408e4add9b5e1f5c97e932f0883110456e83df15c91ffe6d787d70e5e1ffc28694cd165a13065a58b45169a173c2604179818605cc5a1817917f234720bccdaf0fae1cbc59f8fd902f12cfe5968b3e9687) (q (ReplayFast.packedGroup 6 0x416c4ae83dd07b61a1c3ad81b704420994118902c85870c9c07482430a7e185c98f8521030a06c437093d7295a4dcc04f830506060bcc16183a50aaa226c65543a58e063a4c94884071d1e0d1426483e30296000c1fa85df01490b0e181832701d2090c29f86170a0e4c7c290818503621b7c3c786e127ae4dcc371936d074e1afc04f830500760eb405285e10ab21c0c2569291074a0b0c2eb81851fc23f742038522874b175c1d6818502020e940a587d30c5a51544b345e181d2090c193853f03620eb43738793013e0c1428385550826068c2368def0a7a3c8c4ad895d0cc641841c4838d07be1784833430380d60c9c07482430a7e185c98f8521030a06c436f809f060a023c63188550aaa37bc9488cab075a41448308fdf08020e94181875a99573a4473e847b12b5318e1218617263e148444d8854925f1324747489b8a0e15540d0846d087a04f242ac06b064e03a4121853f030a06c437093d70dbe4c7c04f8305011e141c2ac8703091e12b494888551d26414c831803b080202943ad82390fa12156035832701d206140d886df011e101c3ad88551d1209e474a4855a5220c9c074818503621b7c3c786e127ae00ec05282390bae1f44827852389920fd454a8e810a451f46135827504e2405c44d90288a430e9ca2b86bf013e0c14074808f064e14fc73f8ff300ca00ec1d68ff70aaa3fe40c5840703621b8436f93d70eb6029411c852105863fbc13a82711fce226c7f445219f9a12144ad424382b205740b1892f074e1f44a2b885504860e2c7fb83ad1fe5090e42a892f074e1f44a2b931f04860bcc0ac815d18c6058c19385070a7e185c24784ad08b215542908ff31ff2062c20382c31f9a121465542c3833e1ce409e82b3057e0aec161801d006653242be83788a43058c6c8852119e7062c0c38fe08a4336441d3945702b2058c1a385211fc2101c7ed4521874e066c01d945702c60564074832703661b8c9fd936d00f233cc3e980f9029d0d1e6c8803b074e515c07483270a420d1c0d986e327f601e4679c19b2646138c1a68d2b19e6121481c8219202133ce81f821920290d1e0cd8065064e4c8c271834d1a563f4c7e8821919e60d1a290c19b1b22019417980e9011e0c9c6558fe1264612fc290879108fa3f4c679c26d1fc532ae01d806501d2023c0d989f10dc61b7c9fd936d0eb601e409b81f50c4218fc34b82a490ab24bc1d387d128ae03a498f824302b205740b183270a7e3a3473f8d91033639f40c3838b0aaa3a4c203848503661b8c36f936d0f1e04d429080f9097e05421c5c50707151f46283892f263e05640ae824308ce156437487d10662153c758815d10aa0eb488047d18a0e056430b931f02ba318c330438b8ab234d423642438672141c65585590a7e4c7c49784ad08b2119c679815902ba318c0b183271b220e9ca2b846708b212b4047853f0c2e090c3e8838b20a640d4744904d1fae406c0c58407090a243a3e8c2db0b660ab415c85970c210e2e074808f19f60e2c3e884071d263f8478190248fa309ac035818901d2023c68e438b9fa6405c81f8485080e2d0a121cd9101320e9ca2b802301d2023c283853f0c2e090c1b9857d0b3e0b6c14e94210c220ae43e8818919f601ac1c58d231fa6405c81f84851685348e074808f1caa34763ad86df03651f4681a8e891fae1f4480d438b87120e2c4f64cfb9d1a3f6c81c8f03203d33ce0ae816301d2027c7fc8e7f167e3dfc7fa806503160c9c0d986df1dfe09ac7f54cab925e0e9c0b1815d02b24c7c2838555195611b4a2b8d351fe639fc1d68ff699570564374853f064e4c7c0ac815d125e155467d8cf300ba4afc49783a702ba03a498f83270a7e32ac37181b326f606248384cab8b020dbc9fd8d09195533ce02e83810b02048c07c810319e533ee02e83a719eb0de4019812299e703a40478c9700ce061c0d986e30dca4fec9b68135195611ec1c4910b21fa09ac23e4cab9d66438c87c803b194f086403c4c979d2e41dc1d6907298c739441c84c2d88f61292611c3b728ad24be2838c2308ce156402e815d02b203a498f83270a7e185c22286e90722198461683b7192e24bc631937b0dc64fec3be8c2b094a11ec7594c9782b24afa631c32702ba05640748e9718561a8437281b30312318c8374c2d8a0e4c7c0ae8c2308ce15640ac86170dd20e449588c2c90ab056442a4c6386624afc8384c53868a10041cc4c2b807601ea497c0e91d6e41dc01d8187125e06ca611c163263e141c30b86bf1856214c24784ab095a4ac40b18c5326aa308a629c0a316a930b60518988985703a498f816302ba056404f83270a0e14fc22c843d0ab234d473f803b00f61a84372937b03663f3c0c1813c9847028c5ae4c1b829e302600e8c08982f06840a04bf981f62fe2604c03306f12fe60c38163008622d645a81b297e346a414f920a97cf03dc6914be585de526a5e8c1cb04f608225b0c20f01ba0502574c04f0251105620a83530cc9005600780150691245e4da81a912b5233e1a693ec8553019c03482a89103140429584e490d714a420784e290ab058c0ae90490dd24412428d3e30bd644aa420c11909fa217241dc0ef236601f241ac50715d10d6e30584e509d20d6c9f640298ca200a2417cb61132d20a6934846a9047197c236481f861e0ce23fec7b30ff9) (ReplayFast.packedGroup 6 0xd3c7a3473b9e860adc79a47119b223cda383c26d1ea1179e0a18f3489bb057c06783c3006a4aba180c2b71e850a2e2df8267012638d411d870727921cec38894710bce0c0414542b185623d0a15dc09310f901be02f8d211a3e060c0c58189030e06147a78f451e6a3cdc209855500de0264085853b0a6a38cc33a84dd0576071c7b54f778426085c79d874b1cc13dae1a780369ecf163419f840907353d8e17780a703013d860718f21882619da4e5c9cb233e128c4ed4f1792b2257c24f8966829305247f64bdf85f62c0a23fc47f05ea2f7a5edcbdb05ea307a5d5c2fb060e2eaa777c2fb08fd3b3e74b82f513853a5e74b89ae8b2352e42c84ec98aba164a762c0ed03593ade79089e49317262c08c89509d673acc8ae826b22c13ace133827122d91a6607886989d57102c3ad4e6b80ba04aa6a5c6131cd5333e4b98119129d1a9e30a86131a961a9c24a8ccf03ba2c7a6a5c6150c26185c24884991a95341630982d71a09179e13985e69d4738f4596801380260e5a26bc19d09ae4c8a74bc2fb13353a5607a93449d2725e44b781a9129d3a3e088814e95c32acc5704e8d882607bc29d4e5f828e397a333c5cf0ccd24be08c892e91a349ac96b9266874b23441d2486589fe13ec4324e898a1236ba73fc50709563762490c4f109ee24822dec097013616f2479c4ab10a5170e27d84f111e513361ef85cf0b8613321fec0a307f939f627c90c29ce7437c7f24e6f9eee43340b08ffa9cdb05847bc42439eda090a734c097013639067208e6d1cd208ec7374e6d847a0904768492d81a60344046831a919314042744879925a23247b188789cc705740d74e55805e006c1bc4e47913e089c3a94e419cda3b3c1238eee9c273c5ca164293806a00cc1494e118a160bb45c44e018b9e13fc3cf4df78b9a50726fac8b9112d37ae93d88969bab194c3e84daf8c9e19826c2c4f90f3d35764cf811912a535562e98850851b52541464d4b98f207745804d238c424f8a54fd305153e2e2a68ed359160d33ee3a3877a8d4f185430b8c6d03ba2be205bc61313e2185c4eb8cfb088e1a9c2d380b713d933ee30a89ea863f0c7c2b84cf9a87a425242ac5d510a902de30e80b699e715748514cef8b9a44a2671c1a30ab132ae3098df51bae390471f8e470b7e16346714ca783be283a64bc49f1405318e4ad811913ad1ffe32d85f901aa1ffc29a4c25a7ee50d450442e9844e0ba25fcc1dd28ed2eb63159414967f041444e4933a4ce087c12d492f89fa4b82473c61709b70bbc68a435986b2136ca4748b58c2e226e16482cd033e532409e485583be2142414cdeb25f5206e00f8cf88fa307744284697860e188496f869728591e3e32c825b0d591c0e30b86510a061982373c0fb030e4e2a35fc65f04bd190e285882881e7013407945f589de10bc2af836b01b20f7c677452180ba11aa0d8c43320d505262908149036103ae12380eb25751786082810909c9148e28584708a43058c0d8448782c6056c7b0447f984a0c1c5d643f5881237521eec62b03ee239a1edc41107450ed61da816102b63e021dacf6b02c6435a121c2431e9106d60da8f3c874b3d347fb815d20150e267f8815d2009090e803815d1fe506d67f3815d1ff906c67be815b1ecd05260b090d2826b07740ec8b3a826700fc6534045a63e027c099804501021bf49b88148808b0e242838617256203a412181b1064e14fc0da86e127ae04cc09a84670ab21ba4022846109d2027c02e895d024625446b08df707be25921c5c20f04160ae40e743898a0e185c95881b1026a017409180310469011602280a503b2253a1a3c03b014904d628381b108ce156404f82c30c2e0bb40ce85f48203040409a41338a0e06c423385592522090c04f84df0586256c29589690c4a12fc193853f01d206d437093730dc64db41a3850d00ba045498f842112ae515c09180f9052e1c64937867103120c1c0a58133192d0d1e28381b108ce0c0ea41855885870bb40be41b181d24c7c121809f060a06c402184450a7e0c9c5fc82c30606256c0da89670dc61b8436093d708fe02941a384ab12ae08844a743478a0e15641c5889b1d2d0c0e19385070a7e111425692ef0ab20e2c60b8e97030a03f445a42c3888a14fc19380e903622fe4021931f013e0c14121850712b606d437186e127f61b049eb8c2b00f211fc05283a70442259c25692ef0ab20e2ca2b8c17192d088624d861f0c7e06de97f932e83634c7c121809f060a06c40db8507007608842ac84ab12ad088619382210aaa226c1c58fcd030a24ca110c187126506de0db8555113632ac74683b712ad06de28385591d2612ac256845928ae299474684851cfa364473f8703167e24bc53341b181d24c7c04f830504860c9c1af85070a7e06dc6c8838b091e12b422c8555044233cc0d882c30dbe39f4749878f080e12142928a890c360ed432142c3844200ec074832703621b8436f93d7014a08e44ad806b1b2203a40478389068e1d6c16184850fa2414a161c7d11fad08866c883a728ae0d7c7ed905f12b6259c243881a836f0e9ca2b80e9263e027c1828243011e0c9c283853f0c2e14840c281b10dc61b8436f93d70f1e0b0c746803b014a175c0db85590e06417c24784ad2522416c2018522836f08e403281850a0e1554209889b08da37bc7ed8f230202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c79a8137021a3f747a8858d02723d1413e8f411e7e3ddc13786f70ea23cbc7b38f4b25223d1a086cf511fba009c79b800f1e9e137c7a584bf00ce009479e83011e92042c79a81370b1a04e47ad8f450b7e09f479f40679fba042c79a81bd02ae042c79a80251e7a069414e86af1e8a0c047a4847b1e9a1fbc0338f411162085c0864067804a3cf40138f3702163cd4033813700620aec79f822f1c4a08e4193933d1e811fbe2c68f508d5f042c79a80251e7a0a7c0d2c1a51ea104360868f3a834b009479e83011e9204dc2c68fa102af003c7a780271e6e00cc04a82f71e95044e0d28f4a804b003c7a7802504f63cfc7a88093026e3d04099810b1e6a019c13f8f4503261aec0ab81130eb61b7c070800b1e720ca40c985350a7e06ca089c0271e6e0c047a484bf09be1fbc7a54025804e3cdc0898033003a009401580311a42347c104820b0b2e534217bc417034b137ca4740f9804a00ac00580e50349003e0188da11e7a003c13f8fa31b423cf4007827f02163cd40ca83011e92121409b80f905ee4fd404986ae85ef00c46ac85850415003e7a283011e9203e40858f351c5e0bdc366875126da368479e8195090a019c09b8fdd27ea3dac0074e2f9b423cf47a08133053a042c79a8195006208347da82089b433d047a8813302163cd40ca83011e92121409b874f8b1a3ddc00ac74f002a0e6a086cda11cc1009e7a88fdd06023d242048e2f1e7a042c79a818d0122019c09b9429269a3d047bb810d004e39847ecc005272535661808f4902163cd407c80250056002c07280e30826103c7a78d591e95392e20985550a6938be0188e2f04fe0ac41044e2f9e8a0b84357d4691e7d19967a28e4f1e7d165620886648603104401986ae837b061c79c410b9ea23d040858f3d1e860adc725410b9eee042a086c1330b1a22c43a58f3a821700cc08584091fb1042e03481331c5e0c040858f370122043c0868137006650a438b934d037a3d143f98f38837b038413e8f3f037a009c2ca8f489c5f042c7f58f368b2b348468f85948603043c08680331a42347c7f08fe71ea23f94015802500163f8407180e51c5e3d141808f3d02163cdc09b858d08123fa47f5c1851e713fa60488ba9053a1ce27f3cf490b2b0efc2ca4fe586023aac79e4fe186023cf47558fdd1fc23cfc1ff83011e7a042c79b81370822104c7a48f511e9e16340c882ba9fbb3f7479c4fe1806208da7eccd071e913e865d48eab9eee3d02717c10b1e6e00c411b82e11e7d0c061808e2e9c97002c0a04e2f8062082209bce2f04ca00c41048e2f1ea209e409b4e2f9e7a09a47a04d49827a3cd2683c3bf1a111c467d78fd88d93061c07c80031c963dfc364418f9e8a064c79a818f0e2133b6005813c8fef0cfc20483a90b0a0e643a886a50752010479c86f381da01ea13acfc11e79092e07b80888017002c73083d501960222005c00b1e7a01a40c1824b1e8a067c0cd81a31e723cd479b8e4b1e9e03b404882750de63d243c894571e823d1c134821700824e4a3c8c40b1ea11bce1258f4503363cdc04881a31e9e067c79a800b1e7a060c2038485121e3d0213ac3a7078e0efc7a38f49008233b445d424b9e82092c79a8f3901da066479b809103423d3c0058f3d042e002c79e827500d2060c3f98f511d561c3a125c00b1e7a092c26ec2171e81092e0058f3d03064af40778f4082bf0ef41ed413381e23ce2036c0ef0265002e00580dd04963d0a005c15f1e6a3d44036800b0fee3ce209bc2b11e8901b63c88f511e6a01b406e84dd0b36082a005cf3502be060c06e8e611e7203b40058f4d1c5e04dc95586a100fe01e41d6803f1e92341c79d400b9ea239847f0800b007e352479d400b82be1fdc07681830de601e40058fba8de701940af818301da1fdc37993931e6e09e40cd8f449c5f39840af80dd1e9a11e423d8f4f1e92067479b8f391ea203b468387f70de600fc79d4791819603747d0415f819603743c88fa10e7638bc0af87909c5f0374104801f01964a643c8415f82be166c7a8806d9e92102414e8f3907aa01b47a28e2f1fbb03c47a0415f819603740af820a8f233f7479c452588ee176c29287910e993f8e283847084970adc1254fe1881210147a48f4b1fbf0ef43ae47f7853a2f4479f82730126037410481c31e76007c10780cb253239843fb84090b363d227eece611a923f6e79d82191e8138be0c18279081238bc2428f4f033a3cdc7258091168138be5968e2f0126003e0078f3f073616147e04d499cc203b406e81c31a0e3ebc7a485851ea210246a48e3b1e8d3f660998f3a9faf2f440498f3e9f470a74104424b841200c409f406d84fe03dc79c81871f464c7c042806d1e8e007c7a7833f041612142c2824b026d3ed62c2827b1e7e024c7a08f5100ce09947da875b0f261b7c2f480e101ba198c3358f4f0a7614fc79c83290365080e1708f368273064c033829f02724ee49fa94110022080a09cc00b001a04e27e9c25d0476086455a4fd186521d6c36f829d056e0b8479a8f3716823b1407c8f7e9f9f061c0c482bf9e6a0afc7a2426784ce08ec1444fcd821a52d27dcc4850bcd3e8e00d80c725313e061d685551e993dfe0ac814e9ef30624135875a9ed7024c13893b8917f0d4c45f4e39869e38e243ec0711a42347c09980791e7600e40e18041006e) (ReplayFast.packedGroup 6 0x2d4c66e410d83ba043414d418f831e064c75e82152239064e10c82131d75063e8898eb9042e44420abd4190ae904e665e8f8f197104de30f8c890267324430f8621178a186433c83170cee14bc48289031ae104368918576821700cc010812281f3325c4ef407f80fe281c4f1849113e102f60ce878880ff01fca1d89da80ff127c742407d8c02183c1654073a25e1584940407189e2173c1ef8d7d036101be21c861b1bde11c4247835f1bd5019e2e681df05d2089c6a98161053100e627e811923a9009e2eb80a309fe43b2012c0f12675008e216836b09f61142007c1a30a75003630685ff0591002e078810a800f3a5c1838ece800b0bb419b4003a6fe0084841400180021c1c7a04001800200147a5800300cd00162028f50800710247a84001801a000479e800305621a2473093291fb5000e0128f35037a00340008f3d000a009479a800701ca1a2473080652726000c01f8b411e760a7401c4005800e003c0058093012a024479f8f4b1e6e072c774822f262613647b140019d56001c0728f41004e0c9c1468eab000e03943448e6100f2008c0008004804f3aac00680251e6a009c0de80059e823aac0128f35000e039406786891cc201943ad93b92726243c34d9411000a01fc0ff83a7071a16141d18f48804f009479a800701ca1a247308093012202f479f8f37081a4d3a006cf41004e1a24730800d0432085c0388f3b03863cf2006c00701ca1a2473080251e6a3d140c9800d257a3cf2006c0270d123984006803f1e7600e60e18007019a0822006c0251e6a3d140c986891cc2019400380e52726009c7a280251e6a001c06680930002003479f80391e760714038806f0d364ddc0398d431e7901ce14f81fc80e3001c06686891cc2085c1048f3c80df001c072868900f2398201cc027004a3cd47a286891cc2086401c8f3d053e220a01ccfd7004f3d140138f3d0072024479b80951e96024c79f8007019e348468f8fc11e86165c31c82ad0c2213847914039853a009479a8193000e03943448e6100ca1d6c9dc86df26da009479a81930d123984007800b1e723d04346832901f1009e0128f351e8a064c00380e50d12398426e92bc804700940de8f34800f01c40038f4900fa01bc7a58f51000e3d24208800b00e600e40c78e4f1e7e16fc0138f3d00463d0413486891cc2085c2f2826e807301bc7a58095000e3d24208802300e63d040138f3d04d21a2473082170266002c08682bb00721992086c0071e9201c403ec58507b500e60118f41004e3cf413486891cc2085c099800f001600e45d44071800e01f2037c00700cf41e47a44023800e3d247a8840520f23d2a003c00f0016001c0608022800f003c0058007053a179c0de8066800f009c79e87ef0d1239847a0821704d2019c099800707563d1c1d68f4d10b63cec0378f3880cf003c0058023827a3d4403385850d1239847a080271e7a3cd413482170266002c1fa84090e9e0eb401182bb090a3d3479f8f4f0aaa104c29d8e4f10b1019e7a080271e7a09a43448e61042e04cc0328f510b1a10244238fd9069100e614f8d48804f019c13d8f3f1ea23d0409986891cc200e41d380711e763d0c1df83d1078e3d247a68f470fee009a03ec3bf1e9101c601f821900fa1a8c38b8266807300e42418f48807300e4038858b1e9501c6033827b1e7e3d4401c840904fe3d147a081330d123984032807105163cea038c1c31c7500e63448e611e8e0eac038806704f63cfc7a0803919e23f4c79d40398d123984033827b1e7e09fc7a280391e7101c60338f51081209ec79f809304fe3d141328f4102661a247308585040a04347a5858b1e8e010419f83ab00e2356a086cf511e7e024c3448e610b7e0d140388aef07563d1c71d8f3b04ba08ec56140718b0a102409986891cc20194007800b04323cec71d8f4707560e649da813d2772064c79a406780e23d0409986891cc201940058d211a3e23147a58095021a3d240338401068a086479d8f431ea23ebca328d43056e0ab415c826d0b0a165c7a28f350c22064c9dc93b507321fac1d383ad07563d3c7a68f471f02192c945410d80e2002c20880e3005e166c2ca406780e2002c0338f4f082616240718f3f1ea216fc44f40679e82003c0058f5100ce09b41a28401012a04cc3448e6100ca003c00593b9276a04dc3f5810d073504de13681330d1239840328d630d361614388406780ce06542f34113839e082a086c73b1f71042e13693b880cf06540cb82be80733d04138821f01263f3c076807100ca003c005806704323d0c79d8fd103860ffc085803900f604347a3805f022500e61ff8071001e00e40208f4702271de429b8f4b08023d22085c329021504361d383ab0f223d247a7859b015d042e007800b0d421b9417080f99d8a3dfc79b40679f9e0a747a08133001e002c1588f450652019c7a182b705720ab479a887d0d923eea033cf451e7e0264101402788123d341368133075a009c79f809300ce3cf47bb83f480cf3d341d6946519e23d1415b8f3508f6064c751402784da04cc0138fc11eee3cf2013c3ad07ea09d2012c00f19d900560c58efe801f00cc1808f49004e3cdc00783ff080e10040898f4e801f3d447a083011e92009479e858d001e3d3c08680f900ce042c79a81371eee06f400a410d80ce009479e83011e92)) (q (ReplayFast.packedGroup 6 0x13720b3c16709a53f762838f628bc3051c2198666820317840804fdb828e49d2534c4ff14d13f660d1938f063529a627b8a689f9b23547e64fd79bee27427e6cfcd0cf524b6188892d13313f4e90093131fa314bc33d4fcf8a1611b4239843b06f201640c04fcd90b648027ddc35f1ce52d561af933726612c7658e849916a93ee6719817a9f6b04644ab4fa394da12545324fa18c3e50fa7c7d1230aed3e3629a81f5819e3d8200cc01903e93a1600c8e848ad300642b4473b80321cea462c019118938e600c8e389ec300647b04da9803236a2321c0190c85266600c89988fdf00643f74f838032528a7c0c0192841393e00c8e4e81c70064071441b8032106a01bc019006d3dfe00c9268980f14ac4408c0709cd36961768cf68d5336947b340d989f60dac35485eb0bda426c06c4f2983ba15748dc8f289eef08dc13e86789ae300646b84f6f83a219a2712c1191c4a00027b5c37311fa11c261fc495187d3d9e29586769ec714ac2ac4f5b9f9a04f27a8c11526f13d3e90f91ad0b1a48b27a6c5d328d93d2e17592a09e9314349684f478c2e3d162838dae9e8708049ef4de18a0637827a0c215211d3cfe25f814a9e7b05ec6c081769e770bbc12d4f398b9e50fa731ce6321791aa62e986a89e6f174c6794019a746108400c40c9819242c279ac467293d3cbe318864c9dff42a48ff847b240d3ba677d93831e011eae10c8eea8e1b398c85d40678f421eac9f7870d0e46019a76cc4390fe93b3e30e862115a13b168b5864b22e93b0e305846a9ce7142c23941f58c2e526423081f49cdf39bc7394ebd828e360a75dc5bf23cd39be737816302b63d7a755c0c7010902d605a80809d4708ec7c643258cee0c9274cc08f012a3dba74bc14728713a562558e8f8a0e11ca742d26908e139ae23d847923f9398e731848508f248e2731d23b08f64902730c6790a7938be24a849f160d38b6049809523b938965f18e6b0b05383e02b81ec9bfb13dc94d42b9857218426f5c38d048537062e98d828d63150c3588078976713f408c8bb28aef15740ee85769b4f47bc6684da18a26143c61f4d97a8ea18fa6cad48105a1361627f84fb14c535f627d90c4935b267c4d684951341356e0bb81810a0a480203cc03d01da01e2374d39713a5076e07680e71f05055e2ea828503b6055a26bc8d50dd2135c2364d5988ee11e485b4d5383ba4c2c93243b182163882056c493259a02b41d84d498ba607742bd483f8aba20fa694c31710b1348617789669a3f0da43b24cfb833a4c8a676c5d312c1337633d879d0a1a152a196c2fb065933562e78a78992f03c41664267842e099a648c09704b90cb61969447285932267e0825c988f00ac0914c3b806600840954c3799e20a02615c14727fa0a5a5fec6e326da03020dcc1bb0372466a5edc11913b12f1687292a29757278c08c896697531f9c9f787c4968306a46e44b2da4de3b62579c60d05752bbe747856d029d27864ee85cd13c12bb632f835b0b052bae80e87c48d5f1abc502492582b63722487c365007124165d58bda920709d427444898866146c244477788661ddc0d848b196a633220c6c18503191bbe0c286ee840b0104102489f8c4a472a127c5d1049d06c627881b090d71404435414d80620532050c0dd01411c1e27e8d948c13141c30445f78bee1c1a441c5531d2917069b885c090fb039c61547ff81a21ffa2edc4770bb5150e0ad85428b8f198c2e342498c7a092242dc5031b4d20a61e988c2903b06649a147f781ea357a3f7c50717f91fae3188ec28f5313f46fe414d803a05323c8c65919a91df62ea8d5281430c4c05042498c3609223bcc2eb04c51db6180930c8e9f13bc3b6473f89fa4362352c34b06aa11c21dbcc37188e145462041c583d207b40e286be83f70edc28840bd89be02f20fac05b25d906360748e628203048c093805d169503060c6810080d3121403481f5018207dc0fd939283eb1d4459686a503ea01e2162c033027e0af41628d10868f08f41a3473b8336393a388c1970cd63702383c5ff0c1a18140d245698242047c2b446f784fe083a364c34b26cd1abe81b89be8d5313dc1b5849f10511a363d492608cff145457946658516098a197cd330e7e0cba304c4ad08d917c649286a908d9179e176833a8bcb04549ea459789f620722cac2f505ca056c6cb45898c9647d22b5c55d0ba64a9c41f45378c2e383a298c31712990cce175833288af046422b44dd817e0d7c84a87d7111e1f52075c21301d513662e685d51699103669484e687ff14c433b4253814613fc93b825287eb15ac11b4399896e108425c43498bae3612180c301093630ea180c9c5092a271a170ce9927f2276a166c0931c590b266b08be2857f0a4c688412980ba119c964812885770b2c166827f02250ade13f82108563143406b42ad83ba180a14fc1df20d9008e248802285370bec9ba428d82f205da145c1e928f607b213dc187035d09d60a78155033a138a04fc09f047a21ba138cd11255d09be13f860884cf2bac133836515d9099e1b58aea845f258c08c89de8183101c242839a817712943bd877d0e8e1b8c1cb80c1017606ba115c4070a8a11dc1cb8cfb094908161d784c727fe1bca101c0fd045507fe032867e83fb174c2e78ce0839f0bac38141cb820a05420dec0550be1069668883a08327) (q (ReplayFast.packedGroup 6 0xf36a368b1685bb0f344b682dd27b6261216ec3cd0c8a1f5c16e8e0112a50b761e6896d0c7a0b7446889a716aa4434869909891a3157c2e681dd1aa1164e310829524ae084c9d543dd9202230c0c043cd91a20f348ae85930c4218fc3ea87250fae167c4b78e0107ba258a4b7ce01129d164e310863f0faa1f743d9896f0b3e164a4aac9551365164e4da89b1226626f42f781f7071a164a468c63d079a0b7456d8b550b3e188431f87d50e4a1f5c97e898711a24cbc1ee899291a32b6c1e6863d05ba2d5446889878c4218fc3eb92fd12de4cbc4c34b558a1218541778d4b040245645c44adb9cf60f3456d85ad0c7a0b7425e917f079a167c220820d235a38a45e38b5495c7048408f8da895b70f342d6863d0a16167c56d82dd204a45fc5718e29235a414e906820e95c7188431f87d725fa1f5457185612372414c14b5025879a16b481248d191a225aa8aec5ad07994436177907d8a1620ea73dc1d11a452b6e31e83cd15b613ac5aa4e29842647a25aac62120f92b6e177883b8b5a2e222cac2171075150610b91e0879b2b6c5aa83cd0c4218fc3eb92fd052e1cbc2ca8960879b0f345aa86210b9e44346bb43cd96aa2b6c310863f0fae4bf41e68541265e26422a0cadb16aa0f34310863f0fae1cbc73d8abe879b18f416e82ef225a15047148d4b0a6e0f341504541a1324a0c2a08a00a29313e47384b5596aa45228acc3d705414526310863f0fae1e8c98481dd229225ca714c50b05de45625aace2909d62d52714c5cd1ce1352e6a58e290401456629b8607054211c46d988c295b726ec31085cd287e13ac5aa8df715b5454627b8c70a293173493587d50c4211246bb4c67a8da319a899d1331379450e5a589a2a26715848dc512d8c9e239a82cc96120b226ea06cc49f01b112263128488868f039c1a34359882e0d62832c46120c90536019814c8f23195c3c84e9981223a62134c6590cae0134027818080d3101c03440eb84d203aa895c065272507fe07781fe80e717640394ef785d63bda7bcc0f11ef114962038524899b13c42665129a0be28527dcd4331f712d5632287d725fa1e8c2af8b55112d43e62e6889721f20d7c2758472a24f0d9456e89451915448e24d89eea23b1d74040503989ee4b6a81ad03507ce037c0969038a2274f147384c1b81be306a1bbc611069e11841bb5111924239c2886c4fb13b9442e24d89f2a20f13fc53050fd86be225a224c55f1d4e11243454c35986a126c2508c60a1f713fc2788a92a1f350fc30f86211341432627f90c8a1eb1f24a1f87a50bd6187c3108573179143b6a248a00a17713fc5524bc789f613dc57c486b827e50cc21e885286db12ac5a5843910d642f41b683e6977f13fc85d4bbd977a2f1c5df4bbd893e12645de50cf822a3782777c4ff1ddd29de27d8a76a05313fc27d8a789ddf13ec8144e6d8c3e18845e44da789fe258241dc269107532668178da697b3188430e8bd8978f12545e349e593ca127c64c44878b9e333212fc2eb04be19a223fceef08fd06d60da84871cda433a86fc4fb21bd2ca630e8b28a1c713dca2850df89fe29d253bc4ff14ed2f0e5ea849f178528be2e78a2e9fb710bc7ed50d98c2a4b4a86bd32f1691434e27b84fb177d292e27f8a4aa19b13fc27d8a7c94ab13ec52a471188161c42525c4f71495432627b8a9ca18b13ec27f8a48979713fc5164b298c3e18845e54ae396522b4456088d115c5430e12f825a97132e2406150bda06a37ba85dc4f1151d3f4e7b38fd2a16f48dc18250a98e321c94967509d8a02240a84dc1d922b1234611388d0a11f03749c74b6389f613c45b1507785de4a82839cfc104b541c631b8d951099206602b8818a0df13dc27d8c6ea0cb0424a4f4adb95b2510456d42bb8bfe1834302860b0c2a0aec081813d01ba067c832506b819a357a717c61d17412bd67178af4a0cf0cc433050658ace082c00650638b9e319a54dc9630352280a34fc4f709fe2a6a12fc69f04bd418628a854a9fa318dc18c8fd09c3b38744f5505f93be12544f6505b8b9e0f7c89950538856511227ac54b09ea4b9a828ca01093e27727c1c36d1f05413e2e98be8a09b140433041eb806a00840f5503f9f823ebc12d4c779936332c6c58c7680fb01f40894da79b4e32ba81cc0d7082e40d281bc0350461306e6f08c1b01ad40d621c8503205b240c08284e8a05313c453850258c7a12ea20ec319062e107280ec6170c22195c236501b8c2e194421c86108ccf051c333441d883a10940714af595ea126457c453b8a76067427450178a16182c2b4846ca02b096c707825e9ab700740548d5aa023230c1504ffd9c0251b453845218a4211b27fdcb970f3d3fe64f9849513c909c620882709fef068c0714ff58a364a327f9cd290835094e2eb8252985713cc6154f638a023d8a74bc4f31d2d387624a89dc8ee30a5470e8308883714242ac852f0835114e21681190ee2114a7f7cf810c21294e27f8a5294cf13fc2788a6691430c1c450814728493fb61798814987f4bf483f4c35987e30d27f5c2db0bcd30e61db85130a3630e27d1c58b10b5298e7d18a6287630ec49f64fe98a0e12b494b8fe906624b727f4c64f19ed3f9e27982271f953f5e4e68fd712e13f6631786791fb222b27f2c4331e513f860ef910c9f970f7c21981471f96134a26ec55d0c3a) (ReplayFast.packedGroup 6 0x46ce2d6939687f713fc1fd506b8ef241ac11b4c498b5a030a5efca6b17da2d046244ad997be2b624cac5cf1329468e786917f043247a28cfc61b287e466e2e985d7157d03e607c8e7099f3025c3d588eb0ea503e667c80f89b2b18dc6ca90808847108c461414f86b6240c0a780df07cd466621085b2a30f1eac47587531ae11dde1c68776a30b0f7c4fe516d8c16160c22c94789dcf432c4c04a3d88623b9c1098efc947328ec51e8add147145a661383df18212c4627b8b1097872f0c73851678b4e10a28b0c31310b12f0e5e1943e9ef713fc2788a9494e34584537843314e112465b68b7b09222e4250fca1f09f22af263ccf7b18f14586217842d14fd3cde1b58f36994b32945e6862917b93296315862d1949454e5e890d0a19725e424c89748847108c94c509d95ea2c7c5868491160120360a4880c9f7b143c9424fa7871a274a63fcfa718a9306e6478d8b196504b681683e727da037c09684e4908b317c63f838d18650ed660d8c0921390e265768583013236a2000c3b507120002075c0eb10890ade15b86789f634d1c33c43cb9bc237bc1e584ba9f0f500460b867a9ebb4c8c0cd819d0cf524ce81484fb0fae1f644994f039f0e3ec473c8f9f1eba3c0c7de4f33a2a6471479990cb240e3c0c92151338ba644ca5adcb5b13990f3e1e7846aa2bf1eb43f3515d8c3e187464d515b8bd641725e1c61d0c422f0a8acc22714314546286885a804b102c0125143a55a42f2899c5d71735443662883df188941ee27d907a842303841085093a126259a5a9d133221a2d4a899d2311e260eb491a510d875e0ea478a4c1ba522233c60d8e20a207194488150f986ce0d9463c48bd8bae22f2849ca0703522702826d093075a3a7265ec65120992d4e78c83ab2471212e4258cbc91630a84308419396a6064c458850f195943d61b28c6ca173194426047cb8f96091243fc5810b650e460c28187072221fc367509988ce0492812c3ad0485401e5ac81f7166940161838968842b08547574bbd977a2cba7fec5d913053fc61d78eae9f9b090c75783ab076a00047e6815d1fe13f3680283ab200d341e28583748b3b341c2ce4f7da8121bc278bc5670b053bc64cc867c842b39bc10a81b49cbf397c6224d1f93e227f428d8a1c8dd31ba49cb8d1e9dcb141c9584ebb8a663aea661ccc30df13b6e77383a91dc925b64c0896d2172260a75dc3b7245539fe0fb81b48f571eac8e092b91db51eae8d187ab22b539ee4b889cf13a6267434b89d48b330f6c2cc8d069c53039c0768f7c9c3f0c4c7b047cb9c3e085c3e54e1fa38e3aec8f54c3998723baa6d0d1e523c60eac77c4d1197e632a4641849318a131366a28217187346ec1d591bc8b33166468843b798720edc6d08c4c9a9700f401d8000836703b40d94d23891e0ebc1d68d450432461a68fca07092e27c2633c4852445301e05788ac977b0f7c58c46f98df2485a5dac55f1a3d2eb607093ea8df33c341d5921e843b1be410e47cf8f9e1e9c1b485730bde37c254bc365015920ce32885052541209e419849b104d2a461b981211bc1295e5338b5514ad297621e8fcc94af13c427f8a9714fe3b2c5484a53a20e294c27f8a571d9629725b5c4f709e213fc5464b5b893627aa51fc4ff09e228fa5aac4f102652b6e31b8f66950310e416e834d09d124963e28925052d261e38d8c07292e18047e945b5930e16d24f0cbbd1ce1272e27d8c6693932dac5bc8add16b526b627d9150930f0794742498586be156c2c1496f92023b8a49cc5610bb22eb2499c5cf1ff9201e27b943e8b7b16f440380e29243197c2da48d1a1b62482417c4f715191f2e7858f110b7e3bc22d1c4f71501113627f93d0888f157c2b993410d150b7621c924901ad03fe28a9306815702ac4d580ab05ba27bc24c8a0522462744a3786210c821f5c97e87d9091e0a5c08a8def1cfe27ec7a68a0c81570b7431e80ab135a03fc05582dd1342126c2d6899c81ff02ac4d382dd091e268430f80ff12a61734753943f06be13cc8a140ff81560b744d0861f134e17342478ea701fe13c41af9142868716b45da42d99bde2d2c08a835f1be903fe87a92e106be045473940ab8c4219043eb92fd01fe02ac16e863d105e17449e882d9089a0a5a16cc0ff05ba02ac31e882f0c4219043eb92fd265e25ca07fc0ab05ba03fc31086410fae4bf43ec85ad091e4c5c2e88297022a37bc16c849b28da279a16cd46d13910aa6700946d12b903fe05582dd0c4219043eb92fd0fb2123c5cb80ff052e51b408a8def13ed08fe4ac849512b502ae16c82dd047e0d0c31086410fae4bf414b80ff11a6380431e893912b2168c22380ab12c503fe31086410fae4bf414b8d230faa1c941548e0101fd0d0e31086410fae1e8c283848f26f20454239835f112e0d0c73f8e010b27256c24d8956868738044b0423f8c7a0b6431082dd0c821f5c97e823f13963c5c83f89db09f24f442d689e0847f164c275823e85b30b6431086410fae1cbc97e82ef052a0744499423f8b9e4f4207fc0490c821f5c3db855f1af23a9c0eb87cb01fe0d0c11f86b28b27188432087d725fa1e8c2478297022a11cc9cb90f906e243b216cc63d05ba52c431e82d90b26185c8968201063a001c70f4593937212644da42dd85ba26ac16e89bf12fe188431f87d50e4a1f5c97e82f50b25)))) (q (q (ReplayFast.packedGroup 6 0x3e4839896d0b5a160c2fb86f8944310cc34546f98c7a01142d682630b760b7c25c94b70df225c24cac841151525b64b680f8930b316c62b905b18b925b613184271abd25164a292cb218e29fa499cc6b1f9229f2464cbdb12b9221e2e78a5f218e2fda07cc88714e608d407c48878c7a11540228615110e3bbc1788cbc910f08d473848798c8a24cc7384865a87e187c30e8a85213e316a42ec85d0c3618748668aa9213e320242ec641126650fa395c0e10e551a3e1c68593886228f476b45238c162b8c29141258c16181457940458b5a04949cb8044824b06dc02281251fa2213429888271ae114a685e8def16960d3481a41258c7a030c0928045262e175c2c984ff1d7e118688589d4879b18f406143438a1604840c042358bae26520a7c8c9119e1392022c59f008904b686d911080c347046f040458c7a01841a48045024b0bac1318ef70fee3c5a022c1b7008a04941888338824b04b40db8061008a451411a82490c7e053c3eb87dd0fb24bf43d981248577160c15d8920846b436c42d8529068501160db8d37008a04b61e6914500c218f4675823502590f369068232829f053c30d8e2e846b12ec85e412d89760924475814e808b06dc69b80610a0e18548a2842701121ab48338045049218fc3ee87b30fae4bf43ec812d024a053e51f8995287d04b68a2855510b504962eb8249287e295c99783cc808b06dc213808919d6018409286590c2a141c14e855909ae107c38d90bd0a7a03740d0823311d604b40228ec30b0501160228461071504b61d28950824b14dc38182b50101018603081b70c7a030c045c31100090186347863d00c212f4220823519d623ac4c5925e80c318f4092808b0b06159c77b808b0c7a06dc2c18567046a049c030801d0166392425c885d0a6221347e8820b230d0186096808b036e160c306856700c214c4188820b1b29018609385830aca159c67584270112018401b8865117a3a0443c412d811606dc2c18567046a15943058adb0a02053c0968ceb084e0074042885c829f14040a7408b8c7a022c092c2ed0601022e9e3808b05d641ac12d408b836e34dc1be8125278e109c045823510bb18f425c88eb131640f4748901304325164563481f96363af451947ed89fe164a392c63d08ab16b43b64343903e0ce418680eb884e038a022c7ab1e061fb40229125223603ac89a433586220cd20dbc63d036e0d0c055834985da41f21a1c343036e02ac17686150c7a1104881834908aa19a21a4c3490b3e0d0c86993cf17850d260db863d06920bbc83e80ab06921a3e2208ef6869306dc055834905da18f483e44a18a0a194486c44578c7a312222acc49014208da1a4c3430c2a06dc05582ed22064f141a485cf0d1e39da1a4c3430c2a06dc05582ed22064f149e893c50c424f349de85d70c82127c5c287d7085e1da4998898508a10d0e0db863d06020bb405543018c2a3a2462441b78b5a0d0c0db8300868706dc1a18441015611543bc85bb08ae167c1a48a2488af02ac22a8669043e1de42dd82eb0b3e06dc1a193b30c7e1f5c3db92fd0882185414b94430b9e45241a48afd15f2158465e85c907be2bda1a4c20d0c7a0d2222ac59f036e0d0c9d9863f0fae4bf422b84ff08a9115e51d8a2488ab18fc9e6943c8687115c24a84a108aa0d0a22bc1b708aa43142cf8441041a02ac31e84570ef216ec86383491441115e0db8455218a167c22b85ad10ba04641b28a4688af115c3eb863f0c3a00e45274457a5fa1da422b8a21265e28d234bc7f70ef1115631084550c821f5c97e93790232167c0db8441041a02ac31e8a2f265e16b434b877912020d2234bc5cf148911560db845514e639dc0db868f8c7a128e2d68c3c88ab13ec2cf81b70882083405584550b5a3a04251864f0c4218fc3eb92fd20fe1da430a868f213628e417587791202221c3d5468f944e2b7451144a38c4218fc3eb92fd20fe25a222ac63d094211542d68a6288ab1884842444d8232115483f41b78b5a06da1a4c2db21a106de05581b704fb18f40ba41b784fa0d242cf84a30d1e11340db861d0c42292c5dc41b7836e1902347c4a30d2e1a3c27b84a31ce11a3e2cf827d14821a3c27f8d768d2f4f6c1a4468f8c3a18845ea44a384fa1a3c2eb8b1d04fa128c9de468f869219142eb87d50e4a194c2cf827d0d1e2d5c59a900716b218849d582f30d2e2d7c7a4867c8d1f175c2e78b3d0c8a0d243ee87570156175c34785cf0faa1c942cf862126f204545ce81f727560bcc19b8b7912420d7c930468f84fa4ef2226c44d094629a49e88b34889b29042268b38869309f42cf8ecf1bfa50fc13e859f1d9e19043eb868f145e0d242e78ac28d1f175c55e427d8b5a141c055861512da0bac9508cbd0c0a0ad42c1808104b64cb413e8d5f0d1d25b62cf896d0a0e02ac31e82db23860a8495089210b062ca408a860b08d6123c801496d8c7a0b6c05591c3011a304c778858b1cf625b48a991a3262e448c0ec91829de3107c21389990671304e055863d05b6470c1508615011a45b460990d11de225b64b6897d1ffa25fa778c555083e109c7784c138f0a18ec10783130aaa19f21fecc1307f9470e29c88c312420cea8e0c10b20692ee69e88bd509462ee2417c7d928da1f5c700882f0f3d46f632f8262a37729a473851b9833a038a51dd32f1475) (q (ReplayFast.packedGroup 6 0x205416d830d061e107c2de42bb85d619a43bc853728d216ec7be86fc8467281424c89ee8373002411981b9226621543e88ac6856b456ca1f41b98466002415a946717f206e455e42b5a8ce50b43eb87a317f2108455a946b158508ce0048a1100122644a1687d725fa0024997897a83f32a7c14a41e19606036459041b989ee467a0dbc5d30fa1067e6ea90e2825b0d9c87a412591a6077c4c540f9852624fa022c2ed220500fe17788328013167c2d68008801b0dbc1b990db1f0205346d4901a801306dc15d863701f2002402286150c7a14c409682ef20e600fc2c182df024a00340cf8f210b7900fe32788e7187a193c473844105de08e431b829d0ade41cc25e853905be3c34a5b917f235a00fc7bb81b923ae07840fc8a36825b03e4004863d060241f409685831242148c08a88d1117a4b82096c1b700120aec31b83010c7a41f41c482b501f214c411993970c7a011416f83731c920dbc15d9321088a03e400481b70c6e193c0ac8615025a3e0425d8e2d22fe3c3491291d7243e15f4032803f03760d14308837714ba412488280fd0ac504b645e812c8713053486d8a911b520e2480d836f1f010c0607c863d187a0c0432283f70c7a30f42e79112860303e431e82bb036e18dc1ff871b187a19143ea84b30a6208cc18089ad20de2f1c8c8861d0ac2076427b925f0d16112c5b24301808a0aec0db8531079a0c641bf850d06010f3615d894d036d0c0607c863d187a19143ef879d1ce24c1c9de42bb879a002207cc5ad01f206dc7e886370a620aec41384508577002407c81b70c7a011424486450fae1cbc18082bb0a623f4429c82df01d600b4015820b273e43441798e4705c512260db80f91fa218dc02286150c7a14c456b8451003600bc06390dd01060492228cd710ced0fde3eb87691392175c3ec87d713961e7a16ed4810ab103e622b8009801203e48d940ff8c3e1874489400981fe002431e85ad01f20b7425d852881f306dc022800901f218dc30a863d15b63d1415d83731eba0b7c075802b012e048c40640eb8c6e2b5c7e8853101d503fe07f85ad272e03fc00485ad07ee03e40db8531091e141c7e88d710ab10fde2e78915093623a207fc6450fbe1e7402280ff01f200240db80450c2a18f47a282bb05be18dc56d8f5d06de0dcc15a85cf07ee11642338451012e052443944518c6e193c30a8f810afa18421fbd22507ee1fdc7db42dd8c8a20bc8648e7081ff173c3578551140903e607c85ad08c20114a1687d70faa49bc3f087430e5e4bf400485ad01f203fc3f68ebe81ff123c2e7852901fe126c5f68ff5188503fe2dc845081f303e407f880f12d103fe2e78a1a81f3092431f87e10e861f7c3ce87d50ee61f5c39792fd001216b4022854b0aca0b7407c84f50b9e0d7c5ef80ff0b721be41c68489093e40d46f040f99d7e03e427584a314b50b762a58605001201140db863d05ba14dc15dc2df0575152e2c182dd06be0114124863f0fba1ecc2d684f51d7e46ec864869f09fe3b2c2d144f58fc21d0c3ef879d0fba1d5c3eb872f25fa173c5ef80ff0b721be49308925153903fe2e7845101fe306224fca93196232342a542dd80120dbc02282490c7e1f743d985ad09ea3afc24f8507049218fc3ee87b30fae1cbc16e814509fe09243e28a5314bd13d6004836f0b5a011427a835f0c7e1f843a187d50ee61f743ab87d70e5e4bf42e7855b0b721be492e89d08df31f843a187d70e5e4bf44928aa68b732494543455b88a230845f694a7181d13d628382dd028a173c57589be894731d41ad449f94ae43ea092c2df024903e65b58e80801306dc07c8009029f127c5394009801221942e785ad17e5002643280f9029e06dc31b8045110e19143ef87e10f3a1d0c0048adb0b9e31c427a8a788013053c32287d70df21f743ab81b701f21104298820b046e18dc15a8f5d0b9e128c1f880088947173c63e85ad24ba30c20a7c4fb029d127e56d8eee829f06dc07c814f10ca125424f8adb09461c6439192d90fc2190430e813319463f6c54244a38b9e41fc543414f9ce219143eb87d50ed2053c30f842d25960d7c2c1855b0d1503e631e80f9094616e224fc49f092a173c64a45b98492011407c86410fbe1e743eb8a730b7235dc44386f9299e173c638906114f11be65378e0118b916e612480f90c8229cc6bb814f0df21f7c3ce85b88df329cc86385cf155916e62e790c701fe2a720a7c5cf218e2a1a07cc249008a053c32087d70faa1cbc93780f90df23bbc42e90630b7226147fa947e8b73418c4998c61190a16e451046f9891e14047fc86f928fd03e60a784950492011432087d524de1f5c97e848f01f221e44b686f90cbe25124b6d07f151525165cf825a90f32954228879e8df3201494644518b9e300a0a7c249008a053c777887908a2418c4ca814719a91146777863f0fae1da44a2835f0b06156c31f87d5218e29c4345414f8df2092431f87e10e861f743d987d70e5e4bf4022814f0b5a160c576855b028a25b44ca8a55205229dc8668d851d9611424cacd77110e2baca67496d89f618fc3ea8d77110e2bac4ca842d0d15053e37c865f008a053c5118a5512da4332511c249008a35dc44394cf12db03e43fb8ae51ec911464928a6e829f092427d835f0c7e1f5c3b4872f1aee114496588870856265463a814e8df3) (ReplayFast.packedGroup 6 0x33c48f291a9042e1d2c78448718fee159a380c1df0e012196113899690c3206c71d431b819a032c18d47b5986a1ed2009cd470e8e12142038013117521769f981c6909732644254835827e050400e80cb253120ce9028e6b214e11dc85047798ef220cc41a8213147a11ec74e48359dae11ec74d48338862086410b91d88ef31de423d90891e823a7a417cd591cc5209e48b89e8903f2b2456a480f9a461de41d48efa901b24fc84147fda56a4d123f6cbd104b91f761ce82628ef328f48b8477792e225d44be8deb129d1d9637b92dc8eb316e41d0475780ca01ac784473f93aa285c1c689f28adb02bc33b43d78dd212ec1eb810b0742487a1ebc6e9097644f44e089f11f4e2a6a148c2910ad90f3e1eb83ce8e4f329c4cb45658c021592381d1a9080e46ba352cb2b165e1584352425394da2d74142825288970bbc473870308951c6e00083a50752090a2b3c56703c6160a388c10b1a191be63ac87e886df18dc32786150afa0dba352cb0d16662c640a78b2e8d3f28544fe877714311a563198d3c8c4b189491987fd1d950cd617683348d2710e4328861724fe4cd2346d163280d19fe10593f302250dbe1b9845906de3fba334d159132d199e2ea913a8bdf37c42f790a2889714cc38a42cb83ba17f2116c22d0d263ebc16580dd02790a3e307828f05221484236844b0245190e4bc897512fa156c4b845fd83be2b0a03ec6330c2601f416345eb86d625ca2f2c1df03ba25aa2dcc10b0d49168e25692ee8acb182c307889a8ac713ec79b455b86ce1a3441f455186f211ba2a5c5d503be417228fc42d0c521d9228cc4f709f62d921a1cc7f19cd02a60548342833f067c5e344cd89f62fd2228c09b1921112e7c1864287cb17f477640d981b239321a8c0351de50b9614b85e505c90c0612c85b6857718f47f581d6856b15bc158c1e901150a9e180864084e7386459687a08453174c01281d10569075e012804983a23552012c2b1004a00240248a991f42002404580250562012454c81d70a323afc6498a8319424b9c179943f10b245720ebcc011cca3052024c025001208a402481d721be2efc27f8adb154a09cca1641d780920ac47d082b11d7e00940048ca1193a075ca1f40498092002401284ff056239b4a1f40498452012400480251b4d01260128009149a2a0c736853f0562180c17a928928821e7c970804906a203c439386e7054d0ac600480250b9e2832139c7d524de1f5c3978a830f8a3fd4946814505622a3a114c08b001200944dd414f8a360882012c5d30a9600940a7822909e209cc5b590c90a52123c322925f0fae04543d184cc84e72b6c09990fb0c823a9c2af82ba8453053c2e987d125c2148c08a835f1bc250fc2f6861f1616289c3338b04829f00942a5814f0a96174c3e880250a460daca1f8e7115fe2bd40ebc5ed0c6e14fc56d813727b24a1a012c5d301160094114845110aa214427f81d70aa209cc8528ea684e72ab4438861b1eca0bec1968a8707ca49cc92b818b0a3e09cc64b42298116009411484ff220e297c30d85511d4d08a62e98ebf212e50fa012c5d308961f44228885509fe13ec81490cd10c2218c30d8f6505f60cb411483e524e6495c0c580248897174c52a8ebf14c22fec2258c288aa313fc1af83670aa22a845b590cf28b115462a88a6716aa3d4474a455188722d2c6f08db3091e04549aa8a6488a3174c3e88ebf08a1152e04580aa8a4750fc2f590a289eb0d9c2bd44cda1fa378225ec4fb09fe2562251c46d0a4233d4235449f884e107c49644898a062a02229c64f0a9901a60ca806887ff394457743b1882e0ec21fbc2ef1f9d059e2798166879b09e4388406f8a0601ba188c31120e10e261778d5a836f13f422941358c4a19fa039c62300e5040628181011bdd03661d58e428117036409a808b026a18f47f54135826a03640db81e1862220520dbc63d02ea04d606c8d3703c204d400481b7233637f442a93d11561078604680d903c218f4004919883730b6c19c413581b234dc00481b9153204d48cd93d1159d04d60048a990712188459d81350bae180a1c4c009172e2a64a1f41b981b234dc0dc436d8ac2088621984cc8373036404681b903c3458442c88cd062a35c20dcc00901b206e455f8b25179628b4113838916123f2c1b68b1283732f640dc899103b24cbc6cb8719091e4b649f78fdd03c208847eb88350a1a28340d889f683c32a0c64e8c8b028e0ba20dcd0df03c206e41e68e1d21350f365ba869516cd0e265168b090d2a2bea0f0ca4d17821a545e441b9948629d4541849521350366004838903720fdc06c81e103fa1f445908b3109ee4b847388cef022a0c3e2478fba83c33344941830e81b306e41c48009079a07840ee81fd01b2157c4f28d5081b3336c06c8c8487ef06e41ff430f83fa0fda180cea705771f5c3ea835f111d06e615d830f03710aee1808389057628cc2e984ff08a3522ca1f42bb83720aec1808389036e28cc5818b310897046445c90c086030e240dc80090c7a2c9c180800903fa2a9485d82bb213e31ea1ffc38915420f340dc8669043e0ffc0e785d30fa2207a1ffc1b714662c0c39f8b2087ef399465043cd8712002450843b59a2e385410c8dc2871306e4334821f285a1f5c3978fed05c50db6283843906da47041da8060861f18f4180c2eb23ea))) (q (ReplayFast.packedGroup 6 0x469c02e81fb0a7e063437193fb10fa0e9c09491ad075a46a4947859f0d910816023931f234d04ee9508374808f011c074911e808f07ec09d9091008e056429f911f030e34bc28c919c827708148d681fb02b214fc01d8103290246bc3e18ee3223e062c0d786e327f604ec43e420580760e5c84882050fca262e87481fb0a7e0ebc43e86a10dca245e0c6911e840b0e5c848810302b200ec0cc911f07e646ac3e18ee3040a4c0c8d747e58f863b8a1cbc39708f646a40fd83f3235616ce210875c872f16cc3a6839723520fcc83c91aa8b6705640fd853f0dca09ec88f4397867e0ea41cb8409236107ee0fd81590b660e9c48b8f9907aa3b8c8ce85190fc9245e48b81fa8df71bec3e4491799fe373c6e88d0283f707ec09348298a2209323b8d0a9052d16ce2d981fb05c246b22d9c1fb0969039607285b2876f11dc23d91af290642420fdc03b03f6469c3b889170a224d148d7885b131620a412683b7115a12ea4c5d1af235246b41d48477138d245e0fd87712356469c48b894b87e63e6248bc1fb07a22d2c48b803b00aa178c896937e926f4e544f347718076103c214877107a246b248bc533184a46ba3b8c03b081e10a40fd848f1696523c79192c1006611ac8d4877108f611dc84887cda90246ba3b8ccff1f3246a41d391a707aa3b8c8d8887d08121a6c3a38f5283f70f1c01d81fb2352119c8d6846900ba373c6e881ef241a4d1446291af235611dc3308d811f320c7c0428ee2863f0eb418f887c8eb7308c8d44519847208f41239197237e4552143c1270246042423541eba35a0f4c01d80888277040c79a91a700ea0e9c28c40e58b024342052d19d04da46c201dc03b2361018e44e90e8807703dc77180f51f3200ec07281eb00c6093403d80632352102405291af233a09b407b8ee300ca03d47cc808f223e039434d813b0eb60614874406380c646b40f591a701ea3e641de8286814b447c0c580f51f3203dc771840b233a018c8d681eb234e01944a593fb07a2029428cc24d050f1d740aec3f32355029643e8ee280c707ac8d3919d04da03dc771806501ea3e6401d808f223e03941d786f30d36018c8d7840b03161d6a031c0e501ee03d47cc911f03d6469c771803b075e1bcc031869d27ae4674066813b21d205741a380a5232e08e475a413b8d3607ac8d3919d04da03dc771806501ea3e64047911f01ca04ec3ad818721220fcc8d581a789be207209dc409080a46a449b91aa80c71a8c38b869d27ae4fec8ce826d1dc60194868915500c604ec123901907e605640ae8287235643a40d381051296227420591ae83d7467413680f71dc6019407a8f990076023c88f80e5184646a420481eb235a0eb4379869b0a321d6a0f5cc23235210248ce826d01ee3b8c03280f51f32023c88f80e5078a1dc4a3893d70f9a017c2c0837903d608e45a7901908ce245a3e6c08f1dc600ec868912a8ee3447c28cc185030e43a46c89090899b44e40c390ae833f067c28c8bc703b214644c584cd178e0a143e690d30c661dc44248d7b17251f3628c898b099a2f1c14287cc9317262c9e286510a3229cc27590d910aa438a4c5c4eb14e60bb49e2865119ee3e5248ac9150529146628c819f9316067c3eb498b9f2a190430f84fb09ee31620cfd2fd1f2a0a540e88009033d261632591fa899b13dc26645198a3229cc2758df90ca24f124b6ce4f1cc117062e08080928b3d6498a42e38caa1cdc30181d105c6087c79d44c18982198249fc0ed044924ce9178c6721691a3686c85b28603343c40c83010d1a07b2180c30103d124967da89c4922f16041ba482f8ef21eaa386c82f0e191e5e06f820108511e3e2098ff68e53007c3cb46c581261b12313c4bf0a650fa60458bbc84bf008401a864f0c4e0fa4040831d265a1ae43c78351263a196432b85ab1712097a313c64f010a033c99590b88917074400442a58c4e0a9439492ea866b0b4c19a429b89160a6a139c5d90b9a09ca2e2c5d10b8924560e8808a8d8f187479c424f850a093a2bac55d052a1c7c3d385d30ae9093e0ec824f0d8e4cba489ced122e20eb48ba48f380363aaa474c5cf225d23462d689d2919b1d0c3918737124922ee5f78c4518aa29b40a3944a9173315417d8bee84ef03ec13b45fd9b2e26022ced00512a5148e5868497163d136e3a5931f0b0511c66278c550bb23142200c06b012a10049dc417d830205f40828ae8861f2acc57081d91691081e2d888c280df0aec31c806e8153017c02c826280df15bc187806f0116017c1a885a706f101be03782070c7a0b7c23882ef0c2e080430382a1015223cc7244471861e0d7c26d865108e1136e45c85d30a4511c630b84db00dd0c3e03782ef040e142c30b8e0508e101be2b78b97040e16742b785fd061e13dc2788a9f258e01bc7b391d0861f148c1878e708bfb1f442fe459d8ade2e5c42842078ade081c1778569972e179442842078c2e0aec31e856f040e0b7c68a85a72021081e090808b20420d440f68569040e167215dc2bb015522e66ea8b1091373c2c78784c91d61223e6608bcf03ee2c62425c84b19323282400c8010535221e278905a90f33e3c932487387b62f345ee8bbb071a2b4c17582d705de16cc439888722f621e48d487f70fd9221e5e68bdd071a0bac16b8ad310e645ec2b3820d235221e610991e490e7) (q (ReplayFast.packedGroup 6 0xf24098c2ef252a10a2084c053234a09e40c480bb235a01348d58095008e40641af844f01823b8c084806b23520fcc7cc81310b7639cc1e088e482630e9c4804109809a46ac04a80bb235a014c8d2818904f20304771810901d20e747cc4109809a46ac04a818904f203047718d630dbe0fcc7cc85bb02b205848ce40c180ca0ebc07693390181014e05d91ad235e01348d5803b0346104c72791970212469c1a080531dc601941d780ed01821a6c9fd874523621b143f88185030e12fc874881d2121014e8d891af034600ec2098e4f009a46ac8cb85bf008e406401d8dcf1ba246741ea874b22aa06ec1ca8f9900a610a2084c13b017646b408483ad0eb504260239019007a46bc379869b258a4fec0768065034600ec2098e4f232e0bcc02691b1048a46743628e35030a4fc2073c38f2351036e3f98f790e1d02ee8d783d1007606aa036c0e901da25bc7cc40638a7614ca029c5bb040203ca026d11f009a3f7c06d404d808e014c7cc806d009a018c05d91a70776042205dc0e700a63e64036804d00764d72031c0531f3201b4026803b26ba04c48d791ad235201b40239019017643a407e815900c60812036c131235e0f640364131808e406446791a7082e02ec87480531f3246b40988021009a523c77184bf075e1bbc88f4131919e469c0298f9900764d74073c159223e011c80c91ad017643a407e86b30d82080a05dc0531f320f6407391af017605642dd806d9dc601b4076911e8177039c8d7840f235a447c1f38545008e406419e834d06a6469c8d4844f075211dc05d40e789be067417b80332625014e8d680472032010c88f80e902c6014c8d780e721d2137c94891a7089e069c84886e70a7e02f2073d11f008e40640b191ad01fa061410186c10d6607ec8d386e125224dcc79f405387b2039c0239019235a03a40c581630a8a06bc02986e3234e4ed42ed818c81cf3b8c073806da356011c80c8ee3007a00ec207806d08520e9c03d869b0e8e0f1c8d680472032469c22785db23524b046f7911f0a8a276a036cee300da46b40239019007a469c1d7807b0d361d1c2ed85b3235101b6771813122aa00ec8ce90d1236203bc136806d0d461c5c9e082891f3208e4692413180ca0f1c29f8047203200ec6e78dd100be160420f919d02560dd472a837910361b248d8866104da3dfc1a691a91b0211b42048f990262155488f91af0316058c49f41bfa2aa091c8ce412b8852141c1ba4109869a161c96040dba352103c01d8dcf1ba2042406d8ee307a606fc21491af02563e6402693df040216ea06dc1092352011c80c807501da088c34d86a10dca08940ac81631f32036c3fb84df049a46bc0098d3921210896207803b044a0f4421442258a7e15540d7818b235d088e0768047203200f403a807900f609341a6929109c234ac8684109a352011c80c90e901fa056c0c281091dc600f407682230dc61b849fd937300f6052c0d9824c844746a40848ee301da011c80c803d21d206140ad840f007606bc29f8429074e01ec9fd8202821343a4207804700760f4c0df8429235e155c0848f99009a3cf49ae41fb808e40640ad80fd235a07ec3598ee3040b014c8d34203a33a011c80c80fd030a1b4c0a584bf2362080c96091a884070614048806b0812002a029c34d00a60f2435541fb808e406407684c7040646bc8d3854f252246a425f83ad0ddd06ce25f9290831b22fc8d4416181e23502095c53f223e023c203806b008e406401d818b01d2058c11281af04ca1b8c462936d033242442428bae8213011c80c8043011e101c035853f01fa06440b0911f01d2063469782250dc208e41329373029612fc11183eb206e465a031c5db0d221aca023c0632352104408492af00c646a409581b3008e07ec1aa8e091875042621081fa8183010437940638256469c0d991ad008e07ec29f83a9040a1114283846b02120bfc848847b185a1dec3a38d47002615c406091af00c646aa17fc1fb040a141c09581b308d6042422291a7067e46b41d4911f04561f32102c12b234e011c01d85e31f32057401d80470bc63e641c081b3235a07ec29f82ff212211ec1028703223e0c7c59f90e8863f2ff40c642ff836646b409591a70752011c3c18ee310fa1a6c3a385db235e10d44c54205808e06cc8d6812b234e0ea40fd853f08f603143a692ab0efe030425490e9004a04145f1412b836646b40238c2323521fdc7cc812b23564c7c77183b7063d04ae61191a9036646b498f8ee3075a06cc98f8ee3008e1fdc7cc8c23235201748d6887d0d361a846a386e50efe0814222812b0206041484890e908f60302102c1b3235a011c0fd853f185a12948488477020646bc44e891721d106ce0d9820505fe0e4c8d342ff85fe3e640ae81b3040a1d7217fc03b008e178a0d9c205008e06cc84c91a6836707ec88f8555235e062c01d82cf1dc603b43818205235201ac29f83ab008201ec34d86a127f6004c37290910366040ca19813d086e20947e891a527720bfc4ea420583f6011c2558126808f37446e781fb008e3e6401d80551e8504ee98f8ee2808f0e5c874816d223e08147718047234e07ec2848dd1068e46b423383c502750d1e07381590a7e00ec61191a9075a21f434e86a127ae1b940d784c7031246bc8d284130e76465c1a3919c872f447c1028ee3008e) (ReplayFast.packedGroup 6 0x25c04c89471252246c4778d2108660e347b68c2a818f034c016820b005e035495780c70036021400489471236229434788ee834f517c13d40e58e92109c2cf841f0aa603940fd8f4b034e00248df81eb040716b4004874b0b02154c3a48427083e07ec7a5859f0b561a340588cfb0aaa1a1419c946101ba06847d7824905b60744193838508d60b243b68f030bfa37cc1f987c083f7193c3428080834f16ac07285ad0b3e154c3468f4b1ef64d4472e81a683d714bc0d7892d186e35c20d3c5ad0b3e03942a98f4b034e109c2d5868d016233ec50a81bf0a5e35c40f583130cf20d7c6d141eb9ef614340f58aab151201c454a41eba6a207ac58c8b8707fa4cba0f5c74926a2143430181eb174601c45bd41eb83b2028c0ad83e91f8506fe0dd85d9198a2cbc5558ba3028e028c0ec8f5e837733a46568cc9155e3f9c5d340e58aa6107c2cf85ab084e16b43a48615037e0b5c0558a1501ca36bc29783db014a004c2c691e5227248748b483292416393c8e985bf165e07dc4d540a58b3e16ac1068cf1003e3c5c0428d810fda02944c040e58b56167c0df80ab05ae107c2d6847101ca14f20d3c1a7263a0e82072c0ab142a155428680dd041e0f6c0dd868901ca330a0dfc5ab0aa6155420f859f0b5a143430a81af018607ac29e80dd0346068426081bf232a3ebc105887104b906fe1ed9469046e095400f80090a2e285423881bb037e1eaa0f5c1af083e0fb421385ab0b5a06bc0618553083e18543c782f1098106fe3bc8199833232a20ddcb2f1666189458641af8a5e14c46b841ad98a22d7457885610b89069e1d0928f034d06ae311910e834f0d5c2c141998ac206346568f2d0b9e176441c418d8c4618a46564189968e46020c2d477155105ae5ae8a6d014630cc0b58e2482fb146c599416b803a00cc6b090dc82c31504782415d80de00920adca15161a0e34578413ba3a22c9c0ec8b9a82631c9c6da403b8bca00ea08ec2c10225043e2098684821324040be40fd835223d432282f319ba1f7a074c055020a05ac09140e783ee004a060ca89071a29b205ccfa713e102962cf899701ca3f04334886e810f0e34796406d9e22085c8f5406b88ca3c42026c04d00da31b2026c06b185e01342d28c6f15f20d9c43c407b80a21f72036c5ab009901ae2d8804d98e6067c9dd804c80a750b43eb92fd12290136a1f861f18b1011e8af8eca80871ad409e810f08dd00f61d7928f22dd00ee4c881d912f50056806903304323a1a009d11f0086062c02691ab008e406400991a7009602940438015074e0f4c1de8ee3235203b403d93fb0801005600a80a5009a46ac00991a7008e4064025804303160fcc7cc803b235201b420093b527f60d9403d8571007a3b8a01dc03b1b9e374468480210a224d746c0929c802b011c80c8013234e012c021804d2356005487480fd02b61324035811c802b0054078919c802b01348d58013234e00541f98f99010e014c8488889010e155c29f80a5008e406400991a7009601348d580430806062c28680951dc6019449f93b902b24fec7ab807b09c6093421f8d0880a7005429f80a5008e406400991a7009601348d580430806062c04a803b01f61b9c1f98e3d02b23e6424291a92166342200ac1ef010e029402390190026469c025804d2356010c201818b012a005405c80c11f32039c0298ee300ca4ee49fd807b049a10441d185a50965039e076896e8183004c8d3804d02b902e68d3804d2356011c01d8de102a200749ae894a802b02640298159002600ec77188290029014e0098053234d021e8d68013234e01348d58043010e01348d580950026469c0218403031602940608ee3008e40642278341074e0f0411591a8810f0254201818b014a03040298ee280d70ecc2a1403d808611dc0f540138086062c023901900d6004c8488087161e4db495586e30d42039c05c81ad263e3b8c01e807881cf010c0099091010e011c80c80fb009a46ac201809510064672043c4850eb5004e98f808721d2004c25f881c8027004c98f8ee301da0194035804d2356010c201818b012a308c8d480e7071a029449f94290a2a1e4c2f491b081cf029402691ab068a4c7c77180ed00ca010c201818b012a1004a3886bb276a52b43ca839b07c6149c2ec91b0810f3b8c076804720320194035804d2356010c201818b012a132435885430daa021c23e86df035a00f6141919c802701ac07390e90132004c0cc813b002b01348d580430806062c02390190076019401e80ed00f61a6c35087470e8a00543728265035e038c20891b123520d142b88c530a1e17741f140138086011c80c9091263e3b8c01e80ed00f61a6c009875a81cf010c02691ab008e406426486ef027501ae023901902b2058c3fb8f98808701348d58043080a46c2029c04d235624044a54043a362014c8d28189009a46ac04a8047203209e408491a702623e6402180e900d604ec05dc065030901ae08491a7017646b48d783a700d63b8c1d680e680d704c47cc8047203203a408491a700a6469413c8189235e01348d580950a9e46a4035947127ae1d2c0df8b4e826304248d391af0076373c6e88161074e104c91b81310fed058602991a504f2062402691ab012a011c80c81611dc6019401e80ed030b4ce437941618212469c8d7803b1b9e374420992370fee))))) (q (q (q (ReplayFast.packedGroup 6 0x430c2ff8ceb02d501ce2d585ad15e231442cf808680e3002c2d594530b3e285401585ad0a7e01c43278073188a3144619910d15e215842e7842f0b921ee43de876b0ec61e2c2698cc7032201e429292a3023229b4043c5090d1a41dc5f7824f16b901e62e7941280e716ac2cf8a1500560e3465485ab0b3e2854015838d1e5a173c2d5859f142a1584015838d001617243de876300e60d9462f4073801616aca2983f880e333a46438cc918aa15842e7836507be17243de876307f100ae01585ad0b3e0f6a015c00b0b561a242d6802f00561564a27850900e200242c086cb00e6076c03c914b249e494492691f9248a3f0c0c5840b04da0ebc020808f017501e63b6924707e63f12039cf251e3a0fcc73a407193c6274c072898106ca3c948fc8219248a16048c5402b8b5a16ac25c800b8b3e16ac34485ad005e1854283855907b6513c247802b0e0a14dc039800b05b6021c0388fe300f210ac300812f1b220b7c33b868d1dca33ac12180a3142a29b45558a95155e3cac54440a3849218fc3ea8773091a256a038c35f0b020024063859316322cbc586836f02fa01c203cc1fb1fc5002e009921d0eae44e478492212446479404a84030316002c10b80db27f6482c03c904508ce10dc009921d1e1248848f29213099a0254201804103fd021e03986890b3e00bc2d683db0056513c2d582db040600242c982df16320fa4586884d02fa493a039c6890b3e00bc28385ad07b600ac3828559091e513c2d5861501063124039845b08ce06f405880870406002405940879f6648741f9921280e716ac017859f0a0e020c2d6855900e6021c004858119e203047f14087891e02ca039c5ab005e167c283808318921a242d683db00561c1429b85590c2a021c03989210afa11640dc4073942a07c428385811f5e070c3658fe301a603742da87f526a2090c5558aaf01fe01ca043c02f0a0e15642cf8083091e0024124875f0c7d00ae01785070ab2123ca27859f0b5a0f6c2d5868903d600ac05a85370106312404389211fc607447d781c30d9610f406980dd0b6a4c4c05240878b5600bc28385590b5a02e416d859f0056020c624944f016a3f040f8861508b6080c0de838b0012097406e8a1506864d440e581bf014606b40438072817300bc2cf85070056020c0f58559091e02e4124800903a233c431f87d725fa353c060c6010c1e10f411640b98b5600bc2cf85070056020c2ac848f0b5a02ce50a818d037502c631d8784810719dc33e86370ded00ae0f5802f0a0e1564a27859f0b561a242d6802b05b6020c0588a1502b602cc22d80b91e8e19f446580130f9607dc5f040b98b3e16ac2bf82db0c2a312431d8911116102ce2cf802f0b56329428385590b5a123c7f186010cee06ea058c0b10b5a1a242d5859f005e141c2ac802b05b6020c0e8848f01562ca42f391f50672127c0598d612402004c31f812302921f5c3ec818512d2163406a40b18b5a1a242d5859f005e141c2ac802b05b6020c2bf81d1091e3dac30086770e7e171c6cb81ba81070024868815a8057167c2d685ab017200ac00e81eb005e141c2ac848f0b3e16b41ed85ab0d1207442bf81e500b6015c7b586010cee02c4060402b83d6513c213841f0b561a2430a8103040a00b4015809701a2034c2e080830a6e08847f1856503f707ec1c2422183ce08040914205820615fc0e881eb005e141c2ac848f289e167c2d683db0b561a2430a820505421fbc0098565022a0d747c088b50c3218dc62481231ac23b948238a1502b622ec03582171b4108160e881eb005e141c2ac848f0b3e16b41ed85ab0d12080c7f18e850c0210f40f1867726fe3124060c155014b02941248d96814b28540608fcd0149080e017944f0b561a2430a82df109a312499981bd1ac21704772410383d6141c2cf85ab0d1216b400480c71e2e160c0ad8da91d0a181430685ff21a2040c29b82d103f70cc416f41eb8b3e16b42d585810173002405c8a148377274c68f869f13e106e616d8d0b05710666492822f071a318a0a7c98312ee053c4bf40ff95560f7c54a40e5a30a286206ac51d2856173c15440b18b5a030c7e98176814b11c40d6402f8aaa16ac017852f18921d240d18081016220542cf81a1019603742d680af01aa143430a8553252a029400480ab1d8216041f08faf1e660e142358c34814b3dec50a8d2101fe066477f80a506860e3472f40a5a29e0ca491e402f9b8e00bc05885ab0c9e167c2d680af01aa18542138553035e4a5495880ab10e60b5c0528a152446004c0fb815a816316ac05880e501aa1d240dc8f2d05be48a20dcc50d01aa02c4072859f142a03fc0dc856104422c641278b868373167c2d680af01aa02c40728a1518a20e3416f922281ff309c608836d180903962d580b10b3e285406a80e50d4a31246758cfb014615840dd85c516f6053c5c340e5805e06bc2d5849f037102c62a987490c7a03fc62484c5016200242d683e10b824a8407282f081ff0394055802f035d03962cf8009005e46fc101852d0a5e109c49680e31a6e30da051ccc515562e8c05181471ee900be2d685ab0b3e006c016802f03ce031a017c5ab0b5a167c28680c72232074401740d581ca0354068853d0b3e193c00d802d0b5a143430a85ab0aa6198406381d103ce00be01780ff27c500be01780d5255e) (q (ReplayFast.packedGroup 6 0x437a110c21d0166194c0129029219a074489f421d833e123c10e8def169604541af939704660dc46fa90ec843b13dc27889f4830f141c4298e8f0ab210ec1bc819d00b20a32025ceeb1e3e3a447548e790096061c6ab82a303ee2a6a0c7c18f105e209a10aca0b12c239fc4d3421384263b52102d42f05fa451c10982a4840716ac5e982030ba615ec2ba836717aa16a45db420383ba2b320ffcd451dd107ee375829683d715742a541e7a73a0f9a06ac5070c2e18e406a41db850e11ca0dcc2d3054106b606181ad0b4a264c05185e5131a15bc0f485a507b60e340dc864b22f506e6314838d0496463476b83af0b2615dc0f887a10f5a3b220d6c6130ade06e428384ad035a08041fb860708d64a9429c80a306a2077437641ad8a0e15bc25685a50c26450c25186010c0e183c21e843b0c9a4ac40aa82d5014607740d68e8f0fc60a1c18181bd003e097464486b905a106b62b7835f254a21843fb8e6f035906e630981b904021424177856f01860d9c1ba83dd0dfd06e60dc80a2837f0d441d041b9818607742b7837506ce049c2d281b92086403c325805106a2415c74583ad074241520dcc5a501860d9c43c822e835b15bc676857a8187274406189cd1bee028a061c5ab01863f5c4e9859f0d8e273a061c1ad09d606e400580c31712067c89682ed131226c412780a28373274c4e68dd5014506b64ab89d31fae167c4e7861d0c82061670087d682174344051405d80ba042c09192a50afa52620aec5311cad028e0a780a303b625ec27b89790b4a06144be414f8146053c27d8972829f076c4bd80a30ca626040a784dd12f9053e0a789731302028c32981db12f621440e8815c829f13ec051c14f014625cc0d68981092a25d2051c1db12f6174c0d6898103723afc0518982837326040ed822912f5053e4ba81db12f6174c0a789730bd617ba0a7c1b903d6184c0f3811503b625ec0fd897d037e1574a26814f0c02183c47385b1034a00ec0f4932712e107ee2d281ea837306e40f5c98103b625ec2e98e811306180c0e880250076193c47389730bd64f0a0d6c1db12f616940d6897c8373076c4bd81b90b4a25f20f3c1db01a625ea0f2c5d50c05076e00585ab1dce26040ed8981091617f20edc61f12e9072e0f4917a837f12b42578642837700ec301414f8c9e19444bf8ffd029d06162b784eb09f613fc2788973129e25dc21c84ad0c122d2c328811506be37e44b5803b115e06120dcc94f09fe06b62b585b112e106463cd8294831b19444a241858baa1c020beccf10fd905ae2eb83fa829b17342234149813633e2027c04f084504be17785bc820f1ff433b41038ac2147a07fd48d17ad036e37b801281ab0a3c30840d38ba64b82063c1d1004903063258ef881770774142829f043902e61b38d48816714042958f670c02138c45680b901663d8c1e88e21097102e62958501081e1aa2059c0b31ece14ac280860109c6042c84140b38a023d9c300888102da0f92041ccbb03ba2c62039c4af00e616b450780a5016612bc03980830956151c30140b593fa03942198fbc816701cc25785d30b5a283a058c5cf1431020e25780730b5a283c2e98073095e142c4f884ab140e020c8968a1d0a2a239c2258607079d02960ee8980810712ac25780730b5a1c9c1858a0680e716b404189eb00e628342e782e6810701cc24780830c89028e89685688107413c3eb407980de280a039c4ab0b5a01c650085d30fa225e2030c4190ced011e708804706e2018424786172566011c038846d0c0237bc1be8371252e4bbc2d0931f0eca16047c387591eba1ddc10a877912b501c61b883730c2e193c091810700e218bc2be837680e30dc4030c00b0dd1011e247847308d60a1c30588fc805f1ce419b400b8016020c2d585ad008e3d8c01784b8808f020c00580470a5215540388060808f18540058cbd0b3e16ac03c80830b5a2854051818d1afa011c4228c7f02b601cc058838d0b9e029405a40b18bb2173c05882eb11724c6a058cb5d03b22eca023c5ab0b3e01e450a818d0162020c6be800b0b5a028c05985cf008d02d66be9351008f427c0c68c8718be011c64140b39906344448740b18b56020c03c8d7d0b3e28542d68c5108e215842e7915f0b1d02961758c05119a1952051c18d155629b45578a891d961ebc3b487b715ba23a453d83d922a21892041c083010f16ac62440838016053401f85010a56107c4c340798c2a002c65e807905da02ac56d845700f316b42cf80790012074431e800b010614ac1248d9728ee1ed2041c00b0a0201e42d6863d236901e6005843900f247047f140798b020022038cfa3001500be005852b10b6162c030402b805a006c88c81e68017021c0058cb50011002e005859f0b5616b450a9453005e198c624802b155629b453d8a9501fe0d9447487bd0ec601e2015c5ad0b56167c005802b005e2854038807398a20e3465440718b9e514c50a905b213e31a2017c5ab0b3e28540158071043e01cc1c68ca9005e16ac015859f0b5a0d0a017c5ab0b3e28540158071043e01cc1c686890b5a00bc32780a302b62a24284868d1a26020ca2782d70f95028e01585ab0b3e01c410f80730016514c2d6884517d60d9422640878b56002c22a40738b56002c2d6802f188a30cc62a864f00e629b408c8bc5091e1564213865f0cee) (ReplayFast.packedGroup 6 0x43e05685070c260bb456f8163024205ec16180f527be0114744810f102905ee1768613015a141c56f819d02c6047c98a866082c70bb405685070b623a3c304817b216e181c83b8186815b16c4051802125de184c05682ed0a122b7c1ee82250b4a002c0c480af060220ba056c01525de02b4a0082250cbe0cda056c5a50b620f6c2d88021015a29dc11780c313be0d9424991d4815b049c2d880a300424bbc12581fb0492030c25e824d071a0d7c9e38245015a08340fb8959203e3e6c0b19120849b00542d8824b014600849778613018612f41c68649048a07dc11586f70eca1e145a9842b060e3ca40058a108493092c051802125de03d43fb935d003e083406184bd071a08ac0fb8245952e267a11fc20f01c21af2112cc170ab107ee38986cf08f61c12030c0a300420cdc41780611331071638a871308f21b3a0e0c5a9038106d62d2820c8043028c2d285b1004104460e28262808f00047f883a480430f6c97789a1044a18ac0fb811103f6011c4e38021049608aa023c9a10eca08fa010c02125de268408882970e3e1ecc3d382250c5607dc0fd835f0aee27ac023876513e624e44f74047802a14e497789a1138e1bc40da80471d060eb480f4047824e11a4023823f860e27ca0dac613047e408a088c22525de26840fb802112b6271c08a811913ae092c0c18111048a1fdc0da8f9f02c644920dac72d19e205f4475898c83070e849908d0c8223005401089c712b6045408c89d70496089497789a103ee04444e3895b022a04644eb824b25de060c0da87f7048b08ac74790528307271c4ad81150232275c12592ef0c7a38cc01980dd01be060c107904d175e1b343c094a5094d06d608a90251ccd00ce6f781510fea007401985ab0aa104466f78613019a032c10786f104561fdc0da864902a204443fa834f003a40742be8550847f192402e42338a72230c2394021804216942d88225938e16ac05c8c9a8267077409941898dee0012010c5b1004104361ce938904c500862c28189021a0bb43098661004239249778035041a142c28482e1040508862d58374840716ac1a887aa831304346d2824b0a0a16ac00a8585138e04341d08da50a16142417092ef0c26341c324920d0cfe08ac62681f71e3e0d9c5e4410d85da4bbc328865704be0fac1ee89370e150056086864d0c0216c40c48015044a0b820c4c189014607742d585b1021a080c32686011e5e4a5c11085e71c1247d409381e9202508860ee82211d7641248bf8b4b045b343c7294221a092230c1ed8cc28313028c2d592ef134e08840c4410d8b5604342d889cd1e5e4c840c491f513d607a41c6803b22f504360c4855d06be080c14b810d0e3e1e9c2b9856f23ea466a115cc391db60ebc1d691b684230e841d1803504210896813846a831316ac3268601002a08ac11682031e5e062411c8667164608949d7422d89d611ac0cf41899e5e06248fa8ac0831300541018f2f0466077414c871f0f4e4c246698f2f252e285c11981dd04064adc3fc82990e421dbc38f87a7261208fc6c5822b002a3cbc3269375113e0bcc19981e916d208b40c4423f9e5e328a119c22b002a080c3268f2f252e332c64d8cdf0a2a08cc915929f1696439463b42339936332c24b85b1139908b65a5929e845700541018f2f06be47d42d885ab045607a41168b9516ee2d6456081dd092e45fa116c5ab06be080c797822d23ea16ac0f48f2f040600541af822b0b62076444c89cd22fe125c64d422d91322c8a115cccb11322e32114c5b106e900563268601002a141c2f385b10b56128a00ad1f50452179c09385ab03d2080c00a80a2845316c412542258ba6175c2d58b948407080c79785b10b56088e4be89cf0172282a110cf2f25de0882101c2031e5e4bbc051822183ee004c37b8338840716ac2d881150c9a180479792ef0442182410189a91342269c2ad80c284434bbc11185e704422922111c5ab0b624bbc1ba89a10b5616c4977899d0232088c2f38a4c8447124c1b4921684434bbc08c899e843b33c41d08c4d1d523cc42428f26829b16e4957413383b22dd206ac5d3090d02fe099821d0016053406a8133017e44c4508414d8266053410ed1b321d9053609982230016035409980bf091e173c72e8025287e187c736915d121a3fca099c0bf0266187c843413393de04cc8ab81dd219504ce2e68133017e123c677835f25c63a3a099c0bf28de1c9470e82bb0b9a18f4416876d00fe123c75f943f1ff2187c30e89d7225224bc694841b047d035611991230842030a05fc0bf043a03540058e1c81ab087409980b31ff250b43eb87b70c3618f43b6946f1d4e0fbc47485a720bd02fe10e81330166123c6f78b4b022a02fca2c8a1106e2118205fc48f02662d2c1af8def022a194c15d80bf029a37d4110821d026610e486d8651091e448c65189c7202e03520a6c61f26f104ce2788229043a04cc11289fb0c821f5c3d1848f09d605343ea4229844a08744fb81330c821f5c97e84eb091e00240e882231a9a3762112c4f128f9088611084ff09e22572110c221044a08a424d84ff150d08a627f8a6a844b088432982250abe08a40638ea484530874059848f0c7a0b643da4225843a0884111c00b16b5088610e80b3091e08846f78b4b022a0dc4111802503a2384a111c1d72175088610e82210016))) (q (ReplayFast.packedGroup 6 0x3664398876b27de02b447d84fb15ba1f9c47685d30b5a2502056c0310096366439a878b015a249c32881591a4214da056c0310122025448c843309e2134a025c0311276012c4938d9d01224df448c404b8a0a00c40ac804b1182348449d8091012613dc6c185d310762502025c0310122024c77081d9114500c602280ad0212012c0188091012604046ef82fb0e5e1cf41958811050a205a080c091012604044634109806222ac04880931dc207644424101a942229a025c8ad0c5e19e40808031009604240d1939d0c5e193c29a850506b60d6430980910126184409082ab21dd0486049809121ee0a4c13790e70fd6211c20a858d21e104269a392dc8203012c05e88ac8097193c0188613009604040b781710cc10406018862f012202540498fb121e5012e96e808f012a024c9a38fa4806300c44568101011e0254084804b006230947e34109821204045ff41098062012c45681411b56042401888ad00960404048808f1ee63dd40908f688283012c7ac41218cd6048449e850f125500c6025803103464b742994031809604043c4929f0c2602540478d3b1d324c4c72288d50062184429a808f012a024c7d280e108320fd44238d3f04163e72090c8d905f62472080c1011ada04842828df8824304046b6812111ce067c04880931b8104860808d6d012202542d589231b321cd4473878b1aca23da080c171020102b628480ad020304046fc41099eb23eac98941019ada458c328887b0d7208dc04080e127cd02b60478093102e366439986c30efa002c4214045808a040400a84b1095a02b417685090212048404a809317ca19446b686f50e163eac0c640ad808a04040a080ad002a123c40b82eb0c2632f44058d7f106d05060228101002a12b441540ad802a12b40568141001623da0a0c0910126077c77040ad802a12c40568239095a202c176850902120486a4d80931ada359c37a410f8122023c3834101808a01e603c89491af2366c3df407980162502022c045107a024441b88311b3a4df2022c045020201e2086c5890029040604a8093020224f449a8d990e661eec2e58d79108e16844984101820213dc6c341018b5600542c48b9680f301e44a08095011e024c6cc87330d861d843be88c1039e23ec0cf8de880f301e4250887480f324ec27c8091011e0404460810d0caa1fa43d486dd0ec623ec0b48079219d04362eb88c0820302b40e788fa815b024404780619b121c1a022c091011e20f40228d990e661cd43b086db00c221d427c870702d223ec08a8de100f2185c28192b3118101e61af809502d501866cc87330f7612844a08d7912910116022808f0126366439986c30efa16ac42140458c260114405865100c2140c804881680c313e4048808f0db20464415404b8a0a19446fc4033806626842e98621100e00cc2e987d1160d00ce2e982e70066075c26e80788067174c0cf93d113c100be18683388037006c623402ba4fa07b2010cae7146206a458f40198386383a00ac5a50b62092c2d580150452005405692ef003216c4170920d0e26083c015802f03d240240f48239002a343c72992ef015a4834107802107b607bc17080a30186087462684130a6a220c7638505009500be9778021015a00642d883db241a083c41780a2805702b400a82e10406028a00cc1410b6207ba00ac02b002a00646c9401580564bbc01082ed0a163ee498f80150b424a3c0fd854c802b4bbc00a802b005e16a40c4402fa5de005440d81b4802b169498f801500564bbc01082ed0a163ee4051928f105d0056015850b002a00bc2c0846a805f00ac00cc6070a99005601581e9002a364c30388e6802b0054810835103d200ac977802105da142c7dc861300be07b41bc81c90c924c7c1dc81fb003209640c0402b805e00ac02f858106a216c41bc402b8b621c442d5802f0fc6030c0158101015a028c01092ef0d9607bc68485a500661c6c086402f8056040405680a300424bbc030802f184a043ca198207024216ac0a6410f82023094237860b2806160c0a6908d2326048423d810f231d05360ee89a7140225844fb88a11421048676e908d2326462423d83af231e0efc061410f8786054a086c96112ba258c7f28952805f4c7c030801500560404017810d0c92169497780150042071408780ad0146184c3c2820f0dee419406680dd0e1a4c8c6af8c251066167475782191cdd043e309859b047d0436017931f01460084611882e805f4bbca019433104600ba030c8ad005702b4977810f0a0614cc01580610eca16a43fe402b815a043c28192b5211e197c19b802b0f1d018600a810f015a140c95a8533253e13ac32f92ef182e028c4098f5d00c20e741678089021a16a42d7803b042a39bc0f28950821f02b40878439211e14cc21d92ef029a350c10481210e5211ca0a6c0ad021e10e429992b5087610f43038163201205320b1c02102c64bbc60b80a3024220bc167847282c707041c1412180424bbc60b80a3263e048441787650b4216a48b0881b041105360f493330b0211ca090c3b90705043e087846b091211b423580ad0c264a7c299864f0b620172087cd350a423ffc23640ad815a141c2ac8121021e02b428385b100163fa425184391b8d048608780ad0a0e16c4119802125de21ac05180dd01be068c0a688150b4a002c0f4820f105d) (q (ReplayFast.packedGroup 6 0x45ec784821923c902362d5808d06e2167c43f80a18012009a046c453011a140c21c8de1205a43ac81a408d801605ac2c18d37011a16ac0b480a10c02114c6b0812302cd028605086790cee0c547c6416982d205ae2ff86770cf20c5469b808d001602847c641699a6e16ac00580a10b5a23f40b583150ffa05a4192416b801623f42d5867902d318040b3d2f908dd058e004815383a202b2028c0510a72160a0a6c0bf0c89050624e87ce806300c41e64069806201a209bc031101104860188b42802f00c400b410f80621aea05dc03128e101d6296896c80cf2f5c5e68497177500f60878663258e00f405280750ade07a42d28067074e301c4bb89b713ce0a141c6917080eb043c4c7403d8b4a019c0878663014a15bc6068b8303be07a458a80bb050a01d48b5864b1d8a00f44894067821e019c0908109882622b2033c1090b4a34dc3b2810f258e0cec17680f700ce4c2465f8b851a662c5a090c92d25b9019e2b781e921a22c5c55d80671451043e0878663014a15bc08482d5074e22b43fe81af0136025c810825c82334d14456410fa52e4b7445681a31c95042632580148203005472b40e5895a005205ac015281d02964ff80a5016a3f5c2d88026816b16b405a40c1942a2a546478c6917d618a408c868b0ece306a05ac5ab188902c604581e103d102960528fd70012002c0e88c4109ee180c2e78c42814b108405280ad03a2002465784f71972173ca1f861d0b4e32da056c0bf1ea9029621088550ba61f4442881d1004a0294896819f287e39c409b8499160902965c280a51f422dc2052c55f09ee2d8c09b82a6813f03047804095847a091c8b24093812609041238dec812736b411e8db080f321bc04f824122d5018650a888f01fe143c025cbcd01ce2c32022c4132371009e03c808f140e13dc50c85cf0046012c4e08349004e073c05a89f0804f259c50c899710ca01840134023814a024c4f18a19009627041768023132e0394328850521b2283c393836b1fc201142bc81452211008e0498023007e0392011ca0f0162023c0cf89e3140e1f243b5802313e1024e04a821f0126278c50c814f014a02b45078d6b03ba1ee43d28942815b023c5038a19007e27f43a788d0814b023c0cf89e31432445c4b34095809627040498f6f011e067c3398a188127265c0308a19132e17440478091833e180a047c00b00f3283c2e9814f03ba0a5438f87a7211628542d384f50185012e0488a19011e283c2af85cd00f2012c4fe84f128da1fa43d2878b012642fc4f1409393fa44b44f88d1f0361024650c804b13fa259c2f089f0811f012c4fe800b140e13b450c85cf07be1fa43c5926313e101e602580e528ba286443280791ade283c2cf8a1480f3265c9c28a188097012c50e80b3140e01e4047811509ee02c49704079809628740598a0713c601e48d089f0811f02cc1e5407993c62eac08b8119023601e45078a19011e00fc4cb408f8062012c50e80b3033e173c3e4876b0caa1cdc30189e3097e213c17485df03aa0be40a589f100fe1b4c96583630d0d01e60258a1d0166281c27b85d3014a180a030c1d91301012e4c0804b0ba6283c0058a070cc60c9c6249093053627c2025c2fb1092265c03084fb0096185c4f1406185f6195417188cd12cd012e27b84ff140e348465e4045932e174c4328251128500c602280311b761f5c320861f0122024c445804b121501160188dbb0fae0112025c1dd1dc101162cf9095108d00c60188045102d00c603c85ab0062077c0ec8894806301e402585a5008a07a403c8095011e024c42380311f163e4c7e08f891f2e16347c885b1073d00c6022803119d5012e2d58078808b00c404a806102020114434886d10ce367493140458202018402280ad123e012c46d40ad808a2084056810100f220f42798091012a35cc0d486d70db64b643a08d8f09a10406030803102020424087886909de218a087c4f309fa23c2084c079020213ac25685590a1a018403c8091012a36646e58735022a1e2c304842b09aa20da080c07900c2024404a81010a0e12b42ac850d1b361e34268883682033624018880b021e20aa056c857020204240308091123e02540568de5121102b603c8101021202b4030891f09e61e2c3f485ab0ba624c2084c00b00c2011404880930212236c4918ddf0e624b54932888c821302b40908109121613cc04885d31751048604880951b3a3792084c04511b102b6030803110d202b404880951bca219a080c0610062024404a810110ee21a46db80ad8f1a1cdc0564101808a01840488095011e040449588e30352059c219891c8203012c27c806100f20114048809511b636dc3c587e90ba616ac46f40618062202c080807902120184090893d1b9a37fa090c0b3107901860848091011e04840598061009904860808091011e018447f410980960422080c1010062042409080ad10ce1cdc40041218122024c6b986d727de377a084c0451041040603c8031008a0244047810110be23746cc87350db61c1c46b8dff022a13fc0b441018122024c6ef873125aa0404005883c8203210c9328891047201e42d881ac815b00c402280910126377c42f4079806221d402288e100f224ec025cd891ae500c60188d9f0e1100c601880ad1182012c02288e1011e002c4a084cb114502b601889190062) (ReplayFast.packedGroup 6 0x68419b807f1c6235a405b83991c6d02de30b819f0c2a184c23d80b701a604ba03fc6150c2603fa031c0330842109401885f30b4e1ffc03f80dd034619e4031407f820e3462031c033084200c4209865b0bf2082c01a908300c501961df803380fe00cc0328d16806700c4062803300ca0e3c72140658062155434140338062184c30b806500663852032c6170c2a184c06190f9014e00c406280650832196c2fc875d0aaa018a062c0c30c2a185c1ba80c50062184c019c555096500c630a861702d200c4061816b00660dd4062c0d9075e0eb471f4033806605ac018816900fe019630a861706ea390c24182671bc500ce0b580310186185430b8e1506ea050a018c6130c2e0e6421081690c2a17cc3098617077e00cc33d8031025e169c1e3909d024603140328e0b1c0e383470d836b08ee19ac630406580ca03bc10b810f1bb6375c6e9826b02b5043e7e081311d6636f46dc815b1b7d031670b8dc5042e379c7e08130806339641df8e4d080e00cc71b81971c2a09ac0b480ef074e019472d85a7006205c42c680411bc604dc7e08131076900ce2f983bf08420e9c0b7816900ca05cc33b81671cb238547268e5b081603bc13680331aea12140ca810f018900ce32d85f9056638cc272803282e705bc0b481710842184c30b83c7213a048c70582171b7a51946eb4171878e390a0b7c07f0c26185c1cc8e2682d7184c30b839882d3184c30b807f0732345a03fc6130c2e01fc210876c82cf184c30b807e8263185432e81c30261024e0498d311a4e08ec696415b832e101c08785da828734041d78e0a826340540f4412fa0a231e2091c6150c26185c84e86a703ba414464f40338c2a184c0c980331095043e3a8810e8207185430981e9026103fe2c88033120903f63298d5281ab192c8bc40cf85f60b92053c0a7019e05343eb819f23d9033e067808d811a008401140cf829a1f5c05880a7033e033c06a80bf1081035602880a7015601344d980bf01f9033e83a8aa28163023406780210161033e0a687df0f3a1f5c053819f017e033c18c90810a1a152406a40cf81620bbc13085310156033c0fa812e81ab03543cf40eb8b9e3072067c0b105de098429880ab26b60bbca438f608163029c0cf814d0fae008c7fd40a780ce02340a687d7016214c47e880ab15ae002c28482ef025e09840718819014e0a2a058c0b301d6170c45e879e815718bc31b808d004d02863ec946c811b014405540878ba6354a03cc86f00f23a8c7d4405182c60ac4058827c807f0034010c0a103a202b404385ab014207442d6802100c200fc005819f00a202346288c83198a0a54756836521c10236005819f0ce501463398cd88043028400580510b3e16ac010800b0b56151c02880a103a2180c067808d0b9e3362067c5cf184d023600585ab0a8e02840e88603011a06a42e78aaa811b02840e880870c6e35ec38e40218a8e28540e88cf105ae004c01080cf0ce62f82043c00b00a216ac04380a103a2167c04683d901fe28542a382950e3e1c8c97e87bb0caa1cf4091810311d23362091c5cf19d1040e4748aab1682309a046c0870142002c2d5858103a2167c0818b6b0a6602340919219244e0fc43014123a586064a081c0870142078c2d6800b0d9648340f78d19046e1afc20640ff83a24b0a067c1f702e62b9a010c0cf004102862d580a0819f285407f81f7176206a4528408d8b560b7c028c5ad00a2021c175800b011a159c9068103019e08dc86141038b5a0bac0058429102a03d49b7408d80a2021c2c0869680a301442d5817480cf054c0124061a25a0032028c1e10045012e5bd81031745008e2d580670a62002c00685ad187a167c046804b00a2048c08380611f5e3584188802280c334dc046800b0a6200342d68c3d0b3e01440918061020d048e01690d504160522028c5ad11e6023407b8106809716b430680510b5a18dc005859f0ada012c2c0812312e21854307800d187a193c298811304ae0aac4a641238c6e330c15586788097002c00685ad187a183c32786150b3e18dc298811300121eac02541078a6218dc7b0408d86322532033c00b001a12da011c00d0b5601840e880ad00450186066800d0b5a002c2d58c3d0966167c2208009041608c49a8804b00c203cc4758b7b16da2d74216859680c330f425982df296d012e0cf897116022c340ad8a96801b16b4025800b001a1a4c083400d8b3e023400685ab001600242c184bb0c163dc423782df07ad003604685ab00960dcc030937f0b3e0f6c43f857d228a002c26d800926a228541af800d03e23f04033814311d6048c2914143a6a22dec5c884f70df24982091c8eb1c821f6c1d682851f5a4724120917080cf25c45f78b5d18960a1410d84f70df50036004835f00ce25c45f78b5d21a20a140ec82d722e6094c006910c80cf019c5bd8b0d180a0764142891280cf0e342c98ac5163e13dc93087550ff501862d5800b0975012e31a808d0b5a0f6c31b80ab0c5e18040059351228a018428184e910b638cc286867520a60b5c50a804b002603fc033815b071a07dc5dd4067a15e2fc403384f70d6d018604691450c6a17fc31b862f0b5a0f6c16b80ab142a002c26d812319e23584025801300c207bc3fe8143126616349104123824645f490e8f0b02b608648f34123942a3cb48868bbd071a)))) (q (q (ReplayFast.packedGroup 6 0x17345d2829524ca00fa04ac06f012e1e7c0cf8097029a1f54027806f10aa01d43d1842101860d9c44b809480eb13645a88b4d13661e7c30d844880df01bc04b92fd0f4615bc5cb8855013601d41af80091f0a378203ac56f172e01d204dc8970f0d013e0a687d9012e4bf42b7863d172e413ca368009009e0a5a04ad2fd0ade0a54932803f2266025426e806f1741025689980950f3d025e3eb814c812b13ec5b7408f801201d6050814c809f02cc08a8027014e05346f087d706be1e8c97e872f052a01d45c58ccd05d20514027407583be225c5c7404f89123782002c005073a013c18240058a12023c2f380050da20e4434086fc809712c400a40478172030a01ed219242a132487f402d81b200b2018c57d006100b605a92dd0b6222b418b802d1fa216ac72a8d70805b16c4061803d00964a5c00a862f05aa3f4429885a515ae301c21392dd01c607fc016809b012e4e440a480d30ea639a41d683af012a3efa01ec015008e193c1ea85171186240400e807502ee22b4178803c80eb18bc7e9404b99fa011e3278075008e03bc0254047915a4b740d1807501b216ac1a880b30aa61434078862f0c9e03dc2d88d0f06a2002406180b100b63a3c22180c702a2011a058c1ed0162018c0ed40f7878e52a2023ce09008d03c63a58074818f0bbc2db4075818e18bc12e84270cee02cc2978074808f049c023896512c217d44ac40c7818e03be2a988ac818f031c06cc62f0aaa19da069c22b0f56164c4078d230752084a063c4510ab214b429780f501c60054317815c801f003c07c40c5801e1662060c00f057d0176007805c817b003c08e40bb801e1e5a05bc00f04e102c6007885c815b003c40640a5801e0a42049c00f0225023e00792b08107003c0d2407f801e440a032c00f1eb5018e007820080c3003c1ff4053801e0b12028c00f1c71012e0078258808b003c1a74041801e071a01ec00f252900d600786608063003c30840119e9a002602089b70062002400a848f13ea028c00889f7007a0774612906d0f324c1a018c009002a123c0228031018612b44d189d913ce18b427d842d13f62ed401a4031801216ac00480450096005424780c300c6014414a87210ede00c48938c64806300c40258009066a27fc029858505a6168c6578533205e04e4917405196260114004804b0062014416981d900c22e02031c00900620114025805105a6030c2e983670af64b1c030d0272011014e0048011008a030c2d28cb701722c52028c1b904d23922025c041136d00ce0199140808b16c4004404180120104022804b131e077c33780a2809708e44c7804b006200244fd85cf0b5627dc2d882fb035a0b8c27b89f480970104004404593ee00462d580098062009c00489ff016201844fb801100120294013861d0c821f5c3d1883e802300c400489ff004e02c4896801100de21545c14011806200244ff8027016244b4030805118162e0465b814d10b21f5c3f082f325fa1cbc3a190ac8013009c00494670cc600c462480090022089c01380511eca302a004c053006201141778027029a1f5c39792fd00a20a540e880091816012c28480ce80a700c402282ef0022009c0a687d70b9a1cbc97e80310f3e13ac0678052808b01445a28027029a1f54937928d03e6009c5bf800b008a2e02008c027029a1f843a187d524de1f5c3978051006205640318065168a22cc196830929124a340c5826d01e2102ca1380bb059a4dcc008814b0f890196013814d00c600c43318c4928ce1f5c97e80511702302c997803f0529018e013814d0fae1cbc97e803100c6509c10f8ddd1e75018e0288c0e80a726dc028c02700a2014c4ff4045829a1f5c3d1856f258e4c24022404b804e32e4a1687d7207241d2019c71924de20146c6403180ce00cc047803500ce00cc04780a3006226dc4ae85b10b4a06b44fc88f90aba0cbc0b28156807f1f843a187d70e5e37241848699284d00ce0198031007e30440188a590096303a01fc03f151a32cc658804b830a053201fc03f03a20a5497e873d015a012a01fc025007e0a5497e873d00972a540d48b410e3a27fc17982f5009619e201fc02501062a542cf8a1500c627fc6628561007e0302031c1a90536323a025c637179d01165c29467197100c60188027004a0744028947713fd00e606394768063005401984ad0062030c247804514fe315c2d5803906d2322a022c015006600c4247804512ba16ac0db89f703be06b2022c015006612b44ec404193fe00f401ac5ab13ed00ce4fa80a30b5612044fb4031802a12bc25889e713ea23248d089d8801f003c07b83d50112003e2f9800f0cf217ec0078033084200c402585f31a320684168807e801f00c401984210ffe109420980410cb618542f9865d0c26185c2fc81a3001e107470f8e4f0a6a029c2749083006a0b5c80a8102808300c40208033084202f2020c033008200c40ce85f308261094210873b0cf23462020c031033a026401980650096169c1d386130c2e0f1c21280450502018c0538531062632ac68282d70082040c701801304721652031c03308423464018404b8c2e00cc210819f084a00c420986150be619743098063016e029c8b382b70e5a285400f81c304b64dfc0498b6d173212441b5804a816f018c03fc033084200c420980650cba184c30b8d19001e) (q (ReplayFast.packedGroup 6 0x42a01ec05500790236013850b05da00542578cf70c960f74150403f807e50c4504403f8a3600fa03dc07b011a3c540589238811b02ac05a8f1880f748d478980b32461017e782920f016602c490593212411016e78291770432478202ccab9158e04d455e40578442009a02ac89b016a0312021c0270b4a0e8a01fc51313d1000601385b1004e16ac0004037a31e464c05986891db9000600084eb172e06ea000c037004e016422f800100aa009c32f850b0a0e169403d81ef241a028c021903f00b5000601380590c02193422f80150a16141c0e882d5007e007c02b805f03de483476c8043001e1694105838505e6023400083a50156090a046c96112c625a4139896480bf009c22f80558b4a060a01fc0270a160164300864d20423dfc0e1801505aa024428380e303de48341c280bd06fd00de0138c091caa117402a881b006e0d2c285803f0a0e197c046807b0b4a41cc051805b804e00540c7405988d611bc6c9805500a206f432f811080ab148402c805508dd0166290805900be46f202ac05b00aa46f2071c03f03de010a01fc0270cae0de4604813f0c6600fc157864c80a316ac013402d81c6196407580270a0e00b425685a50b56128c40d8c090c02183c0088f7f00a2040402c82dd1912031c1c240eb804e141c256847303b638243948303037a016c30085a50202322412e86b90709038e01385ab004e12b428385370c0e128a04cc1910a91022e04c808a81a7174c06940d9811e239a06bd11d1c4503567869217016a487a069c07119e5033e06e92f0818f338c025403985f600e2062d2212202132490e409d800a410a022d2a508d500fe0228710804313b42898021284617b401f408b813a025a025c559083e0282006cea1216202cc857400b9e22486c05a9222800b3a1c05a90448007000c06280050116000c062800b001a005409281e911a600341ba807101a90016025800c8007142408a8305000a03cc6fd800305da1ab401a40c581ca009a061c58b0f8d02fe008809108d902f62098d1a817710c405987aa81730e1c06140b58756030a059c3ad018501de03b80c281630ebc06140ab8752030a053c38d0185029624b80c2814312fc29e409b897e0552004c4e70011025e2748008812b141400440918a060022047c651001102362c0886081170434013407f8b5601fa024c3bd018900a637b827f0179008e06580ba8043133c3c687370f89005e4f68ab903d62c22007c017046a003a00bc021225a009c3278df905de16c42d58067023203d496e91bd0cca343c7298388801f003c01385ab004201bc033864f002e008c02688e7153e07e438f87a7140238645014023802e009c2d580210c9e008c6fc912d09d6277415680a28047009c2d5803b0615005e01385b10186008c24e8021002e0bbc0148009085e165a011c067004e16ac2d88021002e0bbc0148009088a067c061812d0f62180c2498d1c802f019c222819f004e16c406185ab00de022c0a0849d00460a743cf92e10f921dd408d81170ed6012455f8b95116e2dd40e980168093045c08d81d503b22c8c4498b09002f18a4216838d25ea1234966827706c24aac00b402380ce11140484021801e0084011863700de019c3278677172e01240468a0d0596180a046c021004634dc047864f00ce01bc31b8021004619dc4a68d3700922e5c179809520d101260cf8b6b0092023204aca9f061e39f41bd40218156003c013809700ce07842d880c3004201bc2b680a31bee026c5008a0b012a27aa04dd0591bee3a4a04bc1e100de019c01385b1018615b43578027140a284c4f78095871a125c89c864b2299023e0518991049e26ea046c50308720ec4481408b953e180a03fc5b11035003e013806700fe003c7ec407f804e18bc007806702124b7418a88a880c3049c6679042801f009c2d880270c5e040403f806f004e192c96e808b0c5e003c2d580670872140c27480610bce0c6c08c408b80ce07ba007c62f0c9e003c0f3407f80ce12d2020c041005501d62d8802680e30d9c061406f8b4a009a033c02d004d012621e80a4807f1fe433840398fce19549f7872305c900360068baa804f0034013401188720022006c163001a00fc01c80bf0022328430f863f0fae2a947008ce0807300e401fc07100920044006807100ce00fc03782ef029a1f5c39792fd0a12023c0fe80cf01d501be0088009029a1f843a187d524de1f5c97e807f00ea3fd43368b7480cf004401f800d00e21944031806705da01fc0a687d70a122e5c3cf814d0faa49bc3eb872f25fa18f403a928d0a1a10842ac806f097101fe6708b9b049e307a033c0710ca2018c0a687d70e5e4bf4284800d007e0044158807500ce033c03ac01121ad01c6038815300ea0034045814d09ee1f5c008807f20ea307203fc14d0fae1e7c0fe814d0fae1cbc97e82ef05f63bd40048505019d01d60a687d725fa01d40fc406799c2093c5cd400d814e05343eb92fd001a0234033912d03f202340538067225a05343ec80b300122e5ca36400d814e00348968066801b00340a687d700eb2e5c5f4400d801a029a024c005056100fe31e814e804b37840044011809200940a687d90021009601f802505de01fa01fc2b5007d01be3e2928d028a1434261804f81ae002201fc1d7012e4bf40a687d5009e01bc42a8075012a) (ReplayFast.packedGroup 6 0x17dc00f805300050026051800700260034083806f003a0a84080800b1b22009401482bd010615542ab80ad001100a60038013001a041c037801d0542014409190d106a207a41d0806300d608ba012c013000e0034083812300ad002e012801f000e004c091806f001a041c00e82a100c608bc75b805700161764a21401f80260034083806f003a0a8400f83a2804b014400381e900260034083806f003a048c01d83750009000e003810101be000c012401380de004a012c065058d007e00380e1000601f2009c0750026011c051401d800e022472480cd0196007c00e820b027a03dc163401380a201d450589eb142228040538515014600a400983db2441004e00684b5000e040431380cf015e0044048802501260104784903b002500a6715810d01ad001e003883500de014409f8b611a1e042a00cc095022d001e03780190052039405180eb00c207dc3318007054900a6051802b001a01cc01980430052277a021c00d00e6267a019c04313da2684014c0330052017a021c0190086081402f4043801a10b4247805120f6269a00cc0190066010c02d80f1014626940148a0280b7028c02d89a4808700cc021805f0145018607780eb0236039a02fc03300be016e0078a1701ce1bdc678800700b5017e00789ae8087145403889ed01462684014c1f705fa00a4009402b81460064019805120a6010c1a8800f003248340f783a101ea00aa021c0190066414c86840298dee33c402d401980de003408383db001a02a400c80431aba08bc01481070332482c06d81f7199d010e0068be7001a02a400c8127005241040339001020e2eb41d190451faa027474380ed0e7e15543fb904b1a96121403889ed13421dc405c8068805300340af8067001a02a400c8029024e041c7ea80331d0e411404e85550fee412c8008e29090a101c39f8071134204843b8403397ce0032014ceb71aba0bf408c4019801a2f9c051815900ce0064003806700c20a8400681071e0a482405a920b1a12040c0604019801a15540338061020e14fc6118019000e3c1485592112082482c89b807701f612140d387d2803300340838128801b01d402f806f07b601e4019824b182e028c006812d003211ec01440198496028c00c806f07b64794784821900a2072a019c06f07b60144344841f084e021409585588053010c0388019018a180403783db00f20144344841f084e07a40429237025600a45658ab900662c2200cc07900ea0062015c01302c201ac08940198d1201bc00c810f07b6021402880c500be109c300841f02560dd440d802b00c2434403f401980da01e45e8805100ea01bc00c821112023cec3fb808480db01e4036817c810b02ac06a4043808601b607f80c480870144087804319be028c6fb8ce4808701b406480e1019a028c028807500860314080820d19e2206c00f80850156468a064c06d041e01e608080c480db1a2405190d100d6014403a81be80d7004c036806b0b1a40aa02fc6890192014403780c50c0204041ed80ab20a6015c40d80010a4207b4085402980e20a8408790d11f8200a40be807900be2cdc17e8b7c819301bc03a868907b603540628101025a043c829920d00ae07bc7a780010be203d40648ad0825b095c67891a2815702ac78480b1242502ae05580b31e0d027e0978131013e02d4096403780a207a4007803f007600da098c0ab01623bf2097cefb23e602cc8fb41258a1e146c02a407f824a017a013c07f004d027e04f80268007000c395412d930a009a092c003103d048e34a8026823b000c413411b8eca009a03ec07d004d04660018954822f37e40134113800611fa003c003000d0446001830e821f4a5c013410d80064bca084c00305e1041e25880268207191c01341018c66009a07fc631004d03e600189b281ef000c19040f580060c8a079c003137503c600189b881df000c4e140eb800626f2072c0031335038e3258026818b193401340a9895a009a046c02f144901c600189b480c3000c18e40458002004402280be80b32c240ef8ab880ab009c2d58cd100e22c8401385ab19a221e42d28cd6809b27cc0528a08804b14e446180248093000c16a402f804e00bc02684bd0b62009c2d589dd11f206b201ec027006e192c8c0402f8006275c4d9853f035201d40528127096a402c007829b1d6d005e17d8e96802b2b64001c027002a192c03a8002800b057c02c4003804e00542d585a523ea015434481e906760ce432c800321a240c40e6804900760162001c02706720bcc344805523ea16942d585e7005e0f6c00b8003024e00140304017804e179c00a848f005e067c00b803d026a013454f81b7145500f600785e71466009c00a848f005e04ec0db8b02801300f40044059a2f645e405a8ed280ab009c110802f804e0054325802f011a01541be8027002a00bc23182eb015233da02ac05900a902a6013802f002a12bc29c82a080b3009c01782eb0b5602a4332405580de009c0178015263e0a8422c808d01ca123c00785ab03d20ce41798029268e434403c8a1f00b100be0138015095e092c01380150c9647d402a8027002a192c8fa80e5005e009400786270b5600ec01f918080ab33f4013402f804e16940468729005e083401380150c9616ac8fa81e9021500be01380150c96169404687290b5647d40f4802f0416))) (q (ReplayFast.packedGroup 4 0x183c05b843d00120044473801f2902000c20980a08007002402881e900de092c06e81a3070a082c013800300f6001408882fb02750016125800501460ca402380f2803f00040088559006d007600480010022001c12580210202364400f86070c1e10f446a8179016e026c2ac80dd03360154012801d070a0bec092805100de239c7d781110079007e004800108d611b429081b3003e03a47ff879100690046003808f012200440048029017e00c404b802b09ad00c6048801100121484235808b011e04041a68f8100620112014c0910022002429080bf011e00a2015c16d0069009601080550a1601c458382fb10922dcc1778c9509e2173c01c4021801214fc000823300421c4c0128011017e14847468029809e00d40b68ffe804b14fc31384ed014600fc798920504320262010c001046614fc052804d014601c417d8849131a0094313803f00421c540a3811712b5009603880bf022a036408e8906803f04140b68274803b189c0928f1b248202cc91d401382660162006cecd0b1a3b5a005c0750bb2028c0288a0d01fa034a001c09f000500260718002800f012400140059d72446c05891148007003c003800d0026041c091805100de007415080030012009404e8127045a018c01d80048007004c006810700de007415083a30742) (q (ReplayFast.packedGroup 3 0x188c005800703ba05fa003c0010ac6001400586230cc602342e98007156e000c27880152635001e00080f90016188c0bf40058ac6021c000800f1605000e04780188003003c03a8011049600840048001003a000c235846d000a001c00d802d002d001e0d9800105de001c02580bd018600d2003c001004607bc0638080800b0024000800308d6308c23680110366001c12584750d5a001408f805100de007c20980a12902037440d820b014620bc05d89ed0026003476f400582020172001c607001200040088021000600d408480050ab2005e02a89e901e2005c4af40058c4e104c05080d10059000e00381010c0e) (ReplayFast.packedGroup 2 0x7500a201bc111800700a2003c0008009000a25845088a0d110e000a000c001001e01440028a10800300040ac802f187e002c31187f9293900260028009001e0144508400981460144003800505f6002c0d582851321001e02880f3000b00042b180f9000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38838 : (runProg 6 (evenMask 217) (s38838,get4 s38838 0) p38838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h38 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s38838 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R (R Z7072 u28 28) u80 80),(R u1 Z4 1)⟩,⟨Z942,(R (R Z4883 u12 12) u76 76),(R Z7719 u88 88),Z942⟩,⟨(R u7 Z1990 7),(R Z5619 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z6492 u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4124 u84 84),(R Z7194 u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z5022 u107 107),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2204,Z5782,Z2204,Z2204⟩,⟨Z3318,(R Z6733 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),Z4588,(R Z7355 u28 28),(R u1 Z398 1)⟩,⟨Z1563,(R Z5155 u84 84),Z1563,Z1563⟩,⟨(R u126 Z2377 126),(R Z5986 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,(R Z6835 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z7528 u28 28),(R Z704 u80 80)⟩,⟨Z1765,Z5286,Z1765,Z1765⟩,⟨(R u116 Z2602 116),Z6248,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3732,(R Z6938 u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3999 u12 12) u76 76),Z7101,(R u65 Z23 65)⟩,⟨Z1024,(R Z4906 u84 84),(R Z7751 u28 28),Z1024⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5643 u117 117),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3022 57),(R Z6542 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z261,(R Z4182 u84 84),(R Z7241 u88 88),Z261⟩,⟨Z1360,Z5041,Z1360,Z1360⟩,⟨Z2256,(R Z5806 u107 107),Z2256,Z2256⟩,⟨Z3355,(R Z6754 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z484,Z4624,(R Z7416 u80 80),Z484⟩,⟨(R Z1603 u93 93),(R Z5177 u84 84),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2423,Z6032,Z2423,Z2423⟩,⟨Z3569,Z6860,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4804 u12 12) u76 76) u107 107),(R Z7582 u88 88),(R u71 Z749 71)⟩,⟨(R Z1815 u107 107),Z5306,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 Z2694 116),(R Z6324 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3775,(R Z6972 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4026 u12 12) u76 76),(R Z7128 u28 28),(R u1 Z39 1)⟩,⟨Z1082,Z4930,Z7791,Z1082⟩,⟨(R u121 Z2128 121),Z5680,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6606,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4247,Z7268,(R u7 Z315 7)⟩,⟨Z1385,(R Z5068 u84 84),Z1385,Z1385⟩,⟨Z2297,Z5830,Z2297,Z2297⟩,⟨Z3415,(R Z6785 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4687,(R Z7455 u80 80),(R (R Z544 u76 76) u107 107)⟩,⟨(R u1 Z1666 1),Z5237,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2455,Z6104,Z2455,Z2455⟩,⟨Z3618,(R Z6890 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4836 u12 12) u76 76),Z7620,(R u1 Z830 1)⟩,⟨(R u104 Z1851 104),Z5467,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2738,Z6380,Z2738,Z2738⟩,⟨Z3823,Z7010,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z87,Z4081,Z7159,Z87⟩,⟨(R Z1127 u118 118),Z4990,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2171,(R Z5760 u107 107),Z2171,Z2171⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6713,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4463,(R Z7309 u88 88),(R u71 Z332 71)⟩,⟨(R u29 Z1461 29),(R Z5121 u84 84),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2339,(R Z5859 u117 117),Z2339,Z2339⟩,⟨Z3470,(R Z6807 u88 88),Z3470,Z3470⟩⟩,⟨⟨Z657,(R (R Z4745 u12 12) u76 76),Z7503,Z657⟩,⟨Z1714,(R Z5268 u107 107),Z1714,Z1714⟩,⟨(R u57 Z2518 57),Z6184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,Z6919,Z3675,Z3675⟩⟩,⟨⟨Z887,(R (R (R Z4864 u12 12) u76 76) u117 117),(R (R Z7688 u28 28) u88 88),Z887⟩,⟨Z1885,(R Z5504 u117 117),Z1885,Z1885⟩,⟨(R Z2846 u56 56),Z6428,(R Z2846 u56 56),(R Z2846 u56 56)⟩,⟨Z3864,Z7050,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3974 u12 12) u76 76),(R Z7076 u80 80),(R u1 Z10 1)⟩,⟨(R Z964 u84 84),(R (R Z4888 u12 12) u76 76),(R Z7733 u28 28),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),Z5625,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),(R Z6500 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4154 u84 84) u107 107),(R Z7204 u88 88),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1205 u56 56),(R Z5027 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2210,(R Z5789 u107 107),Z2210,Z2210⟩,⟨Z3322,Z6739,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R Z4595 u107 107),Z7364,(R u65 Z422 65)⟩,⟨(R u29 Z1568 29),(R (R Z5159 u84 84) u107 107),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u126 Z2390 126),Z5996,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3527,(R Z6841 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4772 u12 12) u76 76),Z7543,(R u7 Z713 7)⟩,⟨Z1770,Z5291,Z1770,Z1770⟩,⟨Z2629,Z6264,Z2629,Z2629⟩,⟨Z3738,Z6946,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4010 u12 12) u76 76),(R Z7107 u88 88),(R u65 Z27 65)⟩,⟨(R u29 Z1038 29),(R Z4913 u84 84),(R (R Z7758 u28 28) u119 119),(R u29 Z1038 29)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5649 u117 117),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u57 Z3032 57),(R Z6556 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z290,Z4196,(R (R Z7247 u88 88) u119 119),Z290⟩,⟨(R (R Z1365 u25 25) u28 28),Z5050,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R Z2267 u12 12),(R (R Z5812 u107 107) u117 117),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3373,Z6760,Z3373,Z3373⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4644,(R Z7427 u80 80),(R (R Z490 u76 76) u90 90)⟩,⟨Z1614,(R (R Z5183 u84 84) u117 117),Z1614,Z1614⟩,⟨Z2429,Z6048,Z2429,Z2429⟩,⟨Z3575,Z6866,Z3575,Z3575⟩⟩,⟨⟨Z774,(R (R Z4808 u12 12) u76 76),(R Z7590 u28 28),Z774⟩,⟨Z1820,Z5435,Z1820,Z1820⟩,⟨(R u116 Z2700 116),(R (R Z6348 u80 80) u119 119),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3782,(R (R Z6982 u28 28) u88 88),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4032 u12 12) u76 76),(R Z7133 u28 28),(R u1 Z43 1)⟩,⟨Z1089,Z4956,Z7800,Z1089⟩,⟨Z2141,(R Z5689 u117 117),Z2141,Z2141⟩,⟨(R u116 Z3106 116),(R Z6628 u119 119),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4252,Z7287,(R u71 Z319 71)⟩,⟨Z1389,(R Z5089 u84 84),Z1389,Z1389⟩,⟨Z2310,Z5837,Z2310,Z2310⟩,⟨Z3427,(R Z6790 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u29 Z615 29),(R Z4715 u117 117),(R Z7464 u80 80),(R u29 Z615 29)⟩,⟨(R u1 Z1678 1),Z5241,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6120,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3644,Z6894,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4841 u12 12) u76 76),(R Z7636 u88 88),(R u65 Z847 65)⟩,⟨(R u104 Z1857 104),(R Z5475 u107 107),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2744 u61 61),(R Z6400 u119 119),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3833,(R Z7026 u119 119),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4091,(R Z7173 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z4995,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,Z5766,Z2180,Z2180⟩,⟨Z3230,Z6717,Z3230,Z3230⟩⟩,⟨⟨(R u7 Z336 7),(R Z4500 u117 117),(R Z7322 u28 28),(R u7 Z336 7)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5126 u84 84),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2346,(R Z5871 u117 117),Z2346,Z2346⟩,⟨Z3489,Z6812,Z3489,Z3489⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4750 u12 12) u76 76),Z7508,(R Z677 u30 30)⟩,⟨Z1726,Z5272,Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z6198,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,Z6923,Z3708,Z3708⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4869 u12 12) u76 76) u107 107),(R (R Z7693 u28 28) u88 88),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5589 u107 107),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R Z2850 u56 56),Z6440,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3874,Z7056,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7088,(R u1 Z15 1)⟩,⟨Z969,(R (R Z4893 u12 12) u76 76),(R Z7738 u28 28),Z969⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5630,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2964 121),(R Z6510 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4163 u84 84),(R Z7217 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),Z5031,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,(R Z5795 u107 107),Z2243,Z2243⟩,⟨Z3333,Z6744,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z430 65),(R Z4603 u107 107),(R Z7398 u80 80),(R u65 Z430 65)⟩,⟨Z1586,(R Z5165 u84 84),Z1586,Z1586⟩,⟨Z2403,Z6004,Z2403,Z2403⟩,⟨Z3546,(R (R Z6847 u28 28) u119 119),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4778 u12 12) u76 76),Z7553,(R u7 Z720 7)⟩,⟨Z1777,Z5296,Z1777,Z1777⟩,⟨(R Z2635 u52 52),(R Z6292 u119 119),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3754,Z6952,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4015 u12 12) u76 76) u107 107),Z7114,(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),(R Z4919 u84 84),Z7769,(R Z1072 u117 117)⟩,⟨(R u57 Z2091 57),(R Z5668 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z6574,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4218 u107 107),(R Z7253 u28 28),(R Z297 u102 102)⟩,⟨Z1372,(R Z5058 u84 84),Z1372,Z1372⟩,⟨Z2285,(R Z5819 u117 117),Z2285,Z2285⟩,⟨Z3382,(R Z6769 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z512,Z4651,(R (R Z7437 u80 80) u88 88),Z512⟩,⟨Z1633,(R (R Z5189 u84 84) u117 117),Z1633,Z1633⟩,⟨Z2441,(R Z6058 u88 88),Z2441,Z2441⟩,⟨Z3593,Z6878,Z3593,Z3593⟩⟩,⟨⟨Z782,(R (R Z4826 u12 12) u76 76),(R (R Z7596 u28 28) u119 119),Z782⟩,⟨(R (R Z1839 u40 40) u52 52),Z5441,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6358 u88 88),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3787,(R Z6988 u88 88),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4042 u12 12) u76 76),Z7141,(R u65 Z64 65)⟩,⟨(R Z1101 u30 30),Z4964,(R Z7822 u119 119),(R Z1101 u30 30)⟩,⟨(R Z2157 u58 58),(R Z5703 u117 117),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6652 u119 119),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4340,(R Z7295 u80 80),(R u71 Z324 71)⟩,⟨Z1393,(R Z5097 u84 84),Z1393,Z1393⟩,⟨(R Z2319 u61 61),Z5842,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3443,(R Z6795 u88 88),Z3443,Z3443⟩⟩,⟨⟨Z647,(R (R Z4734 u12 12) u76 76),(R Z7483 u80 80),Z647⟩,⟨(R u65 Z1695 65),Z5246,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6138,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3651,(R Z6900 u119 119),Z3651,Z3651⟩⟩,⟨⟨Z864,(R (R (R Z4845 u12 12) u76 76) u117 117),(R Z7644 u28 28),Z864⟩,⟨(R u116 (R u104 Z1861 104) 116),Z5487,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R u62 Z2781 62),(R Z6412 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3841,Z7039,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4105 u117 117),Z7179,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),Z5013,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,(R Z5770 u117 117),Z2187,Z2187⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6721 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4559,Z7336,(R u7 Z342 7)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5136 u84 84),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z5962,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3501,(R Z6819 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z687,(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z7515 u88 88),Z687⟩,⟨Z1752,(R Z5277 u107 107),Z1752,Z1752⟩,⟨Z2579,Z6208,Z2579,Z2579⟩,⟨Z3715,Z6928,Z3715,Z3715⟩⟩,⟨⟨Z917,(R (R (R Z4874 u12 12) u76 76) u107 107),(R Z7701 u88 88),Z917⟩,⟨(R u38 Z1930 38),Z5597,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6456 u28 28),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,⟨Z3878,Z7060,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3984 u12 12) u76 76),(R Z7097 u28 28),(R u65 Z19 65)⟩,⟨Z982,(R (R (R Z4899 u12 12) u76 76) u117 117),(R Z7745 u28 28),Z982⟩,⟨(R u71 Z2021 71),(R Z5634 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z6524 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4170 u84 84),Z7224,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5036,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2248,(R Z5801 u107 107),Z2248,Z2248⟩,⟨Z3341,(R Z6749 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u26 Z459 26),(R Z4615 u107 107),(R Z7405 u80 80),(R u26 Z459 26)⟩,⟨Z1598,(R Z5170 u84 84),Z1598,Z1598⟩,⟨Z2412,Z6016,Z2412,Z2412⟩,⟨Z3563,Z6852,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4783 u12 12) u76 76),Z7572,(R u71 Z742 71)⟩,⟨Z1788,Z5301,Z1788,Z1788⟩,⟨(R u116 Z2647 116),(R (R Z6308 u80 80) u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3759,(R Z6961 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4020 u12 12) u76 76),(R Z7121 u88 88),Z35⟩,⟨Z1076,Z4925,Z7778,Z1076⟩,⟨(R u121 Z2115 121),(R Z5673 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z6588,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4232,Z7259,(R u7 Z305 7)⟩,⟨Z1376,(R (R Z5064 u84 84) u107 107),Z1376,Z1376⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5824 u117 117),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3388,(R Z6779 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z519,Z4666,(R (R Z7446 u28 28) u80 80),Z519⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5215,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2451,Z6078,Z2451,Z2451⟩,⟨Z3610,(R Z6886 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4831 u12 12) u76 76),Z7606,(R u1 Z814 1)⟩,⟨(R u116 Z1847 116),Z5449,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2726,Z6366,Z2726,Z2726⟩,⟨Z3805,(R Z6998 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4048 u12 12) u76 76),Z7149,(R u65 Z68 65)⟩,⟨Z1119,Z4983,Z7837,Z1119⟩,⟨Z2164,(R Z5754 u107 107),Z2164,Z2164⟩,⟨(R u126 Z3199 126),Z6690,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4435 u107 107),(R Z7300 u80 80),(R u71 Z328 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5117 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2330,(R Z5848 u117 117),Z2330,Z2330⟩,⟨Z3454,Z6800,Z3454,Z3454⟩⟩,⟨⟨Z652,(R (R Z4741 u12 12) u76 76),Z7495,Z652⟩,⟨(R u65 Z1703 65),Z5253,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6168 u119 119),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3658,Z6909,Z3658,Z3658⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z4860 u12 12) u76 76),Z7654,(R u26 Z875 26)⟩,⟨Z1871,Z5494,Z1871,Z1871⟩,⟨Z2836,Z6420,Z2836,Z2836⟩,⟨Z3860,Z7045,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4120,(R Z7188 u80 80),(R Z162 u12 12)⟩,⟨(R u7 Z1149 7),(R Z5017 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z5777,Z2196,Z2196⟩,⟨(R (R Z3259 u119 119) u128 128),Z6727,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z387,(R Z4576 u117 117),(R Z7346 u88 88),Z387⟩,⟨(R u29 Z1556 29),(R Z5150 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 Z2364 62),Z5976,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3509,(R (R Z6829 u28 28) u88 88),Z3509,Z3509⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z7523 u28 28),(R Z700 u80 80)⟩,⟨(R Z1761 u102 102),(R (R Z5281 u107 107) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2585 u58 58),(R Z6232 u119 119),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3722,(R Z6933 u80 80),Z3722,Z3722⟩⟩,⟨⟨Z928,(R (R Z4878 u12 12) u76 76),(R Z7712 u88 88),Z928⟩,⟨(R (R u38 Z1945 38) u40 40),Z5615,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u121 Z2952 121),Z6468,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3882,Z7065,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3895 u12 12) u76 76),(R Z7073 u80 80),(R u1 Z5 1)⟩,⟨Z943,(R (R Z4884 u12 12) u76 76),(R (R Z7722 u88 88) u119 119),Z943⟩,⟨(R u7 Z1992 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R (R Z6494 u28 28) u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4131 u84 84),(R Z7195 u80 80),(R Z189 u76 76)⟩,⟨Z1187,(R Z5023 u107 107),Z1187,Z1187⟩,⟨Z2206,(R Z5784 u117 117),Z2206,Z2206⟩,⟨Z3319,Z6735,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),(R Z4590 u107 107),(R Z7356 u28 28),(R u65 Z415 65)⟩,⟨(R u29 Z1564 29),(R Z5156 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 Z2380 126),(R Z5988 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3522,(R (R Z6838 u88 88) u119 119),Z3522,Z3522⟩⟩,⟨⟨Z705,(R (R (R Z4767 u12 12) u76 76) u84 84),(R (R Z7530 u28 28) u119 119),Z705⟩,⟨Z1766,Z5287,Z1766,Z1766⟩,⟨(R Z2611 u118 118),(R Z6252 u88 88),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3733,(R Z6939 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4002 u12 12) u76 76),Z7103,(R u65 Z24 65)⟩,⟨(R u29 Z1025 29),(R Z4909 u84 84),(R (R Z7753 u28 28) u119 119),(R u29 Z1025 29)⟩,⟨(R u104 Z2074 104),Z5645,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3029 57),(R Z6544 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4183 u84 84),(R Z7242 u88 88),(R u38 Z267 38)⟩,⟨Z1361,(R Z5043 u117 117),Z1361,Z1361⟩,⟨Z2259,(R (R Z5807 u107 107) u117 117),Z2259,Z2259⟩,⟨Z3357,Z6756,Z3357,Z3357⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4627,(R Z7417 u80 80),(R (R Z487 u76 76) u90 90)⟩,⟨Z1604,(R Z5178 u84 84),Z1604,Z1604⟩,⟨Z2425,Z6040,Z2425,Z2425⟩,⟨Z3570,(R Z6862 u119 119),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4805 u12 12) u76 76),(R Z7584 u88 88),(R u71 Z751 71)⟩,⟨(R Z1816 u107 107),(R Z5308 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 Z2695 116),(R Z6326 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3776,Z6975,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4027 u12 12) u76 76),(R Z7129 u28 28),(R u1 Z40 1)⟩,⟨Z1083,Z4931,(R Z7793 u119 119),Z1083⟩,⟨(R Z2131 u107 107),(R Z5683 u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6614,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4248,Z7269,(R u7 Z316 7)⟩,⟨Z1386,(R (R Z5069 u84 84) u117 117),Z1386,Z1386⟩,⟨Z2299,Z5831,Z2299,Z2299⟩,⟨Z3417,(R Z6786 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z545 u107 107),Z4688,(R Z7457 u80 80),(R Z545 u107 107)⟩,⟨(R u1 Z1668 1),(R Z5238 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2458,Z6108,Z2458,Z2458⟩,⟨Z3619,(R Z6891 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4837 u12 12) u76 76),Z7627,(R u65 Z840 65)⟩,⟨(R u116 Z1854 116),Z5468,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2740 u61 61),Z6386,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3824,Z7016,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z88,Z4083,Z7160,Z88⟩,⟨(R (R Z1128 u88 88) u118 118),Z4992,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2173,Z5761,Z2173,Z2173⟩,⟨Z3211,Z6714,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z333 71),Z4467,Z7313,(R u71 Z333 71)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5122 u84 84),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2342,(R Z5864 u117 117),Z2342,Z2342⟩,⟨Z3471,(R Z6808 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z663,(R (R Z4746 u12 12) u76 76),Z7504,Z663⟩,⟨(R u38 Z1717 38),Z5269,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u57 Z2521 57),Z6188,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3677,Z6920,Z3677,Z3677⟩⟩,⟨⟨Z897,(R (R Z4866 u12 12) u76 76),(R (R Z7689 u28 28) u88 88),Z897⟩,⟨Z1897,(R Z5505 u117 117),Z1897,Z1897⟩,⟨(R Z2847 u56 56),Z6434,(R Z2847 u56 56),(R Z2847 u56 56)⟩,⟨Z3866,(R Z7052 u119 119),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3975 u12 12) u76 76),(R Z7078 u80 80),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R (R Z4889 u12 12) u76 76),(R Z7734 u28 28),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z5626,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z6502 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4155 u84 84) u107 107),Z7211,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1206 u56 56),(R Z5028 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2212,(R Z5790 u107 107),Z2212,Z2212⟩,⟨Z3323,Z6740,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),(R Z4599 u107 107),Z7366,(R u65 Z424 65)⟩,⟨Z1578,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1578,Z1578⟩,⟨(R u126 Z2393 126),Z5998,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3531,(R Z6842 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4774 u12 12) u76 76),Z7546,(R u7 Z714 7)⟩,⟨Z1771,Z5292,Z1771,Z1771⟩,⟨Z2631,Z6268,Z2631,Z2631⟩,⟨Z3739,Z6947,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4011 u12 12) u76 76),(R Z7108 u28 28),(R u65 Z28 65)⟩,⟨(R u29 Z1041 29),(R Z4914 u84 84),(R Z7763 u28 28),(R u29 Z1041 29)⟩,⟨Z2083,Z5652,Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z6560 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z294,Z4203,(R Z7248 u28 28),Z294⟩,⟨Z1368,(R Z5052 u117 117),Z1368,Z1368⟩,⟨Z2279,(R (R Z5813 u107 107) u117 117),Z2279,Z2279⟩,⟨Z3375,Z6761,Z3375,Z3375⟩⟩,⟨⟨(R Z491 u90 90),Z4647,(R Z7428 u80 80),(R Z491 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5185 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2430,Z6052,Z2430,Z2430⟩,⟨Z3579,(R Z6868 u119 119),Z3579,Z3579⟩⟩,⟨⟨Z778,(R (R (R Z4809 u12 12) u76 76) u117 117),(R Z7591 u28 28),Z778⟩,⟨Z1822,Z5437,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6352,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3783,(R Z6983 u88 88),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7134 u28 28),(R u1 Z44 1)⟩,⟨Z1092,Z4959,Z7812,Z1092⟩,⟨Z2143,Z5691,Z2143,Z2143⟩,⟨(R u116 Z3117 116),Z6632,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4319,(R Z7289 u119 119),(R u71 Z320 71)⟩,⟨Z1390,(R (R Z5093 u84 84) u107 107),Z1390,Z1390⟩,⟨Z2313,Z5838,Z2313,Z2313⟩,⟨Z3428,(R (R Z6792 u80 80) u119 119),Z3428,Z3428⟩⟩,⟨⟨Z621,(R Z4716 u117 117),(R Z7468 u80 80),Z621⟩,⟨(R u65 Z1689 65),Z5242,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2477 u64 64),Z6124,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3645,Z6895,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4842 u12 12) u76 76),(R Z7637 u88 88),(R u65 Z849 65)⟩,⟨(R u116 Z1858 116),(R Z5476 u107 107),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2745 u61 61),Z6404,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3835,Z7031,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4092,Z7174,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4998 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,Z5767,Z2183,Z2183⟩,⟨Z3231,Z6718,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z337 7),Z4506,Z7326,(R u7 Z337 7)⟩,⟨(R u126 Z1541 126),(R Z5128 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2348,Z5956,Z2348,Z2348⟩,⟨Z3491,Z6814,Z3491,Z3491⟩⟩,⟨⟨Z683,(R (R (R Z4751 u12 12) u76 76) u84 84),(R (R Z7512 u28 28) u88 88),Z683⟩,⟨(R u38 Z1729 38),(R Z5273 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u121 Z2548 121),Z6200,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,Z6924,Z3710,Z3710⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4870 u12 12) u76 76) u107 107),(R (R (R Z7696 u28 28) u88 88) u119 119),(R Z913 u84 84)⟩,⟨(R (R Z1922 u102 102) u117 117),Z5591,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2939 57),(R Z6448 u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3875,(R Z7057 u88 88),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3980 u12 12) u76 76) u84 84),Z7091,(R u1 Z16 1)⟩,⟨Z971,(R (R (R Z4894 u12 12) u76 76) u117 117),(R Z7741 u28 28),Z971⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5631,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6512 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4165 u84 84),Z7220,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5032 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2244,(R Z5796 u107 107),Z2244,Z2244⟩,⟨Z3335,Z6745,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z431 65),(R Z4604 u107 107),(R (R Z7400 u80 80) u88 88),(R u65 Z431 65)⟩,⟨Z1588,(R Z5166 u84 84),Z1588,Z1588⟩,⟨Z2404,Z6006,Z2404,Z2404⟩,⟨Z3547,Z6848,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4779 u12 12) u76 76),Z7561,(R u7 Z722 7)⟩,⟨Z1779,Z5297,Z1779,Z1779⟩,⟨(R Z2637 u52 52),(R Z6296 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3756,Z6953,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R Z7118 u28 28) u88 88),(R u65 Z32 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4920 u84 84),Z7770,(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),Z5670,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),Z6576,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4221,(R Z7254 u28 28),(R Z298 u102 102)⟩,⟨Z1373,(R Z5060 u84 84),Z1373,Z1373⟩,⟨(R Z2289 u107 107),Z5821,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3384,Z6772,Z3384,Z3384⟩⟩,⟨⟨(R Z514 u12 12),Z4654,(R (R Z7438 u80 80) u88 88),(R Z514 u12 12)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5192 u84 84),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2448 u107 107),(R Z6060 u88 88),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3594,(R Z6880 u119 119),Z3594,Z3594⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4828 u12 12) u76 76),Z7599,(R Z783 u12 12)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5442,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6360 u88 88),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3789,(R Z6994 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4044 u12 12) u76 76),Z7142,(R u65 Z65 65)⟩,⟨(R Z1102 u30 30),Z4979,Z7827,(R Z1102 u30 30)⟩,⟨(R Z2159 u58 58),(R Z5704 u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 Z3191 62),Z6660,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4344,(R (R Z7297 u28 28) u80 80),(R u71 Z325 71)⟩,⟨Z1427,(R Z5100 u84 84),Z1427,Z1427⟩,⟨(R Z2320 u61 61),(R Z5843 u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3445,(R Z6796 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4736 u12 12) u76 76),(R (R Z7485 u80 80) u119 119),(R Z649 u93 93)⟩,⟨(R u65 Z1698 65),Z5248,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2482 104),Z6142,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3653,Z6901,Z3653,Z3653⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z4847 u12 12) u76 76),(R Z7645 u28 28),(R u26 Z866 26)⟩,⟨(R u104 Z1862 104),Z5488,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6414,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3854,(R Z7042 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4108 u117 117),Z7181,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),Z5014,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,Z5772,Z2188,Z2188⟩,⟨(R (R Z3235 u61 61) u64 64),Z6723,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4560,Z7337,(R u71 Z361 71)⟩,⟨Z1553,(R Z5137 u84 84),Z1553,Z1553⟩,⟨(R u62 Z2358 62),Z5964,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3503,Z6822,Z3503,Z3503⟩⟩,⟨⟨Z695,(R (R (R Z4758 u12 12) u76 76) u84 84),(R Z7516 u88 88),Z695⟩,⟨Z1758,(R Z5278 u107 107),Z1758,Z1758⟩,⟨(R (R Z2581 u52 52) u58 58),Z6212,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3716,Z6929,Z3716,Z3716⟩⟩,⟨⟨Z919,(R (R (R Z4875 u12 12) u76 76) u107 107),(R Z7705 u88 88),Z919⟩,⟨(R u38 Z1931 38),(R Z5608 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2949 121),Z6460,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3879,Z7061,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3990 u12 12) u76 76),Z7098,(R u65 Z20 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4900 u12 12) u76 76) u117 117),(R (R Z7747 u28 28) u119 119),(R (R Z992 u28 28) u52 52)⟩,⟨(R u104 Z2061 104),Z5636,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z3019 57),(R (R Z6530 u88 88) u119 119),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4171 u84 84),(R Z7228 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5037,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2250,(R Z5802 u107 107),Z2250,Z2250⟩,⟨Z3351,Z6750,Z3351,Z3351⟩⟩,⟨⟨(R u26 Z460 26),(R Z4616 u107 107),(R Z7407 u80 80),(R u26 Z460 26)⟩,⟨(R Z1600 u93 93),(R Z5171 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2413,Z6020,Z2413,Z2413⟩,⟨Z3564,Z6853,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4800 u12 12) u76 76),Z7574,(R u71 Z745 71)⟩,⟨Z1791,Z5302,Z1791,Z1791⟩,⟨(R u116 Z2649 116),(R (R Z6312 u28 28) u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3760,Z6964,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4022 u12 12) u76 76),(R Z7122 u88 88),(R u1 Z36 1)⟩,⟨Z1077,Z4927,Z7779,Z1077⟩,⟨(R u121 Z2117 121),(R (R Z5676 u107 107) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3069 u107 107),Z6592,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z306 7),Z4236,Z7261,(R u7 Z306 7)⟩,⟨Z1379,(R Z5065 u84 84),Z1379,Z1379⟩,⟨(R (R Z2293 u76 76) u107 107),Z5826,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3390,(R Z6780 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z540 u76 76),Z4667,(R (R Z7447 u28 28) u80 80),(R Z540 u76 76)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5216,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R Z2452 u107 107),Z6080,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3613,Z6887,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4832 u12 12) u76 76),Z7608,(R u1 Z817 1)⟩,⟨Z1848,Z5452,Z1848,Z1848⟩,⟨Z2729,Z6368,Z2729,Z2729⟩,⟨Z3806,Z7003,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4050 u84 84),Z7152,(R u65 Z69 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z4984,(R Z7839 u119 119),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2166,(R Z5756 u107 107),Z2166,Z2166⟩,⟨(R u126 Z3205 126),(R Z6698 u119 119),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4439,(R Z7301 u80 80),(R u71 Z329 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5118 u84 84) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2332,(R Z5849 u117 117),Z2332,Z2332⟩,⟨Z3456,Z6802,Z3456,Z3456⟩⟩,⟨⟨Z653,(R (R (R Z4742 u12 12) u76 76) u107 107),Z7497,Z653⟩,⟨(R u65 Z1704 65),(R Z5254 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z6172,Z2507,Z2507⟩,⟨Z3661,Z6911,Z3661,Z3661⟩⟩,⟨⟨Z877,(R (R Z4861 u12 12) u76 76),Z7667,Z877⟩,⟨(R u38 Z1873 38),Z5498,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2837,Z6422,Z2837,Z2837⟩,⟨Z3861,Z7046,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4121 u84 84),(R Z7189 u80 80),(R Z163 u12 12)⟩,⟨(R u71 Z1167 71),Z5019,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z5778,Z2198,Z2198⟩,⟨(R Z3260 u128 128),(R Z6730 u119 119),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4583,(R Z7347 u88 88),(R u1 Z389 1)⟩,⟨(R u29 Z1557 29),(R Z5151 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z5978,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3510,(R Z6831 u88 88),Z3510,Z3510⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z7524 u28 28),(R Z701 u80 80)⟩,⟨Z1762,(R Z5283 u107 107),Z1762,Z1762⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6236 u80 80),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3725,(R Z6934 u80 80),Z3725,Z3725⟩⟩,⟨⟨Z935,(R (R (R Z4879 u12 12) u76 76) u117 117),(R Z7714 u88 88),Z935⟩,⟨(R u38 Z1949 38),Z5616,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u121 Z2953 121),Z6470,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3883,(R Z7068 u80 80),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3903 u84 84),(R Z7074 u80 80),(R u1 Z6 1)⟩,⟨Z956,(R (R (R Z4885 u12 12) u76 76) u117 117),(R Z7727 u88 88),Z956⟩,⟨(R u7 Z1993 7),(R Z5623 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),(R (R Z6496 u28 28) u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4139 u84 84),(R Z7199 u80 80),(R Z190 u84 84)⟩,⟨Z1193,(R Z5024 u107 107),Z1193,Z1193⟩,⟨Z2207,(R Z5785 u117 117),Z2207,Z2207⟩,⟨Z3320,(R Z6737 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z418 65),(R Z4592 u107 107),(R Z7358 u28 28),(R u65 Z418 65)⟩,⟨(R u29 Z1565 29),(R (R Z5157 u84 84) u107 107),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u126 Z2384 126),(R Z5990 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,(R Z6839 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4769 u12 12) u76 76),Z7533,(R u7 Z707 7)⟩,⟨Z1767,(R Z5288 u117 117),Z1767,Z1767⟩,⟨Z2613,(R Z6256 u28 28),Z2613,Z2613⟩,⟨Z3735,(R Z6940 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4003 u12 12) u76 76),Z7104,(R u65 Z25 65)⟩,⟨(R u29 Z1028 29),(R Z4911 u84 84),(R Z7755 u28 28),(R u29 Z1028 29)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5646,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u57 Z3030 57),(R Z6548 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z268,(R Z4184 u84 84),(R Z7244 u88 88),Z268⟩,⟨(R (R Z1363 u25 25) u28 28),Z5046,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R Z2264 u12 12),(R Z5809 u107 107),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3359,Z6757,Z3359,Z3359⟩⟩,⟨⟨(R Z488 u76 76),(R Z4636 u117 117),(R Z7419 u80 80),(R Z488 u76 76)⟩,⟨(R Z1605 u93 93),(R (R Z5179 u84 84) u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2426,(R Z6044 u80 80),Z2426,Z2426⟩,⟨Z3572,Z6863,Z3572,Z3572⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4806 u12 12) u76 76),(R Z7588 u28 28),(R Z754 u80 80)⟩,⟨(R Z1817 u107 107),(R Z5309 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6328 u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3778,Z6976,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4030 u12 12) u76 76),(R Z7130 u28 28),(R u1 Z41 1)⟩,⟨Z1086,(R Z4933 u117 117),Z7797,Z1086⟩,⟨Z2136,Z5685,Z2136,Z2136⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6620,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4250,Z7274,(R u7 Z317 7)⟩,⟨Z1387,(R Z5071 u84 84),Z1387,Z1387⟩,⟨Z2304,(R Z5833 u117 117),Z2304,Z2304⟩,⟨Z3422,(R Z6787 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z599,Z4702,(R Z7461 u80 80),Z599⟩,⟨(R u1 Z1672 1),Z5239,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,(R Z6112 u80 80),Z2461,Z2461⟩,⟨Z3620,Z6892,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4839 u12 12) u76 76),(R Z7629 u119 119),(R u65 Z843 65)⟩,⟨(R u104 Z1855 104),(R Z5473 u107 107),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2741 u61 61),Z6390,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3825,Z7018,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4084,Z7167,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R Z4993 u107 107),Z1129,Z1129⟩,⟨Z2175,Z5762,Z2175,Z2175⟩,⟨Z3228,Z6715,Z3228,Z3228⟩⟩,⟨⟨Z334,Z4473,Z7314,Z334⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R Z5123 u84 84) u117 117),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2344,(R Z5865 u117 117),Z2344,Z2344⟩,⟨Z3472,Z6810,Z3472,Z3472⟩⟩,⟨⟨Z667,(R (R (R Z4747 u12 12) u76 76) u117 117),Z7505,Z667⟩,⟨(R u38 Z1723 38),Z5270,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2541 121),(R Z6192 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3684,(R Z6921 u88 88),Z3684,Z3684⟩⟩,⟨⟨Z909,(R (R Z4867 u12 12) u76 76),(R (R Z7690 u28 28) u88 88),Z909⟩,⟨(R Z1919 u102 102),Z5508,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2848 u56 56),Z6436,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3868,Z7054,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3976 u12 12) u76 76),(R Z7085 u28 28),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),(R (R (R Z4890 u12 12) u76 76) u117 117),(R Z7735 u28 28),(R Z967 u84 84)⟩,⟨(R Z1998 u40 40),Z5627,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u121 Z2962 121),(R Z6506 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z194,(R Z4159 u84 84),Z7212,Z194⟩,⟨(R Z1207 u56 56),Z5029,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2213,(R (R Z5792 u107 107) u117 117),Z2213,Z2213⟩,⟨Z3324,Z6741,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z427 65),(R Z4600 u107 107),Z7373,(R u65 Z427 65)⟩,⟨Z1584,(R (R Z5163 u84 84) u107 107),Z1584,Z1584⟩,⟨Z2401,Z6000,Z2401,Z2401⟩,⟨Z3534,(R Z6844 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4775 u12 12) u76 76) u107 107),Z7548,(R u7 Z716 7)⟩,⟨Z1773,Z5293,Z1773,Z1773⟩,⟨Z2632,Z6272,Z2632,Z2632⟩,⟨Z3741,(R Z6949 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4012 u12 12) u76 76),Z7111,(R u65 Z29 65)⟩,⟨Z1046,(R Z4915 u84 84),(R (R Z7765 u28 28) u119 119),Z1046⟩,⟨(R u57 Z2086 57),Z5664,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R (R Z6568 u28 28) u119 119),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4208,(R Z7249 u28 28),(R Z295 u102 102)⟩,⟨Z1369,(R Z5053 u117 117),Z1369,Z1369⟩,⟨Z2280,(R Z5816 u107 107),Z2280,Z2280⟩,⟨Z3376,(R Z6763 u119 119),Z3376,Z3376⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4648,(R Z7430 u80 80),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5186 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2435,Z6054,Z2435,Z2435⟩,⟨Z3589,Z6870,Z3589,Z3589⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4811 u12 12) u76 76),(R Z7593 u28 28),(R Z779 u12 12)⟩,⟨Z1827,Z5438,Z1827,Z1827⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6354,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3784,(R Z6985 u88 88),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4036 u12 12) u76 76) u117 117),Z7138,(R u65 Z62 65)⟩,⟨Z1095,Z4960,Z7819,Z1095⟩,⟨Z2149,Z5692,Z2149,Z2149⟩,⟨(R Z3120 u128 128),Z6638,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4332,(R Z7293 u80 80),(R u71 Z321 71)⟩,⟨Z1391,(R Z5095 u84 84),Z1391,Z1391⟩,⟨(R Z2316 u61 61),(R Z5839 u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3430,Z6793,Z3430,Z3430⟩⟩,⟨⟨Z632,(R Z4720 u117 117),(R Z7470 u80 80),Z632⟩,⟨(R u65 Z1692 65),(R Z5243 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6128 u88 88),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3647,Z6897,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4843 u12 12) u76 76),(R Z7639 u88 88),(R u65 Z851 65)⟩,⟨Z1859,(R Z5479 u107 107),Z1859,Z1859⟩,⟨(R u62 Z2777 62),(R Z6408 u88 88),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3837,Z7037,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4095,Z7175,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),Z5000,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,Z5768,Z2185,Z2185⟩,⟨(R (R Z3232 u61 61) u64 64),Z6719,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4507,Z7328,(R u7 Z339 7)⟩,⟨(R u126 Z1542 126),(R Z5132 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2351 62),Z5958,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3498,(R Z6817 u119 119),Z3498,Z3498⟩⟩,⟨⟨Z684,(R (R (R Z4753 u12 12) u76 76) u84 84),(R Z7513 u88 88),Z684⟩,⟨Z1740,Z5275,Z1740,Z1740⟩,⟨(R Z2556 u117 117),Z6202,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3712,Z6925,Z3712,Z3712⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4871 u12 12) u76 76) u107 107),(R Z7698 u88 88),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R Z5594 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2940 57),(R Z6450 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3876,(R Z7058 u28 28),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3982 u12 12) u76 76),Z7092,(R u1 Z17 1)⟩,⟨Z973,(R (R Z4896 u12 12) u76 76),(R Z7742 u28 28),Z973⟩,⟨(R u71 Z2016 71),Z5632,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6518 u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4167 u84 84),Z7221,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5034,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2245,(R (R Z5798 u107 107) u117 117),Z2245,Z2245⟩,⟨Z3337,(R Z6747 u119 119),Z3337,Z3337⟩⟩,⟨⟨Z440,(R (R Z4608 u107 107) u117 117),(R Z7403 u80 80),Z440⟩,⟨Z1589,(R Z5167 u84 84),Z1589,Z1589⟩,⟨Z2407,Z6008,Z2407,Z2407⟩,⟨Z3548,Z6849,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z7563 u119 119),(R u7 Z723 7)⟩,⟨Z1782,Z5298,Z1782,Z1782⟩,⟨(R u116 Z2642 116),(R Z6300 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3757,Z6955,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4018 u12 12) u76 76),(R Z7119 u88 88),(R u65 Z33 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4922,Z7772,(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2099 57),Z5671,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3055 121),Z6580,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4224,(R (R Z7256 u28 28) u119 119),(R u7 Z303 7)⟩,⟨Z1374,(R Z5061 u84 84),Z1374,Z1374⟩,⟨(R (R Z2290 u76 76) u107 107),Z5822,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3385,Z6773,Z3385,Z3385⟩⟩,⟨⟨(R Z515 u12 12),(R Z4659 u117 117),(R (R Z7440 u80 80) u88 88),(R Z515 u12 12)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5210,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2449 u107 107),Z6068,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3595,Z6884,Z3595,Z3595⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z4829 u12 12) u76 76) u107 107),Z7601,(R Z784 u12 12)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5445 u107 107),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2722,(R Z6362 u28 28),Z2722,Z2722⟩,⟨Z3801,(R Z6995 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4046 u12 12) u76 76),Z7145,(R u65 Z66 65)⟩,⟨Z1107,Z4981,(R Z7829 u119 119),Z1107⟩,⟨(R Z2161 u58 58),Z5707,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6664,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4356 u117 117),(R Z7298 u80 80),(R u71 Z326 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5101 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2321 u61 61),Z5845,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,Z6798,Z3446,Z3446⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4738 u12 12) u76 76),(R Z7491 u28 28),(R Z650 u93 93)⟩,⟨(R u65 Z1700 65),(R Z5249 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2485 104),Z6148,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3654,(R Z6902 u80 80),Z3654,Z3654⟩⟩,⟨⟨(R u26 Z869 26),(R (R Z4848 u12 12) u76 76),(R Z7646 u28 28),(R u26 Z869 26)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5489,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u62 Z2790 62),Z6416,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3858,(R Z7043 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z141,Z4115,Z7182,Z141⟩,⟨(R u7 Z1146 7),Z5015,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2193,Z5773,Z2193,Z2193⟩,⟨Z3256,Z6724,Z3256,Z3256⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4564,Z7339,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u29 Z1554 29),(R (R Z5148 u84 84) u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 Z2360 62),Z5968,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3505,Z6823,Z3505,Z3505⟩⟩,⟨⟨Z696,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R Z7518 u88 88),Z696⟩,⟨(R Z1759 u102 102),(R Z5279 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6218,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3718,(R Z6931 u119 119),Z3718,Z3718⟩⟩,⟨⟨Z922,(R (R Z4876 u12 12) u76 76),(R Z7706 u88 88),Z922⟩,⟨(R u38 Z1933 38),Z5610,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u121 Z2950 121),Z6462,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3880,Z7062,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3992 u12 12) u76 76),Z7099,(R u65 Z21 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4903 u12 12) u76 76),(R Z7748 u28 28),(R (R Z996 u28 28) u52 52)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5639 u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z3020 57),(R (R Z6532 u88 88) u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4174 u84 84) u117 117),Z7232,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,(R Z5038 u117 117),Z1341,Z1341⟩,⟨Z2253,(R (R Z5803 u107 107) u117 117),Z2253,Z2253⟩,⟨Z3352,Z6751,Z3352,Z3352⟩⟩,⟨⟨(R Z462 u12 12),(R Z4619 u107 107),(R (R Z7412 u80 80) u88 88),(R Z462 u12 12)⟩,⟨(R Z1601 u93 93),(R Z5172 u84 84),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2417,(R Z6028 u119 119),Z2417,Z2417⟩,⟨Z3566,Z6856,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4801 u12 12) u76 76),(R (R Z7578 u28 28) u88 88),(R u71 Z746 71)⟩,⟨(R Z1813 u107 107),(R Z5303 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2665 u119 119),(R Z6316 u80 80),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3762,Z6965,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4023 u12 12) u76 76),(R Z7124 u88 88),(R u1 Z37 1)⟩,⟨Z1079,(R Z4928 u107 107),(R Z7781 u119 119),Z1079⟩,⟨(R u121 Z2119 121),(R Z5678 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z6600 u119 119),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z308 7),(R Z4240 u117 117),Z7262,(R u7 Z308 7)⟩,⟨Z1381,(R Z5066 u84 84),Z1381,Z1381⟩,⟨(R Z2294 u76 76),Z5827,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3412,(R (R Z6782 u80 80) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4671,(R (R Z7449 u28 28) u80 80),(R (R Z541 u76 76) u107 107)⟩,⟨Z1659,(R Z5218 u117 117),Z1659,Z1659⟩,⟨(R Z2453 u107 107),Z6092,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3615,Z6888,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4833 u12 12) u76 76),Z7614,(R u1 Z823 1)⟩,⟨(R u104 Z1849 104),(R Z5464 u107 107),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2731,Z6370,Z2731,Z2731⟩,⟨Z3808,Z7005,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,Z7154,(R u65 Z70 65)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4986,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2167,(R (R Z5757 u107 107) u117 117),Z2167,Z2167⟩,⟨(R u126 Z3206 126),(R Z6700 u119 119),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4443,(R Z7303 u80 80),(R u71 Z330 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5119 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2334,Z5852,Z2334,Z2334⟩,⟨Z3458,Z6803,Z3458,Z3458⟩⟩,⟨⟨Z654,(R (R Z4743 u12 12) u76 76),(R Z7501 u88 88),Z654⟩,⟨Z1706,Z5256,Z1706,Z1706⟩,⟨(R u57 Z2509 57),(R Z6176 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,Z6913,Z3663,Z3663⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4862 u12 12) u76 76),Z7674,(R u26 Z879 26)⟩,⟨(R u38 Z1876 38),Z5501,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2838,Z6424,Z2838,Z2838⟩,⟨Z3862,Z7047,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z164,(R Z4122 u84 84),(R (R Z7191 u80 80) u88 88),Z164⟩,⟨(R u71 Z1169 71),Z5020,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2200,(R Z5779 u117 117),Z2200,Z2200⟩,⟨(R (R Z3261 u119 119) u128 128),Z6731,(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4584,(R Z7349 u88 88),(R u1 Z392 1)⟩,⟨Z1560,(R Z5152 u84 84),Z1560,Z1560⟩,⟨(R u62 Z2367 62),Z5980,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3517,(R Z6832 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z7525 u28 28),(R Z702 u80 80)⟩,⟨(R Z1763 u102 102),(R Z5284 u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2589 116),Z6240,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3727,(R (R Z6936 u28 28) u80 80),Z3727,Z3727⟩⟩,⟨⟨Z938,(R (R Z4881 u12 12) u76 76),(R Z7715 u88 88),Z938⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5617 u107 107),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u121 Z2954 121),Z6472,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3884,(R Z7069 u80 80),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3939 u107 107),(R Z7075 u80 80),(R u1 Z7 1)⟩,⟨Z958,(R (R Z4887 u12 12) u76 76),(R (R Z7729 u88 88) u119 119),Z958⟩,⟨(R u7 Z1995 7),(R Z5624 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),(R Z6498 u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4142 u84 84),Z7202,(R (R Z191 u76 76) u84 84)⟩,⟨Z1203,(R (R Z5025 u107 107) u117 117),Z1203,Z1203⟩,⟨Z2208,Z5788,Z2208,Z2208⟩,⟨Z3321,(R Z6738 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R Z4594 u107 107),(R Z7359 u28 28),(R u65 Z421 65)⟩,⟨(R u29 Z1566 29),(R (R Z5158 u84 84) u107 107),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u126 Z2386 126),(R Z5992 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3525,(R Z6840 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4771 u12 12) u76 76),Z7539,(R u7 Z710 7)⟩,⟨Z1768,Z5290,Z1768,Z1768⟩,⟨Z2626,Z6260,Z2626,Z2626⟩,⟨Z3737,(R Z6942 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4004 u12 12) u76 76),(R Z7106 u119 119),(R u65 Z26 65)⟩,⟨(R u29 Z1032 29),(R (R Z4912 u84 84) u107 107),(R Z7756 u28 28),(R u29 Z1032 29)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5648 u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u57 Z3031 57),(R Z6554 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z287,(R Z4187 u84 84),(R Z7245 u88 88),Z287⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5047 u117 117),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R Z2265 u12 12),(R Z5810 u107 107),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3372,Z6758,Z3372,Z3372⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4643,(R (R Z7424 u28 28) u80 80),(R (R Z489 u76 76) u90 90)⟩,⟨Z1606,(R Z5182 u84 84),Z1606,Z1606⟩,⟨Z2427,Z6046,Z2427,Z2427⟩,⟨Z3574,Z6865,Z3574,Z3574⟩⟩,⟨⟨Z761,(R (R Z4807 u12 12) u76 76),(R Z7589 u28 28),Z761⟩,⟨Z1818,Z5312,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6340 u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3780,Z6978,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4031 u12 12) u76 76),(R Z7131 u28 28),(R u1 Z42 1)⟩,⟨Z1088,Z4954,Z7799,Z1088⟩,⟨Z2140,Z5686,Z2140,Z2140⟩,⟨(R u116 Z3105 116),(R Z6626 u119 119),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4251,Z7275,(R u71 Z318 71)⟩,⟨Z1388,(R Z5072 u84 84),Z1388,Z1388⟩,⟨Z2306,(R Z5834 u117 117),Z2306,Z2306⟩,⟨Z3425,(R Z6789 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u29 Z609 29),Z4704,(R Z7462 u80 80),(R u29 Z609 29)⟩,⟨(R u1 Z1677 1),Z5240,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2467,Z6116,Z2467,Z2467⟩,⟨Z3642,Z6893,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4840 u12 12) u76 76) u107 107),(R (R Z7633 u28 28) u88 88),(R u65 Z845 65)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z5474 u107 107),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R Z2743 u61 61),Z6392,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3830,Z7024,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4087 u107 107),(R Z7169 u119 119),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),Z4994,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,(R Z5764 u117 117),Z2177,Z2177⟩,⟨Z3229,(R Z6716 u80 80),Z3229,Z3229⟩⟩,⟨⟨(R u7 Z335 7),Z4486,Z7320,(R u7 Z335 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5125 u84 84),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2345,Z5868,Z2345,Z2345⟩,⟨Z3473,Z6811,Z3473,Z3473⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4749 u12 12) u76 76),Z7506,(R Z676 u30 30)⟩,⟨(R u38 Z1724 38),Z5271,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2542 121),(R Z6196 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3707,(R Z6922 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4868 u12 12) u76 76) u107 107),(R (R Z7691 u28 28) u88 88),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1920 u102 102) u117 117),Z5588,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R Z2849 u56 56),Z6438,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3873,Z7055,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7087,(R u1 Z14 1)⟩,⟨(R Z968 u84 84),(R (R Z4892 u12 12) u76 76),(R Z7737 u28 28),(R Z968 u84 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5628 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2963 121),(R Z6508 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4162 u84 84),(R Z7216 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),Z5030,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R Z5794 u107 107),Z2242,Z2242⟩,⟨Z3326,Z6742,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),(R Z4602 u107 107),Z7385,(R u65 Z428 65)⟩,⟨Z1585,(R (R Z5164 u84 84) u107 107),Z1585,Z1585⟩,⟨Z2402,Z6002,Z2402,Z2402⟩,⟨Z3545,(R Z6845 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4776 u12 12) u76 76),Z7549,(R u7 Z719 7)⟩,⟨Z1776,(R Z5294 u117 117),Z1776,Z1776⟩,⟨(R Z2634 u52 52),Z6284,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3750,Z6950,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4014 u12 12) u76 76) u107 107),Z7112,(R u65 Z30 65)⟩,⟨(R Z1070 u93 93),(R (R Z4917 u84 84) u117 117),(R (R Z7767 u28 28) u119 119),(R Z1070 u93 93)⟩,⟨(R u57 Z2089 57),Z5665,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),Z6572,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4216,(R Z7250 u28 28),(R Z296 u102 102)⟩,⟨Z1370,Z5056,Z1370,Z1370⟩,⟨Z2282,Z5817,Z2282,Z2282⟩,⟨Z3378,(R Z6764 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z493,Z4650,(R (R (R Z7434 u28 28) u80 80) u88 88),Z493⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5188 u84 84) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2437,Z6056,Z2437,Z2437⟩,⟨Z3591,Z6871,Z3591,Z3591⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4812 u12 12) u76 76),(R Z7594 u28 28),(R Z780 u12 12)⟩,⟨Z1833,(R Z5439 u117 117),Z1833,Z1833⟩,⟨(R u116 Z2706 116),Z6356,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3786,(R Z6986 u88 88),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4041 u12 12) u76 76),Z7139,(R u65 Z63 65)⟩,⟨(R Z1098 u30 30),Z4961,Z7820,(R Z1098 u30 30)⟩,⟨Z2151,Z5700,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6644,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4336 u107 107),(R Z7294 u80 80),(R u71 Z322 71)⟩,⟨Z1392,(R Z5096 u84 84),Z1392,Z1392⟩,⟨(R Z2318 u61 61),Z5841,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3441,Z6794,Z3441,Z3441⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R Z7473 u80 80) u119 119),(R Z646 u93 93)⟩,⟨(R u65 Z1694 65),Z5245,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6136,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3649,Z6898,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4844 u12 12) u76 76),(R Z7643 u28 28),(R u65 Z853 65)⟩,⟨(R u116 Z1860 116),Z5486,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6410 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3840,(R Z7038 u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4096,(R Z7178 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5012 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,Z5769,Z2186,Z2186⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6720 u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4508,(R Z7333 u28 28),(R u7 Z340 7)⟩,⟨(R u126 Z1546 126),(R (R Z5134 u84 84) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2354 62),Z5960,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3500,(R Z6818 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z686,(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z7514 u88 88),Z686⟩,⟨Z1746,Z5276,Z1746,Z1746⟩,⟨Z2560,Z6206,Z2560,Z2560⟩,⟨Z3713,Z6926,Z3713,Z3713⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R Z7699 u88 88),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1929 38),Z5596,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z2945 57),(R Z6452 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3877,Z7059,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3983 u12 12) u76 76),(R Z7096 u88 88),(R u1 Z18 1)⟩,⟨Z976,(R (R Z4897 u12 12) u76 76),(R Z7744 u28 28),Z976⟩,⟨(R u71 Z2018 71),Z5633,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6522 u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4168 u84 84),Z7223,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5035,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2247,(R Z5800 u107 107),Z2247,Z2247⟩,⟨Z3339,Z6748,Z3339,Z3339⟩⟩,⟨⟨(R u26 Z450 26),(R Z4614 u107 107),(R Z7404 u80 80),(R u26 Z450 26)⟩,⟨Z1597,(R (R Z5168 u84 84) u117 117),Z1597,Z1597⟩,⟨Z2409,Z6014,Z2409,Z2409⟩,⟨Z3550,Z6850,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4782 u12 12) u76 76),(R Z7568 u28 28),(R u7 Z725 7)⟩,⟨Z1787,(R Z5299 u117 117),Z1787,Z1787⟩,⟨(R u116 Z2643 116),(R Z6304 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3758,(R Z6958 u119 119),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4019 u12 12) u76 76),(R Z7120 u88 88),(R u65 Z34 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4924,Z7776,(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2100 57),(R Z5672 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3057 121),Z6586,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4229,Z7258,(R u7 Z304 7)⟩,⟨Z1375,(R Z5063 u84 84),Z1375,Z1375⟩,⟨(R (R Z2291 u76 76) u107 107),Z5823,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3386,Z6775,Z3386,Z3386⟩⟩,⟨⟨(R Z518 u12 12),(R Z4660 u117 117),(R (R Z7444 u28 28) u80 80),(R Z518 u12 12)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5213 u107 107),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R Z2450 u107 107),Z6074,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3596,Z6885,Z3596,Z3596⟩⟩,⟨⟨Z811,(R (R Z4830 u12 12) u76 76),Z7605,Z811⟩,⟨(R u104 Z1845 104),Z5447,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2723,(R Z6364 u28 28),Z2723,Z2723⟩,⟨Z3803,(R Z6997 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4047 u12 12) u76 76),Z7148,(R u65 Z67 65)⟩,⟨Z1108,(R Z4982 u107 107),(R Z7831 u119 119),Z1108⟩,⟨(R Z2162 u58 58),(R Z5753 u107 107),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3198 126),(R Z6672 u119 119),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4431,(R Z7299 u80 80),(R u71 Z327 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5115 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2325,Z5846,Z2325,Z2325⟩,⟨Z3451,Z6799,Z3451,Z3451⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4739 u12 12) u76 76),Z7494,(R Z651 u93 93)⟩,⟨(R u65 Z1701 65),Z5251,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2491 104),Z6160,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3656,(R Z6907 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z4859 u12 12) u76 76) u107 107),(R Z7648 u28 28),(R u26 Z873 26)⟩,⟨(R u116 Z1864 116),Z5492,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6418,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3859,Z7044,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z160,Z4119,Z7184,Z160⟩,⟨(R u7 Z1148 7),Z5016,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,Z5774,Z2194,Z2194⟩,⟨(R (R Z3258 u119 119) u128 128),Z6725,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4567,(R Z7342 u119 119),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u29 Z1555 29),(R Z5149 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z5972 u80 80),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3506,Z6825,Z3506,Z3506⟩⟩,⟨⟨(R Z699 u80 80),(R (R (R Z4760 u12 12) u76 76) u84 84),(R Z7522 u28 28),(R Z699 u80 80)⟩,⟨(R Z1760 u102 102),(R Z5280 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6224,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3719,(R Z6932 u80 80),Z3719,Z3719⟩⟩,⟨⟨Z926,(R (R Z4877 u12 12) u76 76),(R Z7708 u88 88),Z926⟩,⟨(R u38 Z1934 38),(R Z5613 u117 117),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u121 Z2951 121),Z6464,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3881,Z7064,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3998 u12 12) u76 76),Z7100,(R u65 Z22 65)⟩,⟨Z1023,(R Z4904 u84 84),(R Z7750 u28 28),Z1023⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5642,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z3021 57),(R Z6536 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z247,(R (R Z4176 u84 84) u117 117),(R Z7240 u88 88),Z247⟩,⟨Z1358,Z5040,Z1358,Z1358⟩,⟨Z2254,(R Z5805 u107 107),Z2254,Z2254⟩,⟨Z3353,(R Z6753 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z473,Z4623,(R (R Z7413 u28 28) u80 80),Z473⟩,⟨(R Z1602 u93 93),(R Z5176 u84 84),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2418,Z6030,Z2418,Z2418⟩,⟨Z3568,Z6859,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4803 u12 12) u76 76),(R Z7581 u88 88),(R u71 Z748 71)⟩,⟨Z1814,Z5305,Z1814,Z1814⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6322 u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3763,Z6967,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4024 u12 12) u76 76),(R Z7125 u88 88),(R u1 Z38 1)⟩,⟨Z1080,Z4929,Z7783,Z1080⟩,⟨(R u121 Z2126 121),(R Z5679 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6602,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4246,Z7265,(R u7 Z314 7)⟩,⟨Z1384,(R Z5067 u84 84),Z1384,Z1384⟩,⟨Z2295,(R Z5828 u117 117),Z2295,Z2295⟩,⟨Z3413,(R (R Z6783 u28 28) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4672,(R (R Z7450 u28 28) u80 80),(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1663 1),Z5235,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z6100 u119 119),Z2454,Z2454⟩,⟨Z3616,Z6889,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4834 u12 12) u76 76) u117 117),Z7619,(R u1 Z827 1)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5466,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z2735,Z6374,Z2735,Z2735⟩,⟨Z3809,Z7009,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,Z7155,(R u65 Z71 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4987 u117 117),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2169,(R Z5759 u107 107),Z2169,Z2169⟩,⟨(R u126 Z3209 126),(R Z6708 u119 119),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4447,Z7308,(R u71 Z331 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5120 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2336,Z5856,Z2336,Z2336⟩,⟨Z3469,(R Z6805 u119 119),Z3469,Z3469⟩⟩,⟨⟨Z656,(R (R Z4744 u12 12) u76 76),(R Z7502 u28 28),Z656⟩,⟨Z1712,Z5257,Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z6180,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,Z6918,Z3670,Z3670⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4863 u12 12) u76 76),Z7682,(R u26 Z882 26)⟩,⟨(R u38 Z1879 38),Z5502,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2839,Z6426,Z2839,Z2839⟩,⟨Z3863,Z7049,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4123 u84 84),(R (R Z7192 u28 28) u80 80),(R Z166 u12 12)⟩,⟨(R u71 Z1172 71),(R Z5021 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2202,Z5781,Z2202,Z2202⟩,⟨Z3317,Z6732,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z396 1),Z4587,(R Z7354 u28 28),(R u1 Z396 1)⟩,⟨Z1562,(R (R Z5153 u84 84) u117 117),Z1562,Z1562⟩,⟨(R u62 (R u38 Z2368 38) 62),Z5984,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3519,(R Z6833 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z703,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R Z7527 u28 28),Z703⟩,⟨(R Z1764 u102 102),Z5285,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u116 Z2590 116),Z6244,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3729,(R Z6937 u80 80),Z3729,Z3729⟩⟩,⟨⟨Z940,(R (R Z4882 u12 12) u76 76),(R (R Z7717 u88 88) u119 119),Z940⟩,⟨Z1977,(R Z5618 u107 107),Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z6484,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3885,(R Z7070 u80 80),Z3885,Z3885⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38838 ok38838)
