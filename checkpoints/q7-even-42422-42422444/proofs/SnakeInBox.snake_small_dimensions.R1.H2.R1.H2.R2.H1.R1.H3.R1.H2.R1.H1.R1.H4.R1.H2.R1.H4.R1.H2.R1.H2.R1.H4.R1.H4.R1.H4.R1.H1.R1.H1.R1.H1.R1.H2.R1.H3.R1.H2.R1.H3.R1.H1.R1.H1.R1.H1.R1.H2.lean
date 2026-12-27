import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s32131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100064886702132) (lf 57349) (lf 57349)) (node (lf 11879702695) (lf 9150404810258172526636) (lf 11879702695) (lf 11879702695)) (node (lf 2040021) (lf 1130491477735243802) (lf 2040021) (lf 2040021)) (node (lf 14093884496544902398014) (lf 7453178237092054122508) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 614411) (lf 83569997578264) (lf 614411) (lf 614411)) (node (lf 174830805049402) (lf 1144040757645852724) (lf 174830805049402) (lf 174830805049402)) (node (lf 140202699612367) (lf 134701315129382) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162411) (lf 7305766418486741418004) (lf 3162411) (lf 3162411))) (node (node (lf 10256632912558071889926) (lf 139650191573046) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8412670170696942895236) (lf 8486529204579442917448) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040039) (lf 138002265931850) (lf 2040039) (lf 2040039)) (node (lf 3277151) (lf 7453376403172240179226) (lf 3277151) (lf 3277151))) (node (node (lf 88255274378863047984037892) (lf 1144008871808172072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 138000520839176) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 90165322481672) (lf 2023603) (lf 2023603)) (node (lf 10201686040) (lf 1071957877524906022) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 1335429) (lf 1117002668079775816) (lf 1335429) (lf 1335429)) (node (lf 11879686289) (lf 9150539918246993887276) (lf 11879686289) (lf 11879686289)) (node (lf 52232909905947) (lf 1130494776672829472) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 7453250294686092181516) (lf 3547567) (lf 3547567))) (node (node (lf 647179) (lf 426024) (lf 647179) (lf 647179)) (node (lf 12819243169) (lf 9371846809433940754486) (lf 12819243169) (lf 12819243169)) (node (lf 1859683) (lf 1103490772168654896) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 891800691847462934) (lf 3375413) (lf 3375413))) (node (node (lf 1270046982567772170) (lf 136352864600136) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 40136939708425) (lf 9371981929517390020684) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 999876089398525960) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 891813892027105312) (lf 3457383) (lf 3457383))) (node (node (lf 10847144912192639614982) (lf 1116992771199516712) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040845519) (lf 137998104707084) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 96762392346632) (lf 8121147495) (lf 8121147495)) (node (lf 11543863340) (lf 882798990822244394) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 4630585349) (lf 1117012563684425818) (lf 4630585349) (lf 4630585349)) (node (lf 34638307680295) (lf 1035927976698888244) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321755) (lf 1130534359092019232) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 999880487445118996) (lf 3244303) (lf 3244303))) (node (node (lf 7600842271574581133446) (lf 109962706092076) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 5570650179) (lf 109958276907066) (lf 5570650179) (lf 5570650179)) (node (lf 13134604257418382180388) (lf 134703731900490) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3350935) (lf 891809487940616214) (lf 3350935) (lf 3350935))) (node (node (lf 19327623192) (lf 139652204838996) (lf 19327623192) (lf 19327623192)) (node (lf 99740291233317385788735498) (lf 1035951066711900256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 84664140349448) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375481) (lf 6494019616045590200356) (lf 3375481) (lf 3375481))) (node (node (lf 10994736881380117200906) (lf 1144024264971190312) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1745107) (lf 1130491477332590612) (lf 1745107) (lf 1745107)) (node (lf 206716307161204) (lf 1071964470836232200) (lf 206716307161204) (lf 206716307161204)) (node (lf 14630871130) (lf 909823887121399856) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 319495) (lf 94568200896536) (lf 319495) (lf 319495)) (node (lf 1107989974287311014) (lf 1026932871938015284) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1576312652513886286) (lf 1130514568150859812) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3277083) (lf 6494001592850987663380) (lf 3277083) (lf 3277083))) (node (node (lf 12013756563) (lf 15033172020) (lf 12013756563) (lf 12013756563)) (node (lf 55531042086981) (lf 1144039658134208570) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 1130512371275055172) (lf 16040911075) (lf 16040911075)) (node (lf 3457357) (lf 999910174259494934) (lf 3457357) (lf 3457357))) (node (node (lf 11476967587) (lf 15435907174) (lf 11476967587) (lf 11476967587)) (node (lf 59928820162629) (lf 134700106678280) (lf 59928820162629) (lf 59928820162629)) (node (lf 974947) (lf 909811792090447880) (lf 974947) (lf 974947)) (node (lf 3359103) (lf 909817290051633188) (lf 3359103) (lf 3359103))) (node (node (lf 11068532859376786292772) (lf 1144039658134208552) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916741) (lf 134701180551190) (lf 14295916741) (lf 14295916741)) (node (lf 2056429) (lf 828743704692031500) (lf 2056429) (lf 2056429)) (node (lf 116557292929064) (lf 909831583702794302) (lf 116557292929064) (lf 116557292929064))))) (node (node (node (node (lf 548869) (lf 126452897726516) (lf 548869) (lf 548869)) (node (lf 12819226795) (lf 94565114003500) (lf 12819226795) (lf 12819226795)) (node (lf 1843353) (lf 1130500273828397082) (lf 1843353) (lf 1843353)) (node (lf 1148555360443547838) (lf 6125057699778824273932) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1663115) (lf 8412490000317058220056) (lf 1663115) (lf 1663115)) (node (lf 12819292319) (lf 918834384642457654) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1130500274902138922) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 882786896194338836) (lf 3309867) (lf 3309867))) (node (node (lf 1253401) (lf 15033172026) (lf 1253401) (lf 1253401)) (node (lf 43435608825923) (lf 1117002666804592712) (lf 43435608825923) (lf 43435608825923)) (node (lf 2040009) (lf 138004682096720) (lf 2040009) (lf 2040009)) (node (lf 3440993) (lf 7305649331493499338784) (lf 3440993) (lf 3440993))) (node (node (lf 125355869642914) (lf 112155286732840) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449747535) (lf 134703328296968) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 882796790993436680) (lf 1859795) (lf 1859795)) (node (lf 981868290710913048) (lf 882796791798988838) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 1597575) (lf 1026932871938015243) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 8412724198492798189612) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 138001058627616) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 909828289194442764) (lf 3227913) (lf 3227913))) (node (node (lf 1302673) (lf 13690830888) (lf 1302673) (lf 1302673)) (node (lf 12416589985) (lf 8486457137089800208438) (lf 12416589985) (lf 12416589985)) (node (lf 6913024067) (lf 909823890007081008) (lf 6913024067) (lf 6913024067)) (node (lf 3522869) (lf 792723697592205334) (lf 3522869) (lf 3522869))) (node (node (lf 86871821664394) (lf 123158993305676) (lf 86871821664394) (lf 86871821664394)) (node (lf 13490512069) (lf 9150611997831264501844) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 738671705165299720) (lf 7315693645) (lf 7315693645)) (node (lf 3457387) (lf 7453340377673756033056) (lf 3457387) (lf 3457387))) (node (node (lf 1035927981531652230) (lf 119852807700520) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750412361) (lf 1130496974353940492) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 108863999754248) (lf 7986798647) (lf 7986798647)) (node (lf 12214255627) (lf 882806693846089776) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 2483200005) (lf 1117015861950873696) (lf 2483200005) (lf 2483200005)) (node (lf 65424633159703) (lf 125351036928052) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 1130496975964553252) (lf 6510321741) (lf 6510321741)) (node (lf 3178773) (lf 6493974571253223391252) (lf 3178773) (lf 3178773))) (node (node (lf 96767761850508) (lf 123156845821996) (lf 96767761850508) (lf 96767761850508)) (node (lf 14161584323) (lf 112157300195386) (lf 14161584323) (lf 14161584323)) (node (lf 15906676933) (lf 16845832272) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 107764488110102) (lf 3342661) (lf 3342661))) (node (node (lf 10805829785) (lf 14630600794) (lf 10805829785) (lf 10805829785)) (node (lf 8043708269824413548682) (lf 1144050653250650218) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1648386740300070990) (lf 96760244649992) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3473785) (lf 828759099465662500) (lf 3473785) (lf 3473785))) (node (node (lf 94569476931722) (lf 112157300195368) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728707) (lf 138001058529300) (lf 1728707) (lf 1728707)) (node (lf 16712130745) (lf 111056043720712) (lf 16712130745) (lf 16712130745)) (node (lf 15301640203) (lf 909834889216999492) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 22541666164741) (lf 112160387203096) (lf 22541666164741) (lf 22541666164741)) (node (lf 16711622809) (lf 1035944469373550644) (lf 16711622809) (lf 16711622809)) (node (lf 15101321435) (lf 1103512761596231716) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 747678907372978196) (lf 3244321) (lf 3244321))) (node (node (lf 46732801155093) (lf 16643981364) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111747289283) (lf 139646433312826) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911047) (lf 138001863278660) (lf 16040911047) (lf 16040911047)) (node (lf 3244369) (lf 7453223280784909303834) (lf 3244369) (lf 3244369))) (node (node (lf 12013854883) (lf 17046683754) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114897932) (lf 16844505096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007699) (lf 101165807435784) (lf 1007699) (lf 1007699)) (node (lf 3473791) (lf 7231889380094826070054) (lf 3473791) (lf 3473791))) (node (node (lf 95119232770189) (lf 918828887084269612) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295802005) (lf 138000520839190) (lf 14295802005) (lf 14295802005)) (node (lf 2007261) (lf 7453151215494289850380) (lf 2007261) (lf 2007261)) (node (lf 126453166161960) (lf 999906875724660804) (lf 126453166161960) (lf 126453166161960))))) (node (node (node (node (lf 548875) (lf 1026920777309929483) (lf 548875) (lf 548875)) (node (lf 16040583343) (lf 7822338316140471222316) (lf 16040583343) (lf 16040583343)) (node (lf 15101239497) (lf 1130512368456482842) (lf 15101239497) (lf 15101239497)) (node (lf 3195139) (lf 7453223273088327909388) (lf 3195139) (lf 3195139))) (node (node (lf 9887797121270128132100) (lf 819738702179123224) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 140200551833775) (lf 1035927976698921014) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457348640) (lf 1130512369530224682) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3506477) (lf 909808493958610964) (lf 3506477) (lf 3506477))) (node (node (lf 18143619751945) (lf 17046683706) (lf 18143619751945) (lf 18143619751945)) (node (lf 12027736542807803314182) (lf 981896876067078220) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59930564976683) (lf 738667307118723080) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391845) (lf 7305658338692754096160) (lf 3391845) (lf 3391845))) (node (node (lf 125355869642884) (lf 126450682724392) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989319) (lf 134703730999304) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 999890383049900040) (lf 991349) (lf 991349)) (node (lf 83571944275992) (lf 909818389563260966) (lf 83571944275992) (lf 83571944275992)))) (node (node (node (lf 1335443) (lf 1008922873824018516) (lf 1335443) (lf 1335443)) (node (lf 12282388643) (lf 9150611975841031946284) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 1130512368859136032) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 7453367388276404027404) (lf 3178765) (lf 3178765))) (node (node (lf 1433739) (lf 15301640232) (lf 1433739) (lf 1433739)) (node (lf 104465954111648) (lf 9371954895824997842998) (lf 104465954111648) (lf 104465954111648)) (node (lf 15504007331) (lf 1130525564072607792) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 90165322481686) (lf 3359035) (lf 3359035))) (node (node (lf 10805829787) (lf 136353133035596) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 9150593986731289870426) (lf 1663051) (lf 1663051)) (node (lf 1941709) (lf 101165002031112) (lf 1941709) (lf 1941709)) (node (lf 3285391) (lf 891800692518862880) (lf 3285391) (lf 3285391))) (node (node (lf 26940786663433) (lf 136347495383080) (lf 26940786663433) (lf 26940786663433)) (node (lf 1513262256791076940) (lf 134699570298892) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 17114783975) (lf 882809985133166600) (lf 17114783975) (lf 17114783975)) (node (lf 13422878792) (lf 999900284157935664) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 13221601413) (lf 1144039658134208523) (lf 13221601413) (lf 13221601413)) (node (lf 101717107957927) (lf 981894675969933364) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853197) (lf 138001058660388) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 720657309608706068) (lf 3211543) (lf 3211543))) (node (node (lf 1812127763) (lf 136350985551916) (lf 1812127763) (lf 1812127763)) (node (lf 15235342531) (lf 1008926169741606970) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365607) (lf 138004682702958) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260743) (lf 122058139484182) (lf 3260743) (lf 3260743))) (node (node (lf 15100813457) (lf 126458870415456) (lf 15100813457) (lf 15100813457)) (node (lf 981897982089117834) (lf 138001460928574) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718415) (lf 111055640641544) (lf 17114718415) (lf 17114718415)) (node (lf 3219847) (lf 891813892295540772) (lf 3219847) (lf 3219847))) (node (node (lf 26941055131661) (lf 1035944469373550632) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 81371712847892) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 130849266335752) (lf 1007723) (lf 1007723)) (node (lf 16644104312) (lf 999907981276201030) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 9740061028098481635332) (lf 10201415704) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 32439015923739) (lf 1008926169741606964) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321423) (lf 1130500274633703462) (lf 15101321423) (lf 15101321423)) (node (lf 3195173) (lf 7453277320681902964756) (lf 3195173) (lf 3195173))) (node (node (lf 117108257235077) (lf 112162400469046) (lf 117108257235077) (lf 117108257235077)) (node (lf 125908377215173) (lf 8486421118188385828936) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 1130514570432561222) (lf 15503777959) (lf 15503777959)) (node (lf 3424597) (lf 7231889373497756303386) (lf 3424597) (lf 3424597))) (node (node (lf 8338730055520019054755) (lf 94561892663336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793800333) (lf 87969184874504) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 87966299193352) (lf 679987) (lf 679987)) (node (lf 100064618266635) (lf 7453277330577507614758) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 103915460010125) (lf 1035922479140732972) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827015) (lf 138001863180310) (lf 1827015) (lf 1827015)) (node (lf 1810621) (lf 738667307118805004) (lf 1810621) (lf 1810621)) (node (lf 139646432772107) (lf 999907975236288582) (lf 139646432772107) (lf 139646432772107))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7114014731) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 20401496108) (lf 9150503889449974857772) (lf 20401496108) (lf 20401496108)) (node (lf 1794139) (lf 137999044706330) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 7305658327697637818380) (lf 3318163) (lf 3318163))) (node (node (lf 918813498284261508) (lf 1008889886529028120) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819341489) (lf 8043681236124437119030) (lf 12819341489) (lf 12819341489)) (node (lf 123710025212065) (lf 1130525563669954602) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244337) (lf 909811792090447894) (lf 3244337) (lf 3244337))) (node (node (lf 12416458905) (lf 123158724870216) (lf 12416458905) (lf 12416458905)) (node (lf 15503843527) (lf 1026932872340865100) (lf 15503843527) (lf 15503843527)) (node (lf 109412288176133265261609034) (lf 101164465094664) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539301) (lf 7305703374689027883040) (lf 3539301) (lf 3539301))) (node (node (lf 56628540137507) (lf 900819985864507432) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972619) (lf 138003608223752) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 101166881308680) (lf 2040053) (lf 2040053)) (node (lf 327691) (lf 909828291207708714) (lf 327691) (lf 327691)))) (node (node (node (lf 1089541) (lf 1008926172358901850) (lf 1089541) (lf 1089541)) (node (lf 1387172460461703188) (lf 1116987273641803820) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029609626) (lf 134700912476192) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 101165002047508) (lf 3293453) (lf 3293453))) (node (node (lf 1695879) (lf 17046683688) (lf 1695879) (lf 1695879)) (node (lf 5033730115) (lf 1116992771199942710) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426148) (lf 138001864130628) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211583) (lf 91264834125846) (lf 3211583) (lf 3211583))) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (node (lf 58829979607107) (lf 1117012562409242714) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 909808493555515400) (lf 15906480301) (lf 15906480301)) (node (lf 3359091) (lf 828753601907441700) (lf 3359091) (lf 3359091))) (node (node (lf 58827831877675) (lf 1026930672914726952) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 134700106694676) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 999903577189629960) (lf 16577781943) (lf 16577781943)) (node (lf 14228185172) (lf 7453367408067613327408) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 882795696851353733) (lf 136348770959466) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 855785096552530086) (lf 1117002666804314164) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1008927827197329612) (lf 1103490771363348516) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326231) (lf 828752501322055700) (lf 3326231) (lf 3326231))) (node (node (lf 5570256915) (lf 13422362676) (lf 5570256915) (lf 5570256915)) (node (lf 42336097181763) (lf 1117012562409111610) (lf 42336097181763) (lf 42336097181763)) (node (lf 65427854647335) (lf 138001460625470) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490121) (lf 107757508788246) (lf 3490121) (lf 3490121))) (node (node (lf 2885984291) (lf 126459138850916) (lf 2885984291) (lf 2885984291)) (node (lf 59928820162635) (lf 138003608412254) (lf 59928820162635) (lf 59928820162635)) (node (lf 1958065) (lf 765696601867108360) (lf 1958065) (lf 1958065)) (node (lf 3441021) (lf 7453340379872779288612) (lf 3441021) (lf 3441021))) (node (node (lf 59926403964941) (lf 1117012562409111592) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308438262509879316) (lf 1130534358286712852) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056411) (lf 6051198665889813790732) (lf 2056411) (lf 2056411)) (node (lf 94560953106443) (lf 7453367415764194721854) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 1138699) (lf 83566373699608) (lf 1138699) (lf 1138699)) (node (lf 1548461) (lf 123152416636980) (lf 1548461) (lf 1548461)) (node (lf 140202833862815) (lf 1130511269750145062) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 891813891221798932) (lf 3227943) (lf 3227943))) (node (node (lf 954846693886673028) (lf 125356540198966) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377182341) (lf 8412670170690432434248) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 1130534361642156102) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 7453277323980437848090) (lf 3359067) (lf 3359067))) (node (node (lf 55528357437477) (lf 1026915279751708712) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062962225558880396) (lf 134701314785288) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 101166075904008) (lf 2007251) (lf 2007251)) (node (lf 123154362793995) (lf 891813892429758502) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 8707709976289488486540) (lf 7527091331768779194412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16577716423) (lf 16442327062) (lf 16577716423) (lf 16577716423)) (node (lf 69826975096895) (lf 891789696731103244) (lf 69826975096895) (lf 69826975096895)) (lf 954857684640038923))))) (node (node (node (node (node (lf 90117) (lf 123154362794036) (lf 90117) (lf 90117)) (node (lf 12819243183) (lf 918828887084318764) (lf 12819243183) (lf 12819243183)) (node (lf 1745049) (lf 1130493676758532122) (lf 1745049) (lf 1745049)) (node (lf 140203773386943) (lf 7305631306099873546252) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1155211) (lf 1116976278524985368) (lf 1155211) (lf 1155211)) (node (lf 174830805049398) (lf 136347495776308) (lf 174830805049398) (lf 174830805049398)) (node (lf 17114587343) (lf 137999850012710) (lf 17114587343) (lf 17114587343)) (node (lf 3195179) (lf 7453340371076686266388) (lf 3195179) (lf 3195179))) (node (node (lf 1252013892092182534) (lf 13422362682) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 8412670172895966150788) (lf 9150611991234194735176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892553) (lf 1130525565817438282) (lf 1892553) (lf 1892553)) (node (lf 3318163) (lf 891797393983979546) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565667) (lf 100059182432296) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 16443179016) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 999889283538255880) (lf 2056419) (lf 2056419)) (node (lf 83571943735320) (lf 7453340380972290916390) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 1597573) (lf 981896878281670732) (lf 1597573) (lf 1597573)) (node (lf 1450157) (lf 9371900847131911159852) (lf 1450157) (lf 1450157)) (node (lf 52232909840411) (lf 1130496975696117792) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 7453277316283856453644) (lf 3383707) (lf 3383707))) (node (node (lf 148439304323078) (lf 12214255656) (lf 148439304323078) (lf 148439304323078)) (node (lf 12685090993) (lf 8412634131997808754742) (lf 12685090993) (lf 12685090993)) (node (lf 6913040483) (lf 1130512369932877872) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 909815090625380374) (lf 3391797) (lf 3391797))) (node (node (lf 1270064574753816586) (lf 139651399532616) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 44535120453641) (lf 1117004865827848268) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742821) (lf 81365337014280) (lf 7315742821) (lf 7315742821)) (node (lf 3359083) (lf 909828290536620064) (lf 3359083) (lf 3359083))) (node (node (lf 819750800901554310) (lf 1144014369366392872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998051014) (lf 1130488178260787212) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 999895880608120840) (lf 8121147447) (lf 8121147447)) (node (lf 1105972) (lf 7453376411968333201450) (lf 1105972) (lf 1105972)))) (node (node (node (lf 1409392645) (lf 1144034161180262490) (lf 1409392645) (lf 1409392645)) (node (lf 30239992635415) (lf 100062672109620) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869909) (lf 1103473179177041956) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 6272586620770541846548) (lf 3260687) (lf 3260687))) (node (node (lf 10805715085) (lf 112161729380396) (lf 10805715085) (lf 10805715085)) (node (lf 6644392003) (lf 1117002666804314170) (lf 6644392003) (lf 6644392003)) (node (lf 15369789637) (lf 111063023444042) (lf 15369789637) (lf 15369789637)) (node (lf 3547567) (lf 909823886718533654) (lf 3547567) (lf 3547567))) (node (node (lf 158336117121048) (lf 123159932829786) (lf 158336117121048) (lf 158336117121048)) (node (lf 113813212455107) (lf 9150621011627589025888) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438291535) (lf 87963077885960) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408249) (lf 828755800930730020) (lf 3408249) (lf 3408249))) (node (node (lf 783720904639398026) (lf 954875276826345512) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698586323) (lf 1103472078591655956) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161204) (lf 909835981346619400) (lf 206716307161204) (lf 206716307161204)) (node (lf 15033491552) (lf 891817192172601406) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 581639) (lf 10200973336) (lf 581639) (lf 581639)) (node (lf 1107989974220161190) (lf 112157300195380) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12913288357932669026382) (lf 134701180911652) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3293467) (lf 828753600833699860) (lf 3293467) (lf 3293467))) (node (node (lf 14161240211) (lf 15301640244) (lf 14161240211) (lf 14161240211)) (node (lf 97926090784102505085681668) (lf 126450951569466) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007367) (lf 107759991914564) (lf 15504007367) (lf 15504007367)) (node (lf 3490125) (lf 6272613645666841002010) (lf 3490125) (lf 3490125))) (node (node (lf 12013838499) (lf 136354877866086) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 81372115009544) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 738678302235164680) (lf 974931) (lf 974931)) (node (lf 3383707) (lf 8191264186018032074788) (lf 3383707) (lf 3383707))) (node (node (lf 11068532857727317475340) (lf 819749693805723692) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916693) (lf 137999715434518) (lf 14295916693) (lf 14295916693)) (node (lf 2056413) (lf 7010429357724455305228) (lf 2056413) (lf 2056413)) (node (lf 123154362794024) (lf 8191264200311683235902) (lf 123154362794024) (lf 123154362794024))))) (node (node (node (node (lf 286727) (lf 136348502523956) (lf 286727) (lf 286727)) (node (lf 16040452267) (lf 1116987273641410604) (lf 16040452267) (lf 16040452267)) (node (lf 2040009) (lf 138001058578458) (lf 2040009) (lf 2040009)) (node (lf 1148555359906676926) (lf 6272631652368769122316) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1155085) (lf 900803493190074392) (lf 1155085) (lf 1155085)) (node (lf 17114325175) (lf 981884780365168694) (lf 17114325175) (lf 17114325175)) (node (lf 53332689952801) (lf 138001058709546) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326251) (lf 7453376399873705295892) (lf 3326251) (lf 3326251))) (node (node (lf 18143619768341) (lf 15301640250) (lf 18143619768341) (lf 18143619768341)) (node (lf 56629748359235) (lf 1144024264971468872) (lf 56629748359235) (lf 56629748359235)) (node (lf 136354878750920) (lf 1130534363252768862) (lf 136354878750920) (lf 136354878750920)) (node (lf 3490145) (lf 7453223284083444187168) (lf 3490145) (lf 3490145))) (node (node (lf 1026915284114751620) (lf 119852807651368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 138001863180296) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 891803990382395400) (lf 1859763) (lf 1859763)) (node (lf 1008889888475185176) (lf 7453376409769309945894) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 1204363) (lf 112157300195339) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 9150593961442522431532) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357895706) (lf 1130507970812559392) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260681) (lf 101164465651724) (lf 3260681) (lf 3260681))) (node (node (lf 1433745) (lf 14227767336) (lf 1433745) (lf 1433745)) (node (lf 104466222612656) (lf 981884781439172662) (lf 104466222612656) (lf 104466222612656)) (node (lf 15504023779) (lf 1130514568956166192) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 101166075904022) (lf 3359031) (lf 3359031))) (node (node (lf 119857371897994) (lf 125358016593996) (lf 119857371897994) (lf 119857371897994)) (node (lf 13490512069) (lf 9371981933915436531796) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 747678904554258440) (lf 7315693613) (lf 7315693613)) (node (lf 3506539) (lf 7305793446681575456800) (lf 3506539) (lf 3506539))) (node (node (lf 8486322024707295297670) (lf 123151745237032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750395977) (lf 1130507969470382092) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114800375) (lf 111063023042568) (lf 17114800375) (lf 17114800375)) (node (lf 12214951990) (lf 891813893100847152) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 4630683653) (lf 1117015862219309152) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578662) (lf 7114014772) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820749) (lf 1103478676735262756) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 828750302298767380) (lf 3195157) (lf 3195157))) (node (node (lf 1204243) (lf 125355869110316) (lf 1204243) (lf 1204243)) (node (lf 15235326147) (lf 1117004865827602490) (lf 15235326147) (lf 15235326147)) (node (lf 15369543845) (lf 134705074077790) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 108863999754262) (lf 3162439) (lf 3162439))) (node (node (lf 15100813471) (lf 136354072559706) (lf 15100813471) (lf 15100813471)) (node (lf 927853687049044106) (lf 137999045009434) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718439) (lf 12348211208) (lf 17114718439) (lf 17114718439)) (node (lf 3506553) (lf 7305703376888051138596) (lf 3506553) (lf 3506553))) (node (node (lf 95668988559498) (lf 1117004865827602472) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728659) (lf 1130507970007253012) (lf 1728659) (lf 1728659)) (node (lf 2039993) (lf 999910174259494920) (lf 2039993) (lf 2039993)) (node (lf 15435874315) (lf 107764488208452) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 40133852209157) (lf 119856968712216) (lf 40133852209157) (lf 40133852209157)) (node (lf 136351858475160) (lf 116555346772020) (lf 136351858475160) (lf 136351858475160)) (node (lf 123710025195727) (lf 1130534359360454692) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 6494019607249497178132) (lf 3277089) (lf 3277089))) (node (node (lf 10182836929063844724740) (lf 17046683700) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 125907840311491) (lf 1144050653250650170) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911015) (lf 1130525565414785092) (lf 16040911015) (lf 16040911015)) (node (lf 3293521) (lf 828753601236353050) (lf 3293521) (lf 3293521))) (node (node (lf 15235080355) (lf 139654620758136) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849541) (lf 137999044263944) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007667) (lf 882793492458504200) (lf 1007667) (lf 1007667)) (node (lf 3539327) (lf 7453250308979743342630) (lf 3539327) (lf 3539327))) (node (node (lf 103915460059277) (lf 981879282806980652) (lf 103915460059277) (lf 103915460059277)) (node (lf 9003002017000365523092) (lf 16443179030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 666609716033650700) (lf 2007229) (lf 2007229)) (node (lf 9329000488) (lf 1071964470836330564) (lf 9329000488) (lf 9329000488))))) (node (node (node (node (lf 286739) (lf 112159514787898) (lf 286739) (lf 286739)) (node (lf 1450033) (lf 8043699245025388494892) (lf 1450033) (lf 1450033)) (node (lf 15101239449) (lf 909811794976522266) (lf 15101239449) (lf 15101239449)) (node (lf 3227907) (lf 738667310071709708) (lf 3227907) (lf 3227907))) (node (node (lf 112709673787525) (lf 83569997725720) (lf 112709673787525) (lf 112709673787525)) (node (lf 140200551833759) (lf 100062672142390) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457250336) (lf 1103492970789290026) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522861) (lf 8191264177221939052564) (lf 3522861) (lf 3522861))) (node (node (lf 101715631349909) (lf 112163608428616) (lf 101715631349909) (lf 101715631349909)) (node (lf 12027736546106405347334) (lf 9150566957436944203852) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076801067) (lf 747674506507681800) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424613) (lf 7453232291282698944544) (lf 3424613) (lf 3424613))) (node (node (lf 1368103) (lf 136347495333928) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 138002265882632) (lf 7449731143) (lf 7449731143)) (node (lf 958565) (lf 792726996127137800) (lf 958565) (lf 958565)) (node (lf 83569997447179) (lf 8191264187117543702566) (lf 83569997447179) (lf 83569997447179)))) (node (node (node (lf 1597587) (lf 1035944471588290644) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 9371972904725949218860) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 909815093511405600) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 882782498147827724) (lf 3195149) (lf 3195149))) (node (node (lf 1695883) (lf 15435874344) (lf 1695883) (lf 1695883)) (node (lf 103366442483872) (lf 8486529194683838267446) (lf 103366442483872) (lf 103366442483872)) (node (lf 1035953273856082082) (lf 1130534360165761072) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391803) (lf 101166210138134) (lf 3391803) (lf 3391803))) (node (node (lf 12819112095) (lf 139651667968076) (lf 12819112095) (lf 12819112095)) (node (lf 58829040083011) (lf 1026940568922259546) (lf 58829040083011) (lf 58829040083011)) (node (lf 1941677) (lf 855765297221763080) (lf 1941677) (lf 1941677)) (node (lf 3309935) (lf 909815091028377632) (lf 3309935) (lf 3309935))) (node (node (lf 26940786647049) (lf 139646432919592) (lf 26940786647049) (lf 26940786647049)) (node (lf 1513262256791076936) (lf 137998105182220) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2089207) (lf 891817184522125320) (lf 2089207) (lf 2089207)) (node (lf 13422911560) (lf 7305766433879904206896) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 11074183301) (lf 1117019160485757030) (lf 11074183301) (lf 11074183301)) (node (lf 105015777091751) (lf 1026930672914726964) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 1103486373316771876) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 6125057704176870785044) (lf 3227927) (lf 3227927))) (node (node (lf 3422740499) (lf 139649520484396) (lf 3422740499) (lf 3422740499)) (node (lf 15235375299) (lf 1026940568519524410) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 1130511271360757822) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 909831583300042774) (lf 3293511) (lf 3293511))) (node (node (lf 1008894837821472912) (lf 15033253984) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1679437) (lf 138001863581764) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 5368889352) (lf 17114718383) (lf 17114718383)) (node (lf 3375485) (lf 909828290805055524) (lf 3375485) (lf 3375485))) (node (node (lf 59926672416811) (lf 1117009263874179112) (lf 59926672416811) (lf 59926672416811)) (node (lf 51132995625029) (lf 134700107169812) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007707) (lf 666609712141336588) (lf 1007707) (lf 1007707)) (node (lf 16643981323) (lf 111063023091786) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 9740205143286557491204) (lf 136349643374616) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11585104751532957909034) (lf 1026940568519524404) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114603743) (lf 134702523793446) (lf 17114603743) (lf 17114603743)) (node (lf 3227941) (lf 792714903646765076) (lf 3227941) (lf 3227941))) (node (node (lf 83572884127876) (lf 116560447045686) (lf 83572884127876) (lf 83572884127876)) (node (lf 125908377247941) (lf 918844282260521032) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526599) (lf 134703462613062) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473749) (lf 7305676349792728727578) (lf 3473749) (lf 3473749))) (node (node (lf 1351717) (lf 918828887084204072) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 137999446966280) (lf 130305886822541) (lf 130305886822541)) (node (lf 111830139851395718072385586) (lf 747687700647411720) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 112159246352395) (lf 792724799251415078) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 6936768500368374268044) (lf 94565113954348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 2023647) (lf 134703462531094) (lf 2023647) (lf 2023647)) (node (lf 1126034063100707004) (lf 765688905285681164) (lf 1126034063100707004) (lf 1126034063100707004)) (node (lf 900814488306286603) (lf 999910174259544138) (lf 900814488306286603) (lf 900814488306286603))))) (node (node (node (node (lf 1106053) (lf 139647305891898) (lf 1106053) (lf 1106053)) (node (lf 20401496104) (lf 9371864818334892130348) (lf 20401496104) (lf 20401496104)) (node (lf 52233044189211) (lf 1130525562596212762) (lf 52233044189211) (lf 52233044189211)) (node (lf 3350935) (lf 7453232280287582666764) (lf 3350935) (lf 3350935))) (node (node (lf 7527046280383705464964) (lf 1116976278525526040) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819341473) (lf 8412616117599299239990) (lf 12819341473) (lf 12819341473)) (node (lf 15101321377) (lf 1130534359763107882) (lf 15101321377) (lf 15101321377)) (node (lf 3260721) (lf 84667764260886) (lf 3260721) (lf 3260721))) (node (node (lf 101165808427156) (lf 125357748158536) (lf 101165808427156) (lf 101165808427156)) (node (lf 8486430125394151096454) (lf 9150611993433217990732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261609002) (lf 882782497342062600) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359079) (lf 7453277327278972731424) (lf 3359079) (lf 3359079))) (node (node (lf 10846928731713944436742) (lf 981884780365135912) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 16040714443) (lf 138004682096648) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 882802288551657480) (lf 2007269) (lf 2007269)) (node (lf 1138728) (lf 101166478917674) (lf 1138728) (lf 1138728)))) (node (node (node (lf 872488965) (lf 1008926172627337306) (lf 872488965) (lf 872488965)) (node (lf 11363716796102272647188) (lf 1144008871808679980) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224362949183415074970) (lf 137999447359520) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326221) (lf 891794094777614356) (lf 3326221) (lf 3326221))) (node (node (lf 1433759) (lf 11543150636) (lf 1433759) (lf 1433759)) (node (lf 5033746499) (lf 1144014369366818870) (lf 5033746499) (lf 5033746499)) (node (lf 13134568224772871192612) (lf 134703463465030) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244351) (lf 792726996127137814) (lf 3244351) (lf 3244351))) (node (node (lf 14966841503) (lf 126458065109076) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 1144034160576118874) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 81369229328392) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 7305658340891777351716) (lf 3391859) (lf 3391859))) (node (node (lf 10994520700901422022666) (lf 1035937872303685672) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5704933443) (lf 137998641578004) (lf 5704933443) (lf 5704933443)) (node (lf 2023607) (lf 909834881834975240) (lf 2023607) (lf 2023607)) (node (lf 14227767307) (lf 882802289357127728) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 1105927) (lf 139646433312779) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925158) (lf 1144024264971190324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1130512369127571492) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 7305649324896429572116) (lf 3162395) (lf 3162395))) (node (node (lf 10403094675) (lf 13690830900) (lf 10403094675) (lf 10403094675)) (node (lf 46734412161093) (lf 1144034160575987770) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219142) (lf 1130525565012131902) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3195211) (lf 909835981346619414) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 15301689444) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 134699569741832) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941681) (lf 101165404733448) (lf 1941681) (lf 1941681)) (node (lf 3473789) (lf 7305793448880598712356) (lf 3473789) (lf 3473789))) (node (node (lf 26941055082509) (lf 1026943867054456872) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308434414017740820) (lf 137999044263958) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007725) (lf 6124985642184786214924) (lf 1007725) (lf 1007725)) (node (lf 9060122664) (lf 882809985938522174) (lf 9060122664) (lf 9060122664)))) (node (node (node (lf 106507) (lf 819738698689347608) (lf 106507) (lf 106507)) (node (lf 1564735) (lf 1035953265466703924) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 1103490771497566246) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 909828289731313684) (lf 3260711) (lf 3260711))) (node (node (lf 116558232961156) (lf 126456051843126) (lf 116558232961156) (lf 116558232961156)) (node (lf 8412670172896167502018) (lf 9150539933640156676168) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870067985174806694) (lf 111058526797898) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391835) (lf 909828290133966874) (lf 3391835) (lf 3391835))) (node (node (lf 55528894308389) (lf 1035922479140667432) (lf 55528894308389) (lf 55528894308389)) (node (lf 1062970472097464460) (lf 137999849668616) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007219) (lf 882795691481792520) (lf 2007219) (lf 2007219)) (node (lf 126452897726475) (lf 909828290939273254) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 8707709974640019669132) (lf 7822239236948668891180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135254830104774) (lf 16844980246) (lf 135254830104774) (lf 135254830104774)) (node (lf 69826438225983) (lf 909804095509020684) (lf 69826438225983) (lf 69826438225983)) (lf 1026915279751708683))))) (node (node (node (node (node (lf 155653) (lf 125351036878859) (lf 155653) (lf 155653)) (node (lf 16040468655) (lf 981879282807029804) (lf 16040468655) (lf 16040468655)) (node (lf 1843401) (lf 1130494776270176282) (lf 1843401) (lf 1843401)) (node (lf 1148555360443678942) (lf 7453205258689818394636) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1269899) (lf 1143997876691861528) (lf 1269899) (lf 1269899)) (node (lf 1432213954964701238) (lf 139646433312820) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 17114587295) (lf 1130525563401519142) (lf 17114587295) (lf 17114587295)) (node (lf 3244331) (lf 7305793440084505690132) (lf 3244331) (lf 3244331))) (node (node (lf 1252030384833748998) (lf 14227767354) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 8412670172896167501956) (lf 1035937872572366920) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2040037) (lf 1130534361910591562) (lf 2040037) (lf 2040037)) (node (lf 3342687) (lf 909811792493494298) (lf 3342687) (lf 3342687))) (node (node (lf 125905692565637) (lf 3892740136) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 16845832200) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 765703198936973320) (lf 2056403) (lf 2056403)) (node (lf 918817895927611416) (lf 7305793449980110340134) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 1204359) (lf 1008918476045942860) (lf 1204359) (lf 1204359)) (node (lf 11879686289) (lf 8412697176895033917484) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 1130500274231050272) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 882806691430170636) (lf 3178761) (lf 3178761))) (node (node (lf 1187979) (lf 475176) (lf 1187979) (lf 1187979)) (node (lf 12685090977) (lf 918834386655871030) (lf 12685090977) (lf 12685090977)) (node (lf 7181475939) (lf 909823889604427824) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 87966299193366) (lf 3424565) (lf 3424565))) (node (node (lf 1270064576834265098) (lf 116561923440716) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 44535120437257) (lf 1144026463994724428) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742797) (lf 693635708220506120) (lf 7315742797) (lf 7315742797)) (node (lf 3391851) (lf 101165807829024) (lf 3391851) (lf 3391851))) (node (node (lf 1035923583015338118) (lf 109955995090984) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523156041) (lf 1130493675819008012) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800679) (lf 104465953177608) (lf 8523800679) (lf 8523800679)) (node (lf 425995) (lf 909820588586516522) (lf 425995) (lf 425995)))) (node (node (node (lf 2483134469) (lf 1144034161448697946) (lf 2483134469) (lf 2483134469)) (node (lf 34638307581975) (lf 1116992771199516724) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869901) (lf 1130494776941264932) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 7453178241490100633620) (lf 3293455) (lf 3293455))) (node (node (lf 11879456909) (lf 116559775957036) (lf 11879456909) (lf 11879456909)) (node (lf 13356277955) (lf 954875276826345530) (lf 13356277955) (lf 13356277955)) (node (lf 15369789605) (lf 138002266783818) (lf 15369789605) (lf 15369789605)) (node (lf 3178821) (lf 96762392346646) (lf 3178821) (lf 3178821))) (node (node (lf 19328139297) (lf 125358956118106) (lf 19328139297) (lf 19328139297)) (node (lf 120410416455883) (lf 1117015860944126048) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648378493627318350) (lf 90162369576968) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3424633) (lf 7010528450110397169700) (lf 3424633) (lf 3424633))) (node (node (lf 783720904639398026) (lf 981896874993221672) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 1130496974890811412) (lf 14295916739) (lf 14295916739)) (node (lf 25233924212) (lf 108857020432392) (lf 25233924212) (lf 25233924212)) (node (lf 15033524320) (lf 909831590682116158) (lf 15033524320) (lf 15033524320)))) (node (node (node (lf 1368199) (lf 10201022488) (lf 1368199) (lf 1368199)) (node (lf 12416639129) (lf 1117004865827602484) (lf 12416639129) (lf 12416639129)) (node (lf 1576329145255452750) (lf 137999715794980) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3178785) (lf 7305658332095684329492) (lf 3178785) (lf 3178785))) (node (node (lf 945853788618653843) (lf 15435874356) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 97926681079912863791333380) (lf 1144040757645852730) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007335) (lf 134703328395332) (lf 15504007335) (lf 15504007335)) (node (lf 3178833) (lf 7453205266386399789082) (lf 3178833) (lf 3178833))) (node (node (lf 15235063971) (lf 139653412798566) (lf 15235063971) (lf 15235063971)) (node (lf 100344827939109294114947140) (lf 137998641561608) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974899) (lf 747685501624123400) (lf 974899) (lf 974899)) (node (lf 3408255) (lf 8781559996377811468324) (lf 3408255) (lf 3408255))) (node (node (lf 97318390292645) (lf 94561892728876) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832804037) (lf 137999849668630) (lf 14832804037) (lf 14832804037)) (node (lf 2056381) (lf 7231790286609372577804) (lf 2056381) (lf 2056381)) (node (lf 125351036780555) (lf 8191246189211708604484) (lf 125351036780555) (lf 125351036780555))))) (node (node (node (node (lf 155659) (lf 139646432870411) (lf 155659) (lf 155659)) (node (lf 12819226791) (lf 9150485875051465343020) (lf 12819226791) (lf 12819226791)) (node (lf 1646745) (lf 1130507970409906202) (lf 1646745) (lf 1646745)) (node (lf 3162371) (lf 6493992581253686394892) (lf 3162371) (lf 3162371))) (node (node (lf 1206988890263601156) (lf 1026904284635496472) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 17114325167) (lf 1008906378532044854) (lf 17114325167) (lf 17114325167)) (node (lf 53332555735073) (lf 1130507971483648042) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375405) (lf 891794095449096212) (lf 3375405) (lf 3375405))) (node (node (lf 13745439023113) (lf 868410) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027628456416746422278) (lf 954875278302806092) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030211084363) (lf 666609712007053320) (lf 61030211084363) (lf 61030211084363)) (node (lf 3514795) (lf 738678305187987488) (lf 3514795) (lf 3514795))) (node (node (lf 125355399856260) (lf 123151745187880) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 134703462531080) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 909818389160312840) (lf 1728691) (lf 1728691)) (node (lf 1026904286984699928) (lf 891803991053746214) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 1335435) (lf 112159515033676) (lf 1335435) (lf 1335435)) (node (lf 3959857203) (lf 8486529189186280128556) (lf 3959857203) (lf 3959857203)) (node (lf 104576584816600607743361050) (lf 1103489671583268896) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 7453340366678639755276) (lf 3293449) (lf 3293449))) (node (node (lf 1695889) (lf 14630469672) (lf 1695889) (lf 1695889)) (node (lf 104466222612640) (lf 1008906379203444790) (lf 104466222612640) (lf 104466222612640)) (node (lf 15369789635) (lf 134701986218032) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 891802890870751254) (lf 3424567) (lf 3424567))) (node (node (lf 119857170497674) (lf 126457528238156) (lf 119857170497674) (lf 119857170497674)) (node (lf 1646791) (lf 1117009263874359380) (lf 1646791) (lf 1646791)) (node (lf 7315497005) (lf 765693303332175880) (lf 7315497005) (lf 7315497005)) (node (lf 3539307) (lf 882793493264105504) (lf 3539307) (lf 3539307))) (node (node (lf 26940786663461) (lf 125351036928040) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396644407632502292552) (lf 1103490769752735756) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2040055) (lf 12348686344) (lf 2040055) (lf 2040055)) (node (lf 475147) (lf 909828291610361904) (lf 475147) (lf 475147)))) (node (node (node (lf 10000375941) (lf 1144037459715145824) (lf 10000375941) (lf 10000375941)) (node (lf 11437512780695877238806) (lf 136347495383092) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 1130500274499485732) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 7305631310497920057364) (lf 3227925) (lf 3227925))) (node (node (lf 1543675923) (lf 126455380754476) (lf 1543675923) (lf 1543675923)) (node (lf 13624729795) (lf 116555346772026) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 138003608961118) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 111063023042582) (lf 3211591) (lf 3211591))) (node (node (lf 10805780625) (lf 139652607492186) (lf 10805780625) (lf 10805780625)) (node (lf 981897982156300426) (lf 137999716098084) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040911055) (lf 107756703105032) (lf 16040911055) (lf 16040911055)) (node (lf 3539321) (lf 7453277329477995986980) (lf 3539321) (lf 3539321))) (node (node (lf 1417261) (lf 1008922871206674472) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 1130512368053829652) (lf 14698569923) (lf 14698569923)) (node (lf 2056315) (lf 1071967769371164680) (lf 2056315) (lf 2056315)) (node (lf 868363) (lf 909835988728627270) (lf 868363) (lf 868363)))) (node (node (node (lf 40134925950981) (lf 125354526933016) (lf 40134925950981) (lf 40134925950981)) (node (lf 34638576115755) (lf 1117009263874179124) (lf 34638576115755) (lf 34638576115755)) (node (lf 140202833862875) (lf 1130496976098770982) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326241) (lf 7453250299084138692628) (lf 3326241) (lf 3326241))) (node (node (lf 10182981044251920580612) (lf 12214288438) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125908377182403) (lf 7822338331533634011208) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781959) (lf 1130534361507938372) (lf 16577781959) (lf 16577781959)) (node (lf 3342673) (lf 7453232287984164061210) (lf 3342673) (lf 3342673))) (node (node (lf 12013887651) (lf 94561490010152) (lf 12013887651) (lf 12013887651)) (node (lf 130305886871749) (lf 87968782221320) (lf 130305886871749) (lf 130305886871749)) (node (lf 811091) (lf 891800691847462920) (lf 811091) (lf 811091)) (node (lf 83571943604235) (lf 828759099599880230) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 97318390243469) (lf 1008900880973856812) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827027) (lf 16845832214) (lf 1827027) (lf 1827027)) (node (lf 1941725) (lf 8191020978444014092300) (lf 1941725) (lf 1941725)) (node (lf 136348502523944) (lf 909835981749305414) (lf 136348502523944) (lf 136348502523944))))) (node (node (node (node (lf 548883) (lf 119856096297018) (lf 548883) (lf 548883)) (node (lf 167129056116776) (lf 8412634126500250615852) (lf 167129056116776) (lf 167129056116776)) (node (lf 15101141145) (lf 909811795379175450) (lf 15101141145) (lf 15101141145)) (node (lf 3252619) (lf 8781388846397831544844) (lf 3252619) (lf 3252619))) (node (node (lf 112711552868493) (lf 9150485864056349065240) (lf 112711552868493) (lf 112711552868493)) (node (lf 1144019320927797406) (lf 1116992771199549494) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1585320401323032608) (lf 1130514568553513002) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178801) (lf 999880487445594132) (lf 3178801) (lf 3178801))) (node (node (lf 10805780629) (lf 116561655005256) (lf 10805780629) (lf 10805780629)) (node (lf 12027736546106338197510) (lf 9371927886321861476428) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 765688905285599240) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457381) (lf 747685504442744864) (lf 3457381) (lf 3457381))) (node (node (lf 30239321546787) (lf 139646432870440) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449862223) (lf 16442327048) (lf 7449862223) (lf 7449862223)) (node (lf 958549) (lf 909820588183601160) (lf 958549) (lf 958549)) (node (lf 1116976279532273688) (lf 828759099868315690) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1597603) (lf 116555346771979) (lf 1597603) (lf 1597603)) (node (lf 100067571941522) (lf 9150620983040286703660) (lf 100067571941522) (lf 100067571941522)) (node (lf 9224371956933029675210) (lf 909815093914058784) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 891789697402585100) (lf 3244301) (lf 3244301))) (node (node (lf 1302663) (lf 868392) (lf 1302663) (lf 1302663)) (node (lf 1597507) (lf 9371972910223507357750) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 134702926594110) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 891803990382395414) (lf 3440955) (lf 3440955))) (node (node (lf 14966595743) (lf 119860995244116) (lf 14966595743) (lf 14966595743)) (node (lf 58829979623499) (lf 9371972930014716657754) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 882786895388639240) (lf 15906676941) (lf 15906676941)) (node (lf 3342703) (lf 8191264183819008819232) (lf 3342703) (lf 3342703))) (node (node (lf 1333091880732508196) (lf 918844280247222312) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1513262256791060552) (lf 1130525561656688652) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114783927) (lf 909831583300042760) (lf 17114783927) (lf 17114783927)) (node (lf 13691314252) (lf 7453340386469849055280) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 13221666949) (lf 1117019160754192486) (lf 13221666949) (lf 13221666949)) (node (lf 135802505339063) (lf 1035937872303685684) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305037) (lf 1130507971080994852) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 6272631656766815633428) (lf 3277079) (lf 3277079))) (node (node (lf 5570224147) (lf 12214255668) (lf 5570224147) (lf 5570224147)) (node (lf 8338874188302428700867) (lf 1035947767908483130) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65428391780391) (lf 1130512370872401982) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342663) (lf 891820483057057814) (lf 3342663) (lf 3342663))) (node (node (lf 1335331) (lf 136354475212896) (lf 1335331) (lf 1335331)) (node (lf 44535388921925) (lf 138001997799494) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452495) (lf 122052099096584) (lf 140203773452495) (lf 140203773452495)) (node (lf 3391869) (lf 101166076264484) (lf 3391869) (lf 3391869))) (node (node (lf 24741897609229) (lf 1144030862041055272) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995624981) (lf 81372115501076) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007675) (lf 5682263784414951669772) (lf 1007675) (lf 1007675)) (node (lf 16644137080) (lf 1071967774337515594) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 9740205152082650513412) (lf 139648178307096) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11585104751532957909018) (lf 119853881704500) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321375) (lf 138001058676774) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 855785094202769428) (lf 3162407) (lf 3162407))) (node (node (lf 954846693886673028) (lf 119858981978166) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 117111747289221) (lf 9150503904843137646664) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 138001997496390) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490133) (lf 7453250302382673575962) (lf 3490133) (lf 3490133))) (node (node (lf 29139809902627) (lf 981879282806915112) (lf 29139809902627) (lf 29139809902627)) (node (lf 1062970472097464516) (lf 134701180551176) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023669) (lf 765702099425329160) (lf 2023669) (lf 2023669)) (node (lf 116557292929035) (lf 855785095410728998) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 8707709976289488486564) (lf 1116987273641361452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 2023623) (lf 138001997414422) (lf 2023623) (lf 2023623)) (node (lf 2089087) (lf 792710503452557324) (lf 2089087) (lf 2089087)) (lf 918828887084204043)))) (node (node (node (node (lf 1138821) (lf 918844284206678088) (lf 1138821) (lf 1138821)) (node (lf 11879702701) (lf 8486457131592242069548) (lf 11879702701) (lf 11879702701)) (node (lf 51133398212635) (lf 1130534358689366042) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 747674509326467084) (lf 3449251) (lf 3449251))) (node (node (lf 918828891648401546) (lf 1143997876692402200) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819308721) (lf 8486403093894271664182) (lf 12819308721) (lf 12819308721)) (node (lf 15101304993) (lf 138001058758704) (lf 15101304993) (lf 15101304993)) (node (lf 3309873) (lf 792721498568917014) (lf 3309873) (lf 3309873))) (node (node (lf 1269787) (lf 126457259802696) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 9371972922318135263308) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261412394) (lf 909804095508938760) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3408231) (lf 792721500716531744) (lf 3408231) (lf 3408231))) (node (node (lf 10847144904496058220550) (lf 1026920777309929512) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14966972615) (lf 1103463281961631756) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 891809487940616200) (lf 2007253) (lf 2007253)) (node (lf 11543830572) (lf 7453340383171314171946) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 1409359877) (lf 1035947770123173978) (lf 1409359877) (lf 1409359877)) (node (lf 1387172460461588500) (lf 9372062976718496792620) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224371956382669815962) (lf 1130525562998865952) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162383) (lf 909808493555531796) (lf 3162383) (lf 3162383))) (node (node (lf 1695903) (lf 100067101294636) (lf 1695903) (lf 1695903)) (node (lf 5570617411) (lf 981894675969933370) (lf 5570617411) (lf 5570617411)) (node (lf 13134604253569890156580) (lf 138001998348358) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3277119) (lf 909820588183601174) (lf 3277119) (lf 3277119))) (node (node (lf 999903581619609754) (lf 14227947604) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 99740291179273090748661770) (lf 1026943867457142880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 999880487445102600) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424627) (lf 7453232293481722200100) (lf 3424627) (lf 3424627))) (node (node (lf 10994736873683535806474) (lf 109958276907048) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5704933395) (lf 1130488178797658132) (lf 5704933395) (lf 5704933395)) (node (lf 2039929) (lf 107757508788232) (lf 2039929) (lf 2039929)) (node (lf 14228217940) (lf 7453376415266868084784) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 73735) (lf 1144050654123114616) (lf 73735) (lf 73735)) (node (lf 1107989974287311026) (lf 981896874993221684) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 69825498701915) (lf 909817292534661156) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 7453223277486374420500) (lf 3195163) (lf 3195163))) (node (node (lf 12013707411) (lf 14227767348) (lf 12013707411) (lf 12013707411)) (node (lf 55530505183301) (lf 1144037459110920250) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219110) (lf 1130534361105285182) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342667) (lf 108857020432406) (lf 3342667) (lf 3342667))) (node (node (lf 3422904355) (lf 136354743648356) (lf 3422904355) (lf 3422904355)) (node (lf 42336231399437) (lf 137998104625160) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973843120) (lf 882790193923571720) (lf 15973843120) (lf 15973843120)) (node (lf 3506557) (lf 882795692287361060) (lf 3506557) (lf 3506557))) (node (node (lf 59926672416805) (lf 1117015860944044072) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726246480931749908) (lf 134700912082966) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 6272559594774731063308) (lf 893021) (lf 893021)) (node (lf 100059182333963) (lf 7453376422963449479230) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 221195) (lf 83566776352792) (lf 221195) (lf 221195)) (node (lf 69823216705591) (lf 1117018059967332404) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587355) (lf 1130512369261789222) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 101165002522644) (lf 3309863) (lf 3309863))) (node (node (lf 116558434312324) (lf 12214681654) (lf 116558434312324) (lf 116558434312324)) (node (lf 7822338331541218279556) (lf 9371927884122838220872) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 134703731048522) (lf 1892581) (lf 1892581)) (node (lf 3440987) (lf 7453340374375221149722) (lf 3440987) (lf 3440987))) (node (node (lf 29140078338053) (lf 94565113888808) (lf 29140078338053) (lf 29140078338053)) (node (lf 8707854107422429315212) (lf 138000118136840) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 891802890870751240) (lf 2056439) (lf 2056439)) (node (lf 10201653272) (lf 101166210482214) (lf 10201653272) (lf 10201653272))) (node (node (lf 8707709976289488437388) (lf 8412535047308448284716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1843413) (lf 138003608223766) (lf 1843413) (lf 1843413)) (node (lf 14093884496544902529118) (lf 76971182833676) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 94565113888779))))) (node (node (node (node (node (lf 286725) (lf 125353654517812) (lf 286725) (lf 286725)) (node (lf 11745452199) (lf 1026915279751823404) (lf 11745452199) (lf 11745452199)) (node (lf 2040033) (lf 1130496975293464602) (lf 2040033) (lf 2040033)) (node (lf 1148555360443678910) (lf 720652911562194956) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1400971) (lf 774702702281457688) (lf 1400971) (lf 1400971)) (node (lf 12819292335) (lf 900819985864540214) (lf 12819292335) (lf 12819292335)) (node (lf 9371954918371161129118) (lf 1130534359494672422) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260715) (lf 7453367392674450538516) (lf 3260715) (lf 3260715))) (node (node (lf 1252030384766599174) (lf 14630469690) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1630279) (lf 9371981927318366765128) (lf 1630279) (lf 1630279)) (node (lf 1876169) (lf 138003608223824) (lf 1876169) (lf 1876169)) (node (lf 3408225) (lf 828752502127362080) (lf 3408225) (lf 3408225))) (node (node (lf 94569074278532) (lf 109955995041832) (lf 94569074278532) (lf 94569074278532)) (node (lf 6376005711) (lf 138001460477960) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 101166210138120) (lf 2056371) (lf 2056371)) (node (lf 954846692946640920) (lf 7453367402570055188518) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1335431) (lf 1026932874287022156) (lf 1335431) (lf 1335431)) (node (lf 1450129) (lf 981879283881033772) (lf 1450129) (lf 1450129)) (node (lf 104576584825608357357961290) (lf 134702523744288) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 891813890684928012) (lf 3211529) (lf 3211529))) (node (node (lf 1187975) (lf 13422362664) (lf 1187975) (lf 1187975)) (node (lf 12685025441) (lf 9150503894947532996662) (lf 12685025441) (lf 12685025441)) (node (lf 7181492323) (lf 1103492971191943216) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 765702099425329174) (lf 3473717) (lf 3473717))) (node (node (lf 10404369013426299748362) (lf 119860458373196) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1477224663142137864) (lf 9372062994310682837068) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7315742765) (lf 720657306387382280) (lf 7315742765) (lf 7315742765)) (node (lf 3441003) (lf 999900283084193824) (lf 3441003) (lf 3441003))) (node (node (lf 1035927981061849222) (lf 112155286781992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750412365) (lf 1130494775330652172) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800631) (lf 107764488110088) (lf 8523800631) (lf 8523800631)) (node (lf 1138740) (lf 8191264189316566958122) (lf 1138740) (lf 1138740)))) (node (node (node (lf 4630618117) (lf 1035951068658057312) (lf 4630618117) (lf 4630618117)) (node (lf 65425170161703) (lf 1144014369366392884) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321749) (lf 1103475378200330276) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 693635711844433940) (lf 3326223) (lf 3326223))) (node (node (lf 11879587985) (lf 119858310889516) (lf 11879587985) (lf 11879587985)) (node (lf 13624713411) (lf 1026932871938015290) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 16443179088) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195205) (lf 104465953177622) (lf 3195205) (lf 3195205))) (node (node (lf 158336117121048) (lf 126458467762266) (lf 158336117121048) (lf 158336117121048)) (node (lf 981897982156300482) (lf 1117018059967381604) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1648386740300103758) (lf 91262015422472) (lf 1648386740300103758) (lf 1648386740300103758)) (node (lf 3449251) (lf 7453250307880231714852) (lf 3449251) (lf 3449251))) (node (node (lf 95669055742090) (lf 1026932871938015272) (lf 95669055742090) (lf 95669055742090)) (node (lf 1794259) (lf 101165002874900) (lf 1794259) (lf 1794259)) (node (lf 2040055) (lf 999907975236206600) (lf 2040055) (lf 2040055)) (node (lf 15301927012) (lf 891820490707484740) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 1630343) (lf 109961363914776) (lf 1630343) (lf 1630343)) (node (lf 16711622839) (lf 1026937269984591924) (lf 16711622839) (lf 16711622839)) (node (lf 1576329145188302926) (lf 1130525563267301412) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3211553) (lf 7453232284685629177876) (lf 3211553) (lf 3211553))) (node (node (lf 1220629) (lf 868404) (lf 1220629) (lf 1220629)) (node (lf 125907571876035) (lf 136347495776314) (lf 125907571876035) (lf 125907571876035)) (node (lf 16577847527) (lf 107760394567748) (lf 16577847527) (lf 16577847527)) (node (lf 3211601) (lf 6272631660065350516762) (lf 3211601) (lf 3211601))) (node (node (lf 11476983971) (lf 16643981418) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939107644646129676) (lf 16441851912) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007715) (lf 792721498568917000) (lf 1007715) (lf 1007715)) (node (lf 3441023) (lf 828755801064947750) (lf 3441023) (lf 3441023))) (node (node (lf 97318390292621) (lf 900814488306352172) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832803989) (lf 138000118136854) (lf 14832803989) (lf 14832803989)) (node (lf 2007277) (lf 7305577262904345001996) (lf 2007277) (lf 2007277)) (node (lf 126450682626059) (lf 909834882237677636) (lf 126450682626059) (lf 126450682626059))))) (node (node (node (node (lf 286731) (lf 1008906381149601846) (lf 286731) (lf 286731)) (node (lf 16040452263) (lf 9371846803936382615596) (lf 16040452263) (lf 16040452263)) (node (lf 2039961) (lf 1130511268944838682) (lf 2039961) (lf 2039961)) (node (lf 3187075) (lf 7305649320498383061004) (lf 3187075) (lf 3187075))) (node (node (lf 1207006482449645572) (lf 83569997676568) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 17114325151) (lf 1026920777309962294) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 1130511270018580522) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440941) (lf 8191246162823429537812) (lf 3440941) (lf 3440941))) (node (node (lf 18143619768329) (lf 16643981370) (lf 18143619768329) (lf 18143619768329)) (node (lf 98531217785703672605851654) (lf 9150539935839179931724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084331) (lf 720652908340805640) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375461) (lf 828753601639006240) (lf 3375461) (lf 3375461))) (node (node (lf 1026915284114751620) (lf 125351036878888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 138001997414408) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 91264834125832) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1035911486239457304) (lf 8191246172719034187814) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1597579) (lf 1117004867103031372) (lf 1597579) (lf 1597579)) (node (lf 3959873587) (lf 1026915280154820652) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350171) (lf 1103490771094913056) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 7305793435686459179020) (lf 3326217) (lf 3326217))) (node (node (lf 1302667) (lf 15033172008) (lf 1302667) (lf 1302667)) (node (lf 104466222547104) (lf 9150593966940080570422) (lf 104466222547104) (lf 104466222547104)) (node (lf 15369789603) (lf 138000521101360) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 909817289648668694) (lf 3522871) (lf 3522871))) (node (node (lf 981871590588432522) (lf 13691076684) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1646789) (lf 9372062998708729348180) (lf 1646789) (lf 1646789)) (node (lf 1941733) (lf 792714901499052040) (lf 1941733) (lf 1941733)) (node (lf 3244399) (lf 7453376406470775062560) (lf 3244399) (lf 3244399))) (node (node (lf 22542605918217) (lf 7114014760) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513254010252525640) (lf 1130512367516958732) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16712130743) (lf 122058139484168) (lf 16712130743) (lf 16712130743)) (node (lf 1138746) (lf 101166881570864) (lf 1138746) (lf 1138746)))) (node (node (node (lf 11074117765) (lf 125351439925259) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091763) (lf 918844280247222324) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853205) (lf 134702523777060) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 7453205263087864905748) (lf 3162391) (lf 3162391))) (node (node (lf 1812111379) (lf 11543593004) (lf 1812111379) (lf 1812111379)) (node (lf 14161600707) (lf 1144030862041055290) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 134706147819630) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 12348686358) (lf 3227975) (lf 3227975))) (node (node (lf 15100813465) (lf 125359358771296) (lf 15100813465) (lf 15100813465)) (node (lf 981896882577490058) (lf 138000521404464) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040911023) (lf 108856348950536) (lf 16040911023) (lf 16040911023)) (node (lf 3187075) (lf 792723699739787300) (lf 3187075) (lf 3187075))) (node (node (lf 26941055131685) (lf 1026937269984591912) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 1130514567077117972) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 122052099571720) (lf 1040507) (lf 1040507)) (node (lf 1138794) (lf 108863999836230) (lf 1138794) (lf 1138794)))) (node (node (node (lf 40134926082057) (lf 126454038577176) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638576050203) (lf 1144030862041055284) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 1103478676869480486) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178789) (lf 828759098391920660) (lf 3178789) (lf 3178789))) (node (node (lf 117108257235091) (lf 109963377180726) (lf 117108257235091) (lf 117108257235091)) (node (lf 125907840344261) (lf 8265060189303468556360) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 1103492972668338246) (lf 16577781927) (lf 16577781927)) (node (lf 3391829) (lf 6494019610548032061466) (lf 3391829) (lf 3391829))) (node (node (lf 15235113123) (lf 819749693805658152) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 134700912082952) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 909815090625380360) (lf 811059) (lf 811059)) (node (lf 9060024331) (lf 7305703377987562766374) (lf 9060024331) (lf 9060024331))) (node (node (lf 130304007577741) (lf 1026915279751774252) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728711) (lf 138001460477974) (lf 1728711) (lf 1728711)) (node (lf 1941693) (lf 8781316788803793485836) (lf 1941693) (lf 1941693)) (node (lf 136348770959400) (lf 8191264204709729747014) (lf 136348770959400) (lf 136348770959400))))) (node (node (node (node (lf 548899) (lf 7114014727) (lf 548899) (lf 548899)) (node (lf 167129056116776) (lf 918828889097732140) (lf 167129056116776) (lf 167129056116776)) (node (lf 1117015867118911640) (lf 1130514567479771162) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3285391) (lf 828753600296828940) (lf 3285391) (lf 3285391))) (node (node (lf 774698310208405636) (lf 981868288764755992) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819341497) (lf 1144014369366425654) (lf 12819341497) (lf 12819341497)) (node (lf 15101321437) (lf 138000118448170) (lf 15101321437) (lf 15101321437)) (node (lf 3211569) (lf 765696601867108374) (lf 3211569) (lf 3211569))) (node (node (lf 12416393365) (lf 119860189937736) (lf 12416393365) (lf 12416393365)) (node (lf 15503777987) (lf 9150593979034708475980) (lf 15503777987) (lf 15503777987)) (node (lf 58830516477995) (lf 792710503452475400) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506533) (lf 7453250305681208459296) (lf 3506533) (lf 3506533))) (node (node (lf 56628540153895) (lf 100059450884136) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198023) (lf 16844980232) (lf 13893198023) (lf 13893198023)) (node (lf 958517) (lf 93463857414152) (lf 958517) (lf 958517)) (node (lf 1143997877296545816) (lf 7453277332776530870314) (lf 1143997877296545816) (lf 1143997877296545816)))) (node (node (node (lf 7158066364012550996100) (lf 1117009264881107028) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1387172460461703204) (lf 9371981911925203976236) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224371956933029675162) (lf 1130514567882424352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 792714901499068436) (lf 3260685) (lf 3260685))) (node (node (lf 1433735) (lf 16643981352) (lf 1433735) (lf 1433735)) (node (lf 4765294659) (lf 9371981917422762115126) (lf 4765294659) (lf 4765294659)) (node (lf 13134604257418382426180) (lf 138001461477438) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522875) (lf 909818389160312854) (lf 3522875) (lf 3522875))) (node (node (lf 12819095707) (lf 123159530176596) (lf 12819095707) (lf 12819095707)) (node (lf 58829979639883) (lf 1035947768177016922) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 891794094777597960) (lf 15906676909) (lf 15906676909)) (node (lf 3482023) (lf 6272640672762163413028) (lf 3482023) (lf 3482023))) (node (node (lf 1400875) (lf 954873077803057192) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1130534357749841932) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 104458973855752) (lf 2023655) (lf 2023655)) (node (lf 13691347020) (lf 7305793455477668479024) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 13221798021) (lf 1144040757645852683) (lf 13221798021) (lf 13221798021)) (node (lf 135802102669479) (lf 109958276907060) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804045) (lf 1103489671851704356) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 6493992585651732906004) (lf 3293463) (lf 3293463))) (node (node (lf 3422773267) (lf 475188) (lf 3422773267) (lf 3422773267)) (node (lf 1613893) (lf 119853881704506) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1130514569895690302) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 909834881834975254) (lf 3457353) (lf 3457353))) (node (node (lf 2617548835) (lf 139653010145376) (lf 2617548835) (lf 2617548835)) (node (lf 51132727140427) (lf 138002266234954) (lf 51132727140427) (lf 51132727140427)) (node (lf 1144045712428351662) (lf 720660604922314760) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3416479) (lf 7305766427282834440228) (lf 3416479) (lf 3416479))) (node (node (lf 59926403964965) (lf 119853881704488) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509879364) (lf 137998642053140) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2089211) (lf 5903624713299868942348) (lf 2089211) (lf 2089211)) (node (lf 17046790270) (lf 7305793463174249873470) (lf 17046790270) (lf 17046790270)))) (node (node (node (lf 9740205152083657170950) (lf 774702701744554008) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11585104749883086422042) (lf 1026943867054456884) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202833862863) (lf 1130507971215212582) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 882806691967041556) (lf 3211559) (lf 3211559))) (node (node (lf 116558434312338) (lf 123157516910646) (lf 116558434312338) (lf 116558434312338)) (node (lf 125907840311429) (lf 9371864833728054919240) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 1130525565549002822) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 765696604417376282) (lf 3539285) (lf 3539285))) (node (node (lf 29140078370853) (lf 1008900880973791272) (lf 29140078370853) (lf 29140078370853)) (node (lf 990904631520952460) (lf 137999715434504) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 792723697592205320) (lf 2007267) (lf 2007267)) (node (lf 119855827861515) (lf 882806693175001126) (lf 119855827861515) (lf 119855827861515))) (node (node (lf 8707655931444491223180) (lf 1144008871808237612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14967005383) (lf 138002265882646) (lf 14967005383) (lf 14967005383)) (node (lf 69826975227999) (lf 882782497342144524) (lf 69826975227999) (lf 69826975227999)) (lf 918828891312324652)))) (node (node (node (node (lf 1204357) (lf 1026930675263766600) (lf 1204357) (lf 1204357)) (node (lf 1450159) (lf 954857686116761644) (lf 1450159) (lf 1450159)) (node (lf 52232909905995) (lf 1130493677161185312) (lf 52232909905995) (lf 52232909905995)) (node (lf 3514795) (lf 828755799320117260) (lf 3514795) (lf 3514795))) (node (node (lf 918828891447050372) (lf 11543085096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819308705) (lf 900819988146356278) (lf 12819308705) (lf 12819308705)) (node (lf 123709958095008) (lf 1130507971886301232) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326257) (lf 101165807435798) (lf 3326257) (lf 3326257))) (node (node (lf 50031738707987) (lf 13422641224) (lf 50031738707987) (lf 50031738707987)) (node (lf 44535120453701) (lf 1035940071595622476) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288167125515646877738) (lf 76971182751752) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424615) (lf 882806692772347936) (lf 3424615) (lf 3424615))) (node (node (lf 10847144912192706764806) (lf 1035927976698888232) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 16040714439) (lf 1130484879725854732) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 909823886718533640) (lf 8523817079) (lf 8523817079)) (node (lf 11543085067) (lf 7453367404769078444074) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 2483101701) (lf 119853881704459) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 1026920777309929524) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1103512761327796256) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 81369229344788) (lf 3211535) (lf 3211535))) (node (node (lf 1695919) (lf 11543199788) (lf 1695919) (lf 1695919)) (node (lf 6644359235) (lf 1035937872303685690) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076771388835266596) (lf 111063023394890) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309887) (lf 93463857414166) (lf 3309887) (lf 3309887))) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385855918090) (lf 9371972933313251541088) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833871) (lf 1071938082556772360) (lf 61030076833871) (lf 61030076833871)) (node (lf 3252619) (lf 747687703466000420) (lf 3252619) (lf 3252619))) (node (node (lf 10994736881380184383498) (lf 1117002666804314152) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 6107586627) (lf 1103469879568367636) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161204) (lf 999906875724562440) (lf 206716307161204) (lf 206716307161204)) (node (lf 14630469643) (lf 891809488611885104) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 188423) (lf 10200875032) (lf 188423) (lf 188423)) (node (lf 1107986675685277862) (lf 1008918473160097844) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 69825364451407) (lf 909817292937314340) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 738671708118220820) (lf 3244315) (lf 3244315))) (node (node (lf 14161191059) (lf 14630469684) (lf 14161191059) (lf 14161191059)) (node (lf 55531042054213) (lf 125351439925306) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238163494748198) (lf 1103490773510832196) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391821) (lf 111056043720726) (lf 3391821) (lf 3391821))) (node (node (lf 11208532131) (lf 139653278580836) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140421) (lf 81371712356360) (lf 51132727140421) (lf 51132727140421)) (node (lf 1007735) (lf 891797393312530440) (lf 1007735) (lf 1007735)) (node (lf 3539325) (lf 891802891542118436) (lf 3539325) (lf 3539325))) (node (node (lf 59926403915789) (lf 1117018059967332392) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509764628) (lf 137999446966294) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1711434936395595868) (lf 6493920523659648335884) (lf 1711434936395595868) (lf 1711434936395595868)) (node (lf 112159246352424) (lf 891817185193279550) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 352267) (lf 1026904284635398168) (lf 352267) (lf 352267)) (node (lf 174826577150006) (lf 1144039658134208564) (lf 174826577150006) (lf 174826577150006)) (node (lf 14967070879) (lf 1130514568285077542) (lf 14967070879) (lf 14967070879)) (node (lf 3457321) (lf 999900282278887444) (lf 3457321) (lf 3457321))) (node (node (lf 30238247673875) (lf 136351656640566) (lf 30238247673875) (lf 30238247673875)) (node (lf 8412634141899923931268) (lf 8486511190180933402696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999717) (lf 111058929451082) (lf 16711999717) (lf 16711999717)) (node (lf 3162463) (lf 882790194729222170) (lf 3162463) (lf 3162463))) (node (node (lf 55528894341157) (lf 1116987273641295912) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062970472097415308) (lf 134701985955848) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023651) (lf 909817289648668680) (lf 2023651) (lf 2023651)) (node (lf 10200743947) (lf 999900283486847014) (lf 10200743947) (lf 10200743947))) (node (node (lf 11879702699) (lf 819749697295401004) (lf 11879702699) (lf 11879702699)) (node (lf 1745097) (lf 138004682096662) (lf 1745097) (lf 1745097)) (node (lf 14093884496544902529086) (lf 6272586616372495335436) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 94567328989228))))))
set_option maxRecDepth 524288 in
private def p32131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ae11f9078a25317646028c1709ae40cc60850058ae6177c8028738a11f12e42b9908f0e1d449e0de8677224b1d4434150e3a1c619e2891c061220d448663f911fa05e441a88ec0a3011e446e31e874f0c614466028809aa22f076c10b51158076186403a819d0c4a005c30786cb061d43661c7839319e1186e36a80a30c36191a30cc6750cfa183c30c86250da64362889c64101451856051863d0c82183c30a86250d9e436686c8074a2230adc887c0a3061e1904886c73f0d9d442e030806318f944260aa81caa20f056c0ce51058bca0aca881c2bb0629440601881caa1ff32ac8198ca2801701fc0e8800aa1fb40cc67b50fb8ca6040287ccc112066305a87bc071000a040287ac5e10ab943ce83e8c0aa1e30234877c21521db18cc875c7510d2d43a687280a2a1c3438405150e78e7e194a872c65321c71cfc32050e18c86437e8118100a1bb028c32090db8c2a194c08342198146191410c869d8c321a7286cc009061d002e2ec821520ee1a54005805f00c6183c5f38bf50d0240cc0de90d78a2a2fda86ac07d00fe301a869c04f030d434629e89f0a0df020c83750cf8e9e193a853c05f214d433602f803f021e42fe03890b5814641d683a8624a11b083403282530345185e3988660825717942f0812b217e020c30b90b5041a42340fa8167039542d630b8c6b190e42d40d78b9aa16b42d48468cb2a197080c2eb85870afa432614a90c7853a097a85ac617190e42fc041812b039a17942f0821303ea08240e58031213e307403e90c5041242fc04181cb004e42d41c0906d018204ec68550c580c241da844d0890ce941ce8398d08a123083412f4617a122185c5cd509b8c1e193c0814617a17e04ac30b820d190e07b484d8cb2a1870854816819aa1831d3c33a4617827e42fc09581ed196607a464d85e50566185c5cd50bf8256423485d50bd8ea2197285dc5e50bc242e60fc81fd010e082485b50b5825617942f080a50156088485a81f903fa42de0b081caa16b04ac1108cb30ece02b405281cd0bca176404a80c3069a34241598b9b1a0a094c02e8081190e06c483950b38e9e1b2a858c38500c642be0518641215b1854367830ca157028c854c65d21471d4431f412b8256334284cc0d100be428a507d0750cc917fe2c3857d00ca097c507412b853e04ac14e8cb2825741fc64d85ff039e31ac0e88bb7009e020c2ec8c411736025c0548767025608fc1298c1d17fe321c068815b2131185e02e807f0c2e04ec09b8d0b17fe3074836810f214f0344852c0a321471904850c6150ca6040a30bc5d7052a094c5ff8c87021e185a84fc13720c142760278096a137185c0878bfe8c2f06c40a0866b0c2e1a6c10d509980c2043c0d881010336425e32a87310cf5425608080712127193c844c74f0c4941c63a8864a8bff334414e8cb320e2227c2ff85d7031231ac0d68c872112094c14a5089913e17fc1068203190e32cc0d6818918d541c62ec85850afa04ec09b8d0b20e24222848cc41053e3342847c7630e71423614e8cd0a0ff021c83f501b8112406a845c6190cf942266829087a0660fea842c76521071d5c39250818cfa028c30c8644a0ff08240e34189831200840c8507d8bb241ee042812aa0f3056c0cd5077842a028c34a90758e9e18f2839c5d9042a1a54307863d01460e0c1c28a34a0e330742ec8423118d41be0268096a0db17641c8838d146b33e48198d04941f175c05a80b705291d9e2eb80a901560a5238fc065041a188e0af81a28bff17fc2e58cd08c3b0194106815f034917fe28386230bae28f451c85cd04f628345cd84fd146a129c2d28a0f0e3e18743b385fe941f41ac26d46238bae173413d90690c46168427e8a368c4709ec2e690690bae141c5078a3b0b7e1d04311871b09fa28dc25384db173641ae1918d08a0d3167c2ff90679ff216fa832c023006a061a831c5ff0ec2188c3a9c7530bbd41862ec905f810a04ba7fdc59f1ff5412622190488d5f152c30346218c421aba82ec2750d62188c3a085c0a097412c358505b82d205ac2c745c387b21bd42e1861f8c3e1d2a82cc5a10b7d415e2cf904ca0ab1d0c829c7570d4541460b28036a09f169c30046ab8ec61aaa826c5cf0c01412e3b186a0a03b08e4352c5df203a1a92824c3b907b1411e115819704951bc63a386f0a08b175c2d586068df31d8c37c473d8ae61bf43a3873c896712cc2c750438e8e1a92820c227043e0302259c031006612ca0e1c209038540fe10381c4a07b115c29a82f306e940ee24790398e8a1d1c3845037803e00cc17e503581ba03ca805c2cd201540ce0448397059a0d42818c0f300620632817c217205b19d43a78694a057175c814c2790be5409e05680bd02a5409636890238e621952810c31b09c613b42c7501f8bbe1c4c80ec7470eb105960b181650b1d406e1cc8350a033172c08c8416a02f0e84060501588aa0dea809c38307611bfe08a841688cb0e1c1d884650dca1d3c37f501188aa0dfa807c6cb201b1d3c372500b81120e5c1a450099726108c5cc4499826a054c24c85f2a00f11142e983350a4a109c2ef86f9200b1d8c3a950038416071a28ec5d30a4a0cd428e50018b22170425c8fff8e861c463ab87109ffb11542f94ffb8b8217fc7fcc7411fef1d8c3b045c58b2217127fac5910b46170a2dfc5910b7d) (ReplayFast.packedGroup 6 0x18d252bc0d10201188e0328622913b00c409646b180fe06ea351c59114f106d60da87488c0305d48bb86008cff07fc0e546018c021a8c0ba82650d6106d639b867f03691ac62c3857d0236448412e46a382ea02142ec86b10d4604440878899a2de2eea44bd16f17811ac60ba8a57027217642eb889d112e226453586b117f929ae0ba80850bb229ac53ac0cb025929ae300823f113522662ec88970bae227461e86b188ba1ac444c4a57a0fa05d2359c7570d65226e02e81410202224e8738668911f1cc4343481982222f7a351cbdf021a170e8ba8bc082eb180445a85e5112630240ba8b6b0362302c6028253055d05d65b588b50c02224c6048c0b168230345ed8175177a06cc601805300ba463c5a5823f0bae172c35185c30506227435d806f0e7e2c2c32983ff020e032c07c46a3916a224c60481b1180a06cc6018175177a014c0af8187039a017440c90f509d6083c8b545c38bb2170c44d8a83167201bc8c48b090d520ffc3618b2d0dee41222e1c5d90b3e29e43a187570d4646244478a7500de170c52b83ff14d5463e0ba8bbd022e302a449cb6b2306224a8c0c6cf061d224e0ba8b4b0c02161c2be85d717b60974132826705523004087889d1126226c447822d04721aa4361874d14f145a6029815f22cf088c0c3513f8dda1b0431d50f38c4a1d3c3278104a0eb023482ec6890e0618e25a0c25305422d020bac60102ea09946054b45810603140f6909c82eb05d45b5479382ce081c0e541758c02302c13380e71696175c5a2889d11261e4c447889b02ea1d5c3a18a7882eb08b402e8b4b0c0208fc45a85cd0d461acc11b827702ea05dc0de86850e7e2f6c3299166968b04345ed4b41980a06c46044b3d91ce21c643880e912792ae610081a28b831704556c5df0e861d5c3aa4aab89e20fea300c8fd0c02243413e85d712d1290e2be858507f527fe051907500e522462e5826a8d63178c24f45c38b220ee422185c28c3f187c37a46238402188a300c90d0b9a1804358817322d2290a358c6b10bae180455c8891026e0a54104829d116a17942e685e103ea290c4ff8597045a05dc89f4891853a0a7c6008891042243d2448c5d91556175c55d829517b604ec60d845d155a10248c0889095731ac4605813721e51ac665b860114862d4430085d71576173411682750d621d8c3a08a790b962ae253cc59f0b811dae0de86fba1421a1235bc4f103511ab63ab86fa8c0341742d3822f116a17348c88a790b2e09d435886b50d6e1d8c3a386c30d421ab43b58237049605ec0d78197167a18045a2826b17092cf62e6904f167a13fc2ec8b3708ba101c5a04b3d8bb22ccc22e8407167929e682e91911506173453c904f231e1d9253cc5d914ea11742038a78a323169c2e685910b821d0c8c7c7570d66441282ec22f0b9a175c8c78b490b22168c82e518f845e175c54285970bae22d42e682750d621d8c35085cb196e302c09b8295041a080c5428c75193a06b411b4b458bae2d242ec8b3908ba10245a247458e8e1d128c6c64501451bbe3ab86eea317165c8c4c22d0471461e0e58c8ca24f056c8939078a30b018483c819b2212301a8c1c29d181546060878b6aa2ff08b411b517d99ae0e3c66e5179810a45e28bdc137052945e60e481c7006202ec8305177826241f28bac08522e717648b75171810a176401e8bcb22df036c0965105845e09f413a5057818641ba3b0c7630ec2415a2ffcc070a2a305a0c8d1630322161c2be85d70422441414a85ff04bd427e8048b6a8bff08442eb81910bfe41fc2758557034a0e04018909f21aa2fb402f8218a20b06441098133220909a615d801883230644134829f22de094c5f28c2116f6043c430516f8322084c87a889f22de084483f90d50bb2175c14a80bd0276155c2758be5190a017c10c914187220e348a0516f842643d410885d7026e427c14a8031003e094c5bd818703663112890c0db213d09a610990f504f609a429d9120a2db175c8b751698b2e45a2890c5cd0bae22ec46988d10b2e3fea0c8d163053e41fc0c8801f213e43548b69121223e06c48a68b7316d2014c5b2810b10c145b68b182110bae45b20c8d1630422175c0c8916da2da45be1328294a2db08442be85d70b0a02f409d855712fb13a41fd4191a0fe25f484f90d522c6084414f80612242447c8a6819109fa45ae2eb855707020862890cb7d18462f9c0d8810f10ed447e10880610bae43141c08557099e447a4bec033005600c48b182110326018483f85d90bae061c8a6897512fa1f6483b8381066e155c1a884cf224232528b4c22d227d437e86f9164a2cf040406880cd1779459603086430cf6028c2a181a0a2c7084c87a5161837a457e05190a30d0545763a78680a2b7176464a903319214566030860f814618f430786950435455e0438209038e0734862515582b6135c0d050e3a1c641e28a9c73f0cf1454606890dc978b2f9c5e28b7d229f0434080514d835a06c45bb514b8cd2452639f8628a28f17645c99033171d44ce03081b12265451602f8102a287145463f514198fe40cc63e50dd80be437289fc237209609d289ec7630d6144ee05e8294a273176489bd03319e944d62cb823720aa1702875c68321d6085a899c03d00e144c62eb85870afa04cc14f912f84be0a52896cc7f09ae33c2319c7510c65)) (q (ReplayFast.packedGroup 6 0xccc05d80af00ba06bc44d86250c521d3c39f864f0d32460c6048215039a073c0e38c06a3070344081509982760a746668333181601f4087805d2132028c1c3838d072244e46624b398666227459c91831811226e02e81af007e01c231bd1af0c6e227408791b711360ccc05d80af038e435402e86011812301c0ad8559183230741c48515014644a43209153034146de09f85e5236b088c157489b81a2226a8d9c26f04fd46be8d786378c6e31da34dc0bd0176175c28085568c6f18dc5d38333180a043c05d80af00ba0504836866b04de1cc4636869b0396071c8ca8161039a31c462281b3042918de1998c0500fa043c05d80af00ba0504836866b04de1cc463686371556071a836c0d100fa41b28d7c333048a303403e80a9015e01748d78cd9236600e401d803f00822eac62a8cd3012e02645a281cd06de467c66b81b1070641da8d9c333181a034408791b180ba01cc84dd09b0c49461e05d80af02aa056c8c351af827e0ccc09e8cd9064642861f88cd4a0db0484635d0a10cbd2eee0468ba6955707344d1c03b0119227608781b11561206626785568b87326c8468c6a866702ec05785d902720ccc2e1889d1909170e09c916b134620642e18395113241b240cc5d90afa161403f8081210e32522e1cbbb02622aac40c810f0b852aae5558bbb015e01742ec812d0196438253ac6430145268e8b58aab177604c409c805d187a326403f89a30146190439f865314e9268e09c80bd015e17648d489a31a0546a605e80bb0bae0e2c1c78cf71a16440e27b855695572aac09c823f066632148b58c99023a180405e80bb016a02bc2ec81a3006a22641a88d0b0a2a340a555c333017602bc2ec8aab113b440c44e8c6ca2070ccc8a0811d0c0202f405d805d0bae01fc05186410e7e1b3c8d48c7f0a2a321c2ab84cf220613a463e51a98666450405e80af00ba1764819835118fa0ad4163830d064231e28a0c5d922812aae11f8139017602d42be8585155606a28d3c4cf0349465e24583b2a2e717ec2a44bbb86662f948b58be7023a180405e80af0bb222645ff851517ee268e1a880330259226605e80bb0bae19562758556866704743008139017602bc02e85d9113219545fe91a51346469c5dd80a3174218f431f864100761d3c3a8873f0c62184433c9109035e2f8c8468be702b60cca884c0bb015e41e40cd910917cd268e09b8131112f179415746559346226408e8601026204e405e80bb00ba225c0d881af184a31348cb87310ca9225e44c8131015e17645588819021e225a84ad10918452ac602e90f70e0619f40cd8013000e42524d1c899026204e405d80af00ba2ac44d18c3d021e43dc381867d20f2066c8848c98a1ef0174316865721ed268e5588899017a02ec02e85d713461cc4321867b0336067c00784cf0146155c879c39520d9268e55890f3113204dc2c3857d0326098c2eb8655134604c48b950f3913204dc098805d22e230ac08790f300e1312661b90331861195632a8bdf80ba043c0824ab1826206bc44c81370b0e15f40c9826317be46a460f8ab11892088c8bc4ab1826204e42f185d7211a32642ac8c9b192e127c2fd848b156146b605182830c8646ae39886bc983f308c8468c1ea353226408e8601026204e405e80bb00ba465c39886550d7a0a0c53a8c3d22e717ec2ac8c4094eb02bc02e85d9021e29d25efc899023a18040988139026e02f405d80af00ba17646158c55021e423464691970e62195453aca75020122660988139026e017444c824522e630ac66d81b1035e043c64f8c55211a323403f855919ba33641ca848b141f028c5078146913304c409b85e5055e04c405785d917be206444c4bdf97762e8401d813917fa469402e80bb234e028c31f87510c2218f43a786250c62047430080af0bb201c40ca8333825a02f405785d90066032c1a8801917ee0ccc0474bbb82722ff48d2813117be017405d91a7014618f43a7862522ea2eec01e811100e206bc5a28be2a34f01fc03d8be7232a2e828d2c5d9071a0e445fb903317e945ce098813700ba09148b88c2b021e01c4312874f0c9e45ca44ec89d039545ce09b81311856043c02e9173179603340815173815e45ca8cfcc9f048a2fa28cbc15b00fe175c321867b01460684267853f0aae41b468551938bae080c8bd4cb981a201fc13782450242295c64ed0e70cbd01a60378069232606c40d7919718a232748468c8b02b601742c3857d233e30a41508cb704b62fb41228cb922ee302a65cc07f01a209bc543832f065a32e46648cbd056e0e14851c0190146428c30851a38e061a228cfc10f17d931366268c89216f021c85b5197a32606c42de919f232e30940878be8a32f16f48c9919f232e468c087829d17dd468e14e8c2aa32f16f48cb51a1a3423072846c1612119467e0d882a9233d46861378c9aa33f465c14f8c9ea32f04248cb519d86a232aa8cbc27b232d466e0b081f8a3331b0436a51978b0e15f4131826aa32b020c0f381c6a32731d408485bd0b0e15f41358263053e30840878be4a323446c051518f809e07a40b08186a31318fc05150a9814642a4090500d81460ecc806863ca2df32241378c9ea2d7021c3c9508d810e07940e44819821a2062824d14b02812f0614e82629683057c8464b3981a22cb6087889a94f309bc0904a6ba292) (ReplayFast.packedGroup 6 0x1cfc36780bb016a0c3c8b2c4cf035208fc13f5141801645ac19991318c0244262ff8c1c868314541a05103801645ac5f390fd821e050287dc45b21f30c1c52150d98c821cfc36782b5006a017419091a7061d426644c800b22d60ccc02e83930722307464d812b1a16337409a826f188240b45ff46478c8e028a806c48b2019425614e8ccca0e70a745f6502580ba043c0819025062541b62eb9102867309bc00a8017024e0ce40e0502d821e41b265bc03503453146183857d0b0a04d41fd461580ba185260fc38f0bb2307c1ca8c50993f03440904c51872604d45724c4da066340a624c73f21f530ee2f088990ab930960878a569803436467c838b1a092fa602e803f036601c45f2c6290e7e1a6410d4be38c7a028a44cc89900152e9e86a8c0702b642025d0c5d9071a0e4487c4b3989d2328a568c26f15a12b9687e8d0295c7073410b46138c4a46ba287c5d90b9a175c2fd826f15b60a1457484230842106c289850f18fe2d5c140c247048240120cac51515ad002e0ca800b066602ec057805d17b62f945fe807d050246943098be7039600d40b08be3035e2b8c5ff9081017a02d426784d717ea0cb418d4ae380160ccc5ed819517fa02bc05e80bb0c262f9c0e58be502c22f8c0d791a5050201f402e85d7132f155c26790808c27002c0ca8bfd234a2f94140833317b601f405e80bb00ba175c3098bff0aae133c84081b10ab22fa2309c00b17ca06545fe91a506662f6c03e805d0c262fdc2118515014618fc3a8865d0db60d0431bc0150245184e1998bdb00fa02f4057805d0bb240cc1a88bf5056a0b1c26b8bf10642443a0cac00b0666161c2be85d70276098c5f78bdb17ca06540d881af17d22f8c8468be704de15645ff8613032e2a5c29e8a928c27002c5f2819503622fa42ac833317b604ec5f781af17c642345f3826f050201f402e85d7132e184c31b8ae4932f2ffc2ec85830afa0704571868309f61d44819863f17ee0e3c051463780162f940ca81b117d215645ff833317b606bc5f1908d17ce01f405e80af00ba176428a854117ee028c81983510c822fec5fa82b50e7e0c8c8c046138bb2160c2be8bff09f614548198bf6832b002c5f2828106662f6c03e813b17de04d405e80bb00ba17642eb8195033a133c31b855717d22ffc26b8bf520662fdc1c780a30c7a18fc3a787510c621a0c3098be704de14540e046378bca084c1574281817602bc0aa815b03962f9a0cac05d001604ec5f7833317b62f940ca86750e9e1a54140821b233d0a06005833317b601f45f2813b17de017433e87030c8a028c33c873f0d761a1431c861317ce056c1378281038215042ac8bfe8c270ccc5ed807d017602bc0e39195039a268c5d0419580fa02f405d80af0bb2442433e86790e061cfc32286bb014609fc1378be7039600d41a88bf707062fea005c5870afa0654309800b04f6098c31b824518022ce4068827b066601745d3813d132e30ec0ab9098983f17641c783931891265e13d8333189a04f231bc1950c26002c12285870afa09ec1318c011672017460f8637174e265c6854ba7848a30045d38b38932f01f46128c9904de265a612c0bd017602bc2ec81cb038e00d40e6835120ee0e3c681463780ba09146008c1f167201f419980bb015e18dc61285fb072a46b2612d073234207340e34c1f817a02ec2eb8557099e067e816819e96730ccc05d80af1672461433a86790e9e1cfc34a86bb050617ec60e855904363022600c3330362307c6008c0b0552302260fc1af0362091405e80bb00ba175c03e8c51184a307c0ad826f152e09fc35d86bd0e7e1cc433c9165034220646204c51835e06c412281351876313666682a9196130ee05d863704de31341548c8b211a314231bc5d90c6e2a2a005c613032a4254615800b036232dc1548c9e80170ccc84a8c0d032a30ac30980bb237230ec8a0800b196d4206840819c80170ccc606807d230e02a405d80af00ba0aa48cf913119ba0e5483b81cd038e3234005909d839e2eac84e8c54a26302f405d85d70aae133c0ce902da05a086a84ac0bb032a46e461d8613226246ec84a51bd844641fa84ac333180201f405e80bb015e01742eb8c29053a30948de8c410aae133c10d86990e7e19e40ce9107212946f6612839522b146ee0d88c29053a30928dcc135027630aa8d7c31b063a01d28cec75723071cec2b95141a30e034402e90998336311633e87030cae041a61dccdb226230f25d3c245174d2ef60ad826f039a06ea5d3c13501a201f41f88c3118760e1486e4b39983604d4600463781a201f42eb8a9708be4372309c195184204d4642914101760ccc602807d015e01743098c6d038e0734111821918e1184e0ca8c21026a32148a0861318e20aa463a46138666301403e80a9015e017410c81cd03a2073c5d3909d1889065631b81950c2625f614e8c748c2718dc09d80bd0176175c87a85570afa16144be41958276043c19980bd015e01742ec8b3921322ef4334866b0e7e1cc430986290ca6190c8c18071036206546048cb100fa03440518019071a0ad48ce5183821e01740028102977b426409d810f028e2ef4327874f0d2a46bc10d9182a35f04ec0d891839962122c6574bbd821e46bc2f2813f21320acc199805d2306300c08180cb019a2ef402991b7822e03ca8d7d099021e))) (q (q (ReplayFast.packedGroup 6 0xc8c05680b3070609a403e805d17d23264051863d0c7e1d3c3a886e50d060ebc1a9833506aa0d6c0df8ceb176a073488c4be980ba1e4c0e58c8502c22fc4633499797d2084405f80b1084617644cb907319ae33646188350932f2fa41078205017e02c420d8421084609a403e805d0bb2265c8129033069a0d441a982b5058e327c6418caf19ea33a40d8839100820c842a0c5410145327e03e805d070e327c0518ce10c7a0c94854c74f0dca0eba812c05d0b9a2d5c6808cab18fe0e1c0ad81b10146420431e863f0c821d3c3a8873f0d2a1a0c33c82170382066c29384a70501265e5f4820b0846265a65bc32119d130c615a8c9e97d3002c2f185d90bae1784812808920660e6c1a683510aae00d40148023056a0b1c060837f0186025406284eb09fa062c65b8c5b17ea30c4651810f17d14096211826900fa01746158d0101a20e1c8544cb780fa01741c88c9f18ca320c65781af0c1d31ae02e8323062530f600a830c932f32dc8ad4269823e265c61e821104d2336a61ecbfd0016175c1348cdb052a08fc5968c3d053e3332628c0290181265e4cb807d0bb23144044839b06a20ad4812821119b231ac83950258bc2314404485d907360d342f18351058e0dfc15a8023005200d48589033132e108c08f800b0bae155c06084cf0186025406284fd0316409486b8c9f18ca336484c8caea1af41cc62d8ca32133073c0c850259846456c64b8be707220c8c8124c51932e108c08f800b0bae30ac66b8211052a08fc5968c37053e3312134c07d04de32640438793041642c40e58c851a0605540b08c67035e00fc683805d0bae0e0c84080a3099e18fc2ab8751073e18441348cf6932f108c03e826f2132314404387930416072c0aa8161132e42c6043820b039600d42ec839b06a1265e02e85d719e2340463f8c61073e0e1c0d78996a13309bc65b502d8416325a65bc391084601f42ec8c3b01120e6c1a88035056a327c64b820b0395327e03e8c6b864642c261dc05d192a340404387930416072c1918c7f02c231845f8c0a3035e00fc2a0c641229201d2199d16b192d04f68368cf48017002c19980bd0176176409e8541182240cc83691408a8304f4199800b22d6435402e8bf10a8204cc09a9099014618fc3a8865d024632dc86c4a7997fe3374068889984de049a2a0cbf10666002c8b590d500ba17642eb8899027630ec53c9033193e32dc32e87510c7e028c816917d04de2b6c56b8c6b0a82310265bc123024a03441378bee993f002c09e833322d6435402e91812206028a61dc0bb017a002c44c906d14f1307e14e8c8a913322640058c3b027a42645f8833322d6435402e80a3183e0a740958333001645ac86a805d014618fc3a886db17e2176464f8cb72066435c00a80d106822fda86bcc290666002c8b590d500ba028c320873f0ca6469265bc13d1979327e005916b1915307e31f87510db6197486a85d9024a048c00a8c1f04de335466e90330682335a60fc6430e621c046468c231932326c2fd84630916325a5f8c13d0666002c8b590d5017a02ec05a80af00ba17645f88133026a41cc628909904de028c31f86430ea21cc432e86bd1132307c8198c9f18572ff42118bf6983f45ac628826f0bb233e467b84230bf633c41428351047e32da5f8c13d001602f405d85d921fa04ec5f88c2b14f240cc836917d04de40b46358c1ea05b2ffc1c78bf698d701748164a79827604f4199800b22d6435402e8c3117ea29e4068810f18d530ae8b58c9120da46025f8d0fd027604f4199800b22d6435405e80bb00ba1764051863f0ea219743418a79206641b48818bf10242004c06881c121ae2ffa5f8d0fd2206190439f86530276047c1378bf11855440e31e874f0cca002c8b5910294f32fd46488cd501a229e260fcc1f1881461e3299184a303456c1c78c9aa1fb04f4199800b22d6435402e9099014618f43a7866523022ff487e8c3ca303002c8b5813d0666426486a85d90846461c8198c3723022fda8c3c13d0666002c8b590d518622fd48c0c10f214d426605e80bb0bb242648798cf72352313284cd06d19ee0e1c67a4a358bb228d2839c5d919aa336c819842319ad31468ad8423193104f6199800b22d6435402e9099027a461c051413da3022264005916b0bb23144839813d15ae43e409d8c8d19ba46b428a8cd6827b3144839918100ba04f409d91b9205a2fba09ed0990666002c8b590d500ba04f405150d981a22f9a09ecc51027941ce84c8333001645ac86a805d21b2028c8c08c3b0666002c8b590d50c7e1d4432e812301a241cc5f750d9a1320ccc005916b21aa017408f80a32302190439f8653027a04ec8dc8bf1a30a2fba09ec63d0e9e199461d8333027a0a7461490fd2132002c05e80bb016a02bc2ec8bfd08462fdc1a890d9058e2fc28d6c333001645ac86a909900ba460405180bd017602d405785d9234f0d4486c82c719a546968c28beca33f17ec233518180160ccc8b590d521320174051918718a246028c3d0991132002c19980bd017602d405785d922820d4486c82c7181d4606199800b22d6435484c805d014618f43a7866522060ccc005916b21aa426402e80a30c7e1d4432e826f02420054068918106462fea881d1031845461602e810f02054606199800b22d6435484c805d0146190c39886bd0c82) (ReplayFast.packedGroup 6 0x83c835830c8e4b40b4268807d00ba028c320873f0cf218fc3a8868304de077422d85cd0bae435c63f8cab02b606c40e081bb220e149c253851909b21c943ab87650bfa26ca86bc4d100fa017405186410e7e1b3c31f87510d06197431e874f0d2a0ce44cb8c83195e42560d8821a9963134403e805d0146190439f86cf0c7e1d44341865d03ba0ce44cb8cb0a05b40b42ac8d04a05b134403e805d0146190439f86cf0c7e1d44341865d03ba0ce44cb8cb1040a3422658c05d0bae2eec18a84cf0aae34225ddc3a11a11265e02e8bba89a3077403e84d10662265c63c90b1196228d41c4913899630e4c1c28d0898f30cc48ad8ba5870a325a4cbc5d9073202241a882c7056a00d4819805d19621e4c85881cb03fe028c31e86410e9e1cfc31286cf132e31e45d28c7c98f3017418683150642135c63c4cb18bb20e640448351056a0cc402e915b0c3632c2268c1dd050213441f88c0089a3077403e805d0146190439f86cf09a245ac64a8ceb201f0fc46484ceba2d60aec658c05d192e2eee191830c89a332c45f489a309a2077403e8bbb19bb0fc463e4bbb80ba028c1f88ba5810e190439f86790c7a1d3c34a805d194606c410b81cd039205540cd824517e9134603e805d0146190439f86790d9e0c1c2688c7f225a32ac0d8819d002e0c52268c07d00ba028c320873f0d9e0aec268830d0646320a268c2bb00ba028c320873f0d9e13424d1c08700fa017405181dd03fe423455581c7039607340aa89a307e218f43a7863100fa316c5d7803f0119268e03e805d014618f43a78631134600fc5dd805d09ae06bc84049a38c7a1d3c318807d13462e925f4c07d17d132c60ee82811a0a32c41c18d089963326c0438793190e01f41348bfe8b87190439f86791936021c3c98c8700ba170c0d78157033609145ff42818bae0e841408655841e1952140c28107e230ea633c245156130ee40c8cf1070633d240cc38b070a3402140c559074201f402e85d70146190439f86cf0cf20a0461d8c9109aa082c40c4c3b874201f45ac8be998da09a45f34b598bae082c274855689ab017463e8c911946021c10581cb036205540ce42818bae0e8402e8c3b05760c5418684cf064640b42ab426981a2091486e41dd84d20a040ee8be909aa206e03e826f21ea17648198b591a1633dc1c9805d014618f43a786410e7e1b3c63380650c861cc435e863f0ea21a0c37282011a0e206c81284cf034a06a40aa823f038214f4142481b8112176415a881a98cf342c67b839300ba321426b831297d309a41408d0b0bb207748198cf70726022403e8c990f26321426b80890f2632145ac85d9206633dc5f48615036232c25acc5d920662d6467b4be98bb240cc67b808903fe2fa45acc3231a0d2aae0ff919483bb09a41408d0303ba135666d909521e9077613482811a160e3c03e805d014618fc3a8865d0d0607748b58c990a2a09bc20ec1c1002604820eec2690502342c1c7807d00ba028c31f87510d0632140ee8c990a2a09bc0ad81c083bb0a0464282691a160e3c03e805d014610742128aab196206c40ee44d189ae0c520eec0870146190439f867916b2173483b81cd039205540b090810336319c26a84d1048207748024aab810e18f43a78631050201f40ff9195038e2aac5da4cc999b20a746644cb3814618f43a786e50c821cfc36780890bb20c8c1d78353061a0ad41a74c5199aa0a7465e497d92fa31da615c23f0529309616380c506fd2fc6628835085031764140903314852d5e0958cdc95bb135c309499780ba321c67c8cb319da06c4020832100e9206e1a78353075d191601d80908c27028c322850f8e061ccc2a4428184d2108c879807d00ba0a0405186430e621af43098c950a1e335c106820318fe32ac35bc1b122b1143e2f0850f04021572287c4230a1e3412309c5e103fe1572140c42304d2341420d842121e601f4005805d0bae1adc3098c95014618fc32086430ea21cfc39886830ca619e435e828100ca206c66b829521ea08fc1508c2b184a30da40dcd050bae178413785fb103603044cb80c70ab9265e68085e30bae127c61b848b15b90a0600585d718fe0a0466b8295047e2fc2140cc7f02b62d5c03e85cd04de17ec0dd81c1050a149c28982808c2701740438793039631fc013803502aa058463080a3035e00fc31e90810e9e133c309912c8d6f108c13490f300fa002c02e85d701720e8c1838997192a028c32086430e7e1cc433c86bd0d6e41cc14a823f17e231fc1298cc497e3017483c81b1198a0a7465546b78846341413785fb050a08fc35b850e932f02cc134842321e601f4005805d0bae1e4c0e58c7f02aa058463080a3035e190439f8679033608fc14a8c2b048a335a134c5d9132e09a4044903307360d341a88cf706a60ad41638ceb00820c845f88d06986345243424bf180fa01741c28bf1040a083c6588c85036215025f8c3850bae155c26783af201e4092134c9971a0610742128b5904d201f402e85cd1a0e0e0c5f88205041e08441058cb1190a336c64c81b102b6028c31f86410ea21cfc341867920ee070483c81d30a2e0a025f8c9971a0e2fc42eb8557099e265c6818c3121ae327e1c1805d0576327a86bc4e919ed409602e8c9f86460c3a5f8c9971a062fc46834c319a060e0c03e805d0c352fc64cb839f19ee)) (q (ReplayFast.packedGroup 6 0x2c2eb85c3175e17ec57e8c5122b60cec1948355191d210e2ec85d719ee33e42fd8adb108609bc6488c5183fe314262ac05d014618f43a7862500ea001c8404c51810e071c5d5c22501812ce6188811f00fa01742ec85cd0bae02cc05f83811672336c5a88cd520660e7c66b8b57014618f431f874f0ea218c432e86830db62ff40048015002e0b041618127175632341388515167606f419f85f70a5a31061ab900497572aac0e38bab039a0d6c0484bfd86820cec646835b15562eaa5dec5d92066335c02e85e30bc20ad400482b900ea334c0d78c550656132c02b8b4506f60bfa5dac5fb1a052c562f185d90bae17845d785fb08c60eac19d8b1522b62aac1bd4baf9a06326419d8aab06b62ed259cc31100ba047c59c838100fa028c5d486430e621c045d7838104d22ede8cf8bfc975318fc3a886830cba01f451a85c306722ea25d7c381190a467c6434ba98c7e1d4436d8381015a02cc08f807d146a0cec1a9835506b633b45db8051013118de31f87510cba047c03e863696730e0405f80b300fa0e6c1cf8cf118fa028c31e863f0e9e1d44318865d0d061b6c4d1833b00120ce4568cc911556071c5d781cd0121268e05680b300fa0d4c1aa835b19c22ebc555805119222ef404d469f80fa0174004833900ea32440d7908d18b50ed62f1849f023e17646858c410b86122c5684347860e0c3418982b5057630dc8968d0486230e140eec07d00ba028c320873f0d9e18fc3a8865d06460e1408f807d00ba18dc186411f823e0c4486c81dc823f047c34f910321ea0ed408f81dd0bae002c188869f22062d5c1c4807d04020d1c14a823f07e245445fa469f8016178434f83472196157236ac20321911a7e08f855906220d1c0cfc00b00ba175c10882950aae08fc26784e9167231f40d8819e868f0c440ee83b521410c4608f83470622440c87a4311868e43d44d185d9023e1b541c58311064241ac0448351058e33a2188c11f068e268c1da831104223362188c05d0bae155c2678c83195e2ea40d8869f06211b564d183470bae047c1da805d19b208442ab84cf1752320c657831503621a7e36a821b0d821a7a5d4c2b5057630dc68049a3868e17640ee85d70016047c2438489076a43d4191838500ba2ea41088997061a0ad415d8c3719ad0d1e1da8cc9068e080400585d903ba175c08f848722820ed403e83851346335c14a823f22a22fda4d1c05d023e07742ec85d70016121c2448323070a268a5d4c3850bae155c2678ba8868f047c1da807d00ba15645ab8393068e186c560c393060e017456082b5057630dc896906b062530de2ec8c1f81120d42560c39300ba0c5426b8c82868f0ed408f855916ae0e4c2ec81dd0bae002c243848900fa01741918ac1068e028a5d4c99706250d1e1c983070bb218f4320874f0e7e1b9436783ad061a0c4c1a982b5068e44b2560c323076a047c2ac8b57072617640ee85d70016121c244805d13470aec18689978d961d3c37283b2823f07742f083a10aba0ed40ee839d18a207741d085e10aba0ed466481dd0742178408f855c92fb0c8c02e89a2823f0ed40ee8399023e335c14e8cc4823f047c4be83b503ba0e845ab899706460e0405f80b900fa017415d8515158206940aa81c1215a1a12560c3230a062b0208fc1dd073202fc1da800b0bae047c5d48cd7052a0a8411f8c37165a2fda5d4c38100fa017405186410e7e1b3c19189a385760c324bec3b503ba0e845ab899707320e0405f807d001601742eb80a30c821cfc367867912fa056c26b8c9f034230ac66b499783ba0e842f0855d076a265c8b58ba8932f0ed41c0807d205a265c4d18aab1753307c64649a3876a07741d08b570702268c5d4502d876a07741d08b5707320e044d18c94932f00ec15d835b011e18d439f86cf132d33d61228515152520661ce8cf48e4b019410080c089a31974341902c876b077439283310732206426883b5227219562eb83890caa28d21dac0890bb207741cc8351058e40cc67085d70016121c244834d06a631f48ac8559194644e40d8804100ba0c9403a86290e7e1ba41da51598bb240cc1988a35071233d2268c81903ba175c392839909a20e4c1c28d090caa02242ec839906a20b1c15a855900fa01746418caf19d2056c0d88041064201d4312874f0c1a00640688bfa903317640ee85d700161c941cc8487091202241a882c7056a0d341a9903300fa0174051863d0c821d3c39f86e50d9e20646709139064a0eb28a0c0890bb20d441638029069a178410080c1018a404265bc26917e9206602e8997196e0c32392c1dd0e4a20648a09118a0db083c836514183ba1c9440c838321b30fc467a472589a2077403e805d014618fc3a8865d0d061c9486c902d22330fc467850d98e4a077465890fd2206337486c826917ed440e2eb8654a1fb0fc467c50d98bb207742eb800b1962121c24484d100fa0174051863f0ea21a0c31e874f0dca09bc66e815b03820cd4134901317f5435e02e84cf210206c459c426980fa09a2658c39d074233e2392c4d100fa017405186410e7e1b3c31f87510d0619741378725205a41ac658830ca0d70c8c6804cb18cba01f4658502d84de01f428a841c99630054090472583ba175c3928cb11a0a0e8432a4cb189a201f402e80a30c821cfc367863f0ea21a0c32e83391962) (q (ReplayFast.packedGroup 6 0xe7c63e81b122ae028c8718c9081af328c1cf906d033d01a60ee811f00fa01742ec85cd0bae01a48b5910307420e6c1cf8b5519e233dc66a8c91014609bc31f8ad715b61d4428885170bf2197434186db0672049c19d80d901ae3102034c1dd05820b0c081807d00ba175c0348cd518ee2d640d88c8d02b6435c2ab80b1015641dc0e681d1213901a60ee82c10a76040c08f807d00ba17642e685d7014618f431f874f0ea2189432e8683032a09bc56b8adb00d2049c192801301b2035c0dd81d3039e0d1c56a84a70b4a136c38d871d0ec61d5c387873b097615cc5698b4d09962d4a1a3c4e921ae31f20cac10300fa01740ee82c10146190439f8679058606542eb820b16b2155c26784d4858701f402e839f18fa06c430742c18a76040c08f807d00ba17642e685d719462d3c819839f16b232ac8368c8922de31c40ad8ad715b6435c051851715aa18fc2d2875109b6197438e81270eae036406b918280d3047c03e805d0bb22af4093800500ea01cc284806915b1065603e805d014618f43a78695212a31b209ec26f1351040e005810322d60804160838105860d6409e90f3032a2d5c1c78346832b43cc08f90d903290d66161838107160e441a3c5d90bae341c6809141090d0b0e1c085d90bae0e141c4838314f228d4243906d228233c2160c103040201f400585d705860a5411f915105810d061a080a285830b045fd434192fa18fa161c2c1020645ac08f805d00fa33641a38c9685830b04081800b0bae08041ac42c18586040c1a082c122060ed48508cda876b45ac08f800b0bb2175c0ca848721fa4504807826f15ae145488c41958bb233dc64c8d0b206609bc0ca8d02858301f402e81030682028c31f87510db645ac08f85d90b9a175c2ac83b516a232345ab8cd520660b0466b43418586040c8b5811f00fa002c02e85d90bae0c8c2318559014618fc3a886db0b8632345ab8cdb0682121c8a08cd68b87190439f86cf0c7e1d4436d865d020645ac08f807d001601742ec85d70bee121c8a0830d0b86005444c45f7823e01f46858c9910360d0468144638586040c100916b00ca047c03e805d0bb21564051863f0ea21b6c1da8c8d16ae0d0466b8089234d0ed61618103040245ac032811f023a002c2ec85d7076a031c0608815108a17ec8d043b58c861cc4380845b020645ac08f85d90bae0ed42fd8adb08c609bc2458c228587040c100800b0bae0b0c1acc2a1052a0a7411f807d00ba028c320873f0ca62fb452b810f18510d5e1cf8cbc86830aec1a042c38c6e040c8b58311023e01f402e85d90b9a175c051863f0ea21b6c36a8b51191a33545ab9033073a335c66d82c18a2a2ff456b8b3b067e0b0416182710bee0d5c1ac90048dab040c8b5831100fa017405186430e621c0431b811f0bb2175c5d4919f0daa09bc56b8adb0a2a14f456a84f119ee0e6467846d599320e7464846378622047c03e805d014643ec31f87510db618dc66d8b570732335c15d8bfc8c6f040c03e805d0146190c39886bd0c821cfc367863f0ea2197487d820100ca047c31b826f024e00548b290248c6f45ac64c83990b87190439f86cf22d633ac64a434784de028c31f87510cba0492188c39f0742290a081c00b0b0e15f42eb86d502063364081811f00160c441a3855921b20e4c6844347870217642ac90f31a160e4c1c78c4d10850c46081807d00ba0c441a385590146190439f86cf1a122b0466e810304d22fea1a3c11f0bb2160c2be80b3017e0e741d08399177620646418d0109f6135c59b851517d2088c0e3431180fa017408185590146190c39887010622341c08f919e862301f402e80a30c7e1d4432e811f0b8609bc09241038c6e0c4463b8103001617642eb8ad1090e156424490a10646265c1a34ad1823e01f41ce83a1073233545ab8cd709ae0aec64f8bfd13471b344bec7510db50c461888637870a0e241c1855914690c46081831107e218da34fc08703fe030231bc55900fa017405186410e7e1b3c1a38cb718f91856044834c868f017419183468623040c03e805d073a0e6405186410e7e1b3c1888c7d12fa31fa188c07d00ba028c31f87510db61a0c31e874f0c620e641ce80bf0166047c1888323196233c44d1833f067614540048ad0862301f402e80a30c7e1d4436d86830cba18f43a7862507420e741cc811f062233c44d1869f06750c4603e805d0146190439f86cf0c7e1d4432e811f062209bc61e8126862301f402e80a30c821cfc36785c317d2135c8468615193e06bc6304103823e01f402e85d906222ce453c863718ee3354033903319ae15645ab80a30c7a18fc320874f0ea21cfc31286db0ca62ff415a8015002e2ef418e831b099e42045f7806f020529e62ec838707062b9231bcb390622047c03e800b00ba17642eb85590146190c39887011086019c31b8c85190e17ec56d884508c609bc2458c6d184207fc06380c08c6f1764819807d00ba028c31f87510db6047c2eb863715fa2c541378adb176a01f408f863f0ea2197453c4b158c861cc4380863f0ea21b6c08f807d162a170a57ec07d00ba028c32187310e0218fc3a8865d023e0054093826f04d22edc2e146378bb240cc31f87510db6047c03e85d70c6e2bf41378adb175e2ed61a08bb4975f0ed41548cd095fb176481980670c7e1d4436d811f00fa) (ReplayFast.packedGroup 6 0x4f408f85d920660364034805d0b0615f46028c11181206c40ca812b09f60e4c26b8ba70fce455a09ec00b20fa036409e800b03bb175c106829504a601a4605419fa18e464a09ec347023e01a46048c17180a04f41c18c18827b06c40348c1701020364005805d0bae028c8ab8641033e301c39f82110cf244ac14a411f81b2002c86540d980d203641a38c0c81b3047c09e80d921ea04be1cd910281b3047c2ec813d2066022419880690016090406c8c1118fa04bc0d880db03b9090608f813d0bb240cc044800b0afa1614120812f00660d441cc83fa84830654198806900ba30746048c0522520e4c0d88241186e0b1c607832118aa1864007819c848301a41cc8333183106562ec903300d2002c02e839b216230dc01982c720c2303c6048c11180a43540208321036201d4312874f0c7a028c1c28c18827b04f4120813d023e0d1c0348c1d033e302460b8c0501020e3c0d8808700d2017405186410e7e19e45ed8245032a066a120d16b068e067a09ec06900160c4409e82c1027a047c005907d048107765fa81dd179909060348c17182230141f880690102302460d8ba10d6d04f6005907d02790776122810d156104f61888069182e440c08f8069181201a460281b10716020402e860e823f01a4300800b00ba17642ac813d181a2fbc5ab8085025e45c401980db1796043408f807f0a2a335c819835119aa0e0466c832313fd047e09e811f03fe323209ec5590016178c2ec85e1027a07748b5907d033e02241a68351184a1c920eec13d00d2002c2ec81dd048202248198351182200cc097424183ba156409e800b20fa01a40058c11033e019c62841dd8ab204f4034800b00ba17640ee833101120d341a88353006a00cc15a82c720c2303c60e8c05225201041908393062a1b2c36686d30e9e1d4438186c50c2219f417282e30cfe01a43008523094a2d2c02e85cd21aa301c0ad910722aa00640d7824704820ef484741dd8016156483e81dc868f002c83e41dd860e3004034805d183a301460b819f09ae0aec846831518061b4c0ab81af0e0619f40ce419f80d244c209ec19f027a02e48b581dd0bb202cc005812f0062032c1c08ab9047e2fec64b833980fe43720eec069183104f6034819f03ba02fc05985590016176487c8c19025e00c406580db039644dc09e41dd817e02cc0348601001617645dd83991832340409785150062072c64b419f870202fc05c80b30ab2002c02e85d903ba067c1a3916b067204bc01880cb01b606941ab83312066456c5fa8bcd00fe04340518ab90c8208fc624435789e20e8a1a3c1dd0ab20d1a0cfc0bf016601a43008cb107e20e640cf851519e10d1e1c080bf0166002c02e85d9067204bc01880cb01b6072c09e83312066456c63e8bf5179a01fc122810d21c104f61c080690c02017409e807f0146190439f8653068e145463f8bf706b22f3a1a3c05d17fe2f641ac8c86827b0e0405f80b300ba04f46368be70102091405190e517890ce61c080bf016601a4300805d0bb2304460e90330bfe305c8468aab038e02046018ba3039a028c01f835b223602420eec0bf017202cc2ac800b0bb20ce4097803101b607740d284cf21f20e641918381017e02cc02e80d7027a2fdc5e7807f007a04344ff41dd817e02cc2ec800b025e00c40e580db0196161c2be826321f20e641c080690c0201741ab834700fe028c320873f0ca6077402e84d717fe2f641acc245229d0d5e183857d0b0613ec1c080bf016601742eb80d71a0a31fc09e8bf7179e056c03f8245021a437c55b43479936135c6364339870201a4300805d183a0ce48b590d5196617fa19cc069183a0c8c1c08601180a135c19c85ff07320cca19cc06900ba42345558c03174606bc88a433380d2307460284d7060e15f42c184fb070201742eb8c1b0bf6215c161c0a30c821cfc3678c6a858341b483e8c10850342cc312411f80d2002c2ec8c0d191a021408f419f80d2002c2ec8c11023e324209ec0690016176460b8c95023f44040974103814642a431e40d780ba020430d8c9e80d3067c081806901ae0a0409e8381023e01f42ec8caf2206320c0d8911f135206e44eb413d827a32ba140c19f0502035c1c08069023e17642c3857d19b2440c1378c8317f609141318a8a8503067c06b81bb191a2e948ad8331071a0a0464c41bb870242c45ac8c3a81af040c06b90f4827b325c104813c81af035c034800b0bae084414a823f00fa45445fd413d8016175c14a823f00ba325c043879320fe072c64181cd02aa06c486140d7833e01a403e805d027a035c051863f0ea21a0c32e833319b201a408f807d0bb209bc40a81270026033c0dd81cd03a2073c5eb8bb318ca440c02980ad012d07768a18c8681af035c0cfc10321e906560aa81c9039a41da06bc0d7027a01a408f85d91906065466c40d7827a01a46418c97010e082c0e381cd01ad04f60348103195d01a6081811f0bb2161c2be806907020e141c4838314f228d432a819f01b204f48198cd718fe0774140413d87120e141c18a35023e176463e8cd519e206c4858813d18f107761318bf704de09145454195836204f206cc5d921fd01a608185e100d2157206bc07d00ba06c483b406983ba002c2eb806904220a5406b910304a60d5a06bc10301ae067c00585d704220a5411f807d00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x21c0e1470180a640d21a4c0890691027e041809e8137020c04d41a380ca068a1a5c08906950d3e044834e835701940d541a780ca069a0d2c065034906a603281a88397021c0e541c5810e07120e3c087038d072604381c88c17175c30546078bae181a302c5d70c0918262eb8608886f176421b44398bb210e221dc5d9087510d62ec84348637019c18d40998106026204bc083012d0276041809c899b166c26643eb8b3a0faa094c085025104b6042812c887b176421e4069866201a237dc00b228d1b760058b9a8db7002c5cc46d580162e5a367c00b171d1b360058b8a8d97002c5bd46c580162dda340c00b16e519d60058b688cb7002c5b2464b80162d72314c1b102b601f403080cf022200f489986250c4e18a43a787510e7e183432d86750d02192c33480190d6e048c8839079037a03b40a184a9077e09c42d481d3088e401235fc5350be51af682480708d7707340c346b780fa033c0904697819e145a34ac0c30106026404b867f0d1314e4341c27903e919fe06180830132025c0a9853903e23ff233cc53903e9197603f826f03821a2438186390a2e0014046451780fe09bc28b8120883b01fc33586670e621d44343865d083919862e18893028118fe122815b00fe018413786b68b8701841228a568a23017c37d40a38a22170c7c18fb51dfa3e746da8ed300c201f40ad80a30212043c0868f291d06030c31f40a381a2056c03e81b100c21904741866101463ca2330c0c320de07343b546558c4a193e3a7864f23091906068863d80c2426c89940a38c6e018404181cd039e3d64027809f06a63f841208fe3230e1cfc32080a3070a0fc47ee424184820e1c245863d0e9e1b941d8463fa0de17dc0e68fe3037a1a0c3a8863f04823f822ffc07d0bfd170e28885c31ed63bb475b807f04de0344090826f00fe19843988687038206fc0aa8159039a434c79e465381a20174137807f0caa049c32f8f930ca6043c78980c30cf1194e02e8a570ca61cfc35d91b28cf304242fb465fa1ba041c22f865709aa0a1232ac05d00fe197c330873f0e62194c3438a57037e043c08681cd1e26415c73345c38a22170c1228e991d86354475e807d036209bc0ad81c10d061d4434b821a8c03013407945c380c2170c6b08ef91dea3a640d8807f02b6227483c8ab11dca19e4086873f1c8a1a1482b81cd0379170e03e85c304de056c0e086830ea21ae48d945f980c219fa2e1cf971d7a365444e81b11e2e2ac40618109021a17dc2fc85c28bef04d424d81528a2319542fb85111ee23dac6c68eed1c3601fc137803b03a241d40df4511848a144474c45f78c02195403e85f71ee23dac6c68eb71c3609bc02e80d103a21a540df45f780fa01842fb8f971d8609bc0ad86b781a2070434ad0db0d0917de030807d0bee09bc0ad81c10d0a1cfc329867920f219fe0d88d5101a2041a2fbcebd0bee3e9c7d2838704d117e62fc85f71f4d19f687386ba8bf3034403085f908be09a232acf831f6a3bf47ce8db51c5a01f40ad81b10c87074431bd0eb037918067768d611df2380477a8061036201ec0e891268bff049c28bc517038117e614190db0d7517de7d283f104d20e147d145c39cda266c21e83cf078603da28bc88f0cc1144603e82451d86354475e8dfb036209bc0ad81d121d6070226ac7030d7d12ee03091b3097641e2268c5f1055512ee33c873f0d750d5e7d681b11b55067e7bd8175848a3b32034c0d90b0e15f40cf80d9237a12ec0ba80d904060d5c14e85d9129203642eb8295027601a225dc0d9053a302c1ab80d909760a742ec8c8b0446241c0dc88c68977036410185d7052a04ec14e806886af161c2be835704bd118e36086dc876b1d3c32d4357853a036606c917700162e4c06c808100162da45b9805f22ea2d94066810b20fa04e45cc838d21490d360058b8481b30b040ca83b504de0d341ab80d921e907760af83bc81b303641de802122d6077406180830bca17841de815f03ea025a1dec20f074701941d141dd80162e045c985e50bc617642f081f916ba07445048a0506f607721dac0d922d604aa1d1c4eb03490d661c1838f1a110d5e44b8195069b0d341a8c00b17250d362ac80d922d643548b5800b17362df41c7851504de205c268875123110d1e05186430e621c042304333a2be070206cc0d905810c4604390028583002c5b540d981b206520ddc20b0aad06560058b8681b3036487a80d903760652123c00b170106ee043820b038e072c0b081cd00fa002c0dd8b8100162dec8a690c4832b002c0ca8b9284830e1c05141dd866a280a0cac07d00162dec5cb8b7d00c20e0c05186430e621af400591b3048a2da209ec061197103660058b6b00fa156406c808703fe071c0e68aab211a002c5c9800b17360e3c5bd806100162e5c5bb8b5d008a0d6c08fd191012103662ac811f0256036409e8cd716ae14541f883070bb241cc4a4413d8b0e15f413185d704de04f463f8bf71a0a01840ad80d1048a2a5c549853d188a068206cc12b0ab215f42c184fb01b215f42ac858309f604ac08f858704c609bc0ca8c7f17ee34148968245152106560958559023e04f613785870afa098c0058b7b16d233d45cd412b80162df206cc0d919ad047e884817481b331dc66a8b5709ae14544b0406988463332005c00b20fa002c06c81dd068e) (ReplayFast.packedGroup 6 0x193a422d145193a048a321c389231a1c0c2a341bf81da06fc3244637821635421abc5f9014603ac0d88d6f053e0d5a089c027030d03ae2fc815b01d618dc0898e048c6f17e40ad80a3022603ac14f8e28822701fc32140eb908a17e408980eb021218dc7278a05039a073c4478f0a9573056c53cc097039a0b2a31bc10d1d4503ae089884501d63c8c08b84a91e16223c0e6863690af115c2f940eb822621142548c35186617e40ad806100fe03ac7274113908a17e40518113053e0424099800b198229e442b8f529557452403a467f873e0b1418d41138cfe045433f81190226013c061815b1cf644cc312915d0c832a4c0de411389523d4c25481131cba1904757467f82660a7c555804f0016330433f4aab853e3d4c254c1cf0ebd0eee0ad806100fe2aac0e78e5d18ba317c075c0cf226600f431286272182457430690710336448c0e084a901d603b42d482710ed60eec2b986a09557056c3af81bd1cba1a148a49132908b17e4422815b00fe190c68e4a97856e0c3a549c1cd012d2a462d986049517056c68e81d1037a1a148738d5103ef03448a241f383ee17bc0f94845908a35ba53cc15b14af073c1654845908a17e2521c2c506560c0251ac04f018607c404b4845818628140e681cf108a35fa502c15b059527fe80f84be902b205484b87e68c9f084406045f98bf23c4c6c689a90c9e36323a8c737031200c407d903d013d1c0626583008c9f3dec3278e671d6e034408b85cb04d608fc596464f819e3adc32785c98cca050212ac7510e0203cc26280df0b1e09542e4826a9353043c75b499b807a1af24cbc4cb0311258618e83231f1622661f484cb112f0b14180488f809a03f4079809f006240f40c7463780fe206c03880070c6d206e316869d04291d7e0ac803f037a30c403846bb8752050a34ac04502b21976046905d037918e628881bc8bf3028c14f8f7a8a8718d48739144859743ac0de42c985960b242c7445f82261a52130c5b308e618120ecc0710c4a06fe8679144824b1aac35040a381b2028c11f81bf00c209842fc8fb51df23e5c6528ca91c4609bc03e815b03821a1434391252346454c30b91ab0c72068414285a5024a145c32e918908be00140ec85430bfa023c3b284450e1919ee3ac870b091d194e02281db0ebd17e606c80a3037e17e477a8ebd1b2a06c411f80d11b2a2ac40868e6d0cf6055c7a3805302aa1aec11f82150ca61a6233dc19b0c0319ec81181068bf306fc0ad826101b2028c11f85f91c0207440de8d610d0a06c48a988148bf3056c300868521ce454c2fc819a8c0307040de826f03a238b2130c1bf01b2028c130823f1f6a3be47cb826f02b6070434290e710363b0a130c1bf01b2028c1308d950362180242bc04f0cfd1a5602686948c0308fc75e8ab10212043473686010466210e2dd826284c306fc06c80a3047e09844218db51e522274769484382b608fc42188568d73070489286b890af056c11f88150cee44940e0826f1ac23b9444e8e9884c3056c11f82611b6a06c440a86772116449431681bd039a415c7419133021a3b4a130c23f04c12116027809684c3056c1308843836235846a8826f01a207043428653a1ce041a130c15b102a19dc8459125038206f413781cd1ac23a6482b90f7021a391212cc2590b0209820dfc0d9014608fc7768f831ed63dc413786531c3607440df868521ce3adc40dc0d1020d194e7768f831ed60364051823f1b1a194c75b427f8d0e46ac13f4763872a45ca3afc07b21e1047e03d811e8ebb0184840475b80ce408206bc38b01ad186603186188eaf0e1c8cb47558b9e3fea3a8c05320611d3e1c290248c8b01ec32247478baa441239fc00b213d1cde02981868e6b173c83447338b9e413a398c00b201101d602e807480e30174038407380ba01ca03bc05d00ed147e2e8851e8a37174428d45198ba21462215c5d30855109e2e98426897b164c25e44bf8b2612fa090c07d0241066e030819a812301ec04841bd80fe06f2091c07d0245049e03e8126861f018c187408d80f6023219ec08106790c36031830c862b018c18a431380c60c4a092c07d0249068603081a0833b01840ce410780be041a082c05f02090cee040833a867f020419f408f80f6023a11dc597047508e62cb8238847b165c11e43db8b2a0f6a1efc59507bd0f762ca83dc87b316541ec42378b2e08da0e0c07f038117f62e785fc84e71754139442d8ba610b2214c5d3085109de2ea827684eb175413a43d78b2a0f5a0dfc07f037d13062c984c0896f164c25b44b98b2612e2389c7470e251c363ab87548dbf1d5c36f46738e7e19ca326c73f0c991b0e3a78be28c1b1d3c30646a98d861aa2349c6c30d251c2e386870a8deb1c3437a46e38e1a1b8a36cc70d0db11ca639b87288e431cdc39046e18e6e1b8236bc7370dad1c5639b87148ae71d8c2b947238ec61c8a38dc7630e351b0636087348e0b1b0438246ed8d821bb2364c6c10d911c0e38187328cd71cc433540198ea20062363c7510d8d19c63a886708bbf1d7c2ef47598eba177a3aac7550bbd1ce63ad85de8c231d642ef45738e7215ca00cc6110031183630680188d7b017435e481980ba04440d8803d0d79205e10481ca902b018483c47e781a2040602f81008f27019455c476b8b2e45fa357c5d70d5d1cee043903e8387)) (q (ReplayFast.packedGroup 6 0xec32890230c6618ac53a808f00e60e947d2445f9f3a319c75e43a782ae226c844819a861304846ca41c18b863af2090c3b501460484030829d03810956195831a838301fc0e08a750cd60a840a08f22838315647e983891fa904f61c386c2824304f409080a3076a095477e85c91dca380401d807f00c2070403986250c4e18ac36186330cd6023c0a183a71e0907060e08efb035e3ba4184805302b63a641228629037a073439b8031236d0c26700803b1c8a3a6418e815b00fe018412280cd0202194432b90230032422c53a82b5061206841c084a91e010b2e15185f284ab09540d78b451dd1095677e81c198ce3a620bac5b308e61822090c13d076a028c0ba80c5018e04847168fe103823f640ad82cb039a117c4cb8f58838300ec192836300e629ac047412182b601fc030826f03821a1434391252292439c30b866b2312170c090800500e63a8c35d8ede82eb04f41da8175035e056c051825509763d647e28e2d00760aa479482cb039a06242658fd9028219a48a48073064a3f8225dc0a3076a04f40ba81af04aa056c03f806104de07043428687224a4524873866b2312170c25d8dfb1d4600ec0a1807307523b7a25dc3b502b609bc0e086872356067c051425584aa056c13781c10d0a439c2e18b451d5d05d609e83b502ea028a12acb451eb105d60ad86391da609bc25d81c102ea1a1415491491d46226c12a8eaf168a37ea31ccab1048a3f141548f2913363a0c12a8e2d20de07340f6875f1eb104f6051813d053a36aa09ec13d1ac118a634290e7020917261548efa8a2f1104308413d876a36d409e8d50876b028c28b83b4883b12742f943b59b1a107470d803b1ed63bb47c1845f076a3cf43188625011a023c03981cd0b92399c7c88053064a25847c345c9876a1924067869701da055416d818700ae3e1a0cfc2a9033e46ca20ec0a3083a145e14e8f7a883b3dac7768f830a2e3bb47b585f91e263e0c6c6826f083a050c1da8625014601f403985c900ba05640e0912523120ea47c845f981460aa47bd45c9968a3cf228bc005000e145a1dac26f076a45740908013038104861378120848304ec12040eb856e0c32051c0a301d63eb2254c4cf06350d5e319866681d7028c0758f9884ab00ec35e42418422405a075c5f902b603ac0e880a3059636aa075c0a31df6028c71483570bf2028c6d580eb021e3b320e9d14b028503ae075804d036212a47a98fd317ca01c403b804106463f247e684cb07d2290a075ccbf198618a473d40a3814603ac0e98ef91f2e32ac6538e23053e3c6c22f8f4d1b3e0904738805304a9090612080cf0b92433c8c28ec288bf075434a42cb807619720e9c0eb014617e40e982cb1dea38040ad81d1037a1a148a48e991ac206c401d810f00e10b2e22f82cb1c4218e431ec10f1d7918e601d81b10d7918de11682728597056c31b803b059518de0d88dfb01a2043c2548e110c6e010471884cb031207345024637821e1954038445f88be3652288c363011d117e5458d5108be00e4084815b00fa04fc030810b1a3a34e40e88047037a36ec89283e9231203e401580c90c9e372222fc15b1a3a0b2e0e8865c83a717e407581d31dea38040ad81d11ac206c416541d381460d5c14f8f1681d7028c1a880eb1ee23be47cb8d9f053e3c6c12081d31f810eee01a818c84ab045c12a4241821e3b0a0e9cec302b603440e981af1e9a013c12091b100823ee42658189039a18e2120cca7063a0c941918fb91f7a132c2e5850b148613b41f081d982ca06320e9c0d1102a08fc0ec803d1ce2045c44840eb86a2028c0758f6b1926365403081b103a639b41208f171f4a3af477a804d00fa0eec1c283871f460fc47d343bb821e1b0c86686251e8e01c403b8041063a0c8c7cf88991f450906099845e83a73bd40678ebd021a18f2075c5f902b601841a880a3077602ac05680c301d606b40d88d7f172235846e48d6f009e090469c8d5101a2074c084825483a73544027851103a606f2120c63700fe050433286c3070a0e241c38dc31b9a372c27481458c06155a075c3bb018617e40ad80a301d609046098c151ac23c140a28e45009a3a6408784a905963ba40e9c1cd0ea105160ad827b022244cc312862b21824574335819b037a07040e9822f04ea44f43a9848d028909061dd80c301d617e40518ad10482045c40c8abd021201fc71e80d10c860e1c85346439d26195403b832307e23a2a120c15b110209040878a571d5e28140e6888e848322042548a0514f2073402680a90156018403f809f06a609044478eaf1ec6227411f82950bea180c3218f6494f328140e684a9111e3d82440cad910bd190636186470c4a466456a40eb81d63b921ddc5f902b6018405183bb035a06c46bf8dc9009e2b021ddc8810bf2056c55c83bb1ac21904722804d14f12af667d8cff0c523a4255cc0eb02323b92440c5f902b6018403f8083014622040d681b11afe37240278abc91032b4c1dd8d611d32043c440464182b6044489984a90c4a3ba48ae804f0c810eee56985f915a22ae4026804f07762b66088810f1c792b5603a800906192b4e05180eb053e3b92449c893228917e62fc8eec95a317e46e4806100fe183c1c383851b960fc46e14ac1810601fc55ec64f231a468c320464f87020e1c1c283891b96370c6e6813b00ce) (ReplayFast.packedGroup 6 0x77c3ea46af8b621aba3acc27b0c0d028e0ef80a30fa919ee0ed8e1e881705e426040a38802028c2ea87c508161ef422385950f421e9c33d87b30112020c017801d07561edc282853106020de2051c7590f562ecc3e0879b0112021404380a3015e0294015801d08461004207815301ea1e845f68780976716b43e084010f4208bc22d87c50f7a110422e85950fae182413d8b968f9f1f3c6fe83551bed1f3e1ad835d1db11e6e058802d03451d663cd80b1015e02945d98bbd081e17c414a81530559182e3ac849083bf077c3d5451d88aa30520efc7a103be14745ed87c50f82114c3d385a30b22175460a87b7088a170228ec7a103be30643e287bd0a3a30543db451d8f4e08bc2c885d508961d4c39187cf03722e5c13d827d0fae2fd43e083b9200e147422d853b0c1530663cd87a103be022404387c5089a11543e781b90f821edc19a8f9896d71bd41eb41df8f421eac0ef8bdb0f8211042c885d516d61e9e29387ce83bf1e6c3d585a30b22175404180870f7a111c3d385bf0e86414c386876b03be075c70f482d8a5a20b2609c74320a6462a3cdc79b182530562988bfa8fff14943ff4c13979e1e82607c53b0c0d3036041801d010e00b40c681fa978b020c04381f903e614dc5e24c0b8972302638a86a6979f09e4041808704462f3a601c22b04711e6e3cd87ae98031c0c8c64befa0861daa5f6c087010a1f3c0dc8e971c86042c771479b97de1e6c01681cd003a061c60080b1005a068c0438f3717da3d040d88d7497db021c058802d03460a745f64c0182ee1e9a3aac59104fa1d525ffc14f04d51a96352876a97db2fb43d54bfd8e86414c3b54bfb8112020c1bd4bf7894a12e25fac089010a11b421c4bef83721f3a416c52710592fb67a28ea7048a3cda5f4c3b907b12f6e0448085089e2f6a28fc3350a3d2f9e1ec8be384721bde35486f697b70f0c21d4bd9803a00b40c344e189c2163a5ebc27901060074043802d205618e631c81fa979f14cc0fc4bcd8e721c5425b4bcb8e52146a5e2c01d005a063234bc6970a352ef6044808517770f1c23e843c976f17543864b978baa2e5a5dac2bb16a11886310874c976702240428baf878e10ea5d5c23917471aa45d14ba984f2088c1594a8b95160f5a5d3c5f105652e962c885bf0e861c44386856709712e8e3a685be9743081c0b381a49737424c0804b9984022e3a4dbc9cf13860b744db4b978a4e06e43a9913d04e505be0b6816f0b1d2e4e03f918c971f057c0d2460d80c2055c3064255858a09525c5c34b183e11443a84b87826e04a25c2c0c7170304cc0604b7d818e04d40604b7b9e42209e7d582a11f851d863b08740903f3ffc2df481d903e207416f8826903f0b8416d881e96ef0d6c1aa8de496e70b7419a8fe696d72ab47fa45ff8bfe0c325b4c39f0c0913ce0618dea85a30fc4168860509e60c6a5b2c42306752d7628a833c8eb31c2c3ac4b5987062d3a2a3c5150a8d2d56043820901812d4e06680d11ba92d4600c8626969f017c8524b4d80ae2d2e265818c9673015c01b4221844209e429c809503f12cde26685350a6e027a596c1db21de0242560c39715812c5672083f11c752bf687481048e13111c384848e95cb0ff420282fc95b707bc062809a95b309f47fa8ff920992b5625184b895a7128c8474ad188a617ca07ec0db025103de07e801f01ed2b06166831a957b1c4c39343058a5e17ca17dc2fb00460c1255cc05106de0b1c17e4ab184561aa411b4a8b8dea1d6253cc45d0882124252bc5230cbd15b63778711096e15b41eb4a0587860faa4d4c2f307d5266e2dd83fa932f1ce4394851e92c31c8c346489985e61332448c5bb04b9223e22e842a91031bd43a585be90331d0c2df47098e0e1c24377874507b2158c2df475f8ebe08e240ac4af095a00da3afc5650b7d1d461e384368e6f08745d5442d888610b235dc55301811a4e34981e28d7316cc30446978e521ce234ac5df0abe16fa13bc753045a44f413b468788fa1822342c22d04ed19ae0b081c48cbf020403f865e8ccf16fc3a287268cbf129428f442d877210b232ec0610da644348459113001e0672327c08301860302324c01f030d0d5e2f785f106e905060a083570119190e0288098850b09bc142463f8c2a307c16390108c7b014c0c64281861e0a0403a46398b360632314c04106420c3c2ffc28100e517e6012905e8b9316cc30345c3848a0402254c3c7089a11a421a4333826204a20cfc04706c60242090c12920f6038c21a40a3814604840cf8d95066618f478b433385523e620cfc1210952067c1998ee5021e3a6222fc03f00e90cce0cf80a30242117c25483330b86043c14e8ecc8b870a7479144bb89760e1c1c88fec89773fcc1c28fee8667056c030807f0b9209bc19985c30976034408782450bfe197c79a45c382b6172403083330bf2043c76f83850b8517e6799838507e23cba2e4cf29021e3b4a2e1c3f11db5067e05185c90146117c150815b0552067c7e244bb9dbe0e1c77044a988be028c6b08dab09520a746da44a98c7e35420cfc26f0d72067a22fc1211b1a17e44d48f12859f0b44167858e866701fc137833283830a9c2f94121814604840e0829d1f31109e2a88604876b0ee4213430987d20c020e0c1211dea3e741da830900fa0184051845f035e3d1c5a28e210382))) (q (q (ReplayFast.packedGroup 6 0x1c06014801b0e0112863f687090fc10ed6012801b01f507b618e8cb118e2019c0328029004a006c01383b503da32ec6d48f791d963f4464a84a11cf20fa420b830102120fcc1f684c30996163c7a8889b0c4a433c4298104894307b403383b51b52325476580651ef20eac073810d019a20f431286270c5a433c319869d0b863f0c4d48e2715ba1284150811a89430ed403381ed1b523b2c08680e709412b7603380651ef2029c00d8fab189a2a4c10b49a980ce36a401e808e907b019c6d48ecb021a01947bc889b1ea21dd62658c488e7b01ec01d911c83db1cf419283b5063a31c403381ed021220f463c87751daa043c79543058b360c1241ec1ed02121cf41da80b5014e20f40a983a8907b04440878b148753019c750810d1c9907b639e8325076a0ea41d5831d00ce0194014801b004e20f4250840313520c0464c8ed51f0a04640668f2b230a194481186330c56226c8998f5b1f6e07b40c549a993520c9403380650036009c64c8ed51f0a04640668f2b230a194481186330c56226c8998f5b1f6e061c0f6c1cd03da191471749a98b3632c40338065098626a47c783f307da32dc2c749a98996019c4d48ead035e226c312805b15731dbc36149a980ce26a4312889b1cb644cc7a58265053a32cc7ab49a980b6433c8a2800d0d85214e11f823489430c941da83ab063a31c43ca87850b8a1d0c3a487410e221c847fb84a10f1a105c3c8c3c1097b115c4d444a1897a1e3c250853b0a961e5c26fc59f0bf912f62d084a309be12f40d787828943019c03285b709f6128425b85230f2120f608b877c8e7b0ed40338dc7107a0ea439e8109022e34dc0338c651a9d20f6033808100fa370c6af84330bf11cf603383b5016a029c39e81531ad91cf61da80671a9e31c418e841707521ddc39e8d368ef704640a94775822e0fa420b473d819a042c65143b5863e0c8c1d483ab18e202e405a8025076a369c6df87750ef6121c39e85f51a9a01946c4805b00fa09a46d8860315ba37023bdc02500360f0c22791b707d51dde012801b01e51dd618f83231a9a0c7420b90190212045c6b58c99019a4514328897d0eea10644228d5d086636ec19dc2bb06751dd66a680b5004a123439ed05f1ab9123603e90a6876b0c8c1d483ab063a31c46578417021232e41da8daf1a961dcc23e85f9214e356a1daccaf063a31c41d583a9064632e42d98417021200a400d8301099613f4261859b1962019480c811718260fb423e858f045217e439e83b51a56348c2468d248e7b01946b28d431aae123639e90a6876b08a4014801b063a0c0426584fd06460ea4032848d0eea351c6a2873d0092055c6a080cf076917e605a85f8876b016c8c486470032466418583b48eeb0c74032805b019a45148738775222601ec0408d13157236323bac0cd04521cf45a743b59066214c18a85c505761d0437c83b510791cf6040807d0ef61dd43bb842d09a613642ca85d307721cf2609c05b0c0a355469e8559019a304c8a2876f21d132e66388417021200a400d83010996166c17e8ca51962019c0328cb91b5e36446c18d55022e34f402480cd228a19443198cbd0be60a5c6dc8cb30b76098c2c683fa997b0dc40478d20997331c420b802900360c04261859b05fa329465880b9016a00941f683f3090e163c22885f319720a5c14d80fb023532e620b81091972019402d8d871a961dcc6d2824515f932e620b8cb784ca00940138234995f32c46574cb380b609143b88afc996302e405a85d70bb2121c36d4caf863a32941f2831f075631c43ce4cab8e8632a68298236982701946c88d83035a368a3e3c17b0ed51ed660985c48f3b16742f982790fa21e8c3ce87b50b8a0bcc3a187c70e22329e0bf852b09813296014801b0a62132417f477380f602043b98d1906de36aa651cb4f08061db264fcc951b510a0600b80070501102e295840a993b0c9476a4c9980ce326464dc323064a3a1264cc067192f34dc18f8d3481ff03fc8514c9586460c947e34c938052006c2648300992314dc8154c8f8a6e17ca646c0e907bd322e85a889a8c530adc3144c8980ce01946c58f3b03663dba643c0651b1e3cfc0d98f72990b302411b47db8fb603a43f04c7198e204242008c790b9631fc641cc83190a34c40858d4a990b35a4641cc83021e044471c4c839c96043474f46018c02068263fc025003603e263ec10d1d9d31e605a80a702a531de6d78ed1021a39fa638c40f0ef931b600d80270a6a319e29c818e98cb03345a74c61821e044471f4bf597ea1df262fc0671d9636a40878f2098bb06c40d78f4898b706c43c14c519d9e36b40878f24989b019c6d481b11f55312600d8027031918e62f58638988b18ac3688323061a002403946198c320672620c15703392aae55586e8987b0e7c18d4c3b89e22e3a0a2c0ad0156051261ac36f06930b1c1a44c338b6a181a618c05f231930a60618096984b0f24169858e908b03440858844980330042a24c2385f2014c2664c2182a2127a60dc7390e52146260cc63f2029305639186a090db238c43680e912712fd63d180e90f712fb62a585b10c092f9e1e08bb38b76163a3e0c2df0f67129425b47af8ac615945f347ab8b6a0a2c30447a7878e10d456083fa8f43014404f46a58b2e1a923cdcf671ef614547c041df979e028e3d780a3080e) (ReplayFast.packedGroup 6 0x19c0358da90bee35b461a848900ce353c628c0cd021645148738669028530d60338d4f00d636a42fb8d6d019a042c8a290e70cd237140a18c13891607b25eac0a7003607a404b4bd180fe056c00c484d8086023a2fbc11900ca019c6c58d4f016a029c01285f71b8e0a7c6d98dc5070e09a40948d5e8fbf010c07644e1816a009409441178052006c2298c12822b16241f5406b822a01ac03384e100d604543ef81169063019c6b58d71063e35b23f0c31f1b1d1e7668f831f1a351e5e03d805b109a41da39ec06709c3317c6d443e39a9a0f6e18f8d52822f326469d4115822e0c9408a80671f9e1f7c74641d38b6e0fea0ccc1db0121045e033806b022a3f1c3ef8e84822b0c8c190806b00ce3a2427081d308b60c8c190839100d60c7403380651f963b646738ce31f12172c418841707c60fec2dd85b30fc2016c087876d0f2a32cc65e879680d70c74014801b00d60bf4201801b063a00a403581150b960bf41f081d308b6019c1fd85bb04d501ae08a802500360f6c3ce865b03a6045c1c88115063a21240328d3b0b9638fc7348bd517a21cf46f5837106de0dcc74882bb059639cc04081b100b632fc889810900d6443406983150026066486e473d86a6016c39e479d83a6045c1c88115063a0c8c3ce82f3186a122424590191a4d30d661a835300b6330261ac07b010234341b78d388f3b00a400d831d06020f9408a85cb0cb60d4c16b85310f39045e08a81d300ce045c7468c350912122c56e8e4c986b019c69b8e3b070e0194732831d00b600a400d8c51186a444c32391530dda330c17f83530761330e2658e5b035e055c866819b1c9a091414f8e809983191c37683b098a310641c3805b18a20d1a645c157033531460538067003601ec0408de71d160dbc04c4c358172019c03d80811bce30d47454117822e04522fcc0670b1215fc1fd411580ce04541f483b59a6239e41918e7c822b074c18e806500b617e41c883b51cfa36b47678f7d0e0204547aa8c511e4a00fc0d780710c4a433c8c2800d19150ed62fc8323076a34c22fcc067076a39e208ac1150bf1187e30f83d6997f06c43618b4f0c4a00140384cbd84861cd265cc0b9005230dc14f80d8996f33cc1928cde9963302426043a7835e0e9a657cc7100ce019479d8e1918ff00fc0ed864514d601c2638c213036232223b0c7610d45304e22a82fc97d3029c00d80989747029c00d809696bf454c0ce49a9835a1d72426c0b7004e07340e2884d1a22073c68a484d83a2076c6ba48498052006c2ce859b0601211e84c812a907301a41a844939b920d7468f42bf88862fa20e9c2bf0926074a418c3fd18fd200e5d1918a8f133cac1918f2c8bf30fa463f411787d2045a249c3fd0769045e08b8c7e87b70fa408b80f4857f074c249831d18e2212415f85f9108e16842df874320a61bbc41c83210f120f6c20b878b18f226a21edc40310620f6c2b88239100520e60e98025003646dc2498c71109217e442385a10b7e1d047fb87430dde0afc0e980651b0e36bc26b8dad063e369c1f4883107be110c2fe883908fa21322fcc1d3063a00a400d8b5f0926074c15f85f91826317e6d3831f1b59304e3ef81d28bf30c74014801b0bf22d7e1f487e389fa0c022fcc3230bf11e2608b8b5e8bf3019c3f1806f0f16138608b8852857f074c1da82bf0926100c5af42bf83a6019c60942498e86414c60141d383a609240338d3709262d7c249824900ce3a340e9840300ce34dc64c80651cca0c7438084e11cb5074e12480671a6e3a341928c991d1e38ec0328e6509260c7424d8e4d021e0afc20987011cb6074c44d42bf80ce34dc71d8e8f093639340878e790b961e541fe878708e611a43cb87890d46110c3a186ef07bd09261248493057e17e25b1c1b10fc517e619083230bf23a225afc78b00de1f8a2fcc5f90eea397a2fcc0651cd213860d787e2857f0c74124832106463a541fe806508d238fc7348e890e02126c72f85f91ca2391c63080d10caa226a124c249057b101c6384249892634f40328d2b1a462d84698865b063a0fb41f9824908d20ff424b8d3b19320e1464985f90be6349413482971a6509265b180651a56348c5af831d00b61de44248d3b19320e141218d3f0492133c2ac8d2f00ca34ac3f1850b035a132c69442498ef2211c5b180651a56348c5af8b610cb6016c12182491a7e08a42704249a226443418a8015057e0af486e82490eed090e26b9113221a0c5400a82bf057a437412482430eef16fc2b98740892712240f684930eee34ea368c6d1221a408c889800d22891dde244877698271f7c6d447778eee07b424981171b592c56252852309711b662e2879489a7171419386d90e9503562ad82ca81a7016c8c4918d0eba006484584d909a6034c06a819b0ae603fc3a085bf0f291f8605a80a702a63cb2249c4930fc21f7e08b87768943414c11e449383da019c74681ed06423a2425087df0926312472f449380ca39a40d7803f18e21fb42e2874b0e16124c63086bc8fbf01947348c7105e6132c72f81af0fda1f7c2e284492075128618e83211d1201947348c710e02397c0d784a095bb046463c47e183da39f43f0811518f11f8618e8c710fc2042462f8321082e26a61f48ec9021e3c7a3f0c7e10ef9214e7e7883d86423f2a3f0c40307691c267bb81b11f51)) (q (ReplayFast.packedGroup 6 0xdb41a5436b80d6012c121c3fd17e9012e20481ed00d607bc121804b06d60e1408c8109019a150c6098779169d150e1c280cd1ade02045a7436b9b920e2c040810918c9012e025831d0052006c1b5840305f90dae18e804b005202e461b884903de0dac1b682cb00960dbc18e824303de0464032854300f6347c6878d131a2e304c3bc84130e0234440d6876e8bef1dd46b1454380960dbc1a98243021201ac06681ed0a8617dc68f4543821201ac066854310991db62bc857507f507ae032805b003207ac3b6815b02b235ca3b6c0651b0a055c6ba41eb816e009c0f581c481db061c266404b83da090c084806b0f1a02dc013804b00fe072c6cb404b9b7a012c15b876d019a016c3cb863320e22f4400c8d9702ae360407682db011e463c3ce47978ca245123c6c24303de0464418810900d6304c3b9c77302851e1635891a317251dce06688928ee3408c8a2476d80ca1f846c4465580f6020470d424383da0c8c190806b007a002c0f7811902120c74032864d04861cf43b68f890caa01c406a8775190d1db618e83210646193465987710caa002c44d876c8ee30c7419083230c9a002c066877501aa32647dd476d81aa3d3a39ec31d06420c8c326803d019a019c03287891e2a1db470387750e7a3c323b6c76d0eea3c323b6c0651e2a00f4005805b02ae2fa41b9836f05963ccc78e808105762d44899473d82ae06bc03d889b0c4a187e860860d06160672121c06b03da07bc2048323064200f408c8109019a0c74033806500b600a400d82430f123c541f283a50e020bf47038f0d06d601ec44d8157176a3cca121c1ed064601ac066831d04860f941d291850052006c17e8353007a019432890230c6618ac04780711c3a06bc3808e12848710fc0f68323064207bc03580b5004a172c121845108ae417c77f88450fa21ee42e283b90c3d198637783d6848710fc0f781ed06420c8c2e58ce319ce01947c480a700b6006c04c8e3300f61f0c3e885c50e961c2c2478391197e090c7dd85591fd519364248ce483df01ac0f781ed0c9a352c1918c7c8c9b01ac0f7810d0e7a1db40f7806b021a0c741a6810901ce320c5c18dad0cc235e40f6838500ca361c08b864d1a321dc40e08d99035a1e5a3b8c3fd19251db60f7810900d6039c63c8c828cc3006c18e802909960bfc38083e5004e319c0f7806b021a2e0c1a6801b004e40a40c745f7870a2d3a0f7c1ef063a01ac6a580cd1b5a07b41c2831f1b4e352c014801b169e328c3b9835305f90e96014801b06e232220f7c1ed0646019c03281ef10a63df444d87751ea907be31381ef074a01ac0f683231d9e033418e90710c6600f4014801b0bee0bf45f483d10fbe38aa2fbc35306de023c71543a580d607b41918ecf019a01947be86270c4a00f418e805b0052006c7e98081057618345e88f551f361c0426583e505fe2f54636837a85b303348a241ef83da0c841918fca83db019c2fb82d903da32547e741ed80d6019c16c8ecb0bee04340328f790036009c0f6862511362d2c7a841ed85b217dc03580671d96043406681ef1f9e07b424d8fd1070e0e9413d813f16f6019c0328f7900b606c455c41ed8bee0b64033806b1d9604347e780651ef2016c0f68fd1070e19847d58c3522662ae4312466185b217dc03580671d96043406681ef1f9e07b47e8838705420e960338ecb00ca3de402d82591f8609143b890e083db0b6403381ef1d963f3c0328f7908b607b41d2866104f6091412c880e8cc3019c41343a58bee019c16c8fcf08b607b40328b631ef10b6618e82d9109201ac2fb81ef0552019c36781190eea317c1d2810d1d823ab43298df90c9b02d4053801b02a6025c04c849d06e640a21d2c5f700d607bc154806705b21dd462f8119007a19340388625219e0e9462d8ec1019a170c14f8fb2874b019c3ba82a9007a01947b7806700ca04643b6805b18be01c431286c3074a0e0c3c28caf06de3e2a326c5f703de019c08c82a900ca3e3462d8fbe85b307bc05a80a70232054c2fb806703de32dc367849d05b20ea615285f285b307bc2fb806b0b96046416c810d0f2a0ea41fe8786875317143a18521063a14c4297881d0f0a1e34225856c85b3019c64e8edc83df17dc03580670cc23c845498f1905b22fa45d181ef00ce30bc36782cb06e2313216cc0671d4203340328f1101ce0ea401e831d00b600a400d8e0300f6193431a808d011e07341a981131e12226c0ab8627003241c416c80ed1e560f4417e464d80ce3a8406680651e22039c1d4803d063a4524326889b01da3c241e88701189b3cac1928f30952701ac33085f700ce3a8406680e70752019478891330c4e19c48388633007a03b41e88f3100ca019c78881b1063a029c014801b064a1e2438082fd06023c241a984b502ae023c0c08a931c05198633085f700d604440338065189a3e3476e8fbf1967033464c4c4d8bee01ac088803d063a019c03283251826050c33491490c9a01c462f8cb322663ad46268f849967019c7db8ec1189b1c0406683d101d930d60338065189a3de2609c489182519862fb806b0222039c03380650efa046c2708c351f1a3b74781829d0cc23f7a61ac5f700d6044461a8c708cab033432a4c998caa44ca644c3e505f931c660987c298bf31c40338c89035e3d2a61ac4090ef9044e00d81128bef) (q (ReplayFast.packedGroup 6 0x20403f87a1013e008402781c51f4e3d1c7cf8d951f4a3c5c215832515561d5a26cc7a507c60d4c26980ad0696008c299809e89a70f8c1a98533013912de2a1842b82f605dc3fd430f80fa01fc34241e38f4a0f8c2f6852100fa020403d807f08b60c3c269852f109e05fc0f1868f0d1a1a4482186f90dc610ac1b3883f05ae0b8441a83c3096d0c3e3d285970a4201ec03f85d1061e17dc2ad81730bbe1a4c26c455b8ab601fc0408f470a5e14cc7cb807f010236540d985428bef0c3c3d28533016a17dc05581c5004205842ad852f010201ec30686550bf23842306c3e306a6027a2fbc7a50a6602d4187852f0bee156c0c4807b0102384432a852f0bf3388c0d685428bef0f8c1a9809c8a871f940bf87d8861f1e94297859707c614cc2e883530a42004400180a100fa020403d807f07320d2c30a803500460b1c1668433031e07246ff8ee71de23bcc56d8ef71dde356418f81b300ea1894859830f094e265a270c4d709f61f2a26cc3e30a42020403d85330a5e1fec32f872b0dc60d9c17082dd0ff20ffc3f944d38a661ff2264c5970baa1ce225bc3eb01ce08f224bc15f03450f8e29783e30a6220a21f1c53107c5104e32f817f0d261cb21f1c5330a4201ec03f87f502fe20ac0f189610cbd0ec61458c32875305e42958ad4874b08040d443738062007c0c6436b82be069a185c01106190a0684980728487073c10a41ef850218620f6c3a10276180c24341eb82b606820dfc47d0ea1060602980fa82af110c2258926823f0b8416f89b4822f07942658161031503fe1e1843681ab04e407e40cf8712047a02dc59f00b502de2748c3c816b059c39d409b873210cc243406b80d6026c45d817b1195026e0bb817911c501ae44f88b102fe2282025c02301e500f62bf85770b06162482d8201034900a60288096804f4434186401b8a5212da00cc5292001002e0f7801b15ba002c0f6806b0032350c6388d5280332b740738065007a0c8c00c8eb90eea3ac40d78ea518c2226c31290c100ca3ae40ab819d0616138474d807d019e183200dc00b003607b400c80270eea3512013c00b00360c740f7867503da0064424811700d6102406a8d4900ca351c0d6878307fa1f6a00dc31d03da002c00c8117109219d40f7806b01ce02dc03280290036009c01e83231d72012c7528c610136104c1808701096a3ac40d781571136189c3388181039a035476281cf038a3afa04dc00b03da0c8c18e8019109219d40f7809b01aa3b1204dc00b03da0c8c0328c5b1d71012e08b8849194a19d41d4401987c60c841918ed8801707b40338019016a0c84191804b00161e2424d809b1fd1002e02581ef03da02d4190832300320c7432680651f1201ac086800b1966026c7dd8fe90ab6125c165404b83de02d42e5806b021a00f4025836a81a7115c1f5409b891201ac05a810d03da0c8402580cd072245141fe8659080e1e1c382879508c2026c2e240b9863e373a05ac06b0096006405c810b048602d405381531061006602581ef00d60b5c00c85cb01a6042c3ca84d303de172c025806b01a6042c066831d007a06fc24480d318a201aa069c31d0052006c06987e303de172c025806b003203fc0f582d706e60c9c36b87490db10dce035803d07fa01ac0f7804b003203fc0f585cb06d70c741b540ff81a607bc2e5831d009601ac07f803d021a0dcc1fe836a86e700a400d87e281ff07bc3ba80d30b96006416b804b00ce01941938d8f1b021b5c3a48c79093616dc2fc84fb0ab217146d081ad0fd9034e025837301fe31e41fe801905ae01ac08683270dae1d2403281ef1b1e172c0f680d309b216fc41b80e9101503fe18e81ef01fe21241b985cb00320b5c025806b0f2a1e3c2d085bf0e921b5c193803d06d6045c1fe8c9307510dce0f785cb00320b5c02581ed00d60c740f587950f1e16842df87490dae0c9c01e836b022e1cf21b6c44307720f5a1b5c0cd037f105c1e881be83d704346b840ff99721a02069c83301d2202205cc04b0ef9026e3a184430772198202dd0670bf90066025806b0052006c00c810b18261e2c572804b00d6016c1798bf480b701ac00c810b00960c74609878b0052006c1fe83008093055c4d4401983da0c8c18e8849009601ac0f780e70172006463c86811a1e172c1d280d5082e359c02d836f0f2235bc04082bb009231246b1404983da0c8c0328d6503de172c5b68b71070a012c035804902ae06b4069405b80ca3594053802900360bfc04d84b5099607346b1804902ae06b40c086730d32085200cc0b903da0c740f7806b022e00644248ca519720ea200cc02900362b941918019009217da00cc3231a1e0dbc6b782bb01020dcc1a980651aca0c743408849022e03546b38385019a016c0f584cb1ac6055c0d68543003203fc33b819a83d702043408489076217cc3738c4903d502e60f6804b00d603340f7804317ea02e41fe8c7907ca0c74014801b0d020dac17f84c90c3d0dae045831d194a0dea05cc06b03da07bc0258bf507ca010c191831d109202e40328029186e0dac1b6866f06a60bcc63c8d65059631246b38d63035a2cb2337c31d06da0dac01480b9186e01ac0f681ef00962fd41f28043019a006c17f861f896a01ec191831d1092019463c8d6509960b2c6b18d6702ae06b40ed81810c3e19ba1b6c0b90052) (ReplayFast.packedGroup 6 0x3db462e8d9898db08d416443c980aa03e206fc0dd01be163a16ac3c905a92a36116822b15192ff65fe86a298cf15640fa4b4393ba065c5a14343a02a18fc1a1901a98c33b646a683231da92c660bf8b188a33129428c4c5f87362fc257ac2e115e9316e2398bec95eb0b7c57a4c5185ba102a589cc11210d20fe58984b88e27168c38942e985d20faa25fc52b097d1c4e2528523107d12fe2c9817f0c221c4c821823d046e039c2b784bf07d53136298837e947314ac2918a388efb1df461a478582b61e1237bc5d316590f7637b83dc97e302245f8477584561dd241ac17f106a27da25fc2d7097d31262988672986b129428d4bf782f62fda426c5d1109921e60bc8878983b0b7c1b64bf7900a30245fb4c1b82fe305e6428bf697971ce42528bca8ff3065c26e4365866a0d92169c2d30ff11ec62c987b087bf03a41ef4c13841617222fbc5910bed30461cc8614980f0f242c74c0586620b5c1ba4be98de20db25f1c57116c51d960748be3057d17f638687650bf92f9e2e785d116912f561cc834a97a303a415f4a6384ca2242370c3b9066a0b6c1d583d706ca1b843794a1f8ba22cb2508d03b0b7d27ce4f9852d0a4a287a4f9cb0d0a4e28423fec7fd14c627ca5dac021006a0bf259dc56310511a562e88b3a8b831a5435482370ad615942e04ba38b4616845544b858456168c1254ab78b3e168c2d08ab694c714b45314b7b8892110452e4b7187821e2a5acc08116b105c6257817096db165c80e46958e9a1a52592c2c7069528ee51d85250a4e286a51dca3b0a5a2c92591cb230a4a149c50c4b23947214b45914777876e15c43bb4b6b8a5e19ca5b1c177046d1dde3bb83ea96a305cc89a4b4b82ca061a59dc5cf0ba62cea598c17710092cb62d187cc96430b1c1a7472d8e5a157c2b58baa96331a8c58bd0010e8615bc6544b138aca321257ec5cf0b3e2b962948a4095bb3fa47f883211b9d2b6e0bd88b495b3302456a47fb8a561fea55cc95b0a56233a4bbc17f02f625da558cab1088a110458b4ab1966211245894aad88ba21123fdc17f0ff512c62dc84b10b1d2a4e0bf817b12fd29c64aa84411295297e52f844514e12a2e2c885a68e5b16443964a858756123a525cf7d036236b2512c527144929062c885c0945f16fc2cf85a112c9285e2cf85a11641276e0bb89da942b148c29388ca936b1e5c47c49a9926211244aa4997929e1124495496191c2112446d4959889e0f0c49bc05700a60faa076c52f01d91fee2cb87fa8cab14bc30a834f07361954076488f88ba223a44dc5330ca9224e49a8441126d207e291881f0f65223e3ff90851089214e295870c909f2dac38b484da03e1eca424c0570601211629e85a50bf920fe0bc9000906f110c223894287bf2f8c1ef483582f62602419c44711ed20c638d8740905708ac2d485729053165454547978f2e3fd2413c44711c1207682c8ff51481203e86889f6901714ec2ae480982fe2016115823685a7148c16940ed806a008c07647ff894e14f428c47fd8a4e14944f447fb9562177a3fcc7f90a5614a450b47f9945e14b458c42d38a4e149450a40ed85a60b1c07647f5899a141c17e46678cce14623f9c7f3124a112449b47f38896111c49447ed809e02623d7c5a10f9908ee38b87190d521bd43f6823a87b31ebc1ec47ed8ae20f723f2c5950b4d1f8e292852312551f8633b834a8fbf05ec56a47db8a0625623e6c5970b811f26166839706951f061dc875e8f63174425285230f3b407c25c4797845632aa3cac5d1094a148c60d45f98bf220123c7c4ab0b6e163a3c5c5d70f1508e68c5823904562a3a37cc6f90b7d1e3682a85c48f1716cc2c7478783d20dfa3c1c2790ce51df639387130f651de6019802301f11dde07382388eeb03a411c476185a6307a3afc5d1094e16843bb4751a3164154351473d8736082c0e58035183d0f662df874320a61bbc1ec473b8b3e199a396c70d0c221d0c821875e8e57103c07b470181d221d237cc4a10e851b661e5858e8d2709ec3b046918b120392346c3cb01c91a16011818c8d0315d42f9467787361572339c5990be519c681c85c48cdf1a14825876a849309247fa466185ee197e0c284cc8cab088c2ae464d80be2bf2005c00b0f6117e62c985f88c731d6c1fd461f815602a40e58031025118662d5860881b7036c07d460d841615722fcc5d10a4617e21ecc3d90ae208e213bc5d504ed17e625289968bef173c2cf85c08b4f2ab42e2455b8baa174452545438b9e174454242d187ea0b42270c5a715b113662f38638833301140cc44d38a461f0225bc59d17cd104e1018b8487c71104447411780ae045a04dc139013507be03e85d90102305c8198c1100fe301c8b58c05216230742c1857d09c1078e2ec812d006641ec05e8c1f026e036201ec4e50079063e29687fe816b01ec03f87cd0f3e104c3e440a183c6028403d80810a6614bc3d280b50312384205ac52f0a6612da050c0a103c601ec03f87a50a6614bc0c484b71c1502863d2853307c60d4c05080210046071405f834a81431e9429983e306a6028401a834b017e071a050c7a50a6602d429781e307c60d4c050807b038a063c05f820b03fe0d2c16684b71c26383c70a8d111c12383419184d7036207ba215c4d703dd078e3d281e309b2134c06180ab0a660f8c1a9852f0006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x424c5ef416b82d205ac5cf8b9d07f137c60878dd29b9f0e1c8064b3980fe444a164c2c9167137362ac8dee842f377c0d98ba1042e073c6ee445f89e634346e481b308bd372e14e8de09b930c8c686472f9b72376c397910d0e060e4c0318dc5099e2e845c98ddc9b8b0c8c1c983129b87094c6f04dc19bd636e66868db583620c8c21541c3870a37aa0aac0610eba41dc0aa815b039a070c6ee4da98c0632ca195c32b016d2b5e2e88ad6943714ac2948a1a87f30fd41f7858e87ef0fdc1fc905a956b3fd455a41d59b5207540e78df49b5337c40e88ea89b4732744484da190c2231407488ba95af174c2ea8ad69b3f2ddc7444aab95563a441ae8dea95570d8c1aa8de88d632aac3584d938572364a6cac38902053556028859b0b3a35526c9c3550d621454373897d067903ee02a80fa9aab0b1c6aa46b186aa1ac26c8c10901ed36361908cf29b0b44fc1d74d83969e0de4437c015061920ee437893b01d22392217c139085e41ea380c70111d5209622388aa8f8b038409447bd8a6a20923dbc7bd0896111c3db851d0f89209622b82f306f9208e41d88250882208a41dc445089220ea3b2c22d0ec935de0ea81d11cad345e14581748f2b164c3ca4d158c6a44346834d119a2a35dc68881cf1a2d35de0e881d51aed35d60dc867a9a2b34546ba81db1b2535fe01a8033046935ce2998672822b115c179811511312fde2918bf69ae3242422389049adf24fc22389549adb17746a64d6b888e24e26b2c907088624126b1c5d70be5358648384411211197e29b82f90cbd357e0fd80c50131356e23e8a9094ef0c8c62c44d9805a021c00e808309b2028a41fc529107d27b61b7864293b7263453b817913d90eee02b83bb060125de4bb89db145115be2b782369ab3166c03548198a5620626abc09503f935561b78302979b128c5e6484d8a462132213c483084d354e49f80e911d135460bd8bfc8ff316a43fc471b845616a40cb8b6309ba1c6c35047b581ce1ed206ac0d508691d6629d8758903305fc41f456d8ada20626a6c17b107d2dee5bd803699c30e846704d4b8b661214304462184fa168c12586210d45092e0cb824a9a8f01746a34d498bca17840fa88469a8f017c0318d4e8c7b057c31e4b198b3e14ac58c4d4584da0a2c61982b1029a1aea6a1c59d0bb2113c2f944df88ba137a6a0c5ed0be207e24f2ca0713ca05ec4b84273996e0b1c06c422f84fa08bc139442b872610aa69fc20b039534f666e86089a6f277c4c9817f12fd29f60bb817914f934d669a8a3f02ee27f269ac17b02f2278a699c03f00e5349e32480f29a4b06a40d2825720b5048e06881229a4705bc0e24d2189ca163a682c1e30581336e01d807284eb08bc13a4c6d9a0a336c69746c9806a00cc636463b8d9218ea68fc167040e068a68cc011002e1d7267bc03d173213325eac2c717a9123e1ca8389091d2e9602f806104991a0e2998682962f083c0d4483f962e158441f4b17962e16fa358c383075d09fe2c98ba50ac2157c3ce426d82920a24158415d84da057413f86b08e53129438a872919ee12e2689c2792369343e02b8ccc9797164c5e5454180ba1502685d05b034d342627882549a0f0e2c15d830c85370a6c2f94d058222043c71b40ff889e03fa681c28b04d53406299902a849708bc1254cff878e11f41fd4cfba0a6175411685730e1a10fc3bb4cf98a461c448418ad519ef224c0b981b703e933d62c5826299e304542664c4589ee326261ac385188912ee22d84ba8a33148c28c48938a4630d241bc8371125198629c86608f67148c3d948998a6a2262574c5cf15d11b4602f90e086f3017c368437786f217b41bb4ced864a06760208072800f01c4003819c8bff043c62283232046461400a80050bfd214e2c9885299d711cc24f4ce9888a184207ad03701e9339e23c849e8d77154435d4ce3868a10d2670c20516f93376147828d0181329622e873286fb020c044837c96f732746524a5f96f6297a66dc1110216352266cc2a101b1335e2a781ca982b185406c47f5895e1fd2603c5bb180d07860dc81e08a3706e45a48c150a35064612381910c953356179837e95d317542e88ae899a714b42938ac88db316dc36c47f58a5e1fd233dcf950cf63d0a666c0891999211e12380d9108e1b120ffc1ff038d2ece1e38bb299a303b41a5451181da307a0c8d07f032207440954047808e1442337c1b90cdd19260188648999b0b1c01b4cc9869e12b416384cc998b32cc108913a8feb008401a87f49987088c0fe4cc18cee307a25dc38d097532fe651855c997b088c0fa8cb9902e0aba541ca8313e9211e83f8846837b14540de4cb7986e0362210c6b3233a108413a4c7998f2224410681a4996708442ab4aeb873a0c6a51ecaeb147932be6d08fbb06423efa655cbd5087532a633b861498e326fc4ee83ab139516e62dc8c9d0b1d31766388d7918ba3ce25a4c1770ed520a62938828950729340dc8a8295d72d240dc8aea87e70fb41f98164994b16ec36c47c18b221f0264ec2311939328e05580ad0aad3226116875f8b221d7a638cc8918e1327611980369933083c0d24c9380c232fa24ac449092922767bf8daf1f623b4444e8f26892b0eac24a46e18a4a1b82644c1b3035a361a643c5bb079608cc2c74c7d83da210a63cc5bb04bd09de2cb827698e3) (ReplayFast.packedGroup 6 0x41c32c919921ce049c6ed805f21ba2ce47034145824e376c11f815508b6005c6ea80e30062074c0d341279ba6051412281271bc505160aa8de7028a37bc26b8dd30196180486e4127824e0c566e58dde828b049c6ef8dd3019608140d590dd028a09146eb821b8542378a0d5c03100fe072c6ee41459ba6032c5a7810f1a19049e68681551bce00c40d8812709ae37bc0a2807f1a7e37720a2cdd31bc2032c5a790dd021e09146eb829f1bc5049e32e8d190629005e0aa8de71ba6017c03e81271bb6119c6ef8145099e06ac6f683910c8e466418a80170eba06c468641ab82aa379c0e181ab1bde18a46f1860309aa04c4615821a88cf06ac6f78dd300fa05546f38025005604c410284670182031c6868dd71bd6043c1c290a688cf06ac6f78dd300fa05546f3805f07020e6c3238de91bd646642db4145835637bc6e9807d02aa379c02f81450c8e4664233839b1bd237ac2dbc2bb1b920c32233cdd3026206ac6f784d50cae049c6ed82451bc636a46f6802b004a030403e805f028a191c3828033194617d42338419084616da0a2cdd3024e376c32b82451bc613540d58def02aa379c012802b02620e041c880c1028a37b232bc1551bce070c10d4629824e376c6e9826902aa070c6f344d5835637bc0938ddb1ba605546f380cb006602fc108820b1bc63774122826f09aa18a410d41ab82aa379c0938ddb035637046ef41ab9ba6049c6ed81ab1bc2091414e8de2835705543468de6824f047409381ab0062195c10d41ab82aa379c01883931bde083c32681aa824f00c4093820d1b86068a093c4cf1bc613ac09381551bce37bc346c3930437374c03e80cb21b9049e0aa8de71bde0e4c6e9807d00be032c0198031047e068c68f91890c8e02fc6ee90bd233209bc0938419183e37a415d831482ab374c3468b771bb637841228de302aa0a746ef415596a61d8c2678d0d0362374c34682451bc6055410d800f16be1a625bbc4f10ec52d4e1f887e79bd60e1c6f6476380661d8c196831a8ec71a3411f8dd3019600c405f8381072e06ac6f48ddb010209146f18de1169e0a7c686810f1bad1a366e980cb0d1a0e041cb8de901024372346cdeb1bea00cc196831b099e0f2c6e980cb173e2e741c390dd00fa18046ea8ddb01c213e2331c0cb0062437432bc23f034d1936119868c89ab198c26a8245236518a6093838b083216de60f8de8885737242158d0c89f313d427c858e89ef2e745cf85b71a410e8e08783a317be00f65cf8b9d00e60c8c6f3803d07f10e8e02f80030012001401f81011bb219648738b992332133c3a78de709ee0de66f783138712444a161c3230726018c03f8a750c8e408c8cc83130586135c6ed83a5047e374c4378106858701fc1c9806305850c4e0318647233231aa142c31f2221059e1bc830c82633434098831d1bd60e8c6f381671bb602f41928de504aa0fc426784e91bda37bc6e98313050a37fc2468de3026e3752098cdeb02620e1c6f683a30b870fc46f3413182623432140c6ed0ead04c60988dd702ce376c314807d000600346ea81371ba6378c08782810b8518a63268def0c52059c6ed8c5503623802326c1671bb601841429113229201cc0028b4f1ba504c631481671bb604c40998d0d1ba637545a98de300fa091462a86d103620a146e68dde8c53133c1d18de71bd6059c6ed8061017a18a418d8ac1058a37a40408b77020518a61d1832d1bcd0e8e1d18dd281d70c7c07543a39bd60e8c6eb838507ef17fc68643a39bd60e140b38ddb026204cc6ea82691bc50c4e1c88de7072a0e346f78de9059a02da0f9cdf11bad073e0b781ca82cf059c6f78dd31a1a0a1431483f682cf0e8c0b386291ba5059e0af81671bba0c4c6eb8131026637546f1826f0ab237746ec8ddf03e6073c4b843f79bae04cc6f181351bda04c46ea80bb07ee06940d183a3099e08fc6f787e70cae1c0c3b143f79bae04cc6f181311baa0c4c0b383f71bb918a66868313021e18a46f783a302be059c6ec8ddd007e01c4316869d1c0518a6686810f1bee193401f86291bb1193608783130c9a3114038800d17353116142805d062642fa1fbc26f11490c4e6e980bb1c1208fc68683f7050a043c0378def1bae34cc098813502be2e3c5a98ded188a133c6f3810707220c4a704c0bb0346057c1fb8d0d050a34cc6f743f787ee374a1d1c0bb0745380e1218e009a6737640d98e00862719648cc8312850b37c46eb8df7026204cc6e98dd51bc60a141348dda850b043c6eb805f0266378c09a8ded0bf60e540988dd500fa02ec53a864723561b042a484cf03522e8411f82851bb9193611f8d1f1bba01fc05d81a302be37640d48d0d219a0e4c70143f79a1a02ec02e83f7047e125c68f81a91bb2377427884eb1bce37bc1c98b39229234cc1918dea87ef343405d8b9f173a18a46ec81b31bbe15646f78e091bce13c40d28ba11bba0fdc03f8ded072a1932704c39306f2193403f8e078022377418a84cf174118a668680bb02be30ec5c78de7099e13ac6f783930c522d346f24e059a3e01fc6ee4e0389e2379a635c4cf18d538062ac8dde972737bc1c484cf1ba6017c6ff8ddb040e37745c987030a9217ec6fa4dff80be0914300911321ba454c00981a08c03003400786009bfb08346fccdc11bb537de1c983951bce37d61f88dec97bf)) (q (ReplayFast.packedGroup 6 0x376401f80091ba6031c6eb810f1bd601743c98d1f02d2377459c91490079003e0128d0d001e06cc0d880d71bb2057c6ed400f9a1a01746e98de3001e444c8a990e7004e376c12281010026041a013c0251a1a009c01f8dd900cb057c00480ab0345009e0128d0d00ba002400786c30c4a009c6f280ab217e37c46eb849700ce3762013cd0d00820192007c0251bc6374c00480ab014e005c03f80810006003c6ee8de9004e37640b08d0f1bca035c03286252182040424b8dda820309140cd40d7801202ac68681b10346376a032c0091a1a019403884f303e5009e0128dd31bc634340d980271bb609143ee40279c0a009601280271bb5019e00480ad01ad009e013807d1baa005c0988128804f00240558d0d00ba1b0c8898625221a37ac01380671bbe379403281b31bb230ec5c78de7099e06aa033cd0d00ba00243618625015a029c0528017173e2e740138ddf01923784128825700ce376406bc45f1a12379a033c15f0591009e0048d0d018e049a006c00d0d86444c368862522a600140098ced00e606846f28323099e09546f3400d9bd6374c686807f001a37740808117204637943158cec804b374c6f18017026209a40a240099bd6009c0128de700ce044c0048ddb1a1a06c409881551bba035c6f28041064a01942a086250102003c8608de903360e5c5aa837881af05546ee80871bd6009c0128de700ce343402e8131058a035c88980811bd20e5c5aa80c11bc6082c5c980251bce02046f4839704a9035e0aa8ddd010e37ac0128de700ce04c406b816b06362d540608de304162e4a0b5c1130012376c686805d004e00946f383971bd202040d89077039a02fc0aa8ddd173e2e741f783f51a45055601381130012376c68681b100ba01fc30740d79a1a044c0048ddb036237ac8a480651bca00941948de680cb01041928074804f1f9c2e180259bd60c1c08980091bb634340d881311b6a05ac19183851bde009c6ee8087041603043b78024804f00246ed807f070a343419181130362009602e86408013044c686805d0012083c1038def1bba01fc6f58389004e379c19180d71bb2057c01284cf169a0a146f24025822600241078213004a37842e5850b007314bc2ae4027804a37ac00482071bba083c6f780bf1a1a34242788de51582087c6f440258012083c6f781131bd6081c6ee807f0162343418e80d71bb2009418e83891a1a15040af80651a1a005c01c8041006e3794173818c804b044c1968de7004a37946868009041e37bc18e8deb0712017415b802702a9035e01f81b300ea18b434e8242804b34340d98dd902be2d32004cdeb022634340988b9f173a00946f3838503d6133c27584ef09ca37bc0ff8009036637646f0872f1682125c2a48de304a217ec2c78ded01ae37a41cc843117e10026686831300720024020803f0e9e37946ec86d30996057c34e8ae3031507fe6868625216637120f5c0251bce044c1098d0d171e376401f81b3062618b434e82168227377c08981eb0436376a0f5cdeb1bbe044c0338131067207ac1c483831bde37a41028089018107ae6ef8dcd1bbe07fc1618ddd1a1a017403f911322a607ac19c811300ce04c41958de90112030410183799bc609146e9432b9bbe07fc1618ddd1a1a01741954339858637746868ddf022607fc02e8381072e0e7c6f48def0657145403f8c00858734341618de1035e37646f58ddf0226019c02e81310d3e045c1ce8397055237946f68de91bae0c940408dce8587377c089806703fe04c419c869f06560e041cb8dd91bd20204620908b05850ce66f58ddf0226019c0ff81311bba01fc891915321160de419c80c107020b0a19ccddd01121fa419c8de886f3377403f8d0d00ba08141bc433989d237bc28a87ea865737ac6ef811300ce3434098869f022e0e5c6f28de900820c943584113822637a46f38deb03fe035c6864113865604c404487251bb637ac6f38d0d0ab237bc21581af1bb2088c089904086570cac6f34127824e375a195c1ff0ab237bc6f58d0d06460e046f082a9053a375c6f180d71bd20e646f687570bf6143c3754313864601d2161cc311ba5087e1c783251b2507fe1618ddb099e156410f82231bde135c6f3832d026237dc686805d06262b041ce8de91bda02046e58de30bf6191c360854703fe3772189c067018200bc18d42c39bd6133c5d08ddd0ab237bc10d8de70586343210dc2010049074e82d81a483570e1418f8a9682d7379c6ed8063070236e46f7839b1bd2020415d8dc9215d0556103820f1bba37bc03f8312828b04a46ea41279bc208fc12883a31ba5032e5c38dd480570b14195402589e205ac0d24017806605546f380171baa00941c08391071637b46f48433183d00966f58025019606ac0aa8de71ba6017c6e486411a1900960e98def028a376c0938ded004a00ac10d8dd719c234340d88dde843705546f383f71ba5074e0aa8de71ba637ac0e983f71bad074e0e98ddf1ba605146ed81551bce135c6ff821a83a705546f381451bf1032e0a28ddb02aa379c6e980cb1bde135c6ff8de3040637f46ef40cb828a376c6e980cb0422082c6f18ddd048a0ce20a2c145002e375407180e109ed05160a28dd3040e377403f8662828b005c6ea80e30066007c012802b00622e7c5ce81a3034a13942dc412782aa379c0658dd3028a) (ReplayFast.packedGroup 6 0xf1c23e861917da04dc2dc843c879f1f243754137826e04a41e784b280371bac00d84510f9311f4579401b922a1bac3c18af9123611f45f6801a84d31f2421e401b900609a442786110e8a006c1348a43109a2c2200dd05915e2006c57f4af98dd611b42268af397da1f42427c5290a462bca3c1c44b1225048609084388ac714e4815456188fa1eaa1cec5390f05006e22582e1073a15842b1884f00351bae48a8af9122e236420786ea8587002c28e853108f21cdc2ae82c30d752be657c891495f7148c48f4209839634fc104860695f3246c57c8443122d2be648f852310062a2c4904af5866a215a571c27905652b462d08a40952f0be461183ea950b027c3d0804d07d5290e57d8af51605200e2e8891e8fa316cc3d342bd8a6240420c5c18b1a35002e15e800a8f870c847c447a381d2200a005c00b07fe1e8a3dcc1ad16f119f66b48daf091636b2141c67d05051e8e202840d0f861f445fa87b9088e0f643d1410b821e042c5b04a399cc234bc0d78e5688a716742298d62940b0c8479849f7889e28124edc4690f4d26e62e98ce8936f14e40fe439d8a520e724cfc5a10b46267a4d1c2090b6d093666b850a824b049412642938526352a0f5c1eb19ba17224bbc35b0c89215e3d98835957a146240dcd6b129d0e4e4bb89da82cf181414a40119b0600440b3400986a6002215bc2b707251f3e6038b7a8727018c1c9910e879b17642c783cf079a00da0b4c7cf02d237ec1b18ede8fd70e241d947e9830203ec26647e786e2190a3eec04f03191df622488ae8ef30e6c1a5400f8be21344159814d001d1dbe2ce88568ecb20d44ca817902f627da3b1c44b12291d7649f844b12611d6e6bb800488d71134235843886770cec4d18d0680530dec01483748e9f1d3c58d852d14611d3e295852914311cbe51c8a310a4e2d1a392c17b15b21f1a380c5a508ba4132375c8670eca240a27cc4f90cc51b8628289448da7141447140e3825a41ec0718033017a0c6c1fd46d18b262132033c5f10bde019a09cc13920f51b062d982c50b5e0c6a2d3c19921da445a27cc12d01c600cc2dd85a720f602f409c899b026e13e418d46b1928a05ec456469f894e1fe234ec6a90e9a3fd2348cced0362206a346c70112811a0e1fe80f68cc7162c34846598162327432c465d80ae132c52146598b7642446d1465789c60952320cd5310e518b673a8ec7021a3692314c58b048912ce3e284b30251188e116817b0a8d184e167875a8c0316f428544f98bd6179427c82628bff11a424f45c38a4a239a2e0c32d07f506fe1e3847d037e16cc304878b026e1f122dcc7c907f516de2c0857b0b0e16340e745af89062da20cdc19b0875169e070812c8b2b09f439942858b4a0a120f0c52703c115b61c483ae86770e2c19d40eb870a03aa174c45705d1064685d81908acf088c3414075807601d2136c26504d9135e29984d68aab115461044278b66109a210c5d5084115262998cbc8a8f148c60b450f8b2e170227bc527183513ce1468c1289df17645d944d784f2330a26ac5230ef912c622186e0892f08c425844678a6219da22fc0c30c8510ce029905088630524158442b853217ca1fbc20b0cd50e9e2fd86128747327c7e7420d841a06a21cec44905c215b2125c5a904950e5e19680b6871f152c1d8437988aa358a19cc4ab11310cae2cd8c8e8653172c5d443158a6640a2184c05118510bd62ce8ad085cf115424f42c98ffa2902161c0950685009e13c802685730bec180805120290a16253853d09b909a62c9859515f109761f4816a84b701fc8b041d580aa0c22045c08b03aa37ca12bcd7f059d03d602a83e901e909462d7826707620a2c280825d04b208c464c424584ba097c10681d284873c3c10fceb3021e361a0d0c1a10c11086e2d18a40840f05ec1034217870a0eba103c5970e72177c38a86a90ade12e2102cfc11ec206b47c841ff88922a120f9c3850bfd07ae66e8d4b0d75070e2aa86048357168489a41a1855a0aac670860680cb0e64032419b825204b409c843480130e3c004418b9b7a0d6c6dd41698f9e3b5a08fc11f02d2271a0b5c0550ef20c02045c08b03aa3a9c0ed8eba82d326dc08f82db1371047e08f89b682c3030c04e415586fe114460f8376828b06cc35e4131871a2d92093c2790a66350a06ac0d5175d045e227869512d210044b5859108ae24cc292843f0b4d044e6cc8faf064a3ea2080c13b0d5d035e116913481a714c47fe40cb8a462f2a053c2f501a501c62b3900080cf0dfc1bd8065858e307a025c033009500f67678e7d021a36b2013c2230555009603d81d120ed005e0dc822e8027162c2bf825a801f08445c0400d86de2c82004c2b916b9001600480050386379c007800d09e5003e00780c90011003e0028df71b9900361c38df4800b00340078ddb000a370c6e98009015634340d4871f1bb206cc6ef80c709e237ac6eb85ff1bcd00160068dd31a1a004c006800f1bb6005c6e98d0d00ba42fc002803f0da2376411f8064802f005c03e80ca801f00346868dd3001e004e6f0810f053e375a007c00f0026377c5f2800f1a1a01c400180131bbe374c6498d0c8027372c006400f801a34340d88314801b374c00480ad1a1a01746f1800f1bbe031c6f58dd7021e004c6ed8245074e00346ec4013801e377c0128d0d0c46))) (q (q (ReplayFast.packedGroup 6 0x1d820abc591148216fc60b81570e8a2d42189c03f06252f363ad8e549653025c50dc0c5197d281650d8a0489f3321c1ff84f892af255c4a04b1d889e0ffc2494443918a110c4634a05963a14b451947898b262f320c5c789064a28120b4caab031604340b4408b81160434688492b8a5a24aa58dc5570ab917f62e785fc961f357c0fa482d961e2c6c59447f7992a24fa0c7c82d031e1fda58dc2db05be2c6a587c2dd05be2c3a134c3f104d12d862ec8b608f3b164c3ce4ae18baa2b82690c52f0999347606183769a37132c2854d198b463102687c3211ebd138e23a8471079d0fe627183f89107343c4418321064a3f7a687cfdb1b620c8c7eb4c9b99363a241908e8c9a1b0c941918fb6992f325c69d4aab9556367c7434d099a5206b46954c6180660c025bdd14d0d95221629784af0999220e6d9831f1b6d21f66848d8687b731845bd83da8c3b18745cc82aa87b70f6c6a7487b910621f443d8755110934267bc83231ef902e66df80b91b8d33ee02a830099d3054435d47c39ea20c8c7aa46998f8633a210ac0ab0176054a003c2150d3245248a9800699e335f46c0831f1af533a66748d8e906b20d458a4ce99b120c7c6c547c38f860c941918f848f871f0c7c64ce19b360c7c6ce4b7b864a0c8476e483d8daa1b3418f86ce87470e8c5bd883d1b59337629a876e992b110c4a54b7b992a0c7c6d34831817e44ea40ac81516f5127e41885be85870b0c24f4cd7889211144a14b5196a22492666c8c3088a231a602c8df088623725a6c8ad088622aa28cc71121061ecc602851892732d3449c443b878603fc163843a92a716d430447bd8ce21252078c819117903be3de8115113203bc0788814927b24f422389529987233c59888b4997b20644674cab890a22d2652c5d504351f0611587c0993f149c5454c9d894e14f43fc4b518a4a2d42606c5331819323e2c08d3f1346181a501c525140531ae2f885ef19e131565ed88229447288c59889d49253236c22288de81ff0f0c65580fe8da30b5c36847cd939226e44eb448582f620121d2c3a5162e15721e9c8ab0a463fd43a085d10b4608ac1e987cc8907121424143d587aa1d7a3fdccd314111f264948926878b09943e442d1878a0b421d3c44d074d16be29887fa858711b416140718abe01c21e2c5b30b5d0ba61e282e8988b165c67d46978ba21a5a620c4471481152613c8548816b285405a4145807e0512065c5d1019501c62ed80709057165c41546a58baa1a925aac53305e903f606a834b017a03f45aa43d38b22129440f83d30ae530ee06c903300ca0fea615cae91515308e2208944984323cc22188f492a324ec2238950925311044944b6596ca24ea60dc8dd0896236a60bc93d089624ba548c48515212ace2d185a11565304e13c853316f9301e2ea85d1135d2f96454852511692ae64a0844b126520ce41988f28efb1df4454446f9272112c49543a7829611ba1cac395074d285650a8ab891ef23c422488f69577173c2e88aba976723cc22588f0939b2ecc455482597ca20944e64c018e3a32ca5fac0c303f12d4e29c876e88ff100c13544358782113c21a843b16a611fc3e24bf18b3614d41bc455581ee00120bac17508e6155438e45698ad20f5a5f2c447115d255e223895696fb2df40fa4bdf8b4608ac0748baa973f2e845cf4827904e2372148c2910aa630ca5e5c53720512ece22588a8973f069410081f4973b05dc5fe4a378b4228da5cdc2970be511be237849e827704ec2434b9384ca0a2412c4b87918214b44894b81919a14b44964b7d8fda07e25bdc619096d2dde1008d2496d3162c63c4b65889624b258fc5290a462c7a5b0c44d0be52b7e2ea8ade8c1716443054b5f80d639625aec3c107f52d5607f839901ab0f0c22780d496a716742ec83c30b1d064641c81908fbb07d43ee81f896a326e449a4a118b3e110422e8a10969f1eac1d083b0969b110c4a24b478466097a581c5cf20c52b7e2e88ade95db0a2406047838c32163a072c0e5122d1d8e3c1876315d92bce1158b5087bb110c1dc83dd23152bc649087298e52246c48188d91aa2229a399cca514f209ec09f8d128e53006c49142758a461ca208ec27d1fee44f4399845b04ea047407f491983f205943ee447782de072200dc01b080211dc49047fb844e157223bc91b15f611dc48d801b0ff6236440c88c08ff7049c48b447788ee0a2c578447788ee2bcc48d880311de230448c88d908821fea23bc01b0b3a340421f8803043623ba0d5c22b03550b0e23b82c28d0f16cc34348938372224a57fc70f0e46224a072c4451225029e07280a7006d2be648c84491225124e23e87d08907120c060435d86ba0d56249835b06aa3892249cfc906c638a20c5c18b09260d541b18d1c86bb38ac7e9835d1f95070e2d9848303852bce1fe801a95e31abc2854915844e07ae21381ea879b031404e400b80160f323e7c00b0f9d003e005800e8867002c2194659801619620d0c00b034107ae00581ea909f002c687484d8016368a40ac00b10291f260058d448e6f002c69e471d8016337235dc00b0d751bae0058ce08c9f002c6664619801632722dcc00b16f9104e00584128967002c39b443d8016193a120c00b04810f3e00590408183002c0604037801600da09bc71d0ff1006e375801b0b5616642eb83cf08a2) (ReplayFast.packedGroup 6 0x315423f43cd97b621321b4c52f0b360a741518d430caa1a5406c85f3087e0da42cf8d3286d3063c52042b387fa055a0c7c78d031d05f62018157815e088c0be815700da14bc3fa8b690999004e15685ef099a33dc009417d82ae01b4690857f015e0a742c1859b0b122ddc67a415782ae01b4057817d04b315641d8418f86d212520becae90fe62a2c0be87fd092a1fec5ce8a3a81fb2ed444240af89fa063c03680af0a6e09e40fa81fd01fa0a2c1d887ab169e0abc10581c7826a10f207ec3fd01fa14dc13c81f5004e071c442881681fb099429b827903fa198c2a48021197e0262057c18f00da02bc07e82b305160ac41fe82151122096411881a48567166c036818f015e117c07e84f30a5e211c33182b3086a16ec1e086df079a11ec33d86291a4119ee33d859b05da0be407a84f90eb620540458780886b16ec1e08629086903f6201818e815f01b4132818f0a5e117c27980af0bae0a4414585b50d7a17c407e8ad700da166c1e08d2504c6162c6908a9705da18644118afe8d7b16d414582910bae166c1e08d250d7a33d469040af89e601b4132845f031e1b5c07e80ae8dbf0c442ae40af88f62ba403680af18d6039c2e2874320a60da454589612316358223dc47b0b3e28da057c3c10bca166c07a82ed05f213e440a80af01660954243899a81fb17c42f2859b01fa0f0c0cd8c6b0986321a36bc06d04ca14bc2798663055e063c22f827b0a5e166c35e8d210b0617cc08b880b0e691af61f288470609198e10a9027163513ce1fe818e88f72ba466684951481117e297867719a10da63fe87fb0a4e14b45a489c884db332406c418f8b7a01b40c78369082e1fd4297859b04da31e42c6858b04661f1426687e908be116408d8c790b0e0a6c12c8c990ab9117e2b0826913362f5423d8baf0aba32cc26843698b7a063c0368265082d063e2978369099a12bc0c7827903ea091669f855c831f166c0368369099a162c2bf85830b12091422f836900da133413280f7031e15fc331907b08ea038a0c7c36900da345c07b84cd095a12bc1e68059006e1edc0c7847f8bee1f5a22fc32700d90da6297806d1a2e32fc32184d702af01b468b83270d2a0b5c0ab8ab908120da42d085bf0e861bbc43a43d9854a0c121b4c83b16560f6454041578b3e1a8c3a186ef02ad0c9e2dd844d13b5071e13c81fd08be0aca0d0c28b0b6a06820bec9cd13e626ca0a0c4f3038d01b60a0806d0fea05f427e88ab0446069c2de832682fb13f40a0806d174616fc3a19053162222aa036c14100da13f43fa81a70b7a05f41118327114505f60be814100da2ecc27e83690a0e23c416d88ee86d30da43a185bf07ab168447d4369a0a61bbc1eb88a317c622f20bec8d500db05f403684fd02821fd40d385bd0ffa239c111852513120c9e62e826b023215220bec06d0282306c47b406d89fa05043fa81a700da05f42d185bf0e86414c3fa8be5166212541118c5d0a0e40642a4417d8b4601b42df874320a613f40a087f5034e16f45f28b31092a088c62e840904d501b60a0817d0fe613f43fa81a70a0e01b450f88b480db1fd403682790446159c62e9019197101b650988c11192230c509806c82fb08ac2d184fd028205f460b8b6507aa2eaa0bec5a309fa05042df87430e92414c39085070bee05f420482610a76300c3ba887110761a7c42f417d8b4616fc3a187410d561bbc49188b912ca24cc16d8197142621d45c288d3029e09ec689406d85b601b20a0c50702f901b622485c50e921b5c3a186df0f7a0eac193836900da01bc0a0417d8d7a05f42de85670446347c23f8c5c8d7b228c0be81270d7a0ff43be8be5130e1bdc4e2498797ca13f44cf85bf0e8a05f40938591137222b235ec3fd02fa166c4c6898713120eac2b38127131628444ca83c10b6605ba0bec17d117a05f435e8d4f11861124504821a8d7b05f424acd53118505f66af817d14260ff46a5852d0a4e2a920bec89f11460ff46af84fd133e16fc3a18d6320a6300c073880502fa1d2c38587490dae1df45458d3b0ba617542e889d705ae26ac4d383ab092a0c9c08886bc935717544d54d638a5a22a26afc3fd12c21ff447bc55b151515ae2df874320a62cc45b188f70ad62902504c5d10baa28226a5c5c520aa352a6a9c525119d353e1fe88c89a9705dc59888f70a1d275e4fb89d69a8b156c5204ce9829633a269ec53703f903f602580fc936717dc54585d51365323611a8d2e90eb21d44758c8d128134ee4018af915152c4646e88c5166223ca509c1770f2d27ce454852d113d15a62b4870c879b027465183cc82af055c58889f306da284c2928a269a6728ec5454cd3974231724fcc5290a5627e264ac5290a5625ca563cac70a5a281a501c59f0b9e1a8c520874312f2214c29489728ff71fec6698a02938f113421b497992f214b44e347598ab21d625cbc09f013a007c64a4aff831e2a2a3acc0c90d751a5e57f8b14841306e45cb87590d2d05be2eb816f04110876299821d0ab933e60bc879c826f129467c8136879b0f342ae4d0d842a0aba670c0bd02512c464f9852d0a4e0db45884c239846253a657ccaf1a1a3382697c3c70f15290e4168a4293ff164c4ff4ae78baa17445734d2b862241fc3034d298266182264ac0a9025131b66368e491ace043474e4b5186fe013404b8375015a)) (q (ReplayFast.packedGroup 6 0x2cd233dc2eb05ee1862260c2f907c20bb43c1423b84761302331c17b0f6104862288120834309e40d04447888e2322002c0050eb6076c735455f8abe21dc0bd88868c53326c64b42e980960ba22e1c52b0b85175621e81f88b8705fc3ce456b9eb63d741918cf08ad314c406084670051157e0bf88788a8f164c5694447888e2312296c0bb017a155a28cc1b709a912062408ce289e709ac1d144118afa1a021e9c0350d090b0e0c481aa843714ac67c40f1896a01aa00cc4f3003203c42ce8457043614e481583d30032086c29c80f108ae167481584f30ad60b0c25285d1103e0b5c2df874320a6006422b85930eee467411589008587006410d853901e2115c2ce902b0ad1086e10d88190586168c45e42c38ad6086c40c80f1058622fa1e9c5a312010b0e2528523082216fa10dc56b11aa22ec38988a082eb14ec28c40f18ad605d40788bf707a503c6078856b0a46174441987e511e505d6078856b0a461744413821b11a903c60ba801901e215ac279852d17ee0b0c45c452d91da08b42a3817b114505d60ba85a301e215ac00c855b0e9216fa0bac4f3003220040ba8a4681e315ac2af852d0a46174407885a3045613dc4648c41118914b6296855f8032028c2af8175884e05d22afc4f30abe23aa2b5c8e70ad623f2161c53908aa2f5c1618ce9113515ae56d87968ad313cc475455f9032234a296c8bb11ae235446e88e10a56175468c44f38d4614b42798279003214e423787488ab709e429c846f844611ba2a4c02717fe344a296c8fd11ce1a8c3a19053195513ce35187430e2212d40358b15074f32f44734345874e147422a85310b5e15740148345079d11fe4638441119111ee2818ba9042a409c2ab889a88bf168c57981aa8033117c00c81ab02e61e5c478445f91b6006600c81ab02e620fa00cc8d50b4606ac0b988e7094a0062225c5cf15c110ee2e88523151510e634a8a8a886b170c530442b8baa1e7220accd70f910b0e22a82c285eb05b464742ad889e10ea07fc44f01fd029e17480a684ff45e469142758446304a0e3c14d056106ae13f82f509ae06ac14587ab169e0a440e38d1283570bd413f85670b7a055c15681ab0efa10540db889b0a76152c0658c07133e2b944e441ab85ea09fc2b381b704ea10540bd889b0a76152c34b8d4d0a522c7c0d58aa4882b16f417a827f02ae0ab444d854b1566055c56f899708f50f362ce8b7084eb055c17a827f0b7a0ab411183cd0a6609e420a853b0a96239c13a87491039105644d827e879b25845248a61147e17542d185c314810ab65e7889b0a9633a45d483cd04d509fe17a8157086a1054156838f05a609fc3be8c07085620643d7897a88572b444c8427f85a60e3c6a689610ab609fc56889f0882b0ab421a8157087210ac20a877d089510ae2158d4c8873055c1568961087210544c28ca5130510e6156896102ae10d4215843904ff05e413f443993c6168c21c444b903225c4652896e8873290413f85d502f22792215c42b0d3a27e221ac2f502ae0ab421a838f1162265c169843915be164452085df0aca16843548b63145910e66a285a114f510d60ab82ad132e10d420a89ad194a267221ac157132e112c21a85a3154627f469a8a8f0a5a1a9221ac157132e112c21a8997148215ac21c4435932e10d4225c9ef14c228fc524852d19490ab617a8c5b055910e62ea8a06886b2b1c2df822d0e86414c5b188ca8823207c3a1874105ae311217ac2f5082210d449988b90a523532208c43905eb104417a8435089613cc23f81270bee117c3be44f3889610d4291852911523544564444b85ea055c4cb844b0bed11ee520844b8fc6256a17ac4350822102423d82f509e6112c45444f38b3e21a427980e90f461be40bd89a689e72b146a889c285eb11ec2088435044614cc351874504f2164429484f305ea049c2258ca90f9a0d4419a88ac89e714a423fcd4d139a17da23dc411086a10240ab847b089622c223dc86d0ea2242a21ac43511d511be44d853b04e9112e13c85330446159c17a916b16f6091a21ac411086a11bc4b0844a88df09e429982230ace11bc17a916b048e1b1436581ad114111be60d844b95fa236a21ac15711c510460ab844b082210d450288191a9a260221ac8eb0823112c0ab8411163211bc4b982d3086911be58c889f0a522c6421a4411889611ec20886a309e61d0a208c44b08de11ec46d86a30e861c444508c510822236223dc9e90a5210d44b6446f8896055c23f846f163210d429488c288df11ec35187430b9e214c45d444b82ae257c0ab88cb08de1a8c3a185cf0b2224ac1fe844a88df055c23744f9903223aa279c5cf12c2214a24acc09194d11fe4e68a0285c30b84260446f88de24ac2fb447b9ada306a22fc5f71a9a297a225c9970e1910e60ab895e886b353445d442b8a5627e4294848513d1105664a8978879b105428543699afe3092156c5bd02ae0ab2159c085011210e2156c4050a15096622582db0b2209643a185bf0abe2cea12cc6ef0ad1063e2c184cc82fb16242c1862882af141c00940f585f20bb440a40af8caa3362036c0d9053a0d32009c4fd015e088c057806d04b202bc29781570b360da407a843f069a10ac0e0801281eb063c615401382fa02bc036815705660da40c7859b00260ab417c82ed0bca03d41e684f9102a) (q (ReplayFast.packedGroup 6 0x3e0202fc27f1ecd004605280ad0156018c78785b900be385c6c3803b00ba01ec001802507e23de475980110c8e1504086919918ba398c683816301ba213c7bd40639b0e015c7be405f9efa030c6c38f0f00af0fc40b38f788007065470b8f7d00be3de40018025015a02a405580a518e631d40fd8f0f093616e412d806301163ddc197805709963dec00d848708320cea045cf7d042e1ba488680ea80c73db479c806314d6066202bc2c7065e126c02b84cb1092075400d808b05fe026c1f980a684b70d4c00181951c2e3df41ad8f7b06c62f547bb41fb9b0e059c7be41959efa017c7bc8d8701863c3c0b3c1f31d65017e1f88003815a31cc63a800300be3de4098c32d07ea0fbc309405f815202ac0568f7d1efe122c787843d1c2e059c7bd805f015202ac0568f7d09163c3c21e8e17018e3db409880a9015602b47be848b1e1e10f470b8d87070e00946c2864482cf3df42458f0f018e3db405480ab015a10f470b8d87004a059c68a897682cf02ac098c1cd03b607440b38f3880bf3df4056835306c62c947bb400380063de402f8f7e80c7361c62e83131e71017e7be8387004a0ecc0318f7d070e009437486e5221a0c2c09e40039efa3dfc1c3805f1c2e030c0988d871efa0094121805d0dd21b948a4813d000601ca098c02507663df202fcf7d1efe0e1c012807b1d66017c09841678cd63d9a098c6c3068e1b9420c83ad06a60d6c8058f7a804b21f4056802509d204c2012c87d1efa02b46398c75032a3dfc0f38f7704aa0b1432b84cf07f213b41f78eb3004a3db40638f0f0486122c3b98e6307d2037c07d4025815202ac0528213004a385c02880c30c32059c15840259efa3e041098f7f00be0e240568c7318ea01ec61883950e063dd42a289a31ece1e6c0128b8b0f4631720f3cf7d03c30c946c3419587e221f20c8cf7d015a0d4c1ad8b251ef500ae0158f7882b30fdc7b341319b0e3df443e832504aa3dda097c1e117de1a3a095d0b90555033e14880c0802f10fc41b87f30bb204ac00b881b003235bc2988673019e209c412812b002e206c00c8d6f106612143538715075214044a840178fe610fc0978d6f1ae220dc2ec8827073a111c0988957025620cc49e80170d6a410c5988824825f10fc41b85d9060a09e422388271ae204c40978956826304c440d84fd087e20dc28384928263209c09580191ade14044a885dd1ae21c94412412b8fe620dc0ac881b0bb210fc0958c491ade04c44134159906e176421f812b060904c66b68824825704ac13c88271ae22094116844712a22d8c35386a90e2a1d341d49059103614146b7412b84f2209c095838f12ad04ae6b884470256206c27f8d6f025f2ff40bb8824825735c4116844709ee24f2067c279088d011606c819116820d32006c5e30a6e04ac00684cb0f0d0036095916b03c607bc2f285d90b0e160c2be858506a614dc0e6842505de0bac68286c50d96018400681fd0c9620e4022873d0daa033c36e400da2d61b2c03080870bb20d4c006809503ce03641a886d50706202c36e80b704821b3c36d82bb068204c2095c5830cc217942ec8537039a04bc0fd8b370cf2003406c812b06a21b1413d855902b20d645ab86750a2a017c12d412f8bc614dc265837f0a6e0b3404a81cd0c3617642f184cb06ea40cc198837d025e442c682812b032a1b5437d86cb04de0e143c2412f825e1b7230dc5e309960dd430d8b450ab9186e2ec821118bd0df65a2880a859b14dc2f184cb0bb202f41668033183e0dd2166c5370bc6132c1be87b70996178c1ba8331059a078c0f784cb0df61b346a386d5070a186c07545cd982a17ca17ad16b05ea098a2a3c597176d10962cd84cd0bc2163a1f0c86d00321902138c505003506f64e58a6502ee2862045c3e1060100160458005179906b66c38d691b5619f40308081141d068e0d18d3682b72a4c0ad41a382b629f454989f482b7277c53e8a30801300bc01a81ad03461b2c030827101b20d4441c8767102e0204123812b1a92056c1e99065039a002412086db071a0862004c1cd02561b740de84cb0d161b34231800904e909c62ec8023006600d4819864f1079068e2f087930346083c2ae41ad8c4217642e685d7006600d43948af10a02069c36587d70fc62a6c4cc8a9f15422a74291853d0b4a1b742ac869b1a7e091c830812b035a0b041388547106a109454c47e3806a069c36587e3160226ec5828bf714a91f8e3eb85d7032e26f44e0853d04fa2d5c66281948faf2a1c4d28197157d1ca628289208c43240c39485d711de229c491862109fa2472092c22b032e0494598451b8a4e146a3e6c5930b2e294a3e4c5250ffd1ef664e88e68f6f06140c180368f5f173c3468bc68f47163c0b280e1109d1ae635c847d18211e7668982790dbd1e3606187ec8f0713f42838ac08f03083c2758d248efb06b464547778a9a13ea3adc59f148105d622a853102ea157210bc31f042d0e4686790b3072221bc8a2475189360ccc4e34713803e3182106c20d162e4112025c04b0c32097a37cc11502ad1af621e81fc817302e456e46598d7a19640d240b981720c8c1928fe48def14dc257818309991b7e5fa8b7c8daf1764228839c8d7b16ec5a3469d8b6a175c260c59b09861302057c52f0b3607042ec80ae8d0b0f0c2ec859d12b22d2a340c5cf0ba6) (ReplayFast.packedGroup 6 0x3043068b7c802701942828507014a021c13a801d005a061c00987d4815f02bc29d852f0aba13f42828473003a00b403280b322ce055a059c85510ba14f442c40af89c614ec01c4065800a11546758064813703b480d408b955227445348b31143901de2218b4d180a284c6104065800a0b9c22a852f0b3601dc27e809b16c217cc20885850b06161c006842500ca022a04dc00505ce13f422a8279011614bc04d8a1b0732025c01180c7183d026e00282e70a5e031c1a1407780ee132c15e407780ee11540f8809a80ef1154297859b015e17ca002c52f0b360014265807708aa0af451a85f317e202be006809a80ef127405780db0a5e141c057800502a21fb406e807720ca1f8418282a5099613f405980b7063612a41ae80de816f001428381510fda037403b80b30a5e02bc83287e10c920ccc18282a5099611ac2ae835d016e037e1d18b8701ca17dc57b40dd8bb2195402240b38a0a13f44b18507015e14bc00284cb20ca157429d80b700820e8c41e83d880832b0c5848a0d14b226fc014c4a70a35004608c83a2800b1414204800505520014153852f0b360d3420e40058a5e166c0a58151016600440ab80410a3a037401380050ad200a426682bd017e16243b08c29003e1d4206ec34d0535001628380b30022055c17980f709fa14bc2ae853b008214741a980db02a2052c24482ab004e15a41888309017e083c0338c5d08d20c9c43d803d18ee0014316846512e209f44b740b38a5e166c14f82a516c21274182858301b21334590836f0cee18fa008c3fd0d06190400888b6816302c4059855681b700e46748d1703bd031e22685fe814f166c3c7409b8a62132c27e8c4d009e2ca2048cd35130625bc0bf899c811f1d944f08a3302ee29fa046c8e912ce257447f8bf7116d010e2af8042811714c41bd8a1b005102160b9869680f719042aa40778b362f2a03ac5310ab9018e0cb800080bf168424f84dc80af344c013826b029a07aa02ac2230a6609e41458b4f0f5616d41488d13026a0bd42ea40478946086a021c889111a05dc43f404188aa06aa01dceab1af2043c78340119cb239bc0d98d30800709e469e40018022398c0008f7b00063df475980cd16b100ae1d08da8802b106483d40019efa00047bb8003002a18946768d86802b433c01540018002005470b402b8022398c001803a800300044f6401580563df46c3887d1ef20e140088e630086000c039862521660c3400a8eb300061dc461a402b87e23dfc0238f7d00020e1c75980410055011e1b78f7d1c2e0e1c759804180f60044731800318c900ee16c8eb2802300442048682804b0e840604011804a103400880f6804b0094008872a804b00947bb80110dfe3c3c6c3803b004a079c7bb403b8082000c039862f0dda3df402b87571efd0096012801101f500ae3218e16804b3acc0088713004a3de401586ff1e1e361c0f98f7c805731cc63a85ad0986037a012c055002231cc63a8897058a0bf41a980251dd603ec01880dd1d6600ac25586d880570b140018ac106362bac33f8f7b017e0e047bf81f7084619444be833f03961e6a012c01100aa036a008c3ff1efa00942008403002100967be83e91eee07841e880031b0e010467686250c4e433c36382e3002a4514759401187d23ddc073800306be0d846c3832511161cb444a40039efa000c75981091b0e04343418e628007087c78780010212054c75981330006361c0868e63004e415a001ceb300063ddc6c3810d1cc60fa46c8400383c2385c1b182d7043e3c3c008800305420092001c21f1e1e000c1b183af0dce18cc02340259eea021404380891dd63d9c1bb826f102500466c38f6d1c2e00441b186350dd219140cc856d039a074479c81591f0100466c3836300f60424886914900ea31740318e6300a603cc02e80331b2a3e041cb80eb1ef1000e1c483871f021bac7bf40018056090c0008e171b0e03140088f7f00563c3c7be802500763d9c00181e918ba01dc140862e8077017403f8dce8007000c055803a800300447bf802b1e1e3df42458387004a01ec02f83ad0dce1b94319808f000204f202fcf7d06c606447bb402b800602b405480ab087a031c70b8f6d005607340e88f67007705b40e2402b80be18d405480ab015a10f470b8d87007600ac7be819f12ee02447bb8f7b06a60d2202fc05f1cc602a405580ad087a385c6c380252292336c031c10d1d65017e05480ab015a10f470b8d870076000c2c0858d004a3df40528c7318ea037402f806302c610cc15a818d030e12d426581cd1eee0d8c0cf863b05c9018e05480ab015a10f470b807b1b0e00ec0638f7d00223dfc1c3802518ba150202fc0c71eda02a405580ad087a385c6c380251efa014c02a8c5d1e723ddc03a81db14d6067a015c4191efa00447bf838700be385c03d80631e1e031c6c38f6d00ba00ec759808b02463bac015808d027a18c2045c05d00f642aa031cf7d00223dfc1c3813f09161184382866d0486050a02fcf7d00223dfc0618f0f0916361c01280ad1d66090c0a186690cca19b48a483910dda06747bc87eb1eee09542748f808057000c2c0858d015631cc0e681d100bd00467be80111eee00ac6c38ced0c4a42cc07583f11ef100ae0088f771efa0fc47bc80ad015202ac121843d1c2e0d8c04540119efa00441c483850056))))) (q (q (q (ReplayFast.packedGroup 6 0x17c33a88390102448412382c101a243748b183811965019e00685d90b760f04589405f869a0364129835100d2091c33a80810bb208fc32d80cd21ba458c1c68c7d0db5012e0258ba9049e344a025c04b08060ff42c5865f0a66088c02f404b87fa161c13c8b530462012c2998403042a16dc0c68b0e80bf08c42c385bb04f20f042ce87dd042a073a025cbcf0b0e09e45a982330b1614dc07a84cd0f1a012c13282a9042a019a025c58b0a6e2f3c119858701ea133413c8b530f1a088c095402d83c22382001c5b5009633fc001802d014a132c0ab82d70a5e175c2cd80cf0aba14142618c8701ea01ec1e283c90c8207cc02f40cf805a109c14983ce814b012c001828b0d7203b44a98c330a76141c01684fd0a0a029406782930bae166c2628c8702be1edc02780530eb2041c0a68416820f11f456b813f082a116c2fa823f0806044c44183db0c52033414181068227219c5c3804102d2182c57740ed895a0b52052c28b014903262018458814b16d429784cd0b160a4427e8263013706945c78884809700b427e8507084e0c6c01a80230a5e1b0425684cd030e09e42eb832b0b6a166c16782930966073414881a50066000c3c1823f0aba34fc6a0843d02522eec22c809b07e21824201824f0096320c000889d10ce044c0f48a4b0d220e1c0d6409b8bae16d4167802307e216d43048403049e217c0258c82800700b406784fd0a5e109c28380030d820c6c5608035004612b41bb84cd012a061a001c02d09fa14140678003018a026c28383c5082d026e2138403207a2c741748c1e80bf27644e989b107ba264a001c505000622dc01684fd0526000c2cd842700be19ec261878b076e22d445288b31912228202fc52f01d9000e01682930a5e109c0768505005a0a4c0018ae7084e166c16b82f30996130c33d80170f160edc0fc88d1127e20a44b34003805a0a4c21385b50b36000c25985591ab6181404d8377098619ec1f6878a8007055401680cf09fa14bc21385070b6a175c2cd855d014a14ec17b82f30996130c33d800309de1f3c6958ad702e203240c98003002e017c1028177193e239a102d019018d017e467805f11990106020896282ab14142838155124107e6259800282ab00b4149852f084e07e4076c15506ee029425980ec83f3166c283802d09fa130c33d878b076e236448e89031912247a052c52f052216d42eb859b02aa0dfc1bb85f1184a03b4033c5b703f100b60168bbd014a020c29784270bae166c14583b10f5615645fd806709a20abc132821a805b2ef42838291005a13f40d2850501120ec45e7855917b2055c425884110b220bc41087ef066a0eac10241798bbe2db4354822d047a26c40bb8a0a82bf175c2cd8c870c3200dc0af8842826b010c4368da102f20642012c1350049087e24a8808843b0bec1808051136d025e04b86890131086e1528498842f09e46b9420f8b320c5424e8ba883370d2c0cd405f894e017a0fdd18b121107de23c8d2919cd07ce51c8d09036606c472941f1836631fa0f4c113000206c46d341e78bbe27fc354856e83c31dac48441d593fa006450041c5962a239a0d0c4a30b85067e2008016819f109c14980ce833b205c13141998a461d6a0cac279001a33720c8c8ab01d222820bec17301ce1be20b6c0430ed505662bf8158829711140a5416788a212020b1c561191904e6108821c81c704e407141598aee05f20a5c52506c9050e1f78268800f06c4003413d800a246a091c22319a6159a07dcb43155d039626587e709ad037e08c8d1281bb099c0d040db8a4a147a063c7c31af102de2cd8c908167172c73e40af85ba14a40bd8cb1090902762368bed08da113420287d080cb22640ab403980aa0622009cd1f0e3e07d2002c013000a031a009c06500720274009815702e6239c4b48bfd1219004e032803902ae0274473801302e61eac3cb88fc813b019401c83fd09fa141c04e80b3016e036c06e892d11f60b6c2d18881015d037628384fd007201940ab809d07fa132c05985d1016e036c32a836b094e037445088df11b6235419a82db032e3e1a06ec03900ca055c0b985a10b7e035c48387430dde1d041dc836d10560b6c47840db922e247446c87c111dd02de00987aa8167249449d89350a4a1684253833504c214ec333409d80720ff427e8065013a249449d8935016e250204ec065007213f4283809d0dea1d2c517409d813a02cc16d8923122e247405bc3350e761f22059c5d10b2224cc50b8927115224b429e83b920b2129c39a87430e9209ec8ce87210452327414288f10326210a04ec09d06da249a057c36d128d0276292836d04b2245a01cc3fd09fa1414283806512c602744b38931124224fc4a5803905b61f245f48726813b0274282896a813b027428283fd00ca109c30a8409116e00e432080f710e601bc69c409d8a0a141c490407b89fa07743fa8c988073259c4a583351261004e00980af00ca304422d852f08e602cc27e84e3197e027401c815702e6192402d84cb098a0ff43f484090d1a2aac4758911142e035a01cc50508e6004c27185070a5e019405984fd12c632fc04e8471015e0014020803903760ff4204864100f603dc43988b718da01bc46881d11a5900e600984e3007102ce239847108ea14bc25980b309fa32fa059c47108ea12cc13c80650a5e) (ReplayFast.packedGroup 6 0x105c23e83c70b66170205bc44f016e000a064c44f0786419432480dd19c203fa040c8050ed62a2202bc22b045a23b2008ca45032e264a006c2251aad002e00285370b362f3c13c805700220034040800b020e03242e6400b8a6e088c2ae800b09fa328a064c04f08b1020629b82230aba015c0408221012a1cf426b84cb06ed02060088bcf0a0e06540068005020e0202006c5370446157429d80110a0e002c2828279000a166c056839f013200342f980e5019209940cd40c9804e0e8c13d89210e6a248a04ccb7d1a7e008404c80a68173033401340a1823209aa008c89b0a0a13f40508057001609e410580df04d6004426580b9060a14b48b681688173004426584d7001613f429b8a1b01c9004628280df04d6033c29b82230016028427e80c904162e84002805700220e7c2ab40118446073434c8caf0022018468981ed017212ec0cf40df801602841058027175204cc14a40cf8a76028427e8ba10a0a141c00588a711de033c013800104f6065c4b18735160d033e282800b014213f406688310375033606f826a8193082c33b85568143001402b82790a6e166c2b38505019e028406685f3019209aa067c5370446141c2ae8005001613f429681950102084414a4081804e406468940578a0e14dc2cd82790bb217cc095800b0446015c6a0808104e9015e2cd82790bb2015c09c812b024e03d202bc005024e009c68985072031002e02b868700ae166c0768127179e0a3428385b301ea159c0c28183098a002c0b18cff01c2050a02bcbcf03d6033c002859b1a02088c13c853708b2088404a80a70a0a205c02b40f5902e42dc07e40a1844614dc2eb85d90caa036405090ba813f088c13c85370b36159c0d584d7001a17cc1b886f7048901062e985168007100c00182f30a0a130c17884fd1a36019417c809f02821f5434e826b03d6089c089400389fa2c740f785510b661444283903d01ea0f0400280030aa214ec27e852f0b3614140f284cd02ae12b42018041063613ca0f2c05303d103d600281ef0aa21444001903d078216cc2eb859b080610040f9816104d60d7407a84c502ca19240f241f387820fac2008403000a000c05181eb044e09ac5d341ef8762028c297842715220f3c2ae41e98bae2d2a0f2c2350799035e16480d70ff62a2a0b6c86302da21920f0c53519a907664ac881480f301e430741cf80f20ada0e5c0790d85012603c8048838f01e4649410380f2040a0e2c0790c8d06b603c8a74833f01e410c419d9906046c439419b809e105a0c6c2e7048201d202bc05500ad05be0bb866e82d314dc006826c820304045f6415f8b960e8a0aac5cb041d006e4a6801b122e14244a541298a4e08b4104401b922e141c00d894500320154094847f13d625d43318a2680370014202801a827716fc3a190530ed6241a095c4510d7d03768328649033501fe03f84310d76172203fc227038d01f6002800280f301e403e812b00fe05a409d407f80f2055403e801900fe1a8c06e885a82ab04ac03c815500fa01e4351816902be0374406416980f201f4351812b10a203761c780dc82bf05ec0bf807900fa1a8c3f880550fb104ae03e812b00f1055600c807d027720442d185bf00f104ae27e80dda0b21f2a050c7ed010313f450d407d8f5a1d0c359807c80ff2c5455e8a5680fb0c3c3d2407980f2101c3e9407980f21f4c20787bf01421e94040807d085a1bf43788bd10efd01e603c807f0fa502d62078862814310043dd407f8f5a1764050850500fe10fc10b80b50f4901fe040807f01ba17e447340dd80fa01fc13b40a18a0a028436b8a1481430b4c13c85cb0b8e2ea401380cd027204cc4d1916b225d01e63e987a500f21eb4187822d0d6a410c5b1879880f3028403c879f04f203746a187a90f7604ac207877e82571eb43ba904b061d02860cf80a0825304ac09484f882571a8c3a187111632073425a806b038904a600c8819076214ec47385c50e86420c44988d68227259c4688d75121d041e1438aec81eb06ac49840ed88a2158a071c1fb11c1033e20080ce81a324640fa40cf8806013c13585d704f22d4c2d983c10b3a05bc066c53304461b7c5d440a7a33607f2052c04f003101ee0f288171a1a072a034c53304461e72027c3ff0097017c034840300f6017c2dd8279078216740258165014a0ff449b804f0bda088c85c87dd1a2608540e540a587821674025805f0b76076403d404b80f6017c2dd83c10b06178c052804b0eee029c31e83ea809701ec1e085e300be0d34025863d04a609cc1f5404b814a012c2ec85830b7613ec1fe8c7d16b9029e2ec85830b760d343bb8253187502962f185d90bae08fc1e08307062e0c6465b80a507fa0fac09d912103de19d437d86db05820e348a840a580be32dc2ec83070bae100c11f83fd0276097433a86fb0cb61b6c0668081071a437203dc3ff047e09e403d85e1039a088c0fa916b0d961b14123877d229a40ba03dc53304f201ec11181f480f701ec02584b709ca0f042ce8497009616ec0ce407b80be01a6200850a80cf15ac67883251a1d017e02583c100be029c25b806704f214dc25785bb173e06742b340678096017c25b84c70a0e12b41e080a700ce27dc0348bcf0f6d01a62dd80e30c99019e02f827907ce0caa02fc34d09fa0ff4025806701b2094c2eb823f06a2)) (q (ReplayFast.packedGroup 6 0x41661c803f195a166c2ce82c719f621245e98c630222051207cc59d0b36011c1918353007e166420b8109195a2fe407c8cfd058e35544248bb103e2318a07cc047064600fc65685e70aba04241c5806909d6071c64040cb99be33941918b88812300fc2f3855d0b3615d42cc85790b821db4274850a80e701cc0488b750362310a048c1b30f7101ce01f8b7f189606bc637406794ee318a021c03f1942194c5d6403f807e04dc033403f80ce032c267857b09d613c401f81090122010c0398c2f187e2f740868bbf01f20c7419781cf185903e62cd859d008e05ac0c5407382121674088810f01ee2ee2021c1090b3a2d9c5b780f7021500fe033859b007e01cc0218b8280e7019c0c982130b3201cc1328b82807f15ec03380910326084c2cc803f00e6099408d9169189d01ce439885f036a171201fc57b00ce024401f807281230aa4150889080e7019c2cd8043184d00fe033859b007e2fac021c2650446010a01fc03f019613c43b6845b00ce13ac1d8823f0b3615ec2cc859d020a439c81186690c56051c0398489063a088c20b81a3011e1a4c53140678196133c2cd8223044e062426c81eb0a06156407c829d00ce35646318be118a631a462183891bfd019e14e80470b36062406585990b3a1e4c2788021006a0c04033888303460244047827d0032281c4d68177149103e60658503008e156411384d903d6166c11181890b32313c6678cc70346023c351874320a603e465d8323170503e62cd82230312166462781a30356089c0f5808f07e2332c2fd8cb50542309c173848b023103960d780008197088c06580e501f2032c09bc5750af62f042ba857b04bd03e62cc859b031216741358b83189e00040d18091008606bc00c89cf17be263a072c59b0b32103428540cb84462e64100859b0b3a0694010803100d2103407c80cb16ea2e0c02182a916ce042c5b740cb880a103411180cb0b8a1d0c829832d0eda116c2ce80170b3604640b680e5021e04445dc40cb8446166c2cc81a310e6313c5e18111021a0aa45ee40698b3616642854047827a140448e8141027a200c0b38047039a058c2d28279123e129c29e816900d21b5c528817112361f3429180cb0f2a1d4c2fe8b03083e229c2b98223026e0572034c13d0a0a247c0b48a4f0a4a058c29e80470b4a059c48d87cd01962c0c0db827b00d105a648f8167114e05c4331891a82c704f40b1816914b6165c58581671006148c39c87150fbe229a023c8a702e2246c0be89e702ce200c023417d827a14140b388031236068446041718a0a04f20b4c2710279059e46c8903027a141448d822d114e17743ef817b1909058e282891a828323642f785ed0bc204f40a081630bda178409e85ef1892244a0b1c163114e1484401820682c70d4c09e84010ec5050e2008407002d05065b5891a827b24840a08143027a164440185c50e862bec386414391b224840b181431235058e002814191b224840b1891b02ce005c0b48141009e23ba0a0c1631236059c00b89210b8a1d0c82988d915f223043c880e7028208f20b4c79702fa09220b3c92102ce164440185c50e861c3448f85271181059e0b1800b1235058e4908591100617143a2816315f618420b1c92111b2050e6b688a6828305dc45340fd916a1f1c48640df8bb6174428788e6816f005c54540a38886301440c893880ef14c422a809d19d610f460c40578032238a01bc19110bd006e01b800b003500de00d807d0036141c00d80fd014602dc2d9859b084e037c81e807715ae13f406e80370a7615942df87490e422a2c02b80ff91ce149c0a0896c806f02dc2d9801b0b36109c06f80fd006e0ddc1ab80a315ae16442eb84fd03d603742ac8d1d01260abc30180ff0b7e1d0c829814302c634842c78173076e08dc8ce88e7094e23920b1c59b0b1212b431c41438b3616342c581e91a4100de00d80fd014602dc2d9859b084e037c81e807715ae34ac29a85d705ae0bac17b84fd074a037407f84c3099614ec2df87430e92414c3778721006e08a40a181131515050e03b8143151500de2cd858f02e20f2c01b41438256233c463836d13f61a7c045414191ce239434f89e28257149c5b188e68227227c29388b4820f0e6c06f40658a6a019422b86f905e62d4207fc5a307a903f600d8005003602dc27e8ad7082a055c0b98a8b01ae16845c040e58ce2124200dc107016e17d4072831d0036174c2c880fd0b8a01543a190530232110409540fd822602dc07e85f501ca0c7400d80191566050400c85bd07c216fc3a190530dde08e407f414187fe0392095ca150e1904661c9802c822710340724107880a039207fc2bf14cd03f628180e481eb212410e40e58c0203942a5889b05850396072860103be152c2d881c301b903961c7860081bf175c1b48c1e81bb181c2d7871c816f11f406e80e50f56006405b80df01db06ac0b989b481cb11442b182b301c9037e06e87ab003202dc40380df08a2158c072c5790aea059c21b86090e3a187c11040df8f56006405b8a3f0b462b7c04e88e114c2112421a8a4081bb02dc1618bed08a216cc1e383fb065a1e9a05bc0b70b3615842068d5b0d0e0a3c06f80dd08a2124c25581be81bf16cc5dd8cff0f8a0b4469740dd8b66166c2eb83690ef1033e4868527117d03364738527117502de05b809d0b7a) (ReplayFast.packedGroup 6 0x15a038c005115d006600c811901fa17143a1871101e205cc58a80a5161a01c42e28743014a1644294883f022103f607885c50e861c440b9810f162a029449740f18356029600c80f1009e029407e85c50e861c4408a804709a62412052c0fd0b8a1d0c08d80f102261c443d982d7014a1764829918b01ce27dc07f8016823710ec07ec1130b8a1d0c82980fc814b02942e2874320a6044c08d876b02f61bbc08a80470086307400d89d50b8a1d0c089811b20a604743b5817b15ae066445a411d822617143a1905302361dac0bd80a51699046e0788019009e17143a186ef022a011c0218c1d15ae006c5668acf0a4635943ad4119809e03c2052c0a501e104562068114811f0d34047411587fe044c2e2874320a61d24078855b167a12848c5817b135d044e2e2874901e214e4473846f04f203c61d385c50e861c440788b148223306c386410f8a520b82086c13308261af2085c04707e20e8a083c4fd0b6601f42ec8cff1ab603ac2838c3c820b0ab44fb406d8bb2304403641038a62017207fc53908aa01ca07cce351f7e076c7af40c7831203dc0638135076903b616e814a805700ac08340d180560342075c02b04ad035e01582ca81a700ac3c040cb805604c2064c02b03a502de0158b60814700ac5cd40a1805611da04fc02b1a0102460158378811f00ac069408b80561b2203cc02b1a1501d60158c8680e700ac814406780560702032c02b02c9017601585f280af00fc00280570036005c00585c50e921c8402e84ab00ce239c2a18a8b0a4e0192033c5c50e921c843a19053002e006c5748a8b00ce330c47e40678a4e019c44f406988a2010a02ec03f09fa00fc0058057003600142978ab70b7e1d24390805d099a05cc03488e711ca22844758c9d11a901a600d8ab70b7e1d0c8298069100a228a034c01b156e16fc3a4872100d2006c55b85bf0e86414c00b8b3115762a2c29388fc80bb00fc02b82d70016006c5748ab70b7e1d2439087430dde414c00280171516044c02e83d70ae204ac034c8cf00cf234c4668c9d1179019600588e7101e03fa02ec7490e421d0c829801b011623cc02e87bd14dd01763a487210e86414c00d819714462cc414288ce80af00fc02b805d00ca115c3c8906f03c1019601f800500ae000c0ab80c9082a1a540b984fd156e035a02ec03f00ae000c27e852f044e32fa02bc00b007f015c01f805d0032006c033874320a621b411c405d87fa006447c80470032015c02e8065008601a400d80670e961c2c3a086ab1fee1d0c35687450b22168c1158ba500ea01044af845d09c201ca03ad053100a1acc59f8a29121208bc3a384e103ae106c2a340738882117426f81ff091e07140d684630c2e1adc1f184290a1a0efc19e406980360064033874320a6462c1248019151d019e3518ab480cb006400d895f00ca1d043514065921623e408e895e807f100c01f806700ba019450a801b0032112c485895f0eaa14ec1a280b680cf006447c801b0032015c20189390d02017450a8b2c80cb0b0c02ec05700ba0064076405d80ba00644a7801b0032257c351874b0e161d047fb853904f223e403287330085019601585d908a217ca02ec0190036257c02b801911f2256c11586a30e861d047fb845f00561acc2cf82790b2214e45b0890b00861d542ca827d045e144c210405b8746011a028c2df008d01263da81148087010c4a1800500b60144024894b0036253402e843907fa028a02dc8df00a201244a5801b129a00145138b1916650146024894b00362534028805b0092252c2e287430016088c539806502ea239a032c0491296006c4948a5d0a5210e202dc043128501462cf813b02e6027c358404391be1224024894b0036253402180510872005c027847f00b62c64611405d8bba173c0cc8a2480b701244a5801b129a167c09d817300ca06aa028c5dd0092252c00d894d0b9e25240cc8527128a002c4634049881e100407b88df0086099c284804710d60124698806f1159012607489348087010c4a5804900322512024c0431296237c00588f50f2e231c0bb88ac8087101c2078401002e21ac46f8509008e23d449a822b07be0b7c370403f803223e2015c03f0bce157404880490086140c01540498aea01242bd82630bd600fc2cc82af01420aaa024c06700860c74048845b007e166c2f5859d0bce157428181dd0a7632645d081f5004200d40248b7518c63164623805d070a2ce4081910d06a60c0c0758c568093166c2cc81a30036016c04740438086019c5c6804700922e2418f8b94809301a42cd859d05f6010c0248079077600fc03984eb00e90126267859b0b3a00fc5bf85e700a235542ae8b9506022e44275838307a62de40248b7480f316742cd82fb06a6010c1dd8b5b007e2dfc2d38b7480cf0fc4048404381220fc4023804300f2011c2cd859d05f6032a021c0470086019c03cc3251b19019e0658046808701e401f8ca10b3a166c2f385e90b3215746798067082e04245f9804306f633bc0288383060200d41de81c718f5010e2ce803f1942011c2cd804280cf00fc650859d0b36011c07c8cef00870b1c6aa884900ce06cc02140f9891233cc1a9805d0706404c0e586e480f3166c2ce85e7008e024419180f90936041415c8cfd0716042c03c8c628217166c1e94079807e32b402e81b300f1))) (q (q (ReplayFast.packedGroup 6 0xbe3b580cc803b00d42a58bed0d5e012c00e84fd0516140c023802f0a02059400c8189030a356c0168043029630442528b150e1e1c5c38c87230dc61aa402e82dd066a036c0768f4d06ce05d40e8817d015e075202ec081026100be2808006803b140c213801d02020f3a00ec047009600d400e802f01122ef4021850109fa04f4016814100320bfc1d58b7280971abc02e8203009614c40808bed006a175c2808061044a09e43b7801709fa006460680c107320ddc368802c80c31abc02e82990a0200d42eb85310ede005c27e8019030a1ec4016405d8a62152c2ae404b8a62152c2ae80830d5e2fb410180c5090500d60258407023a101c04e8043005a0cd4203802d000a00642028261006a14ec41a4035805a05cc02384b5013a09841fe80430a7600d4025816915ea04c40bf8136809709842a985b3084e11540fb8076806b011c130853b07fa00b425a853304f202440b484d5036e319a012c35306620cd402180d50209004e1d58046800f088c5e78007002603fc01290bb012a063414f834c804b001c00980ff0012344c0a7816301ee196a009c00700120094005853302e20bec0098d13093a1b3403940138016009400482fb02e2001c29980470446157410880350152054457180130ace142c1b9854b09d2060414a862904ca058a009c2230a66157429d800b0026006201ac2230a66157429d800b004a00240b8801904f22df4009c1b709aa00b2003c0250012002c00c8279044614cc003817105f61b3402e84590aba14ec28584e7078e00b428c80d0800f001c004802504f2088c005853301ea00d43ee824d0ab9001e0048025002e011c0058019000e0b7c08980330cc600b2003c02500260424023800b003209e45e782230a660734366805d08a2010c02580950aba07ac29d850b099e153c27484eb0a9a03040168caf0d3205245c98857000e0abc8bd83db066e12346ae404b84f214cc366805d08a2088c00584d707a633041bb40138012009420b4009804a012c09382790a6601ec5aa8453005a00942a48009008609e41118533039a20c40098c1f048e1b2c1a88061066e067a03dc1270086009413c8223001614cc05c855d042207b4285854b09d2153403d805d22f6002461b873e80f7100c01cc04704d60f941d14025805a002c00c8279044614cc03d855d0a7600941108085001900960058019044601ec2998503031615742ad87690de61a9c1ff8025017a154423383a1007209ec0908043011a0b9c206816301c60afc38080d2811b01ec01280bd0446119c01c829f04f2103404790268073344c01380d901fe1dea012c2230a6615742818bcf1802344c01c820b037600942d987368073002c281807b044614cc2ae8bcf1802009c689856707a632dc07f808d04d6054c01c852c80f7226c2818279044614cc0a6807b15c6029c6818ca30131029e111807b15c6002c046c265011901ee206814d02660a7c299822304f22f3c03d86bb069a017424e847a810b06dc042407b842209e405681510186043436f80a700f505362818d13004e065c0a68ca300aa09aa0cbc2230a6609e404c4195800a006600c895c802300640084193803206720c8c01910e505e600c817881f7006407d408d803202320adc01902b5062e00c8962830b00640d14183803206f20bec01918e105d600c8a8282e30064521416d80321fda0b5c0190e5d05a600c882c82cf00643ae416580321d3a0b1c0190c81057600c8a3c82b300645f3415780322c8a0a5c0191561051e00c8a70828b00644d44141803220ba09ec019109504ee00c8aa6826f006450c413180322992095c019116d047600c8930823700644aa41198032234208ac0191499044e00c8a6c822300644ee410f80321fba07ec019144103c600c8a2a81bf006455740d780322c9a069c019165d033e00c8aca819b006454a40a580322802051c019121d01c600c89b080d700644b5405f8032272a02bc01912fd012600c88e8808300644c9403f80322682019c01913a500c600c893e805b00644b3401b803201f43974019803213f401880330032017c019801b003200b401f8156805b00cc5ed85d900620064324906503b1006e02185c50e823fdc035801b0092028c03885c50e86414c3a2859100ae149c020802d02ee2382051c00b003100ce0518031814a006200fc031003e00cc32c40a3803217143a1905300d6005c02480a3019e2d240bb80df001617143a180170199033e0518019001617143a08ff70e921c843a1806b002e006c46785d1019a08b427e88d3119a167c25388450a7a1d7c26d845b076e0c1c4cd40cd8b22033c38640a38032002c2e2874300d6005c00d85910a8603343864071919e234c4648aad119901ae002801880af233c4738b49121900fe00c803f07860ffc02b8535089e17642dd868511320ce42c5815901ae028c13180d30ab900fe1ff805f00ad006600c803f0036257c00c890b11c601ac5fe403f803600fc00c895e807f00fc00c895a807f1a8c3a4872100920064038803f11f232743ed40718032242c35187430d66414c00c88e317fa462c0b98567036e18dc13d802704ca013c4364049803222c445080710b8a1d0c82988a50ed605cc024407180e2122400b80f10bee22d4293800b113d03c600d88b880e301c400c88b0809301240ab40a58a0e) (ReplayFast.packedGroup 6 0x1428280150012000401b80f703122d7a00ac0050a0a002400080f7006e2f2413c8ba90a66088c0138bc5005634c409c9027021a39f41dd805f0095004e09180118a020012007c0050002103c436400d800a140428281890c3a369c11187088013103c0024007800a101c47085090012004c46d800d000e003c01780690205003e00188a111d6000446e80050a12101c470805106da1bcc37787150e0e102c53c88bb027e0ca2003c005001a14140018009016a101c0008017081e142413c80070a020074007805500be25b44c8852b0f11003e0c4800101ee34c409a8d78801b1b4c002400b9a62018473c4009800a02d42e58005081e000407b803c800f172c002c001009204ac003800502ee0462002c005002e002435280a2800b04ac0028063006201240048005003201bc11e86a70e2a1f7c0c58503001a014411d400980120064291802c8013002c0168527023100062008007000206242018401001e09ac200800700020644004801907fe003c0c28d7900aa017c020803f043e015a004c4030802003c13584011eaa002420081850003100c007840100220ff429784fd0002132c135834d03260f9410a806703520052000c3ff0802004400783c108060fac01c800f080200441fe8791001613f420183c107d6178c135800307e20fd43c18079000203ec019826b0322064c63b803d02c211741aa80d68023100c00880530016349a008c40307d2004200acc5d025500461f383c10022002c5428401001e09ac29784cd0b1600940c88005002a032c3c1902706ba060c01d401588020ffc007826b0a5e13342bf810b16b9004620084fd0316000c00680e707fe003c17980ef110a0644135800b005a05640d3801b00aa01746bc400f801e1414201800f009e064400882f105e60bb41fe87a1003e005401781e30582010c398804500da211a00fc003010e13f409e8141021e02c40c5801300aa011a00ac00f0b761302008c00f0a5e0f0402785bb001e005401183fd099a12ac0c58011001e0f0402785bb002a008c26684ab0b160094006802d0ba206441ff83eb01ce03cc182801f0142006c151829700aa098c04d80ab012e0082012c5e1031d008e324818701e601942f183ea802b003c28383fd001e0be402783c1000613f40ac818b004a0054026879107d62e5c0114025801e13f40c5804f07fa0f0449b801180660044011c4570066000c0ab8117005a047408d8025111d008668881188037015c293801a802b0be401081c9002a13f40c5852f0006003401181910052055c02c80350ab2011c07380550035011e0168dd11b2e14f40ae401b8036010201ac1c9005a157461e81190146344407c81b9008e3e8200ac029023a004c08d400f8802003a008c5e30b7600442178035002a266c070807504c602ec27a80c880230a2400a400f8022115c02781650032012408c811d02fe00cc2e9843f001e01aa008c401009e0f0408c800d0092000c0ac8010801f0ffc007406f88120ff4203816280d7164c0f34063803205ec02440478642011a030c323008d017e192804680ab01bc023404388320d3a01ac419025900ce2278042805f1764021402b82aa001a014c45703c1007607b87ae8037165c0bc4011897e0062006c01107fa0032008c12b001a0654016816702da00342528531016e028c13c8119068a14ec28d8048801b00440a38145002e00b41e184bd01ce00342ee84fd014603540c583310ffe1c9c821918b0091004600c80a302560124311802c801b01ac001c00d0005003e16e8046801b007403e800d04a2142a006c3b10a1200b4006807d0032061429d8697003a062c00d8ad50e321aa40ba876b0145003602a80038006100421380030b56077c01485cb0a1214c401785050bae03740158559001a01fc007871d06f60dd4049808b060100362eb801d000616ac284801103be00a402385cb0a6214140af81eb018e022c4248279001900a601980030a0a00a417d801d041a00bc01a8459013e06242e58c5d023e103c025c0f7006e39da019c1df122900be0018509000616ac00e85d71ab6004467f40298a12000a008c0eb1879000e0038049003a062c01684a70022000c00c815b02d6302c02540118b2e00740c584a7006a005c2d9801100e204a402b40118b66046400e818b094e00442988177005e0334014812f0a76084c2ae402f803a062c2d48b310d4e1a8439086ab208e09ec60787f8802300740c580110262017c067813b000e04dc59886a10d56092c13d802d0b66303c0144011803a00bc29783a5006600bc0058507008e000c2d98d2b003a062c01882db00c200440ba8f6909963cda030c02f0016141c0238035003a000c01882db002e062c01684a700c2044406f8909151a03c42d483df0e3605bc092853f09190186017800b0006141c0188047005a12c40218107005d00ce017800b0a0e011c01a8003005a00cc031817701e2018407e4063805e002c0018507008e00b401a88e100c2044a02ec05d00220002019c02f0016141c0238003005a00d4088803300c312c4083804280bb05dc03180a4805f00bc0038184805f0064294801d03162b6400c8529003a062c2518035005e238408a8449085500be00c805d090a00ba02ec0190a5200740c584a309721c5401a811100e21124264404b80961dac038404b97ee)) (q (ReplayFast.packedGroup 2 0x23145d48013204e0eec1e9831b00b500562828004801b001428480050286001400a80090002000c00e8011000e0064074883b0a0a003c02881a110c209e400983bb001900660028009000203dc005c0b3000a000400480f7002234c45e485ad00be002c73b83ef04aa197405f8e590192039200ac0050a12) (q (ReplayFast.packedGroup 1 0x3dc2848d31000e01544554007800a14240018009000203dc005885e800700140008009006e0034284800300de005c008883b003a001c00a800f0342) (ReplayFast.packedGroup 0 0x285cb000a000c00680090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32131 : (runProg 6 (evenMask 217) (s32131,get4 s32131 0) p32131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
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
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h8 h14 h15 h23 h28 h30 h64 h68 h75 h78 h84 h90 h93 h96 h104 h107 h108 h116 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have good : Claims4 f s32131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4256 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1161 71),Z5220,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6236,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R Z3234 u64 64),Z6926,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4764 u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1577 u15 15) u23 23) u32 32),(R Z5411 u90 90),(R (R (R Z1577 u15 15) u23 23) u32 32),(R (R (R Z1577 u15 15) u23 23) u32 32)⟩,⟨Z2441,(R Z6430 u104 104),Z2441,Z2441⟩,⟨Z3517,Z7138,Z3517,Z3517⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4965 u14 14) u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1762,Z5693,Z1762,Z1762⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6656 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3754,Z7377,Z3754,Z3754⟩⟩,⟨⟨Z887,(R Z5072 u84 84),Z887,Z887⟩,⟨Z1977,(R Z5988 u68 68),Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R (R Z6801 u68 68) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z3976 u14 14) u78 78),(R Z7596 u28 28),(R (R Z3976 u14 14) u78 78),(R (R Z3976 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4508,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1222 96),Z5275,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2308,Z6300,Z2308,Z2308⟩,⟨Z3339,Z6976,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u96 Z1640 96),Z5453,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2507,Z6506,Z2507,Z2507⟩,⟨Z3563,(R Z7195 u75 75),Z3563,Z3563⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5000 u14 14) u78 78),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1822,Z5746,Z1822,Z1822⟩,⟨Z2772,(R Z6728 u68 68),Z2772,Z2772⟩,⟨Z3789,(R Z7446 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R Z943 u23 23),(R Z5100 u84 84),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u71 Z2023 71),(R Z6036 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R (R Z6834 u68 68) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4056 u14 14) u78 78),(R Z7662 u104 104),(R (R Z4056 u14 14) u78 78),(R (R Z4056 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1352,(R Z5322 u90 90),Z1352,Z1352⟩,⟨(R u62 Z2351 62),Z6348,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,(R Z7050 u75 75),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4925 u14 14) u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u1 Z1677 1),(R (R Z5528 u93 93) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2586 u52 52),(R Z6546 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3613,(R Z7241 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R (R (R (R Z779 u8 8) u14 14) u15 15) u32 32),(R (R Z5020 u14 14) u78 78),(R (R (R (R Z779 u8 8) u14 14) u15 15) u32 32),(R (R (R (R Z779 u8 8) u14 14) u15 15) u32 32)⟩,⟨Z1897,(R Z5843 u117 117),Z1897,Z1897⟩,⟨Z2839,(R (R Z6748 u68 68) u75 75),Z2839,Z2839⟩,⟨Z3858,Z7501,Z3858,Z3858⟩⟩,⟨⟨(R Z1049 u23 23),(R Z5137 u84 84),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6112,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6862 u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨(R (R Z4092 u14 14) u78 78),(R Z7718 u104 104),(R (R Z4092 u14 14) u78 78),(R (R Z4092 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4734 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1392 u75 75),(R Z5367 u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2423 u15 15) u43 43),Z6380,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3446,Z7096,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1729,(R Z5576 u93 93),Z1729,Z1729⟩,⟨(R u116 Z2640 116),Z6604,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3675,(R Z7280 u75 75),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1936,(R Z5958 u68 68),Z1936,Z1936⟩,⟨(R u57 Z2939 57),(R Z6773 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3880,(R Z7552 u104 104),Z3880,Z3880⟩⟩,⟨⟨(R Z1098 u30 30),(R Z5182 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 Z2164 108),(R Z6178 u75 75),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3197 126),(R Z6891 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4150 u84 84),(R Z7782 u104 104),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4294 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1169 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6252,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R Z3260 u128 128),Z6946,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4778,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 Z1585 96),(R Z5420 u93 93),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2454,Z6452,Z2454,Z2454⟩,⟨Z3524,(R Z7147 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z546,(R (R (R Z4972 u14 14) u78 78) u93 93),Z546,Z546⟩,⟨Z1766,(R Z5703 u117 117),Z1766,Z1766⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6688 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3760,Z7404,Z3760,Z3760⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z5998 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z6810 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4018,(R Z7607 u104 104),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4531,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1235,Z5292,Z1235,Z1235⟩,⟨Z2318,(R Z6312 u28 28),Z2318,Z2318⟩,⟨Z3353,(R Z6995 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u96 Z1649 96),Z5468,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 Z2521 57),Z6511,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3570,(R Z7204 u75 75),Z3570,Z3570⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5005 u14 14) u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u108 Z1846 108),Z5777,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2789 62),(R Z6734 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3806,Z7455,Z3806,Z3806⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5107 u84 84) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2035,Z6056,Z2035,Z2035⟩,⟨(R u57 Z3033 57),(R (R Z6841 u28 28) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4063 u14 14) u78 78),(R Z7689 u28 28),(R (R Z4063 u14 14) u78 78),(R (R Z4063 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4666,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1361,(R (R Z5334 u90 90) u93 93),Z1361,Z1361⟩,⟨(R u62 Z2362 62),Z6356,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3412,Z7071,Z3412,Z3412⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4930 u14 14) u78 78),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u65 Z1694 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2598 116),(R (R Z6552 u28 28) u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3641,(R (R Z7249 u28 28) u75 75),Z3641,Z3641⟩⟩,⟨⟨(R u96 Z790 96),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1919,(R Z5871 u117 117),Z1919,Z1919⟩,⟨(R (R Z2850 u23 23) u56 56),(R (R Z6753 u68 68) u75 75),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z3862,(R Z7512 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5144 u84 84) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6132 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u116 Z3106 116),(R (R Z6869 u68 68) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R (R Z4099 u14 14) u78 78),(R Z7742 u28 28),(R (R Z4099 u14 14) u78 78),(R (R Z4099 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4740 u14 14) u78 78),Z155,Z155⟩,⟨(R u96 Z1439 96),(R Z5377 u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u107 Z2428 107),Z6398,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3471,(R Z7102 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z456,(R (R (R Z4950 u14 14) u78 78) u90 90),Z456,Z456⟩,⟨Z1743,(R (R Z5583 u93 93) u117 117),Z1743,Z1743⟩,⟨(R u116 Z2645 116),(R Z6612 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3691,Z7314,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1950,(R (R Z5964 u68 68) u75 75),Z1950,Z1950⟩,⟨(R u57 Z2943 57),(R (R Z6783 u28 28) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3884,Z7570,Z3884,Z3884⟩⟩,⟨⟨Z1108,(R Z5197 u90 90),Z1108,Z1108⟩,⟨(R u108 Z2177 108),(R Z6192 u75 75),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3205 126),Z6895,(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R Z4172 u84 84),(R Z7809 u104 104),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4347,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1175 71),Z5258,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2279 108),Z6268,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3319,Z6953,Z3319,Z3319⟩⟩,⟨⟨(R Z270 u8 8),(R Z4809 u117 117),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1597,(R Z5426 u93 93),Z1597,Z1597⟩,⟨(R (R Z2477 u44 44) u64 64),Z6468,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3533,(R Z7158 u104 104),Z3533,Z3533⟩⟩,⟨⟨Z557,(R (R (R Z4978 u14 14) u78 78) u93 93),Z557,Z557⟩,⟨(R Z1789 u43 43),(R Z5728 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2729,(R Z6717 u68 68),Z2729,Z2729⟩,⟨Z3776,Z7416,Z3776,Z3776⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z6006 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6815 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4034 u117 117),(R Z7618 u104 104),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4562,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1276 121),Z5301,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,Z6324,Z2332,Z2332⟩,⟨Z3372,Z7010,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5493,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 Z2548 121),Z6524,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R (R Z7210 u75 75) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5010 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,Z5821,Z1871,Z1871⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z6738 u28 28) u68 68),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3823,(R Z7469 u104 104),Z3823,Z3823⟩⟩,⟨⟨Z976,(R (R Z5113 u84 84) u93 93),Z976,Z976⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z6082 u104 104),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u121 Z3055 121),(R Z6848 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R Z4074 u14 14) u78 78),(R Z7694 u28 28),(R (R Z4074 u14 14) u78 78),(R (R Z4074 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1369,(R Z5355 u90 90),Z1369,Z1369⟩,⟨(R u126 Z2382 126),(R Z6364 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,(R Z7077 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4935 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1701 65),(R Z5559 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2626,(R Z6568 u28 28),Z2626,Z2626⟩,⟨Z3647,(R (R Z7254 u28 28) u75 75),Z3647,Z3647⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z5037 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1923 u117 117),Z5918,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2859 120),(R (R Z6758 u68 68) u75 75),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3868,(R Z7524 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z1079,(R Z5152 u84 84),Z1079,Z1079⟩,⟨Z2136,(R Z6149 u104 104),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6877 u68 68) u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R (R Z4114 u14 14) u78 78),(R Z7751 u28 28),(R (R Z4114 u14 14) u78 78),(R (R Z4114 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4747 u14 14) u78 78) u117 117),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1464,(R Z5390 u90 90),Z1464,Z1464⟩,⟨(R u107 Z2432 107),Z6408,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3489,Z7122,Z3489,Z3489⟩⟩,⟨⟨Z481,(R (R Z4955 u14 14) u78 78),Z481,Z481⟩,⟨Z1752,Z5658,Z1752,Z1752⟩,⟨(R u116 Z2649 116),Z6632,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3710,Z7335,Z3710,Z3710⟩⟩,⟨⟨Z859,(R (R Z5059 u84 84) u93 93),Z859,Z859⟩,⟨Z1968,(R Z5971 u68 68),Z1968,Z1968⟩,⟨(R u57 Z2947 57),(R (R Z6788 u68 68) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3915,Z7582,Z3915,Z3915⟩⟩,⟨⟨Z1119,(R Z5203 u90 90),Z1119,Z1119⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6204 u75 75),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3209 126),(R Z6903 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨(R Z4187 u84 84),(R Z7824 u104 104),(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4407 u93 93) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R (R Z1206 u8 8) u23 23) u32 32) u56 56),Z5266,(R (R (R (R Z1206 u8 8) u23 23) u32 32) u56 56),(R (R (R (R Z1206 u8 8) u23 23) u32 32) u56 56)⟩,⟨Z2295,(R Z6276 u104 104),Z2295,Z2295⟩,⟨Z3326,Z6964,Z3326,Z3326⟩⟩,⟨⟨(R Z295 u78 78),(R Z4885 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u96 Z1634 96),Z5446,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2484,Z6484,Z2484,Z2484⟩,⟨Z3547,(R Z7182 u75 75),Z3547,Z3547⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4995 u14 14) u78 78),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u107 Z1808 107),(R Z5739 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2740,(R (R Z6721 u28 28) u68 68),Z2740,Z2740⟩,⟨Z3783,Z7437,Z3783,Z3783⟩⟩,⟨⟨Z932,(R Z5090 u84 84),Z932,Z932⟩,⟨(R u71 Z2018 71),(R Z6020 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6829 u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R (R Z4051 u14 14) u78 78) u84 84),(R Z7646 u28 28),(R (R (R Z4051 u14 14) u78 78) u84 84),(R (R (R Z4051 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨Z35,Z4622,Z35,Z35⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5308 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2345,(R Z6330 u104 104),Z2345,Z2345⟩,⟨Z3378,(R (R Z7043 u28 28) u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u1 Z1666 1),(R Z5504 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2582 u52 52),(R Z6540 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3608,(R (R Z7222 u75 75) u104 104),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5015 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1888,(R Z5833 u117 117),Z1888,Z1888⟩,⟨(R u126 Z2818 126),(R Z6742 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3833,(R Z7491 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z1032,(R Z5132 u84 84),Z1032,Z1032⟩,⟨(R u57 Z2089 57),(R Z6102 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),(R Z6853 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4082 u14 14) u78 78),Z7706,(R (R Z4082 u14 14) u78 78),(R (R Z4082 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4716 u117 117),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1388 u75 75),(R Z5361 u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2396 u78 78),Z6374,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3430,(R Z7085 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1713,(R Z5564 u93 93),Z1713,Z1713⟩,⟨Z2633,(R Z6584 u104 104),Z2633,Z2633⟩,⟨Z3658,(R (R Z7267 u75 75) u104 104),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5042 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1927,Z5942,Z1927,Z1927⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6767 u68 68),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3876,Z7533,Z3876,Z3876⟩⟩,⟨⟨Z1086,(R Z5170 u84 84),Z1086,Z1086⟩,⟨(R Z2159 u44 44),Z6168,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6887,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4123 u84 84),Z7770,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4752 u84 84) u90 90),Z194,Z194⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5399 u90 90) u117 117),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2437,Z6420,Z2437,Z2437⟩,⟨Z3501,(R Z7130 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4960 u14 14) u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1758,Z5666,Z1758,Z1758⟩,⟨Z2659,Z6652,Z2659,Z2659⟩,⟨Z3733,Z7347,Z3733,Z3733⟩⟩,⟨⟨Z877,(R Z5067 u84 84),Z877,Z877⟩,⟨(R Z1973 u104 104),(R Z5978 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2952 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3947,(R Z7590 u28 28),Z3947,Z3947⟩⟩,⟨⟨Z1126,Z5211,Z1126,Z1126⟩,⟨(R u107 Z2232 107),(R (R Z6214 u75 75) u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3230,(R Z6910 u75 75),Z3230,Z3230⟩,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4286 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1163 71),(R Z5224 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6240,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3257,Z6939,Z3257,Z3257⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4766 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1578 u15 15) u23 23) u32 32),(R (R Z5413 u90 90) u117 117),(R (R (R Z1578 u15 15) u23 23) u32 32),(R (R (R Z1578 u15 15) u23 23) u32 32)⟩,⟨(R u107 Z2444 107),(R Z6432 u104 104),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3519,Z7139,Z3519,Z3519⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R (R (R Z4967 u14 14) u78 78) u93 93),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1763,Z5696,Z1763,Z1763⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6664,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3756,(R Z7378 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z897,(R (R Z5073 u84 84) u90 90),Z897,Z897⟩,⟨(R u7 Z1981 7),(R (R Z5990 u28 28) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),(R Z6803 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3978 u84 84),Z7599,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5276,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2310,Z6304,Z2310,Z2310⟩,⟨Z3341,Z6986,Z3341,Z3341⟩⟩,⟨⟨(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R (R Z4906 u14 14) u78 78) u84 84),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23)⟩,⟨(R u96 Z1643 96),Z5458,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 Z2509 57),Z6508,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z7196 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5001 u14 14) u78 78),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1825,(R Z5748 u117 117),Z1825,Z1825⟩,⟨(R u62 Z2777 62),(R (R Z6731 u68 68) u75 75),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3801,(R Z7447 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R Z964 u84 84),(R Z5101 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2024 u104 104),Z6040,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3022 57),(R Z6836 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R (R Z4058 u14 14) u78 78) u90 90),Z7667,(R (R (R Z4058 u14 14) u78 78) u90 90),(R (R (R Z4058 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4646,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1355,(R (R Z5323 u90 90) u117 117),Z1355,Z1355⟩,⟨(R u62 Z2354 62),Z6350,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z7056,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4926 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u1 Z1678 1),(R Z5530 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2589 116),(R Z6547 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3620,(R Z7242 u75 75),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z780 u8 8) u14 14) u15 15),(R (R Z5029 u14 14) u78 78),(R (R (R Z780 u8 8) u14 14) u15 15),(R (R (R Z780 u8 8) u14 14) u15 15)⟩,⟨Z1898,Z5845,Z1898,Z1898⟩,⟨Z2842,(R (R Z6749 u68 68) u75 75),Z2842,Z2842⟩,⟨Z3859,(R Z7502 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R Z1070 u93 93),(R Z5138 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2115 121),Z6114,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6863 u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨(R (R Z4094 u14 14) u78 78),(R Z7734 u28 28),(R (R Z4094 u14 14) u78 78),(R (R Z4094 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1393 u75 75),(R (R Z5369 u90 90) u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2425 u15 15),(R Z6382 u104 104),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3447,(R Z7097 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1734,(R (R Z5577 u93 93) u117 117),Z1734,Z1734⟩,⟨(R u116 Z2642 116),(R Z6609 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3677,Z7295,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5049 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R Z5959 u68 68),Z1937,Z1937⟩,⟨(R u57 Z2940 57),(R Z6779 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3881,Z7554,Z3881,Z3881⟩⟩,⟨⟨(R Z1101 u30 30),(R Z5193 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 Z2166 108),(R Z6180 u75 75),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3198 126),Z6892,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4162 u84 84),Z7784,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4306 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z1171 71),(R Z5233 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6256 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R Z3261 u128 128),Z6947,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z247,(R Z4787 u90 90),Z247,Z247⟩,⟨(R u96 Z1586 96),(R Z5423 u93 93),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2463,(R Z6456 u28 28),Z2463,Z2463⟩,⟨Z3525,Z7152,Z3525,Z3525⟩⟩,⟨⟨Z547,(R (R (R Z4973 u14 14) u78 78) u93 93),Z547,Z547⟩,⟨Z1768,(R Z5704 u117 117),Z1768,Z1768⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6708,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3762,Z7405,Z3762,Z3762⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5080 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),(R Z6000 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z6811 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4022,Z7612,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4539 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1239 57),Z5296,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2319,Z6316,Z2319,Z2319⟩,⟨Z3355,(R (R Z6996 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5484 u117 117),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u121 Z2535 121),Z6512,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,(R (R Z7205 u28 28) u75 75),Z3572,Z3572⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5006 u14 14) u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u116 Z1847 116),Z5782,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2790 62),(R Z6735 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3808,Z7461,Z3808,Z3808⟩⟩,⟨⟨Z969,(R (R Z5108 u84 84) u93 93),Z969,Z969⟩,⟨Z2041,Z6068,Z2041,Z2041⟩,⟨(R u121 Z3045 121),(R (R Z6842 u28 28) u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4064 u14 14) u78 78),(R Z7690 u28 28),(R (R Z4064 u14 14) u78 78),(R (R Z4064 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4668,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1363 u28 28),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2365 62),Z6358,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3413,(R Z7072 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z387,(R (R Z4931 u14 14) u78 78),Z387,Z387⟩,⟨(R u65 Z1695 65),(R Z5540 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2602 116),(R Z6558 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3642,(R (R Z7250 u28 28) u75 75),Z3642,Z3642⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z5034 u14 14) u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1920 u117 117),Z5890,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2856 120),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3863,Z7515,Z3863,Z3863⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5146 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6136,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6871 u68 68),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,⟨(R (R Z4103 u14 14) u78 78),(R (R Z7743 u28 28) u104 104),(R (R Z4103 u14 14) u78 78),(R (R Z4103 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4743 u14 14) u78 78),Z156,Z156⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5378 u90 90) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2429,Z6400,Z2429,Z2429⟩,⟨Z3472,Z7107,Z3472,Z3472⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4951 u14 14) u78 78) u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1744,(R Z5586 u93 93),Z1744,Z1744⟩,⟨(R u116 Z2646 116),Z6620,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3694,(R Z7322 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5056 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1955,(R Z5968 u68 68),Z1955,Z1955⟩,⟨(R u57 Z2944 57),(R Z6785 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3886,Z7572,Z3886,Z3886⟩⟩,⟨⟨Z1110,(R Z5200 u90 90),Z1110,Z1110⟩,⟨Z2187,(R (R Z6194 u28 28) u75 75),Z2187,Z2187⟩,⟨(R u126 Z3206 126),(R Z6896 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7811 u104 104),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4380 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1182,Z5260,Z1182,Z1182⟩,⟨(R u108 Z2281 108),Z6269,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3321,(R Z6954 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z286,(R (R Z4822 u93 93) u117 117),Z286,Z286⟩,⟨Z1598,(R (R Z5427 u93 93) u117 117),Z1598,Z1598⟩,⟨(R (R Z2479 u44 44) u64 64),Z6470,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3534,Z7160,Z3534,Z3534⟩⟩,⟨⟨Z584,(R (R Z4991 u14 14) u78 78),Z584,Z584⟩,⟨(R Z1790 u43 43),Z5730,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2732,(R Z6718 u68 68),Z2732,Z2732⟩,⟨Z3778,Z7417,Z3778,Z3778⟩⟩,⟨⟨Z917,(R (R Z5086 u84 84) u90 90),Z917,Z917⟩,⟨(R u7 Z1996 7),(R Z6008 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6818 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4035 u117 117),Z7620,(R Z4035 u117 117),(R Z4035 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1277 121),Z5302,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,Z6325,Z2336,Z2336⟩,⟨Z3373,(R Z7011 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5494,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2556 u117 117),Z6532,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3591,(R (R Z7217 u28 28) u75 75),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5011 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1877,(R Z5824 u117 117),Z1877,Z1877⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6739 u68 68),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3824,(R Z7474 u104 104),Z3824,Z3824⟩⟩,⟨⟨Z982,(R (R Z5114 u84 84) u93 93),Z982,Z982⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6084 u104 104),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6849 u68 68),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,⟨(R (R Z4076 u14 14) u78 78),Z7698,(R (R Z4076 u14 14) u78 78),(R (R Z4076 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4702,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1372,(R Z5357 u90 90),Z1372,Z1372⟩,⟨(R u126 Z2386 126),Z6366,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,Z7082,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4936 u14 14) u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u65 Z1704 65),(R Z5560 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,Z6572,Z2629,Z2629⟩,⟨Z3649,(R Z7259 u75 75),Z3649,Z3649⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z5038 u14 14) u78 78) u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1924,Z5922,Z1924,Z1924⟩,⟨(R u120 Z2860 120),(R (R (R Z6759 u68 68) u75 75) u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3873,(R Z7525 u28 28),Z3873,Z3873⟩⟩,⟨⟨Z1080,(R Z5155 u84 84),Z1080,Z1080⟩,⟨Z2141,(R Z6150 u104 104),Z2141,Z2141⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6884 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R (R Z4115 u14 14) u78 78),(R (R Z7754 u28 28) u104 104),(R (R Z4115 u14 14) u78 78),(R (R Z4115 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4749 u14 14) u78 78),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1469 u30 30),(R Z5391 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2433 107),(R Z6410 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3491,(R Z7123 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4956 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1755,(R Z5659 u117 117),Z1755,Z1755⟩,⟨Z2651,(R Z6634 u104 104),Z2651,Z2651⟩,⟨Z3712,Z7336,Z3712,Z3712⟩⟩,⟨⟨Z864,(R Z5062 u84 84),Z864,Z864⟩,⟨Z1969,(R Z5972 u68 68),Z1969,Z1969⟩,⟨(R u57 Z2948 57),(R Z6793 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3931,(R Z7583 u104 104),Z3931,Z3931⟩⟩,⟨⟨Z1123,(R (R Z5204 u90 90) u117 117),Z1123,Z1123⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6206 u75 75),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6905 u75 75),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,⟨Z4207,(R Z7834 u104 104),Z4207,Z4207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4420 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R (R Z1207 u8 8) u23 23) u32 32) u56 56),Z5267,(R (R (R (R Z1207 u8 8) u23 23) u32 32) u56 56),(R (R (R (R Z1207 u8 8) u23 23) u32 32) u56 56)⟩,⟨Z2299,Z6284,Z2299,Z2299⟩,⟨Z3328,Z6965,Z3328,Z3328⟩⟩,⟨⟨Z296,(R Z4899 u117 117),Z296,Z296⟩,⟨(R u96 Z1635 96),Z5448,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u108 Z2487 108),Z6492,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3548,(R (R Z7183 u75 75) u104 104),Z3548,Z3548⟩⟩,⟨⟨(R (R Z593 u68 68) u75 75),(R (R Z4996 u14 14) u78 78),(R (R Z593 u68 68) u75 75),(R (R Z593 u68 68) u75 75)⟩,⟨Z1814,Z5741,Z1814,Z1814⟩,⟨Z2741,(R Z6723 u68 68),Z2741,Z2741⟩,⟨Z3784,Z7438,Z3784,Z3784⟩⟩,⟨⟨(R Z938 u23 23),(R Z5094 u84 84),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u71 Z2019 71),(R Z6028 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6831 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R (R Z4052 u14 14) u78 78) u84 84),(R (R Z7647 u28 28) u104 104),(R (R (R Z4052 u14 14) u78 78) u84 84),(R (R (R Z4052 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4624,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1312 u28 28),(R Z5309 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2346,(R Z6332 u104 104),Z2346,Z2346⟩,⟨Z3380,(R Z7046 u75 75),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u1 Z1672 1),(R Z5505 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2583 u52 52),(R Z6542 u28 28),(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3609,(R Z7227 u75 75),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5016 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,(R Z5834 u117 117),Z1893,Z1893⟩,⟨Z2825,(R (R Z6743 u68 68) u104 104),Z2825,Z2825⟩,⟨Z3835,Z7494,Z3835,Z3835⟩⟩,⟨⟨(R Z1044 u23 23),(R Z5133 u84 84),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u57 Z2091 57),(R Z6104 u75 75),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6857 u68 68),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨(R (R Z4083 u14 14) u78 78),(R Z7707 u104 104),(R (R Z4083 u14 14) u78 78),(R (R Z4083 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨Z88,(R Z4719 u117 117),Z88,Z88⟩,⟨Z1389,(R Z5362 u90 90),Z1389,Z1389⟩,⟨Z2401,Z6376,Z2401,Z2401⟩,⟨Z3441,Z7088,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1723,(R Z5565 u93 93),Z1723,Z1723⟩,⟨(R Z2634 u52 52),Z6592,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3663,(R Z7272 u75 75),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5043 u14 14) u78 78) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,(R Z5954 u68 68),Z1928,Z1928⟩,⟨(R u120 (R u116 Z2917 116) 120),(R (R Z6769 u28 28) u68 68),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3877,Z7539,Z3877,Z3877⟩⟩,⟨⟨Z1088,(R Z5172 u84 84),Z1088,Z1088⟩,⟨(R Z2160 u44 44),(R Z6172 u75 75),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 Z3181 62),Z6888,(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R (R Z4126 u84 84) u90 90),(R Z7771 u104 104),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4753 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1553,(R Z5403 u90 90),Z1553,Z1553⟩,⟨(R u107 Z2438 107),Z6422,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,(R Z7131 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4961 u14 14) u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1759,Z5670,Z1759,Z1759⟩,⟨Z2665,(R Z6653 u104 104),Z2665,Z2665⟩,⟨Z3735,(R Z7356 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z879,(R Z5068 u84 84),Z879,Z879⟩,⟨(R Z1974 u104 104),(R Z5980 u68 68),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2953 121),(R Z6798 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3955,(R Z7591 u28 28),Z3955,Z3955⟩⟩,⟨⟨Z1127,Z5212,Z1127,Z1127⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z6216 u75 75) u104 104),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3231,(R Z6911 u75 75),Z3231,Z3231⟩,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4291 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1165 71),(R Z5227 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6244,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R Z3258 u128 128),Z6940,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4767 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1579 u15 15) u23 23),(R (R Z5414 u90 90) u117 117),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u107 Z2446 107),Z6440,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3521,Z7145,Z3521,Z3521⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),(R (R (R Z4969 u14 14) u78 78) u93 93),(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1764,(R Z5698 u117 117),Z1764,Z1764⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6672,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3757,(R Z7383 u104 104),Z3757,Z3757⟩⟩,⟨⟨Z909,(R (R (R Z5074 u84 84) u90 90) u93 93),Z909,Z909⟩,⟨(R u7 Z1984 7),(R (R Z5992 u28 28) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),(R Z6806 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4006,Z7605,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u120 Z1224 120),Z5286,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2313,Z6308,Z2313,Z2313⟩,⟨Z3351,(R Z6993 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z4907 u14 14) u78 78) u84 84) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 Z1644 96),(R Z5460 u117 117),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 Z2512 57),Z6509,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R (R Z7197 u75 75) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5002 u14 14) u78 78),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1831,(R Z5749 u117 117),Z1831,Z1831⟩,⟨(R u62 Z2780 62),(R Z6732 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3803,(R (R Z7448 u28 28) u104 104),Z3803,Z3803⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5103 u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2031,Z6048,Z2031,Z2031⟩,⟨(R u57 Z3029 57),(R (R Z6839 u28 28) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7673 u104 104),(R (R (R Z4059 u14 14) u78 78) u90 90),(R (R (R Z4059 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4648,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1358,(R Z5325 u90 90),Z1358,Z1358⟩,⟨(R u62 Z2356 62),Z6352,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,Z7062,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4927 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1689 65),(R Z5532 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2590 116),(R Z6548 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3632,(R (R Z7243 u75 75) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R (R (R (R Z782 u8 8) u14 14) u15 15) u32 32),(R (R Z5030 u14 14) u78 78),(R (R (R (R Z782 u8 8) u14 14) u15 15) u32 32),(R (R (R (R Z782 u8 8) u14 14) u15 15) u32 32)⟩,⟨Z1899,(R Z5848 u117 117),Z1899,Z1899⟩,⟨(R (R Z2848 u23 23) u56 56),(R (R Z6750 u68 68) u75 75),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3860,Z7503,Z3860,Z3860⟩⟩,⟨⟨(R Z1072 u117 117),(R Z5140 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2117 121),Z6124,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z6864 u68 68) u104 104),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨(R (R Z4096 u14 14) u78 78),(R Z7735 u28 28),(R (R Z4096 u14 14) u78 78),(R (R Z4096 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4737 u14 14) u78 78) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 Z1426 96),(R Z5371 u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2426 u15 15) u43 43),(R Z6384 u104 104),(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨Z3469,Z7100,Z3469,Z3469⟩⟩,⟨⟨(R Z436 u75 75),(R (R (R Z4947 u14 14) u78 78) u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1735,(R Z5580 u93 93),Z1735,Z1735⟩,⟨(R u116 Z2643 116),(R Z6610 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3689,Z7301,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5050 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1945,(R Z5960 u68 68),Z1945,Z1945⟩,⟨(R u57 Z2941 57),(R Z6780 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3882,Z7556,Z3882,Z3882⟩⟩,⟨⟨Z1103,(R (R Z5194 u90 90) u93 93),Z1103,Z1103⟩,⟨(R u108 Z2173 108),(R Z6184 u75 75),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3199 126),Z6893,(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4167 u84 84),Z7800,(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4311 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1172 71),Z5256,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6260,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3317,Z6948,Z3317,Z3317⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4793 u90 90),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u96 Z1588 96),(R Z5424 u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2469,Z6460,Z2469,Z2469⟩,⟨Z3527,(R Z7153 u104 104),Z3527,Z3527⟩⟩,⟨⟨Z548,(R (R (R (R Z4975 u14 14) u78 78) u93 93) u117 117),Z548,Z548⟩,⟨(R Z1787 u43 43),(R Z5713 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2722,(R Z6713 u68 68),Z2722,Z2722⟩,⟨Z3763,(R Z7406 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z6002 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z6812 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4026,(R Z7613 u104 104),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4540 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1242 57),Z5298,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2320,Z6318,Z2320,Z2320⟩,⟨Z3357,Z7003,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5490 u117 117),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u121 Z2541 121),(R Z6514 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z7208 u75 75),Z3575,Z3575⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5007 u14 14) u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5784 u117 117),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u62 Z2792 62),(R Z6736 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3809,(R Z7463 u104 104),Z3809,Z3809⟩⟩,⟨⟨Z971,(R (R Z5109 u84 84) u93 93),Z971,Z971⟩,⟨(R Z2052 u8 8),Z6074,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨(R (R (R Z4067 u14 14) u78 78) u93 93),(R Z7691 u28 28),(R (R (R Z4067 u14 14) u78 78) u93 93),(R (R (R Z4067 u14 14) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4670,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1365 u28 28),(R (R Z5338 u90 90) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),Z6360,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3415,Z7075,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4932 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1698 65),(R (R Z5547 u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R Z6560 u28 28),Z2611,Z2611⟩,⟨Z3644,(R (R Z7251 u28 28) u75 75),Z3644,Z3644⟩⟩,⟨⟨(R u96 Z801 96),(R (R Z5035 u14 14) u78 78),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R Z1921 u117 117),Z5898,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 Z2857 120),(R (R Z6756 u68 68) u75 75),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3864,Z7516,Z3864,Z3864⟩⟩,⟨⟨Z1076,(R Z5150 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z6144,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3124,(R Z6873 u68 68),Z3124,Z3124⟩,⟨(R (R (R Z4107 u14 14) u78 78) u117 117),(R Z7748 u28 28),(R (R (R Z4107 u14 14) u78 78) u117 117),(R (R (R Z4107 u14 14) u78 78) u117 117)⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4745 u14 14) u78 78),Z157,Z157⟩,⟨Z1458,(R Z5380 u90 90),Z1458,Z1458⟩,⟨Z2430,Z6404,Z2430,Z2430⟩,⟨Z3475,Z7112,Z3475,Z3475⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4952 u14 14) u78 78) u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1746,Z5653,Z1746,Z1746⟩,⟨(R u116 Z2647 116),Z6628,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3696,Z7326,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5057 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1956,(R Z5969 u68 68),Z1956,Z1956⟩,⟨(R u57 Z2945 57),(R Z6786 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3895,(R Z7578 u28 28),Z3895,Z3895⟩⟩,⟨⟨Z1114,(R Z5201 u90 90),Z1114,Z1114⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z6196 u28 28) u75 75),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3207 126),Z6898,(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R Z4182 u84 84),(R Z7818 u104 104),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4392 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1203 u8 8) u23 23) u32 32),Z5262,(R (R (R Z1203 u8 8) u23 23) u32 32),(R (R (R Z1203 u8 8) u23 23) u32 32)⟩,⟨(R u108 Z2286 108),Z6271,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3322,Z6958,Z3322,Z3322⟩⟩,⟨⟨Z289,Z4847,Z289,Z289⟩,⟨(R Z1605 u93 93),(R Z5429 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6472,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3545,(R Z7164 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4992 u14 14) u78 78),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1791 u43 43),Z5731,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2735,(R Z6719 u68 68),Z2735,Z2735⟩,⟨Z3780,(R Z7418 u104 104),Z3780,Z3780⟩⟩,⟨⟨Z919,(R (R Z5087 u84 84) u90 90),Z919,Z919⟩,⟨(R u7 Z1997 7),(R (R Z6010 u68 68) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6823 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4042,(R Z7633 u28 28),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4575 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5305,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2342,Z6327,Z2342,Z2342⟩,⟨Z3375,(R Z7017 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1659,Z5498,Z1659,Z1659⟩,⟨Z2560,(R Z6534 u28 28),Z2560,Z2560⟩,⟨Z3593,(R Z7220 u75 75),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5013 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1879,Z5827,Z1879,Z1879⟩,⟨(R u126 Z2815 126),(R Z6740 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3825,Z7476,Z3825,Z3825⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5127 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6092,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u121 Z3057 121),(R Z6850 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R Z4078 u14 14) u78 78),Z7699,(R (R Z4078 u14 14) u78 78),(R (R Z4078 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4704,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1374,(R Z5358 u90 90),Z1374,Z1374⟩,⟨(R u126 Z2388 126),Z6368,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,Z7083,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1706,(R Z5561 u93 93),Z1706,Z1706⟩,⟨Z2631,Z6576,Z2631,Z2631⟩,⟨Z3651,(R Z7265 u75 75),Z3651,Z3651⟩⟩,⟨⟨Z811,(R (R Z5040 u14 14) u78 78),Z811,Z811⟩,⟨Z1925,Z5926,Z1925,Z1925⟩,⟨Z2868,(R (R Z6761 u68 68) u75 75),Z2868,Z2868⟩,⟨Z3874,(R (R Z7526 u28 28) u104 104),Z3874,Z3874⟩⟩,⟨⟨Z1082,(R Z5156 u84 84),Z1082,Z1082⟩,⟨Z2143,(R Z6151 u104 104),Z2143,Z2143⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6885,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R (R Z4116 u14 14) u78 78),(R Z7758 u28 28),(R (R Z4116 u14 14) u78 78),(R (R Z4116 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4750 u14 14) u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1470 u30 30),(R (R Z5393 u90 90) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2434 107),(R Z6412 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3498,(R Z7128 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4958 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1756,Z5661,Z1756,Z1756⟩,⟨Z2655,(R Z6636 u104 104),Z2655,Z2655⟩,⟨Z3713,Z7337,Z3713,Z3713⟩⟩,⟨⟨Z866,(R Z5065 u84 84),Z866,Z866⟩,⟨(R Z1971 u104 104),(R Z5974 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2949 121),(R Z6794 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3935,(R Z7588 u28 28),Z3935,Z3935⟩⟩,⟨⟨Z1124,(R Z5206 u90 90),Z1124,Z1124⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6208 u75 75),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3211,(R Z6906 u75 75),Z3211,Z3211⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4470,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u120 Z1212 120),Z5272,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2304,Z6292,Z2304,Z2304⟩,⟨Z3333,(R Z6966 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z297 u78 78),(R Z4900 u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u96 Z1637 96),Z5449,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u108 Z2493 108),(R Z6496 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3550,(R Z7191 u75 75),Z3550,Z3550⟩⟩,⟨⟨Z599,(R (R Z4997 u14 14) u78 78),Z599,Z599⟩,⟨Z1818,Z5742,Z1818,Z1818⟩,⟨Z2743,(R Z6725 u68 68),Z2743,Z2743⟩,⟨Z3786,(R Z7439 u104 104),Z3786,Z3786⟩⟩,⟨⟨(R Z940 u23 23),(R Z5096 u84 84),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u71 Z2021 71),Z6030,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6832 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4054 u14 14) u78 78),Z7654,(R (R Z4054 u14 14) u78 78),(R (R Z4054 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4630,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5312,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2347,Z6340,Z2347,Z2347⟩,⟨Z3382,(R Z7047 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4922 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1674 1),(R Z5524 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2584 u52 52),(R Z6544 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3610,(R Z7232 u75 75),Z3610,Z3610⟩⟩,⟨⟨(R Z754 u75 75),(R (R (R Z5017 u14 14) u78 78) u117 117),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1894,(R Z5839 u117 117),Z1894,Z1894⟩,⟨Z2836,(R Z6745 u68 68),Z2836,Z2836⟩,⟨Z3837,Z7495,Z3837,Z3837⟩⟩,⟨⟨(R Z1046 u23 23),(R (R Z5134 u84 84) u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u57 Z2093 57),Z6108,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3071,(R (R Z6858 u68 68) u104 104),Z3071,Z3071⟩,⟨(R (R Z4084 u14 14) u78 78),Z7712,(R (R Z4084 u14 14) u78 78),(R (R Z4084 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4732,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1390 u75 75),(R Z5365 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2404,Z6377,Z2404,Z2404⟩,⟨Z3443,Z7089,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1724,(R Z5571 u93 93),Z1724,Z1724⟩,⟨(R Z2635 u52 52),Z6600,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3670,(R (R Z7273 u75 75) u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5045 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1931,(R Z5956 u68 68),Z1931,Z1931⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6771 u68 68),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z3878,(R Z7541 u104 104),Z3878,Z3878⟩⟩,⟨⟨Z1089,(R Z5176 u84 84),Z1089,Z1089⟩,⟨Z2161,(R Z6174 u75 75),Z2161,Z2161⟩,⟨(R u62 Z3191 62),Z6889,(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R Z4131 u84 84),Z7776,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4754 u84 84) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1566,(R Z5406 u90 90),Z1566,Z1566⟩,⟨(R u107 Z2439 107),Z6424,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3505,(R (R Z7132 u28 28) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z4962 u14 14) u78 78) u117 117),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1760,Z5686,Z1760,Z1760⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6654 u104 104),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3737,Z7364,Z3737,Z3737⟩⟩,⟨⟨Z881,(R (R Z5069 u84 84) u117 117),Z881,Z881⟩,⟨Z1975,(R Z5984 u68 68),Z1975,Z1975⟩,⟨(R u121 Z2954 121),(R Z6799 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z3974 u14 14) u78 78),(R (R Z7592 u28 28) u104 104),(R (R Z3974 u14 14) u78 78),(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨Z1128,Z5216,Z1128,Z1128⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6224 u75 75),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R Z3232 u64 64),(R (R Z6912 u75 75) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4292 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1167 71),(R Z5229 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6248,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R Z3259 u128 128),(R Z6941 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4768 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 Z1584 96),(R Z5419 u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2451,Z6448,Z2451,Z2451⟩,⟨Z3522,Z7146,Z3522,Z3522⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R (R (R Z4971 u14 14) u78 78) u93 93),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1765,Z5701,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6680 u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3759,(R Z7401 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5076 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z5996 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4010,Z7606,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4530,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5288 u117 117),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2316,(R Z6310 u28 28),Z2316,Z2316⟩,⟨Z3352,(R Z6994 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1646 96),Z5462,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u57 Z2518 57),Z6510,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,(R Z7203 u75 75),Z3568,Z3568⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z5004 u14 14) u78 78),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5752,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u62 Z2781 62),(R Z6733 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3805,(R Z7450 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5104 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2032,Z6052,Z2032,Z2032⟩,⟨(R u57 Z3031 57),(R (R Z6840 u28 28) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R (R Z4060 u14 14) u78 78) u90 90),Z7675,(R (R (R Z4060 u14 14) u78 78) u90 90),(R (R (R Z4060 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4654,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1359,(R Z5326 u90 90),Z1359,Z1359⟩,⟨(R u62 Z2360 62),Z6354,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3390,(R Z7063 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4929 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1692 65),(R Z5536 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R (R Z6550 u28 28) u104 104),Z2596,Z2596⟩,⟨Z3633,(R (R Z7248 u28 28) u75 75),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z783 u8 8) u15 15) u32 32),(R (R Z5031 u14 14) u78 78),(R (R (R Z783 u8 8) u15 15) u32 32),(R (R (R Z783 u8 8) u15 15) u32 32)⟩,⟨(R Z1918 u117 117),(R Z5858 u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z2849 u23 23) u56 56),(R (R Z6751 u68 68) u75 75),(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,⟨Z3861,Z7506,Z3861,Z3861⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5142 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6131 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z6866 u68 68),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,⟨(R (R Z4098 u14 14) u78 78),(R Z7741 u28 28),(R (R Z4098 u14 14) u78 78),(R (R Z4098 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4739 u14 14) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u96 Z1427 96),(R Z5376 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2427 u15 15) u43 43),Z6392,(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,⟨Z3470,Z7101,Z3470,Z3470⟩⟩,⟨⟨Z440,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),Z440,Z440⟩,⟨Z1741,(R (R Z5582 u93 93) u117 117),Z1741,Z1741⟩,⟨(R u116 Z2644 116),(R Z6611 u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3690,Z7308,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1949,(R (R Z5962 u68 68) u75 75),Z1949,Z1949⟩,⟨(R u57 Z2942 57),(R Z6782 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3883,(R Z7568 u28 28),Z3883,Z3883⟩⟩,⟨⟨Z1105,(R Z5196 u90 90),Z1105,Z1105⟩,⟨(R u108 Z2175 108),(R Z6188 u75 75),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3204 126),Z6894,(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4171 u84 84),(R Z7803 u104 104),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4342,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1174 71),Z5257,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6264,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3318,Z6952,Z3318,Z3318⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4795 u90 90) u117 117),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u96 Z1589 96),(R Z5425 u93 93),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6464,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3530,Z7155,Z3530,Z3530⟩⟩,⟨⟨Z551,(R (R (R Z4977 u14 14) u78 78) u93 93),Z551,Z551⟩,⟨Z1788,Z5715,Z1788,Z1788⟩,⟨Z2723,(R Z6716 u68 68),Z2723,Z2723⟩,⟨Z3775,(R Z7413 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5082 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1993 7),(R Z6004 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),(R (R Z6813 u68 68) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4030,Z7615,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4548,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1248 57),(R Z5299 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2325,Z6322,Z2325,Z2325⟩,⟨Z3359,Z7009,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5492,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u121 Z2542 121),(R Z6516 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,(R Z7209 u75 75),Z3579,Z3579⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5008 u14 14) u78 78) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5788,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6737 u68 68),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3821,Z7468,Z3821,Z3821⟩⟩,⟨⟨Z973,(R (R (R Z5111 u84 84) u93 93) u117 117),Z973,Z973⟩,⟨(R (R Z2053 u8 8) u56 56),Z6076,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u121 Z3048 121),(R (R Z6845 u28 28) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R (R Z4068 u14 14) u78 78) u93 93),(R (R Z7692 u28 28) u104 104),(R (R (R Z4068 u14 14) u78 78) u93 93),(R (R (R Z4068 u14 14) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4679 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1368,(R Z5352 u90 90),Z1368,Z1368⟩,⟨(R u126 Z2380 126),(R Z6362 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,Z7076,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1700 65),(R Z5550 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z6566 u28 28),Z2613,Z2613⟩,⟨Z3645,(R (R (R Z7252 u28 28) u75 75) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z5036 u14 14) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1922 u117 117),Z5910,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 Z2858 120),(R (R Z6757 u68 68) u75 75),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3866,(R Z7517 u104 104),Z3866,Z3866⟩⟩,⟨⟨Z1077,(R Z5151 u84 84),Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z6148,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6875 u68 68) u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R (R (R Z4108 u14 14) u78 78) u117 117),(R (R Z7749 u28 28) u104 104),(R (R (R Z4108 u14 14) u78 78) u117 117),(R (R (R Z4108 u14 14) u78 78) u117 117)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4746 u14 14) u78 78),Z161,Z161⟩,⟨Z1461,(R Z5381 u90 90),Z1461,Z1461⟩,⟨Z2431,Z6406,Z2431,Z2431⟩,⟨Z3488,(R Z7118 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z470,(R (R Z4954 u14 14) u78 78),Z470,Z470⟩,⟨Z1750,Z5656,Z1750,Z1750⟩,⟨(R u116 Z2648 116),Z6630,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3708,Z7332,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z856 65),(R Z5058 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R Z5970 u68 68),Z1957,Z1957⟩,⟨(R u57 Z2946 57),(R Z6787 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3903 u84 84),Z7581,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨Z1118,(R Z5202 u90 90),Z1118,Z1118⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6200 u75 75),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3208 126),Z6900,(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R Z4184 u84 84),Z7820,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4405 u93 93) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1205 u8 8) u23 23) u56 56),(R Z5264 u117 117),(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R (R Z1205 u8 8) u23 23) u56 56)⟩,⟨(R u108 Z2294 108),Z6272,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3324,(R Z6961 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z294 u78 78),(R Z4879 u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u96 Z1633 96),(R Z5430 u93 93),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u108 Z2481 108),(R Z6476 u104 104),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3546,(R Z7176 u75 75),Z3546,Z3546⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4994 u14 14) u78 78),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u107 Z1805 107),Z5736,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2738,(R Z6720 u68 68),Z2738,Z2738⟩,⟨Z3782,Z7428,Z3782,Z3782⟩⟩,⟨⟨Z926,(R (R Z5088 u84 84) u93 93),Z926,Z926⟩,⟨(R u71 Z2016 71),(R (R Z6012 u68 68) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6824 u68 68) u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z4046,Z7637,Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4582,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5306,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2344,Z6328,Z2344,Z2344⟩,⟨Z3376,(R Z7042 u75 75),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u1 Z1663 1),Z5502,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2581 u52 52),(R Z6536 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3596,(R Z7221 u75 75),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5014 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1885,(R Z5828 u117 117),Z1885,Z1885⟩,⟨(R u126 Z2816 126),(R Z6741 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3830,Z7489,Z3830,Z3830⟩⟩,⟨⟨Z1023,(R Z5128 u84 84),Z1023,Z1023⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6851 u68 68) u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨(R (R Z4080 u14 14) u78 78),Z7705,(R (R Z4080 u14 14) u78 78),(R (R Z4080 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1376,(R (R Z5359 u90 90) u117 117),Z1376,Z1376⟩,⟨(R u126 Z2391 126),Z6370,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3428,Z7084,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z4938 u14 14) u78 78) u90 90) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1712,(R (R Z5562 u93 93) u117 117),Z1712,Z1712⟩,⟨Z2632,Z6580,Z2632,Z2632⟩,⟨Z3656,(R Z7266 u75 75),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5041 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1926,Z5930,Z1926,Z1926⟩,⟨(R Z2877 u117 117),(R Z6764 u68 68),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3875,Z7532,Z3875,Z3875⟩⟩,⟨⟨Z1083,(R (R Z5168 u84 84) u117 117),Z1083,Z1083⟩,⟨(R Z2157 u44 44),(R Z6152 u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6886,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R (R Z4120 u14 14) u78 78),Z7769,(R (R Z4120 u14 14) u78 78),(R (R Z4120 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4751 u84 84),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1472 u30 30),(R Z5397 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2435,Z6416,Z2435,Z2435⟩,⟨Z3500,(R Z7129 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4959 u14 14) u78 78),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1757,Z5662,Z1757,Z1757⟩,⟨Z2658,Z6644,Z2658,Z2658⟩,⟨Z3715,(R Z7338 u104 104),Z3715,Z3715⟩⟩,⟨⟨Z875,(R Z5066 u84 84),Z875,Z875⟩,⟨(R Z1972 u104 104),(R Z5976 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2951 121),(R Z6795 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3943,(R Z7589 u28 28),Z3943,Z3943⟩⟩,⟨⟨Z1125,(R Z5207 u90 90),Z1125,Z1125⟩,⟨(R u107 Z2226 107),(R Z6212 u75 75),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3228,(R Z6909 u75 75),Z3228,Z3228⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4490,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5273 u117 117),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2306,Z6296,Z2306,Z2306⟩,⟨Z3337,(R Z6972 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4904 u14 14) u78 78) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u96 Z1638 96),(R Z5450 u117 117),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6500,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3551,(R (R Z7192 u28 28) u75 75),Z3551,Z3551⟩⟩,⟨⟨Z618,(R (R (R Z4998 u14 14) u78 78) u117 117),Z618,Z618⟩,⟨Z1819,(R Z5743 u117 117),Z1819,Z1819⟩,⟨Z2744,(R (R Z6726 u68 68) u104 104),Z2744,Z2744⟩,⟨Z3787,(R Z7445 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R Z942 u23 23),(R Z5097 u84 84),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u71 Z2022 71),Z6032,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),(R Z6833 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4055 u14 14) u78 78),Z7661,(R (R Z4055 u14 14) u78 78),(R (R Z4055 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4635 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,(R Z5321 u90 90),Z1341,Z1341⟩,⟨Z2348,Z6346,Z2348,Z2348⟩,⟨Z3384,(R (R Z7048 u75 75) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4923 u14 14) u78 78) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1675 1),(R Z5527 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2585,(R Z6545 u28 28),Z2585,Z2585⟩,⟨Z3611,(R (R Z7233 u75 75) u104 104),Z3611,Z3611⟩⟩,⟨⟨Z758,(R (R Z5019 u14 14) u78 78),Z758,Z758⟩,⟨Z1895,Z5842,Z1895,Z1895⟩,⟨Z2837,(R Z6747 u68 68),Z2837,Z2837⟩,⟨Z3854,(R Z7496 u104 104),Z3854,Z3854⟩⟩,⟨⟨(R Z1047 u23 23),(R Z5136 u84 84),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u57 Z2100 57),Z6110,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6860 u68 68),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨(R (R Z4091 u14 14) u78 78),(R Z7713 u104 104),(R (R Z4091 u14 14) u78 78),(R (R Z4091 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1391 u75 75),(R Z5366 u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2415,Z6379,Z2415,Z2415⟩,⟨Z3445,(R Z7090 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1726,(R (R Z5573 u93 93) u117 117),Z1726,Z1726⟩,⟨(R Z2637 u52 52),Z6602,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3672,(R (R Z7278 u75 75) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5046 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1935,(R Z5957 u68 68),Z1935,Z1935⟩,⟨(R u57 Z2938 57),(R Z6772 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3879,(R Z7547 u104 104),Z3879,Z3879⟩⟩,⟨⟨Z1095,(R Z5181 u84 84),Z1095,Z1095⟩,⟨(R Z2162 u44 44),(R Z6176 u75 75),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6890,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨(R Z4146 u84 84),(R Z7777 u104 104),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4762 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1574 u15 15) u23 23) u32 32),(R Z5407 u90 90),(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R (R Z1574 u15 15) u23 23) u32 32)⟩,⟨(R u107 Z2440 107),Z6428,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3512,(R Z7134 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z496,(R (R Z4964 u14 14) u78 78),Z496,Z496⟩,⟨Z1761,Z5688,Z1761,Z1761⟩,⟨(R u116 Z2694 116),(R Z6655 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3750,(R Z7372 u104 104),Z3750,Z3750⟩⟩,⟨⟨Z882,(R Z5071 u84 84),Z882,Z882⟩,⟨(R Z1976 u104 104),(R Z5986 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2955 121),(R Z6800 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z3975 u14 14) u78 78),(R Z7594 u28 28),(R (R Z3975 u14 14) u78 78),(R (R Z3975 u14 14) u78 78)⟩⟩,⟨⟨(R u71 Z1158 71),(R Z5218 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6232 u75 75),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R Z3233 u64 64),Z6920,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4240 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32131 ok32131)
