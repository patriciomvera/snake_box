import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s22464 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486322023603420708908) (lf 57349) (lf 57349)) (node (lf 103915460059277) (lf 1130493675819008012) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101321435) (lf 891817189756682302) (lf 15101321435) (lf 15101321435)) (lf 3277151)) (node (node (lf 1138699) (lf 8043699250522946633782) (lf 1138699) (lf 1138699)) (node (lf 136902151184537) (lf 1130525563267301412) (lf 136902151184537) (lf 136902151184537)) (lf 109412288176133265261609002) (lf 123154362794024)) (node (node (lf 10256632912558071889926) (lf 8043681241621995257920) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1026930679425286276) (lf 134703731114058) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1040507) (lf 1035953267681312868)) (node (node (lf 12013887651) (lf 1035940072937799756) (lf 12013887651) (lf 12013887651)) (node (lf 15101173961) (lf 7453223273088327909388) (lf 15101173961) (lf 15101173961)) (lf 3211559) (lf 981879282806915112))) (node (node (node (lf 1335429) (lf 8412616112101741101100) (lf 1335429) (lf 1335429)) (node (lf 7449600047) (lf 16442884144) (lf 7449600047) (lf 7449600047)) (node (lf 15504023779) (lf 90165859352598) (lf 15504023779) (lf 15504023779)) (lf 3441003)) (node (node (lf 918828891648401546) (lf 1035927976967716918) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35738356244511) (lf 138000118186026) (lf 35738356244511) (lf 35738356244511)) (lf 13503584176538449985582) (lf 100059450884103)) (node (node (lf 3959676955) (lf 981890280339488832) (lf 3959676955) (lf 3959676955)) (node (lf 13490512069) (lf 101165002981384) (lf 13490512069) (lf 13490512069)) (lf 14093884496544902529086) (lf 1116976278524985368)) (node (node (lf 125355869642884) (lf 1117012562812010586) (lf 125355869642884) (lf 125355869642884)) (node (lf 1728659) (lf 111060607123478) (lf 1728659) (lf 1728659)) (lf 3375413) (lf 105557411708968))) (node (node (node (lf 2483134469) (lf 9150593961442522431532) (lf 2483134469) (lf 2483134469)) (node (lf 417827) (lf 16844718102) (lf 417827) (lf 417827)) (node (lf 61029808365607) (lf 747687704002871332) (lf 61029808365607) (lf 61029808365607)) (lf 3219847)) (node (node (lf 1433735) (lf 1026930672914726970) (lf 1433735) (lf 1433735)) (node (lf 1581121) (lf 138001997414448) (lf 1581121) (lf 1581121)) (lf 2056439) (lf 9329000506)) (node (node (lf 253975) (lf 918844282260521032) (lf 253975) (lf 253975)) (node (lf 99740291233317385788735498) (lf 738665111585325064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3178761) (lf 8412580072309605793816)) (node (node (lf 1035927981061849222) (lf 1117019159479009382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8120901705) (lf 101166076821540) (lf 8120901705) (lf 8120901705)) (lf 3522875) (lf 918844280247222312))) (node (node (node (lf 319495) (lf 100062672142390) (lf 319495) (lf 319495)) (node (lf 11437512784544503578662) (lf 1130507970409906202) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711999717) (lf 999900283486847014) (lf 16711999717) (lf 16711999717)) (lf 819738704125280280)) (node (node (lf 1204243) (lf 119855223881786) (lf 1204243) (lf 1204243)) (node (lf 13624729795) (lf 134702925807678) (lf 13624729795) (lf 13624729795)) (lf 8523800679) (lf 1026930675263766600)) (node (node (lf 4362280977) (lf 1026930674659786824) (lf 4362280977) (lf 4362280977)) (node (lf 990904631520952460) (lf 693635715870965772) (lf 990904631520952460) (lf 990904631520952460)) (lf 3162391) (lf 8412724187497681911832)) (node (node (lf 90068884532267569981440010) (lf 138001058430984) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9224371956933029675210) (lf 882798995385647146) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293515) (lf 1026943867054456872)))) (node (node (node (node (lf 548869) (lf 981879282807029804) (lf 548869) (lf 548869)) (node (lf 103365704237196) (lf 1130507969470382092) (lf 103365704237196) (lf 103365704237196)) (node (lf 14967070879) (lf 891820488291565636) (lf 14967070879) (lf 14967070879)) (lf 3490145)) (node (node (lf 614411) (lf 8265123229802647207990) (lf 614411) (lf 614411)) (node (lf 136352328261784) (lf 134702523793446) (lf 136352328261784) (lf 136352328261784)) (lf 7315742797) (lf 126450682626059)) (node (node (lf 1677910025) (lf 900825485704495168) (lf 1677910025) (lf 1677910025)) (node (lf 12027628456416746422278) (lf 16442572888) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 2056411) (lf 1117019160485757030)) (node (node (lf 3020234789) (lf 8412724223781565628506) (lf 3020234789) (lf 3020234789)) (node (lf 15101173905) (lf 765688908372852748) (lf 15101173905) (lf 15101173905)) (lf 3326247) (lf 1116987273641295912))) (node (node (node (lf 1597575) (lf 8265060173910305767468) (lf 1597575) (lf 1597575)) (node (lf 104465350082726) (lf 16845832340) (lf 104465350082726) (lf 104465350082726)) (node (lf 1876069) (lf 5905973270) (lf 1876069) (lf 1876069)) (lf 3342703)) (node (node (lf 647199) (lf 100064014712886) (lf 647199) (lf 647199)) (node (lf 34638576148527) (lf 1130512369530224682) (lf 34638576148527) (lf 34638576148527)) (lf 974931) (lf 1116992772206690358)) (node (node (lf 6107389979) (lf 9150593972437638709312) (lf 6107389979) (lf 6107389979)) (node (lf 13490512009) (lf 909808497716707336) (lf 13490512009) (lf 13490512009)) (lf 3187075) (lf 8412490000317058220056)) (node (node (lf 56628540153895) (lf 1026943868799320160) (lf 56628540153895) (lf 56628540153895)) (node (lf 22817734724) (lf 765696608980779034) (lf 22817734724) (lf 22817734724)) (lf 3506485) (lf 125351036928040))) (node (node (node (lf 10000343173) (lf 1026915281496997932) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 134703328296982) (lf 12282388627) (lf 12282388627)) (node (lf 13208400242012121219142) (lf 882806693040783396) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3441021)) (node (node (lf 1695919) (lf 109959619084346) (lf 1695919) (lf 1695919)) (node (lf 106115624304824) (lf 138003608223792) (lf 106115624304824) (lf 106115624304824)) (lf 2056419) (lf 9060728890)) (node (node (lf 4228112411) (lf 8412697192288196706376) (lf 4228112411) (lf 4228112411)) (node (lf 927853687049044106) (lf 747672310840082440) (lf 927853687049044106) (lf 927853687049044106)) (lf 3293449) (lf 8043681219631762702360)) (node (node (lf 22542605918217) (lf 1130480481410842632) (lf 22542605918217) (lf 22542605918217)) (node (lf 66526963769369) (lf 765703206050545702) (lf 66526963769369) (lf 66526963769369)) (lf 3375425) (lf 109958276907048))) (node (node (node (lf 1630343) (lf 8043645207327418089526) (lf 1630343) (lf 1630343)) (node (lf 105015777091763) (lf 134700509888538) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711999689) (lf 909818390100131878) (lf 16711999689) (lf 16711999689)) (lf 1035911486239457304)) (node (node (lf 12013707411) (lf 1117015860944044090) (lf 12013707411) (lf 12013707411)) (node (lf 15235375299) (lf 1103490773510832196) (lf 15235375299) (lf 15235375299)) (lf 16712130743) (lf 109960223342664)) (node (node (lf 2617548835) (lf 109959619362888) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 81373256089612) (lf 7449731147) (lf 7449731147)) (lf 3293463) (lf 8486529178191163850776)) (node (node (lf 94569476931722) (lf 1130512367248523272) (lf 94569476931722) (lf 94569476931722)) (node (lf 9224371956382669815962) (lf 12349243440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473749) (lf 123153758814248)))) (node (node (node (node (lf 548875) (lf 94566456180780) (lf 548875) (lf 548875)) (node (lf 3288719399) (lf 1130525561656688652) (lf 3288719399) (lf 3288719399)) (node (lf 193520556818520) (lf 108861583982662) (lf 193520556818520) (lf 193520556818520)) (lf 3424613)) (node (node (lf 1663115) (lf 981884782781349942) (lf 1663115) (lf 1663115)) (node (lf 11585104751532957909034) (lf 1130511269750145062) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 7315497005) (lf 136348770959400)) (node (node (lf 101715094446217) (lf 918839884214009920) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027736546106338197510) (lf 7453115184498247565320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2056381) (lf 8456585227)) (node (node (lf 6778363941) (lf 8486529214475047567450) (lf 6778363941) (lf 6778363941)) (node (lf 1843345) (lf 882782498684698636) (lf 1843345) (lf 1843345)) (lf 3244331) (lf 900819985864507432))) (node (node (node (lf 1335443) (lf 9150503889449974857772) (lf 1335443) (lf 1335443)) (node (lf 35737416572945) (lf 16442884184) (lf 35737416572945) (lf 35737416572945)) (node (lf 1603336999258325028) (lf 747682206444732442) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3252619)) (node (node (lf 1187975) (lf 1008911876090232890) (lf 1187975) (lf 1187975)) (node (lf 106115691372719) (lf 1130525563669954602) (lf 106115691372719) (lf 106115691372719)) (lf 811091) (lf 112159246352442)) (node (node (lf 981871590588432522) (lf 1026926276613275712) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1663051) (lf 738665108095549448) (lf 1663051) (lf 1663051)) (lf 3252619) (lf 900803493190123544)) (node (node (lf 88859811120685952419553286) (lf 123153758896224) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14899888326) (lf 882790199292624922) (lf 14899888326) (lf 14899888326)) (lf 3424567) (lf 8456192040))) (node (node (node (lf 11074117765) (lf 94566456573996) (lf 11074117765) (lf 11074117765)) (node (lf 20669939748) (lf 16845045782) (lf 20669939748) (lf 20669939748)) (node (lf 15504007367) (lf 882796790993518630) (lf 15504007367) (lf 15504007367)) (lf 3359103)) (node (node (lf 139277) (lf 112157300195386) (lf 139277) (lf 139277)) (node (lf 12953551032) (lf 134703463465030) (lf 12953551032) (lf 12953551032)) (lf 1859763) (lf 1026926277217255488)) (node (node (lf 12819095707) (lf 8412724213885960978504) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 882806691161735176) (lf 42336231399437) (lf 42336231399437)) (lf 3244301) (lf 9150485864056349065240)) (node (node (lf 1333091880732491784) (lf 137997836271624) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 52232909840411) (lf 882796796362391590) (lf 52232909840411) (lf 52232909840411)) (lf 3547567) (lf 1117004865827602472))) (node (node (node (lf 79791760533807327459983364) (lf 9150449851752004452406) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 855785096552530086) (lf 1130494776941264932) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 2040009) (lf 108857557303344) (lf 2040009) (lf 2040009)) (lf 94560953106443)) (node (node (lf 945853788618653843) (lf 1117018059967332410) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 55530505183301) (lf 134703328460868) (lf 55530505183301) (lf 55530505183301)) (lf 2039929) (lf 1117004866834595916)) (node (node (lf 6644129827) (lf 1008918473831350348) (lf 6644129827) (lf 6644129827)) (node (lf 1695947) (lf 891794099475628044) (lf 1695947) (lf 1695947)) (lf 3391773) (lf 9150620972045170425880)) (node (node (lf 26941055131661) (lf 137997836812296) (lf 26941055131661) (lf 26941055131661)) (node (lf 123160135155916) (lf 111060607123504) (lf 123160135155916) (lf 123160135155916)) (lf 3277145) (lf 125352782102568)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864785693569187884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243499) (lf 134701181468708) (lf 4228243499) (lf 4228243499)) (node (lf 6913040483) (lf 122055723565144) (lf 6913040483) (lf 6913040483)) (lf 3408231)) (node (node (lf 112711552835717) (lf 8486529194683838267446) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953559213) (lf 91267720216614) (lf 12953559213) (lf 12953559213)) (lf 69826438324271) (lf 1026915279751708679)) (node (node (lf 101165338624136) (lf 8412697187890150195264) (lf 101165338624136) (lf 101165338624136)) (node (lf 48933166964805) (lf 738671711876317192) (lf 48933166964805) (lf 48933166964805)) (lf 137455329837244) (lf 900803493189976088)) (node (node (lf 125905692565637) (lf 9150621008329054142554) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 91269397528598) (lf 680003) (lf 680003)) (lf 3211569) (lf 1035927976698888232))) (node (node (node (lf 1089541) (lf 981879283881033772) (lf 1089541) (lf 1089541)) (node (lf 11215908654132681310224) (lf 137999044263958) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15369543845) (lf 747687701318516772) (lf 15369543845) (lf 15369543845)) (lf 3449251)) (node (node (lf 1302667) (lf 1116998268757737530) (lf 1302667) (lf 1302667)) (node (lf 105565935550622) (lf 138001460478000) (lf 105565935550622) (lf 105565935550622)) (lf 2023669) (lf 126452897726522)) (node (node (lf 221197) (lf 1116998268758081600) (lf 221197) (lf 221197)) (node (lf 58829979607107) (lf 74772696449032) (lf 58829979607107) (lf 58829979607107)) (lf 3350935) (lf 83569997725720)) (node (node (lf 127005875298467) (lf 1035953267077333092) (lf 127005875298467) (lf 127005875298467)) (node (lf 135254830104774) (lf 84672328351770) (lf 135254830104774) (lf 135254830104774)) (lf 3391803) (lf 1026926274868150312))) (node (node (node (lf 13221798021) (lf 981884780365168694) (lf 13221798021) (lf 13221798021)) (node (lf 34638307680279) (lf 1130494776270176282) (lf 34638307680279) (lf 34638307680279)) (node (lf 127008828350631) (lf 882806693175001126) (lf 127008828350631) (lf 127008828350631)) (lf 3506559)) (node (node (lf 401425) (lf 1026940568519524410) (lf 401425) (lf 401425)) (node (lf 5033746499) (lf 16845832302) (lf 5033746499) (lf 5033746499)) (lf 2007269) (lf 1116998270033264704)) (node (node (lf 532505) (lf 1008916276150272072) (lf 532505) (lf 532505)) (node (lf 14832738507) (lf 891787498916200456) (lf 14832738507) (lf 14832738507)) (lf 3244303) (lf 8412697165899917639704)) (node (node (lf 58827831861283) (lf 1130494775062216712) (lf 58827831861283) (lf 58827831861283)) (node (lf 12765696389844702937114) (lf 91269398118438) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260743) (lf 1035947767908483112))) (node (node (node (lf 7379382255801213173892) (lf 8412616117599299239990) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1107989974220161190) (lf 138001058660388) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 59930564976683) (lf 108863999901766) (lf 59930564976683) (lf 59930564976683)) (lf 105562176487464)) (node (node (lf 10000416900) (lf 136347495776314) (lf 10000416900) (lf 10000416900)) (node (lf 125907840311429) (lf 1130514570432561222) (lf 125907840311429) (lf 125907840311429)) (lf 25233924184) (lf 1026943869403299936)) (node (node (lf 15235063971) (lf 1026932872340865100) (lf 15235063971) (lf 15235063971)) (node (lf 14966972619) (lf 81373256597516) (lf 14966972619) (lf 14966972619)) (lf 3244321) (lf 94561892663336)) (node (node (lf 26941055082509) (lf 134700107661324) (lf 26941055082509) (lf 26941055082509)) (node (lf 69825364451407) (lf 108864000393286) (lf 69825364451407) (lf 69825364451407)) (lf 3473755) (lf 8456585256))))) (node (node (node (node (node (lf 90117) (lf 9150404810258172526636) (lf 90117) (lf 90117)) (node (lf 103915460010125) (lf 1130494775330652172) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101321423) (lf 909831588266197054) (lf 15101321423) (lf 15101321423)) (lf 3318163)) (node (node (lf 106507) (lf 8265060179407863906358) (lf 106507) (lf 106507)) (node (lf 105565532897432) (lf 137999716040740) (lf 105565532897432) (lf 105565532897432)) (lf 109412288167125515646877738) (lf 125353386082344)) (node (node (lf 10256632915856673923078) (lf 8265042170506912530496) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1026932878649892996) (lf 138002265997386) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1007723) (lf 125351439925259)) (node (node (lf 15235113123) (lf 1117004865827848268) (lf 15235113123) (lf 15235113123)) (node (lf 1679561) (lf 738667310608580620) (lf 1679561) (lf 1679561)) (lf 3227943) (lf 1026915279751708712))) (node (node (node (lf 1597573) (lf 900814490588217388) (lf 1597573) (lf 1597573)) (node (lf 11745452199) (lf 16845537328) (lf 11745452199) (lf 11745452199)) (node (lf 15369789635) (lf 91262686642198) (lf 15369789635) (lf 15369789635)) (lf 3457387)) (node (node (lf 918828891447050372) (lf 9150620988537844842550) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 69823350956091) (lf 134702523826218) (lf 69823350956091) (lf 69823350956091)) (lf 13503584176538181550126) (lf 864791188308672523)) (node (node (lf 6107160603) (lf 8412724209487914467392) (lf 6107160603) (lf 6107160603)) (node (lf 13490512069) (lf 855765302188163080) (lf 13490512069) (lf 13490512069)) (lf 14093884496544902398014) (lf 83571339755544)) (node (node (lf 1368103) (lf 8486529217773582450784) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 9932832790) (lf 14698569923) (lf 14698569923)) (lf 3391797) (lf 109955995090984))) (node (node (node (lf 4630618117) (lf 8486529189186280128556) (lf 4630618117) (lf 4630618117)) (node (lf 417811) (lf 16443179030) (lf 417811) (lf 417811)) (node (lf 65428391780423) (lf 765702102512386084) (lf 65428391780423) (lf 65428391780423)) (lf 3375485)) (node (node (lf 1695879) (lf 1035937872303685690) (lf 1695879) (lf 1695879)) (node (lf 4362592305) (lf 138002265882672) (lf 4362592305) (lf 4362592305)) (lf 2023651) (lf 136348502523962)) (node (node (lf 516127) (lf 9150503904843137646664) (lf 516127) (lf 516127)) (node (lf 120410416455883) (lf 828753600028393480) (lf 120410416455883) (lf 120410416455883)) (lf 3211529) (lf 8486367048604578218008)) (node (node (lf 1035927981531652230) (lf 1117019159881777254) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5973286937) (lf 855774099086491684) (lf 5973286937) (lf 5973286937)) (lf 3244351) (lf 1008916274136809512))) (node (node (node (lf 581639) (lf 1116992771199549494) (lf 581639) (lf 581639)) (node (lf 11437512784544503578646) (lf 1130511268944838682) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504023753) (lf 101166210727974) (lf 15504023753) (lf 15504023753)) (lf 83571943882776)) (node (node (lf 1812127763) (lf 1026943867054456890) (lf 1812127763) (lf 1812127763)) (node (lf 14161600707) (lf 138001460691006) (lf 14161600707) (lf 14161600707)) (lf 8523800631) (lf 1035937872303685639)) (node (node (lf 6510092313) (lf 9150620998433449492552) (lf 6510092313) (lf 6510092313)) (node (lf 1695823) (lf 738671712144752652) (lf 1695823) (lf 1695823)) (lf 3211543) (lf 8486511163792654336024)) (node (node (lf 783720904639398026) (lf 1130507969201946632) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9224371956933029675162) (lf 891806194640404522) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3375445) (lf 1035951066443415592)))) (node (node (node (node (lf 286727) (lf 1026915279751823404) (lf 286727) (lf 286727)) (node (lf 103365704188044) (lf 1130512367516958732) (lf 103365704188044) (lf 103365704188044)) (node (lf 1008928926708908190) (lf 909834886801080388) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3514795)) (node (node (lf 1155211) (lf 8412697182392592056374) (lf 1155211) (lf 1155211)) (node (lf 34638576115739) (lf 138001058676774) (lf 34638576115739) (lf 34638576115739)) (lf 7315742765) (lf 7113867275)) (node (node (lf 5972893719) (lf 9150485886046581620800) (lf 5972893719) (lf 5972893719)) (node (lf 98531217785703672605851654) (lf 16845226072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1007725) (lf 1117019160754192486)) (node (node (lf 55528357437477) (lf 8486511200076538052698) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679505) (lf 76971719917580) (lf 1679505) (lf 1679505)) (lf 3457321) (lf 94566456066088))) (node (node (node (lf 1204363) (lf 8412634126500250615852) (lf 1204363) (lf 1204363)) (node (lf 35737416622121) (lf 138001461182526) (lf 35737416622121) (lf 35737416622121)) (node (lf 59930162274341) (lf 12348751894) (lf 59930162274341) (lf 59930162274341)) (lf 3482023)) (node (node (lf 647215) (lf 900825483422728250) (lf 647215) (lf 647215)) (node (lf 69823216705591) (lf 1130514568553513002) (lf 69823216705591) (lf 69823216705591)) (lf 974899) (lf 105562176487482)) (node (node (lf 50031738740763) (lf 8486529200181396406336) (lf 50031738740763) (lf 50031738740763)) (node (lf 1646789) (lf 81372987981832) (lf 1646789) (lf 1646789)) (lf 3195139) (lf 9150359763266782461976)) (node (node (lf 56628540137507) (lf 9150621011627589025888) (lf 56628540137507) (lf 56628540137507)) (node (lf 14967005383) (lf 84672327843866) (lf 14967005383) (lf 14967005383)) (lf 3522869) (lf 126450682773544))) (node (node (node (lf 11074084997) (lf 9150620983040286703660) (lf 11074084997) (lf 11074084997)) (node (lf 100067571941522) (lf 138001997414422) (lf 100067571941522) (lf 100067571941522)) (node (lf 13208400242012121219110) (lf 101166076330020) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473789)) (node (node (lf 7600842271574581133446) (lf 981896874993221690) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115624304824) (lf 16845226032) (lf 106115624304824) (lf 106115624304824)) (lf 2056403) (lf 8456192011)) (node (node (lf 6375596059) (lf 8486484168583169130568) (lf 6375596059) (lf 6375596059)) (node (lf 981897982156300426) (lf 765686709349597192) (lf 981897982156300426) (lf 981897982156300426)) (lf 3326217) (lf 8265042148516679974936)) (node (node (lf 26940786663433) (lf 134700107628552) (lf 26940786663433) (lf 26940786663433)) (node (lf 66526426767385) (lf 91269397610534) (lf 66526426767385) (lf 66526426767385)) (lf 3408193) (lf 1117002666804314152))) (node (node (node (lf 1122313) (lf 8412580088802280210486) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 137999044771866) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040037) (lf 91266847801382) (lf 2040037) (lf 2040037)) (lf 1116976279532273688)) (node (node (lf 14161191059) (lf 123153758814266) (lf 14161191059) (lf 14161191059)) (node (lf 8338874188302428700867) (lf 1130512371275055172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2023655) (lf 1117002667811340360)) (node (node (lf 2885984291) (lf 1117002667207360584) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 101165003014156) (lf 6375989319) (lf 6375989319)) (lf 3326231) (lf 1026904285038542872)) (node (node (lf 95668988559498) (lf 1103492968507588616) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101305051) (lf 104463537258544) (lf 15101305051) (lf 15101305051)) (lf 3490133) (lf 1035953265466703912)))) (node (node (node (node (lf 286739) (lf 7379562415175108132908) (lf 286739) (lf 286739)) (node (lf 4228259887) (lf 137998105427980) (lf 4228259887) (lf 4228259887)) (node (lf 15101321437) (lf 999907978860281926) (lf 15101321437) (lf 15101321437)) (lf 3457381)) (node (node (lf 1155085) (lf 8412724203990356328502) (lf 1155085) (lf 1155085)) (node (lf 11585104751532957909018) (lf 1130512369261789222) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 69826438324327) (lf 8456044555)) (node (node (lf 101165338624136) (lf 9150503900445091135552) (lf 101165338624136) (lf 101165338624136)) (node (lf 15503794375) (lf 630578720528236552) (lf 15503794375) (lf 15503794375)) (lf 2007261) (lf 136348502573176)) (node (node (lf 6778298373) (lf 9150612001129799385178) (lf 6778298373) (lf 6778298373)) (node (lf 1008919579920498832) (lf 909804097925365772) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3309867) (lf 981884780365135912))) (node (node (node (lf 1597587) (lf 8265123224305089069100) (lf 1597587) (lf 1597587)) (node (lf 91880723694654925561987088) (lf 16845537368) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 13134568224772871192612) (lf 84668301312026) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3375481)) (node (node (lf 1302673) (lf 1026926274868150330) (lf 1302673) (lf 1302673)) (node (lf 106115691372703) (lf 138000118693930) (lf 106115691372703) (lf 106115691372703)) (lf 811059) (lf 119856096297018)) (node (node (lf 119857371897994) (lf 1035933474525855808) (lf 119857371897994) (lf 119857371897994)) (node (lf 50033081294923) (lf 747672307484508168) (lf 50033081294923) (lf 50033081294923)) (lf 3260675) (lf 981868287690752024)) (node (node (lf 88859811120685952352403462) (lf 1117015861346893920) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16510599378) (lf 891797398547382298) (lf 16510599378) (lf 16510599378)) (lf 3473719) (lf 900825483422728232))) (node (node (node (lf 13221601413) (lf 1116987274044571692) (lf 13221601413) (lf 13221601413)) (node (lf 2523172) (lf 138003608223766) (lf 2523172) (lf 2523172)) (node (lf 15504007335) (lf 891803990382477350) (lf 15504007335) (lf 15504007335)) (lf 3383707)) (node (node (lf 3288473613) (lf 1117004865827602490) (lf 3288473613) (lf 3288473613)) (node (lf 1597507) (lf 138002266783818) (lf 1597507) (lf 1597507)) (lf 1728691) (lf 1035933476472012864)) (node (node (lf 14966579355) (lf 8486511190180933402696) (lf 14966579355) (lf 14966579355)) (node (lf 59928551710733) (lf 891813890416492552) (lf 59928551710733) (lf 59928551710733)) (lf 3293453) (lf 900803496814116888)) (node (node (lf 1400875) (lf 1103466580228128776) (lf 1400875) (lf 1400875)) (node (lf 50033349713947) (lf 891803995617148966) (lf 50033349713947) (lf 50033349713947)) (lf 3162439) (lf 112158642372648))) (node (node (node (lf 79791760605864921497911300) (lf 864791192469504054) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1107989974287311026) (lf 1130496975964553252) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 136354878750920) (lf 104465953390654) (lf 136354878750920) (lf 136354878750920)) (lf 94567328481320)) (node (node (lf 83572884127876) (lf 125352782102586) (lf 83572884127876) (lf 83572884127876)) (node (lf 6778593349) (lf 1130525565414785092) (lf 6778593349) (lf 6778593349)) (lf 206716307161176) (lf 1117004867103031372)) (node (node (lf 11208532131) (lf 9150593979034708475980) (lf 11208532131) (lf 11208532131)) (node (lf 1695943) (lf 909808497985142796) (lf 1695943) (lf 1695943)) (lf 3490077) (lf 1116976278525526040)) (node (node (lf 24741897609229) (lf 1130525561388253192) (lf 24741897609229) (lf 24741897609229)) (node (lf 1826911) (lf 9932832816) (lf 1826911) (lf 1826911)) (lf 3359067) (lf 126450951569448)))) (node (node (node (node (lf 1106053) (lf 864785694911365164) (lf 1106053) (lf 1106053)) (node (lf 7449468971) (lf 137999716352036) (lf 7449468971) (lf 7449468971)) (node (lf 7181475939) (lf 9933013080) (lf 7181475939) (lf 7181475939)) (lf 3424615)) (node (node (lf 774698310208405636) (lf 1026920777712959542) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12886450348) (lf 137999850078246) (lf 12886450348) (lf 12886450348)) (lf 69826438291535) (lf 1026915282100977708)) (node (node (lf 12349284488) (lf 8486484164185122619456) (lf 12349284488) (lf 12349284488)) (node (lf 40136939708425) (lf 747678911131074568) (lf 40136939708425) (lf 40136939708425)) (lf 69826975227967) (lf 1008889885857480728)) (node (node (lf 94569074278532) (lf 1035947769519194202) (lf 94569074278532) (lf 94569074278532)) (node (lf 679955) (lf 93468420816918) (lf 679955) (lf 679955)) (lf 3244337) (lf 100062672109608))) (node (node (node (lf 872488965) (lf 9150566939844758159404) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 137999715434518) (lf 1466419) (lf 1466419)) (node (lf 1099004218327990436) (lf 828753601907441700) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3473785)) (node (node (lf 1433739) (lf 105561572507706) (lf 1433739) (lf 1433739)) (node (lf 105565935485086) (lf 134703328297008) (lf 105565935485086) (lf 105565935485086)) (lf 2056437) (lf 126450682773515)) (node (node (lf 19059130380) (lf 105561572851776) (lf 19059130380) (lf 19059130380)) (node (lf 99739700883462732043010058) (lf 693629115311538184) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3449251) (lf 1116976278525132824)) (node (node (lf 127005875364007) (lf 1117018059967381604) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510288969) (lf 747687708029403172) (lf 6510288969) (lf 6510288969)) (lf 3440955) (lf 1035933474257109032))) (node (node (node (lf 1105927) (lf 1008906378532044854) (lf 1105927) (lf 1105927)) (node (lf 34638307581975) (lf 1130496975293464602) (lf 34638307581975) (lf 34638307581975)) (node (lf 135805189808295) (lf 891813892429758502) (lf 135805189808295) (lf 135805189808295)) (lf 3539327)) (node (node (lf 9731940489) (lf 1035947767908483130) (lf 9731940489) (lf 9731940489)) (node (lf 6644359235) (lf 1130511271360757822) (lf 6644359235) (lf 6644359235)) (lf 8523817079) (lf 105561572507659)) (node (node (lf 794649) (lf 8486529204579442917448) (lf 794649) (lf 794649)) (node (lf 13758980237) (lf 909801897425715208) (lf 13758980237) (lf 13758980237)) (lf 3260687) (lf 981868288764755992)) (node (node (lf 90067113590792198824411146) (lf 1130496974085505032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12765696388194831515674) (lf 93468420866090) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293511) (lf 119853881704488))) (node (node (node (lf 900799099506311300) (lf 8486403093894271664182) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106115288719513) (lf 1103489671851704356) (lf 106115288719513) (lf 106115288719513)) (node (lf 61030076801099) (lf 107759522218052) (lf 61030076801099) (lf 61030076801099)) (lf 109955994943495)) (node (node (lf 10201768068) (lf 8456585274) (lf 10201768068) (lf 10201768068)) (node (lf 1026932878649893058) (lf 134703462678598) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16712130745) (lf 1035951068658057312)) (node (node (lf 11476983971) (lf 9150611993433217990732) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 76971719704588) (lf 14966972615) (lf 14966972615)) (lf 3277089) (lf 864785690750451752)) (node (node (lf 59926672416805) (lf 81373256704012) (lf 59926672416805) (lf 59926672416805)) (node (lf 69825364451359) (lf 111063023648842) (lf 69825364451359) (lf 69825364451359)) (lf 3490139) (lf 136347898544168))))) (node (node (node (node (node (lf 155653) (lf 819749698637578284) (lf 155653) (lf 155653)) (node (lf 103365704237220) (lf 1130496974353940492) (lf 103365704237220) (lf 103365704237220)) (node (lf 15101321375) (lf 104463537471550) (lf 15101321375) (lf 15101321375)) (lf 3408225)) (node (node (lf 221195) (lf 8412634131997808754742) (lf 221195) (lf 221195)) (node (lf 136352328261814) (lf 1130496976098770982) (lf 136352328261814) (lf 136352328261814)) (lf 109412288176132714901618730) (lf 126450682626055)) (node (node (lf 10256632915856606773254) (lf 8412616123096857378880) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1630279) (lf 1130525565817438282) (lf 1630279) (lf 1630279)) (lf 1007707) (lf 125352782102539)) (node (node (lf 1351717) (lf 112158642618444) (lf 1351717) (lf 1351717)) (node (lf 13758963857) (lf 828753600296828940) (lf 13758963857) (lf 13758963857)) (lf 3260711) (lf 1035922479140667432))) (node (node (node (lf 1204359) (lf 9150485875051465343020) (lf 1204359) (lf 1204359)) (node (lf 12819226795) (lf 16443179156) (lf 12819226795) (lf 12819226795)) (node (lf 15369789603) (lf 101166210138134) (lf 15369789603) (lf 15369789603)) (lf 3285391)) (node (node (lf 139271) (lf 1035927978309894198) (lf 139271) (lf 139271)) (node (lf 69823350956087) (lf 138001058709546) (lf 69823350956087) (lf 69823350956087)) (lf 1007735) (lf 900819990092513334)) (node (node (lf 3959644179) (lf 8486511185782886891584) (lf 3959644179) (lf 3959644179)) (node (lf 1646791) (lf 882786899952435208) (lf 1646791) (lf 1646791)) (lf 14093884496544365527102) (lf 774702702684110872)) (node (node (lf 30239321546787) (lf 1026943867457142880) (lf 30239321546787) (lf 30239321546787)) (node (lf 22817734738) (lf 9933013014) (lf 22817734738) (lf 22817734738)) (lf 3424565) (lf 119852807700520))) (node (node (node (lf 4630814725) (lf 1026915280154820652) (lf 4630814725) (lf 4630814725)) (node (lf 3959873587) (lf 16845832214) (lf 3959873587) (lf 3959873587)) (node (lf 65428391780391) (lf 101166076002340) (lf 65428391780391) (lf 65428391780391)) (lf 3391869)) (node (node (lf 1433759) (lf 109958276907066) (lf 1433759) (lf 1433759)) (node (lf 175926223028272) (lf 16442392624) (lf 175926223028272) (lf 175926223028272)) (lf 2023635) (lf 136347495383051)) (node (node (lf 778271) (lf 918844283602698312) (lf 778271) (lf 778271)) (node (lf 120410282221763) (lf 7010510420318724866056) (lf 120410282221763) (lf 120410282221763)) (lf 3227913) (lf 864774698452910104)) (node (node (lf 8486322024707295297670) (lf 136347898544234) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8120901657) (lf 882795696850763812) (lf 8120901657) (lf 8120901657)) (lf 3277119) (lf 1026930672914726952))) (node (node (node (lf 1122439) (lf 100064014319670) (lf 1122439) (lf 1122439)) (node (lf 11437512780695877238806) (lf 1130512368456482842) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2040039) (lf 882796792335859750) (lf 2040039) (lf 2040039)) (lf 900803497418096664)) (node (node (lf 5570224147) (lf 1035951066443415610) (lf 5570224147) (lf 5570224147)) (node (lf 15235342531) (lf 1130525565012131902) (lf 15235342531) (lf 15235342531)) (lf 7986798647) (lf 1035937874518523976)) (node (node (lf 10625756967207314849808) (lf 1035937873914544200) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 5302214727) (lf 747678911399510028) (lf 5302214727) (lf 5302214727)) (lf 3227927) (lf 1008889886529028120)) (node (node (lf 783720904639398026) (lf 1103489669972656136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9224371956933029609626) (lf 909820593149919274) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391829) (lf 123152416636968)))) (node (node (node (node (lf 155659) (lf 94565114003500) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 1130514566540247052) (lf 1433647) (lf 1433647)) (node (lf 1843297) (lf 107762072354884) (lf 1843297) (lf 1843297)) (lf 3375461)) (node (node (lf 1269899) (lf 8486484158687564480566) (lf 1269899) (lf 1269899)) (node (lf 34638576050203) (lf 1130507971215212582) (lf 34638576050203) (lf 34638576050203)) (lf 7315693645) (lf 9329000488)) (node (node (lf 48929945346057) (lf 8265060184905422045248) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027736542807803314182) (lf 138003608354910) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 25502367852) (lf 126452897923174)) (node (node (lf 2751766533) (lf 9150593986731289870426) (lf 2751766533) (lf 2751766533)) (node (lf 1843401) (lf 101164465717260) (lf 1843401) (lf 1843401)) (lf 3162411) (lf 100059450884136))) (node (node (node (lf 1335435) (lf 8486421102795223040044) (lf 1335435) (lf 1335435)) (node (lf 35737416605737) (lf 134703328952388) (lf 35737416605737) (lf 35737416605737)) (node (lf 1603340847750594628) (lf 738675007189975066) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3359091)) (node (node (lf 81605370723245044590002182) (lf 918839882200645690) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96111964126363120197550110) (lf 134701583630378) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1007699) (lf 105557411708939)) (node (node (lf 85232590957989897410068490) (lf 1026926275271098432) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13490495625) (lf 999880490264281096) (lf 13490495625) (lf 13490495625)) (lf 3219847) (lf 9150404799263056248856)) (node (node (lf 88858040197222780681601030) (lf 1035951068054077536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16577716423) (lf 101165405732890) (lf 16577716423) (lf 16577716423)) (lf 3359031) (lf 7114014760))) (node (node (node (lf 13221568645) (lf 1035922480751755308) (lf 13221568645) (lf 13221568645)) (node (lf 20669939748) (lf 138002265882646) (lf 20669939748) (lf 20669939748)) (node (lf 13208400238163494748198) (lf 882795692824231972) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506557)) (node (node (lf 1187857) (lf 1008918473160097850) (lf 1187857) (lf 1187857)) (node (lf 12953567420) (lf 134702926594110) (lf 12953567420) (lf 12953567420)) (lf 2056371) (lf 9329164346)) (node (node (lf 4228112407) (lf 981894677043822664) (lf 4228112407) (lf 4228112407)) (node (lf 981897982089117834) (lf 101164196954120) (lf 981897982089117834) (lf 981897982089117834)) (lf 3178765) (lf 8412616101106624823320)) (node (node (lf 26940786647049) (lf 137998642511880) (lf 26940786647049) (lf 26940786647049)) (node (lf 12691900407449987383320) (lf 101166211039270) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3440961) (lf 109959619084328))) (node (node (node (lf 40134926082057) (lf 8486367065097252634678) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015777091751) (lf 1130525562596212762) (lf 105015777091751) (lf 105015777091751)) (node (lf 1876169) (lf 93464394334250) (lf 1876169) (lf 1876169)) (lf 83571944439832)) (node (node (lf 12013756563) (lf 1035953265466703930) (lf 12013756563) (lf 12013756563)) (node (lf 1613893) (lf 1103492972534120516) (lf 1613893) (lf 1613893)) (lf 16577781943) (lf 109960223506504)) (node (node (lf 2886000675) (lf 8486484170782192386124) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 855765302456598540) (lf 7449731143) (lf 7449731143)) (lf 3195163) (lf 9150611964845915668504)) (node (node (lf 1417261) (lf 1130514566271811592) (lf 1417261) (lf 1417261)) (node (lf 14832853197) (lf 107762072191024) (lf 14832853197) (lf 14832853197)) (lf 3539285) (lf 125351439925288)))) (node (node (node (node (lf 548883) (lf 8412580083304722071596) (lf 548883) (lf 548883)) (node (lf 7449485359) (lf 16845537302) (lf 7449485359) (lf 7449485359)) (node (lf 15101313244) (lf 111060607238218) (lf 15101313244) (lf 15101313244)) (lf 3539301)) (node (node (lf 5167751181) (lf 1008906379203444790) (lf 5167751181) (lf 5167751181)) (node (lf 11585104751532957843482) (lf 1130514568285077542) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 61030076833871) (lf 900814492534374444)) (node (node (lf 10268868744) (lf 918839885556187200) (lf 10268868744) (lf 10268868744)) (node (lf 8486430125394151096454) (lf 81372987441160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2007229) (lf 136348771008632)) (node (node (lf 88255274378863047984037892) (lf 1026940570264436826) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728595) (lf 84672327663638) (lf 1728595) (lf 1728595)) (lf 3326251) (lf 1008906378532012072))) (node (node (node (lf 1597603) (lf 8412697176895033917484) (lf 1597603) (lf 1597603)) (node (lf 11215841098488869093392) (lf 138003608666206) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1603340847750348836) (lf 101165405241370) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3408249)) (node (node (lf 1433745) (lf 1035933474257109050) (lf 1433745) (lf 1433745)) (node (lf 864796144030826654) (lf 16443179056) (lf 864796144030826654) (lf 864796144030826654)) (lf 679987) (lf 123154362794042)) (node (node (lf 119857170497674) (lf 9150620994035402981440) (lf 119857170497674) (lf 119857170497674)) (node (lf 58829979623499) (lf 74770012094472) (lf 58829979623499) (lf 58829979623499)) (lf 3293443) (lf 1026904284635545624)) (node (node (lf 100617059360931) (lf 1035953265735155812) (lf 100617059360931) (lf 100617059360931)) (node (lf 16510501062) (lf 909811797056897050) (lf 16510501062) (lf 16510501062)) (lf 3522871) (lf 981890277923356712))) (node (node (node (lf 11074183301) (lf 864791188308705334) (lf 11074183301) (lf 11074183301)) (node (lf 1499191) (lf 16845226006) (lf 1499191) (lf 1499191)) (node (lf 16577781959) (lf 91265371078694) (lf 16577781959) (lf 16577781959)) (lf 3408255)) (node (node (lf 139273) (lf 112158642372666) (lf 139273) (lf 139273)) (node (lf 4765294659) (lf 16443179096) (lf 4765294659) (lf 4765294659)) (lf 9224480056518695862450) (lf 105560230330379)) (node (node (lf 14966841503) (lf 1008916274808094792) (lf 14966841503) (lf 14966841503)) (node (lf 59928551661581) (lf 101164197281800) (lf 59928551661581) (lf 59928551661581)) (lf 3162383) (lf 9150503878454858579992)) (node (node (lf 58827831877675) (lf 1130488177992351752) (lf 58827831877675) (lf 58827831877675)) (node (lf 12765696389844703002698) (lf 909818394126663718) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211591) (lf 1008926169741606952))) (node (node (node (lf 79791760605869320014209030) (lf 7527172402059630149686) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1107986675685277862) (lf 137999715532836) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 61030211084363) (lf 891820490707484740) (lf 61030211084363) (lf 61030211084363)) (lf 100059182333963)) (node (node (lf 10201768082) (lf 1117019159478976570) (lf 10201768082) (lf 10201768082)) (node (lf 6778626117) (lf 134703328641092) (lf 6778626117) (lf 6778626117)) (lf 25233924214) (lf 119856096428122)) (node (node (lf 11476967587) (lf 1008918475173527628) (lf 11476967587) (lf 11476967587)) (node (lf 1827023) (lf 81373256417292) (lf 1827023) (lf 1827023)) (lf 3522845) (lf 83571340296216)) (node (node (lf 59926403964965) (lf 134699302109192) (lf 59926403964965) (lf 59926403964965)) (node (lf 69825498701915) (lf 9933013040) (lf 69825498701915) (lf 69825498701915)) (lf 3391835) (lf 1117019159478976552)))) (node (node (node (node (lf 1138821) (lf 7527172396562072010796) (lf 1138821) (lf 1138821)) (node (lf 4228243495) (lf 134701315686438) (lf 4228243495) (lf 4228243495)) (node (lf 6778806307) (lf 84668301131798) (lf 6778806307) (lf 6778806307)) (lf 3457383)) (node (node (lf 918813498284261508) (lf 9150611981338590085174) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564735) (lf 1130525563401519142) (lf 1564735) (lf 1564735)) (lf 69826438291503) (lf 94567060553772)) (node (node (lf 101165338624136) (lf 981890278997311552) (lf 101165338624136) (lf 101165338624136)) (node (lf 48933166964745) (lf 765693309640589320) (lf 48933166964745) (lf 48933166964745)) (lf 69826438225983) (lf 1026904284635398168)) (node (node (lf 125355869642914) (lf 1117012562409242714) (lf 125355869642914) (lf 125355869642914)) (node (lf 1794259) (lf 12349243414) (lf 1794259) (lf 1794259)) (lf 3260721) (lf 1116992771199516712))) (node (node (node (lf 2483101701) (lf 8412724198492798189612) (lf 2483101701) (lf 2483101701)) (node (lf 450611) (lf 137999849668630) (lf 450611) (lf 450611)) (node (lf 1892455) (lf 7231871364596804927524) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 1695883) (lf 918844280247222330) (lf 1695883) (lf 1695883)) (node (lf 864796144030826654) (lf 138001863180336) (lf 864796144030826654) (lf 864796144030826654)) (lf 2007251) (lf 9060565050)) (node (node (lf 1302559) (lf 1116998269160849472) (lf 1302559) (lf 1302559)) (node (lf 99740291179273090748661770) (lf 828752500516749320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3547567) (lf 83571339903000)) (node (node (lf 819750800901554310) (lf 125352782151780) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8120967257) (lf 765702106538917924) (lf 8120967257) (lf 8120967257)) (lf 3473723) (lf 105560230330408))) (node (node (node (lf 73735) (lf 1026920777309962294) (lf 73735) (lf 73735)) (node (lf 65425170161687) (lf 137999044444186) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108012517094375590) (lf 909828290939273254) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 136348502523915)) (node (node (lf 1187981) (lf 119853881704506) (lf 1187981) (lf 1187981)) (node (lf 13356277955) (lf 1130512370872401982) (lf 13356277955) (lf 13356277955)) (lf 8121147495) (lf 918844284206678088)) (node (node (lf 532497) (lf 1026930673317609544) (lf 532497) (lf 532497)) (node (lf 13758931085) (lf 74774173384712) (lf 13758931085) (lf 13758931085)) (lf 3293455) (lf 9150566928849641881624)) (node (node (lf 90068884478223274941366282) (lf 134699301601288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 122610245066907) (lf 101166479474730) (lf 122610245066907) (lf 122610245066907)) (lf 3342663) (lf 1117012562409111592))) (node (node (node (lf 900803497552822404) (lf 900819988146356278) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 136902151184567) (lf 1130514568150859812) (lf 136902151184567) (lf 136902151184567)) (lf 61030076604459) (lf 109960223064104)) (node (node (lf 84022336846697872777953286) (lf 136347898544186) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 918844288368394372) (lf 1130525565549002822) (lf 918844288368394372) (lf 918844288368394372)) (lf 136905708437688) (lf 123152416636939)) (node (node (lf 12013854883) (lf 1026932873683042380) (lf 12013854883) (lf 12013854883)) (node (lf 1695949) (lf 6051225687487578062860) (lf 1695949) (lf 1695949)) (lf 3227941) (lf 900814488306286632)) (node (node (lf 103915460059301) (lf 137998642544652) (lf 103915460059301) (lf 103915460059301)) (node (lf 12913153249393756454942) (lf 12349243480) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3539291) (lf 7379517379178834346028))))) (node (node (node (node (node (lf 286725) (lf 864785690750566444) (lf 286725) (lf 286725)) (node (lf 95119165653132) (lf 137998104920076) (lf 95119165653132) (lf 95119165653132)) (node (lf 14967070927) (lf 999903580813770814) (lf 14967070927) (lf 14967070927)) (lf 3440993)) (node (node (lf 352267) (lf 918834387998048310) (lf 352267) (lf 352267)) (node (lf 136351858475160) (lf 137999849750566) (lf 136351858475160) (lf 136351858475160)) (lf 7315742821) (lf 126452897726504)) (node (node (lf 1253401) (lf 8486403099391829803072) (lf 1253401) (lf 1253401)) (node (lf 56629748359235) (lf 138002266177610) (lf 56629748359235) (lf 56629748359235)) (lf 1007675) (lf 1117019159478976519)) (node (node (lf 2751766563) (lf 1117004866230616140) (lf 2751766563) (lf 2751766563)) (node (lf 1843405) (lf 747674509863337996) (lf 1843405) (lf 1843405)) (lf 3309863) (lf 94565113888808))) (node (node (node (lf 1335431) (lf 900814491930394668) (lf 1335431) (lf 1335431)) (node (lf 12819226791) (lf 12349243515) (lf 12819226791) (lf 12819226791)) (node (lf 15504007331) (lf 91265370996758) (lf 15504007331) (lf 15504007331)) (lf 3309935)) (node (node (lf 253963) (lf 1116992771199942710) (lf 253963) (lf 253963)) (node (lf 69823350956063) (lf 1130507971483648042) (lf 69823350956063) (lf 69823350956063)) (lf 974947) (lf 981884780365135879)) (node (node (lf 6107127827) (lf 1008911876761583680) (lf 6107127827) (lf 6107127827)) (node (lf 13490512009) (lf 891794099207192584) (lf 13490512009) (lf 13490512009)) (lf 3162371) (lf 8043555118842196099096)) (node (node (lf 30239724216359) (lf 9150612004428334268512) (lf 30239724216359) (lf 30239724216359)) (node (lf 22817685572) (lf 747682210471264282) (lf 22817685572) (lf 22817685572)) (lf 3473717) (lf 123151745237032))) (node (node (node (lf 9463472261) (lf 9150611975841031946284) (lf 9463472261) (lf 9463472261)) (node (lf 12282388643) (lf 138001460477974) (lf 12282388643) (lf 12282388643)) (node (lf 61029808136231) (lf 90165859450916) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 1695903) (lf 1117002666804314170) (lf 1695903) (lf 1695903)) (node (lf 106115691421881) (lf 16845045808) (lf 106115691421881) (lf 106115691421881)) (lf 2023603) (lf 136348770959418)) (node (node (lf 2080595991) (lf 8265123239698251857992) (lf 2080595991) (lf 2080595991)) (node (lf 8043708269824413548682) (lf 7305658325498614562824) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3260681) (lf 9150449835259330035736)) (node (node (lf 26940786663461) (lf 134699302215688) (lf 26940786663461) (lf 26940786663461)) (node (lf 66526963769417) (lf 90169886310436) (lf 66526963769417) (lf 66526963769417)) (lf 3350935) (lf 1035937872303685672))) (node (node (node (lf 1368199) (lf 7527136373262611120182) (lf 1368199) (lf 1368199)) (node (lf 11437512784544503480342) (lf 1130514567479771162) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892553) (lf 891803991590617126) (lf 1892553) (lf 1892553)) (lf 1008889888475185176)) (node (node (lf 10403094675) (lf 123152416636986) (lf 10403094675) (lf 10403094675)) (node (lf 14161633475) (lf 138001460871230) (lf 14161633475) (lf 14161633475)) (lf 2040055) (lf 109958276907015)) (node (node (lf 1335331) (lf 1117002666804592712) (lf 1335331) (lf 1335331)) (node (lf 6375989323) (lf 765693309909024780) (lf 6375989323) (lf 6375989323)) (lf 3277079) (lf 9150593950447406153752)) (node (node (lf 95669055742090) (lf 1130511267736879112) (lf 95669055742090) (lf 95669055742090)) (node (lf 9224362949183415074970) (lf 93468421193770) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3424597) (lf 1117015860944044072)))) (node (node (node (node (lf 286731) (lf 1116987273641410604) (lf 286731) (lf 286731)) (node (lf 3288719403) (lf 134699570364428) (lf 3288719403) (lf 3288719403)) (node (lf 6510338137) (lf 107762072535108) (lf 6510338137) (lf 6510338137)) (lf 3391845)) (node (node (lf 1400971) (lf 9150566945342316298294) (lf 1400971) (lf 1400971)) (node (lf 32439015923739) (lf 1103489671985922086) (lf 32439015923739) (lf 32439015923739)) (lf 7315693613) (lf 136348502523944)) (node (node (lf 5972893705) (lf 8412634137495366893632) (lf 5972893705) (lf 5972893705)) (node (lf 12027736546106405347334) (lf 666609719791681544) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2056413) (lf 136348770959466)) (node (node (lf 6778331173) (lf 1008926171754922074) (lf 6778331173) (lf 6778331173)) (node (lf 1646737) (lf 855760900920426508) (lf 1646737) (lf 1646737)) (lf 3195179) (lf 864791188308672552))) (node (node (node (lf 1597579) (lf 918828889097732140) (lf 1597579) (lf 1597579)) (node (lf 26941055115281) (lf 138002266488906) (lf 26941055115281) (lf 26941055115281)) (node (lf 1603340847750594596) (lf 828753601236353050) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3391859)) (node (node (lf 1187979) (lf 981890277923356730) (lf 1187979) (lf 1187979)) (node (lf 96114251527134608856825886) (lf 138000118513706) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1007667) (lf 109960223064122)) (node (node (lf 86871821664394) (lf 9150611986836148224064) (lf 86871821664394) (lf 86871821664394)) (node (lf 1646729) (lf 81372988162056) (lf 1646729) (lf 1646729)) (lf 3227907) (lf 864774695634288664)) (node (node (lf 88859811084653856798556166) (lf 1117015860944126048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 135254830104774) (lf 855768601528352794) (lf 135254830104774) (lf 135254830104774)) (lf 3408183) (lf 136347495383080))) (node (node (node (lf 10000375941) (lf 1116987273641803820) (lf 10000375941) (lf 10000375941)) (node (lf 2523186) (lf 16442392598) (lf 2523186) (lf 2523186)) (node (lf 13208400242012120989734) (lf 101166210220070) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539325)) (node (node (lf 1140957193) (lf 1026932871938015290) (lf 1140957193) (lf 1140957193)) (node (lf 12953567416) (lf 134703329247300) (lf 12953567416) (lf 12953567416)) (lf 1859795) (lf 900825487650652224)) (node (node (lf 6375596055) (lf 981894678385999944) (lf 6375596055) (lf 6375596055)) (node (lf 1679437) (lf 74772696662024) (lf 1679437) (lf 1679437)) (lf 3195149) (lf 900803495471939608)) (node (node (lf 1333088032240467976) (lf 134699301388296) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1794139) (lf 855775198598119462) (lf 1794139) (lf 1794139)) (lf 3522881) (lf 1026932871938015272))) (node (node (node (lf 79790579942186610048679940) (lf 864791191127326774) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 135802505339063) (lf 137999044952090) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711983305) (lf 107758045659184) (lf 16711983305) (lf 16711983305)) (lf 94560953106439)) (node (node (lf 14161240211) (lf 125351439925306) (lf 14161240211) (lf 14161240211)) (node (lf 5167980613) (lf 1130514570298343492) (lf 5167980613) (lf 5167980613)) (lf 2023607) (lf 109960491941960)) (node (node (lf 3422904355) (lf 8412724216084984234060) (lf 3422904355) (lf 3422904355)) (node (lf 7449862223) (lf 882786900220870668) (lf 7449862223) (lf 7449862223)) (lf 3375389) (lf 1026904286380720152)) (node (node (lf 26941055131685) (lf 134699301928968) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101305037) (lf 108861583835184) (lf 15101305037) (lf 15101305037)) (lf 3227993) (lf 1117018059967332392)))) (node (node (node (node (lf 548899) (lf 8486367059599694495788) (lf 548899) (lf 548899)) (node (lf 3154468903) (lf 137999045263386) (lf 3154468903) (lf 3154468903)) (node (lf 1859683) (lf 111060607418442) (lf 1859683) (lf 1859683)) (lf 3359079)) (node (node (lf 81000834017446539126980612) (lf 9150593966940080570422) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11585104749883086422042) (lf 134701315194918) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 69826438324303) (lf 981879286095626284)) (node (node (lf 12349284500) (lf 8265123235300205346880) (lf 12349284500) (lf 12349284500)) (node (lf 1646665) (lf 693635715602530312) (lf 1646665) (lf 1646665)) (lf 1810621) (lf 83566776352792)) (node (node (lf 125905692565667) (lf 1035947768177016922) (lf 125905692565667) (lf 125905692565667)) (node (lf 745555) (lf 90169885884438) (lf 745555) (lf 745555)) (lf 3178801) (lf 1026920777309929512))) (node (node (node (lf 7158066364012550996100) (lf 8486484153190006341676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11215908654132681342992) (lf 16845537390) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15369789605) (lf 855768597501820954) (lf 15369789605) (lf 15369789605)) (lf 3424633)) (node (node (lf 1695889) (lf 105560230330426) (lf 1695889) (lf 1695889)) (node (lf 105565935550638) (lf 16845832240) (lf 105565935550638) (lf 105565935550638)) (lf 13651140118577370775602) (lf 125351036928011)) (node (node (lf 981871590588432522) (lf 1035933475868033088) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 58829979639883) (lf 101164196741128) (lf 58829979639883) (lf 58829979639883)) (lf 3318163) (lf 1035911484024504344)) (node (node (lf 127005338427555) (lf 9150621013826612281444) (lf 127005338427555) (lf 127005338427555)) (node (lf 16510599366) (lf 84672328171546) (lf 16510599366) (lf 16510599366)) (lf 3359035) (lf 1008911876090232872))) (node (node (node (lf 13221666949) (lf 900819985864540214) (lf 13221666949) (lf 13221666949)) (node (lf 34638307680295) (lf 1130493676758532122) (lf 34638307680295) (lf 34638307680295)) (node (lf 15503777959) (lf 855785095410728998) (lf 15503777959) (lf 15503777959)) (lf 3441023)) (node (node (lf 3288473609) (lf 1008926169741606970) (lf 3288473609) (lf 3288473609)) (node (lf 5033730115) (lf 138003608961118) (lf 5033730115) (lf 5033730115)) (lf 2040053) (lf 1116998269764829248)) (node (node (lf 532511) (lf 9150593976835685220424) (lf 532511) (lf 532511)) (node (lf 13758980293) (lf 882780299661443080) (lf 13758980293) (lf 13758980293)) (lf 3211535) (lf 8265123213309972791320)) (node (node (lf 58827831894059) (lf 1130493675550572552) (lf 58827831894059) (lf 58827831894059)) (node (lf 12765696389844703002650) (lf 91269397938214) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227975) (lf 1026940568519524392))) (node (node (node (lf 684626317392527492) (lf 8265042165009354391606) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1107989974287311014) (lf 134702523777060) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 61030211084331) (lf 107764488273988) (lf 61030211084331) (lf 61030211084331)) (lf 9060171816)) (node (node (lf 83572884127876) (lf 126452293746746) (lf 83572884127876) (lf 83572884127876)) (node (lf 125907840344261) (lf 138001863524420) (lf 125907840344261) (lf 125907840344261)) (lf 206716307161176) (lf 1117012563684425818)) (node (node (lf 12013838499) (lf 8486529206778466173004) (lf 12013838499) (lf 12013838499)) (node (lf 13893198023) (lf 999880490532716556) (lf 13893198023) (lf 13893198023)) (lf 3178785) (lf 819749693805658152)) (node (node (lf 59926403964941) (lf 137997836992520) (lf 59926403964941) (lf 59926403964941)) (node (lf 69825498701903) (lf 107764488765508) (lf 69825498701903) (lf 69825498701903)) (lf 3440987) (lf 136347495776296)))) (node (node (node (node (lf 1204357) (lf 8265042159511796252716) (lf 1204357) (lf 1204357)) (node (lf 7449468967) (lf 137999850569766) (lf 7449468967) (lf 7449468967)) (node (lf 7181492323) (lf 90163174998038) (lf 7181492323) (lf 7181492323)) (lf 3391851)) (node (node (lf 7527046280383705464964) (lf 1026920779055136822) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35738356244535) (lf 137999850258470) (lf 35738356244535) (lf 35738356244535)) (lf 13503516619794991923246) (lf 1116987274916986924)) (node (node (lf 1269787) (lf 9150566950839874437184) (lf 1269787) (lf 1269787)) (node (lf 48933166948361) (lf 81372987654152) (lf 48933166948361) (lf 48933166948361)) (lf 14093884496544902529118) (lf 83569997578264)) (node (node (lf 125355399856260) (lf 119855224012890) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728707) (lf 104463537258518) (lf 1728707) (lf 1728707)) (lf 3309873) (lf 100064014286888))) (node (node (node (lf 4630585349) (lf 1008900881645305900) (lf 4630585349) (lf 4630585349)) (node (lf 483379) (lf 138000118136854) (lf 483379) (lf 483379)) (node (lf 61029808365639) (lf 7305658340891777351716) (lf 61029808365639) (lf 61029808365639)) (lf 3187075)) (node (node (lf 1302663) (lf 1008916274136809530) (lf 1302663) (lf 1302663)) (node (lf 105015575691422) (lf 134703462531120) (lf 105015575691422) (lf 105015575691422)) (lf 2007219) (lf 7114014731)) (node (node (lf 253979) (lf 8412634141893413404744) (lf 253979) (lf 253979)) (node (lf 99740291233317385855918090) (lf 7231862342004387381256) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3383707) (lf 8043645190834743672856)) (node (node (lf 1035923583015338118) (lf 1117018060370149476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510288921) (lf 90169885982756) (lf 6510288921) (lf 6510288921)) (lf 3506491) (lf 1116998268757737512))) (node (node (node (lf 188423) (lf 1035927976698921014) (lf 188423) (lf 188423)) (node (lf 11437260579116744491030) (lf 138001058578458) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1892581) (lf 101166210547750) (lf 1892581) (lf 1892581)) (lf 83565568262155)) (node (node (lf 1187977) (lf 1117012562409111610) (lf 1187977) (lf 1187977)) (node (lf 13624713411) (lf 1130514569895690302) (lf 13624713411) (lf 13624713411)) (lf 8121147447) (lf 1008916276754251848)) (node (node (lf 794689) (lf 9150611991234194735176) (lf 794689) (lf 794689)) (node (lf 14832738445) (lf 81373255876620) (lf 14832738445) (lf 14832738445)) (lf 3326223) (lf 981868290106933272)) (node (node (lf 90068884532267570048622602) (lf 137997836484616) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 122610245001371) (lf 855777397621375018) (lf 122610245001371) (lf 122610245001371)) (lf 3195211) (lf 119855223881768))) (node (node (node (lf 900803498022609030) (lf 9150485880549023481910) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 136901614297241) (lf 134701180977188) (lf 136901614297241) (lf 136901614297241)) (lf 109412288176133265261609034) (lf 109955994943499)) (node (node (lf 10256524826167014998022) (lf 7527172407557188288576) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8412634141899923931268) (lf 138001997742150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056315) (lf 1117015861950873696)) (node (node (lf 15235080355) (lf 9150621000632472748108) (lf 15235080355) (lf 15235080355)) (node (lf 1843407) (lf 693631315811188748) (lf 1843407) (lf 1843407)) (lf 3162407) (lf 918828887084204072)) (node (node (lf 95119232770189) (lf 137998104707084) (lf 95119232770189) (lf 95119232770189)) (node (lf 12913288357932668928030) (lf 882809990501924926) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3162463) (lf 8412535047308448284716))))))
set_option maxRecDepth 524288 in
private def p22464 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7bc06c836f1a21058e28881631a66022c2938ad91a3b089c1028d1582f607aa67bc32105fd2b662938a831a6634b426584c1153e2b640e489f700ca011c03d832907692b6668a8acb0a4e2a0c54f81691a66022c0b181ed0a22081411281eb0062347c537808515b203643944ad9844a34cc04581eb004e34b41b18d05019605545864729842201840568d110ab20b0429882b70b0609540d645279a6634b40b181ed03fe01445598acb010e083c29380bf027a05540a88b0d14aa29bc682805f01b202b42ac85310b061ca454f8ad91a22344c1608255056d2b660e589f700ee041c67b45278a22149c11382bf057609b416845279a66058c5658ad913ee035c0ff8ab3153e05b40308d3d1a3229bc0288d2d01160274107808703da347415b82c10466165c294835d06b6149c2c68af7160e076c01f82d7024a006256ccd3300a234b456c4d3d9a662b2c0288d2d0e522a7c0e589f715b32b640328077022228da394c067044e05cc39481bc9a77051c07e4d398a52158407f4d1d9a66058c56581cb03fe2acc0b6820f04aa347452a4cbd846632f40d64d378c7e15fa69ac06500ed34ce0b18d318a2234be104820b011e08946944d2d82c6144405780b501ba0824695c20b1a5305d40f545d38c7e174a691c6410aad058e0b18ad899ef038c02f8d228d2f144467b416395960684559816303de2a0c0f88a1300a2022c10785091a2a34844fb809b016633fc099825504da29bc52a8a9f01c605b434b4d2781c634960568d238ab214c42b280fe9a43014404580db0135347e0a88cd09a3b01840d6857f0a52150406b8d150d2e0424002806e9a17044403b469780c204240e580fd035a19ce2b386250b0914ee07e806f03b3158431f854082c72b6456581d902c614ec0ce8a83038e2a7c34b826d057d07660ec86728d2f058c29d8227153e2b2c0e3819d150519ce28486970166054468541a1811e068230fc35b06950e2629b858683b3142426584c103b1058e28484cb09821e040b181d982aa05445868a6f07a22c1c0ebccc10771058e3c387790ce6068455981d703b214ec0b18487083619bc33885090f021e2c68a829d07120adc15d8255044e2a7c56581ad0b0614c42ac861f1a130364056461f89fe341419b852508fe1954323861e87130b043c387790ce6068455981d70cde19c428487811a2a2b2c06c8d1106c6341419b8d09161a2c1c20583890695346e2c380ad0a6e15720d0c22503cd06760ce8021034134662848d17811a04ca68ac14114a9344e0b681ac9a2308cc687c0ad0b2e343631f85549a131424684813314dd342e5378d09827228dc5098d07809e026a682c50906d60d9c681caff19822c1a680c4cb194933fe05980b5057d33f60338cfb844e33e60b981bc80fb019403e4cf7816a321e16882ba8a77321c235853b109d186e0118035033514ee643846d16162094429845f1096138420f8cf70cae14ec30d8449063a0c644fb8af71937013464d4cf790a613fc14e852099eb036c03d4cf38a4233c6328853f0c87190c2864cd18a1204de0468136990f0a7427f84cb0982321c4288cd1104e118c426841f09ba13d4319853f0c2e1124677c305076933461e08b0a990f136c64345b58996130418a837b0765058e27f829d1092058c42384db0a42194429f86330b691ca61368ad88b6b212425dc4db09e90ae626584c10769058e0b184c1097613f4585827f0e52042c52a416382c616d415c884682c7142441a8849107a0fd4586815502c6032420542b98a1e0ae415f815508290ae615b87ff016a089c54f8acb19a22a7c34d84690f06072c56c89f7050201fa15bc2b9018a0ada2dac7ff10920a7427f84e3190d058e0aa8163057d14f629e85b499db0a4c2db853f0c6613d266accd50b6d05fe0be817f09a9058e14e883d07e6058c423884909b633ac328853f0c660ef427b4ceb89b63362674c63519cf191c2d14ce18c6e14ec2e682c482c720f4672881509d2135c0b18ce10e51339627484d704fa13f2671c4db09ed338613f84fc99bf05dc01b4cdd8a7e172266dc4e30a4516b632985ac99b314042914cd78ca2335632985a08b4b093c0bcc50d02f21692669c23d049d334642181a90f05333e1cb83a4999b08f40d482608bcf18e42f34ccb8bc617ce32985f2999318e42d241e3844a078a663c22303c9331620886370c72181a661c4e3054a0982637c01f00660bf25c8cb9103f231ba653c2e1194d3306048837705c20d3265fc235197b15fc31f859699770a6428c4cb980d213ac18a4cb78bb232d63128566996701a41bb8455862a114422a84d4996302f40618036995f143430881798c7219220bbc17702f213521d8c4eb076201a41bb8314995b130c26783b28bff18fc2ff4cab80ca32a6197807a994f02441bb8346994b13041d943b7876e13141d84ca388261462650c9ed07a227ca64ac09105be325264fc373193b01a419082dd0629326e03280df065a01ea64cc06506e60c9c18a4c9780ca037c1968078992b0d5c1b883469927143416286450c8e172a648c505066a12241ea850d0be6323e3298642991b13d42178c8b8c6a183e323860e9913132c25e83ef0a31321e27a85210c6632163298650826303bc0984c83878e13e2640c4df09ed31fe255824c98fb141c122829f052107160bd82230389) (ReplayFast.packedGroup 6 0xa743c58811038e197c40282b7048a0a0442984df1b01197e428881109fe09fc429823f049a16ac2d085d10ca6185431e85b709ea0a4425384dd08ee2134217845f1091027e04f853780ca037c197807e8a530db41b4836300ca282c6b88a0d064e011c67a409f82c60204294809f0a5b0da41b68ad6813f058c040852901b2018410a865f13b6021c0568d970aae157429685370b1e177c31387230a6207c44e4808b013d14c60308163042a021c05685590a62160c2ab852d0b1e05b40ee847d15ae111c0d982551a960b0415b409f93ae021c10a80510c3e27b423e849f087a111c4f4806901ba0dcc192809f062a0d3c169833c8e4705b4043821503da34c40ee847d0c3e27b232fc08f044a079c0f581ed1a6207fc018816713ae347c394808513a914a606c81cb0a52023c11281e703d634c40138031006a347c3918d99010a197c0848a388e4714241b1836906de0d3458280dd02aa032a294c1cb01b201846ce8d9b06c60da41b68d9f1b0614a42a08da1149a042439184970e3d36862848cc11416292c01d810900dd367e2848aab19822aa26cec0870cbe042451f4d9b839603640308215015a15542ac85290a6215042c18d97147e042403787230e3e001c24981ae9b2f018410a80ad0ab214c42c185550a52165c6cb4d99811e08940f381eb03da059c3944d979a26095415b82c1047136560308d130362111c5544d938c62160a6c8c0e31aad34b62328d2c93af071c0e589d69b1f18c42a24d8380c208542aa857f015a0da41b68ad70396356c24a849b0ff12b5e28489ed198227a2040c5270102036451e81411b0502060408085010e2964542815115ad360e2938a3d00be058c6c58215015a156429885651b06042c54d4d839b06363602f80fe9b1714241b4836d1b132a546608a929aaf017c6ab4d8381c2038c6c14d87849a33541494d858ca616da6c1cd1f14b1282e284809119820d2c1ad8a0a9b0309346bfcce909e935f62d1824c95f32a542238af89a13342404b454f8c82153a687cd0f0469323e25b850d191e18b2678ccf10a4514fe29f865119b135ee0f6808900c2155c2ac852d0a62177c2c181b1035e095400b8cff057e0cec05d834f012a02845024d798c82163a6afcd5f0b0535de0308d5a9aeb2a544f68d5b01ae32fa6b9c5550c7e15326a9c08b1aa5187e1b8861e9ae30da41b68af88a73177405685390abd350e2bf85870a5214dc2a085db1a8535be2ac80ac9adb02b42aa85590a5214c42a085d71a87350c0394d6b8c62175a6b4c5870c06176a6b3c06100c62a4a6b2c16703d5356e0b681ae9963111c643461f8116142430f4c8785b20c4256bccd1044a00c40f54aa58a120da41b68a29958633045604527990e34c40d081630a4e28a45524a4581c2038c68f8a5a9453058c6438527044e019c288808719620b4415b82bb04aa02cc09e815502a2291456b8d5b020e01dc0248a289ac7038c6ac4d5580de001407e4d47809632aa699c7870f1619bc24b8d109a13153c32085989963058c6438527156d2b4e04883710195149e69881a1044e019c284826d056e33fc15f81bd058202e4063813d02aa0544010803502ce05cc1a68cb10a4e2974517c139140d149e02f8d330a4e34240f781f11401149e02f8a7d0a4e2b4c5174d33940a345609c8a5a996302e40d08d33147d321e1138067196205cc6a38cb1044e058c2888c871aaa04f40aa815105a20adc12a8d149ac335840564d599ab202b26aec6310ac934560458d151a7e2adc6ae805100ce01dc0838ad7842a291452f805f01c6036407e8ad71ac315946afc6310ab1357669f8a451ab7278402f821501ae297c56b810901c635662ad8cb501f935561138c87196205cc0458067019606fc22b8d549aaf02b42ac85310aca04126aac4cb09820dd41dc4d4b815a15746a2c2370b3f14dc2cf4d4380120c2a69fc085010e296a69ec17300a2066a658c2270116345403381630a22133426582051a8634f415d82bf058209b464380cb1a3234fc6a580f11a8a2a945228ab714be086c0a3808506c6022c26584c900be344406b89e1008e0dc41b9809f19620d741754d5194b6051c51f4d45956e351453c4d4b8116341a6a2c1ef1549350631f85609a7f089c15f826d1a82011c69f4d3d9a861444113808b1a2a08140338163016604f40aa81511a8a021c10d8d511a9606f41368d3d1aa7011c04d4d5180ce29d451d8a57150203641b78d27020e042450d89d7009e01da6a7c08b0136013c50d4d4b82c6089c0458d151a86351410d808702a2055409e80b30a2208142848d4b14ba2904564836f1a9a277c023809f06b62b0c23e83d10fb5349e02f8d269a9b017c01e80d50212343603780ad1a1a15026a5c163044e022c68a8d431a8a055409e806703de351c06c821b010e352c2cb85290aaa2b5e5228ad700be0dbc0564d4b843608d26a4c22700ce351e13681bc9a8b089c03381bd04da2a926a1c511044e022c68a820500423504059809a95a707340f78d0915a6342c4f64d098436021c1b4847d03ba163c29685571a11350628882270116345410282bf04da321c04d4d3f94f234f655b81cd13c134ce0188d1f006a14240638155069a290451d8a39149a294c0f7847d07a220e2643c5110166321a696c7870f16124c3c245278436021c5618a7d160a)) (q (ReplayFast.packedGroup 6 0x54409e805d15ca2ac406a808704321de405685590c62159451a477982a6031c05c85091b361de45824d9b86d22c3267fccff02a609543518a9d1a5a2ac408f809f018e031405f80b90a1206f401a834d161a11f45824cff8d46031405c850919fe1dd66cd87751509366e35189d702a22a3406a811f013e04f402e8087043202b42ac86310bae366c6ceca9508fa2a7a6cdc6a313ae031c05c805d0a1233041a68a9305a60b7c184831b1521275e28489d69b0f08845594d65858608e267fc25502a6031405f84c1099633fc0e14cf9818a02fc67c4d558d4628f46968a3f023e027c06380b90a12295423e8a4d0ef30d3401981348db7031405c8d13035a359451f46a382a21de4523821d01aa1b6c26684c1034609e402e8511059a29040e582c30d4636723bcc0d50db6047c04f8153027a031402e8779039607246c38a748ef31b6c09e8779043a042429dc05d1aaa180c2c381ad0026001c29d4d5580ba15242b48d549a0b0dbc6824d5f9abe06c26c3cd870c4a366a6d1c50911220a8c42c4d9b8ace04f402e8109020528d609e80b900ba14240848a3501f91b6e6cd815100ba144452380d5043a0b346c481cb0586367435682ab0db536760a88a470586054c5298d9d027a368605685550c7e165c11c4d9d8a120d9c1b58a4d1982292a6cdc25b0ef11dd63ba81ea8ef3054451580b90ef1362655c825b1481361e10b816d010e156c2c280ad036612546828b0c9a53206445b4d23803202b4691852a8b27180c2c94a7594ea2a840478d289b070d345614d7d82ea08222eec5c70bb935ce6b980ac9a93155c0564d3395420a3455c4d2d811e3482528c1731a9127c652889f094af04e450145519b1e154250ac0e301f9201614681da8eeb00c409a4697810e076a2dcc6471af90b2e15182c4813f01dc035809f100a045204fc077011a142404f81090d2e285204fc0770b72054c0a8813d05960b043ba809f148e294c28e8a54813f01dc0468509013e28d60708134813f0354284875b0eea017403b808d013e095407e85610c7e15dc0b283f5026a039c51a45b99a3201da291c6470b710b2e03b82cb14ae34b43a28523058a073469945238a121d6c39c87750a1e13fc2e585cf0c8e17442dc865b052612ac29183f307ea10543b24a578212201450a4077813e0b2c2888a5d14ae01dc4ea81cb14be29641368a61059a28e40848d2c80ef295c50b80650092037c03b4a638c6a168e32385a310a1295e165809f142e041c52e82551472163402f81030ac218fc2a08d8713aa07340e58a5714b201540b98a6b033e360c21c803f14c5361e0888a5e8aa7180c2a94d8381ae01c418e831f14ca298c22b8c9e9aeb351c52b4d3389fe1dd439c87450546197a696c7750e720a8c3a24d2182f6088c0f54d1f8c6a12ea099c509011a04ca29ac6030a69347627a850d0c6a191c3224d0b8b4e162e315858a99ff115c1dc4cfb898233d626583ae994b023434b4a518216043c4e849f194a204244f8484d847e1b0412747e59afe093a04fc511013e2064683829d05991b062d585d10c7a12ea04fc7e5013e298428486c1026704cc35ec4cb02a6329204fc7e505961b0435e809f19ea285a04fc511109a297c52e8cfb14ae06240e3809f1a3a296267dc84d14ba33fc67d805514b2072c68589d48fcb13fc11f87e48103020454345f58c8e17d267ac5091a3d1f9614985b799ea16da337c3f3076518de31c863689ef157405642cb8f5a1fe4288866f053a0a8c15587bd0f360b2c13e827b0fee1c7c26d823f049e16ac2e8863d09ee0f241e587e5071a1f2268fc1510265179632385e499eb194c2d0824e8cdf1eb43378ced8b6e194c2d08851847e093a337c7ad09fe19ba40cc2c119ea33b447d480d901a214415188189a0f22dc67accf5053e0aac49d4cf591520a8c4374cdd858a33742db4ced854a2182668c23f0499328656f836915cd29e60a882be900b02343bcc5090d2f039c09a4671848a0aac149466f847e0a4a328c6530ca233aa095c29d0a1213fc0b182150d2e1e2c3bc87810f0e19c43378d2d092e1e2426d812b047e33b2095c12b100929ce52d847d14cd1a5e293809f1516071c0e58a7913c2351c0598696948b32844ea43fb82560fec5364a1b841e084454249e980be2ac4522814f0209027e04f808093af0dac1b38d88909b039c68f4839816602e4683481193fa04e450b4531850209fc15b409f813e163409e8cd100660234284881102c60684298847d10720dc41a6483982822932408c09f0a1220e43c3880d038e04ac406829d09fe197e11f8d868b1b050409f8a388a63050451f452d88ba33046ba409f9022072c0b181a101b2027c4ed852d0a61027e40881c7013e044450d81a10b1a021c0418d211409163606c858d013e041c0b1821100c2068432f8a3f148a03f42b386250ab602b41b4836d1b3d197e025809f022203642c6865f020e058c10880610a1205b40cd802d006204d442686250ace285407e80e3142d2136030855b0b0a02b424d81b29023027c32f8163042201843c38671092e201606c8d0e8b1b027c32f81630422095415b82c10b1a19c406c8d328b1b095415b82c119fe06840e381cb034a03642c689db1a8e29ca394c1dd0e4702b4691858e8b1b021c10880611a9608dc24b859703ba18fc2c6465f82c6) (q (ReplayFast.packedGroup 6 0x18fc2a080bb1a422a540e58b07044a2b7c28e84a3087a2be464f8aef007e01cc18f8b02894702b42ae86030c4e128a364c3d1160e34140a58085018e017436d8aab043633ec3648adf057e095406a80ad0ab218c42b28a008d932aac146851d0d9a1b246b880ca99f70dcc67d46db87a22c1c682814b010a361c6c186da9b0f035c5614a7d952a2b0c0e58d968db701740478d2103d62a54013803502ce05d410f8a7d015a072401e8555055a18fc21e86db15f1360e05e83d1160e34140a58085018e017469081eb152a059c0ba821f14fa02b40e485590c62160c0d68255057e294c12d8ade940328045294d3f9a7e02b26a7c08f03d6009c6a74d7195862aac14e851101ba0b34506ca0d041235b60f888069a9f144404781e703d6032c0ba8d4e9aab00541844d4f81ba082a69fc5591b1e01ca69ec61f1421346e30f8a12940b2ac450283d10c3e2aaa063c0d5018d29b652a8ae701c60a34096481b94da206a68aca47149a04d609a83388abf157c05641df851a05be27f847d07a604d447d81df03c20cf428d816e94a7294c1e88a4c9a0729541b48a4c99f3367c1b48ab2957b14246814a73869e0d2a511c05d1073042407f409f813e20365398a6e867311f41a041718432361a07ec1391421031e063880d01fa149c55c40fd901a1a8c07e416f82e205bc2488c8e826b08641468015002e04b419c81e081fb04d40638d2d1a7e20345508219027a017405685590c62159409a880d14ba031c696813d00ba1444520810901c603f412a81391446281c67c82051071097602e8d6c84b3097412c8c8e94d7364451f480d826a031c6968d3f027a031405f805d0a22149c1668a5b101a07b4102820902e6187c0df81bd08ae095440d80ad1a961564161863114c2291c2b28a018212285240dcd7115fe0d94583480d826a031c6968d3f027a017440d8109021e291c557880d140207bc55e4a0183e2203240dc135018e34b469f813d00ba29ac5008d1503e2203409c8a60901b0b0c403880d1a96206c24b8a6e9a2b04d40638d2d1a2929ae02e803d039a01bc2a286310b3608d46b281ef154d28060598a6b1a9e2802535c0c7018a02fc5354d018aaa02b255ec0c7021227fc69e8a3a900f0b0c146880694db04e45054a6b82e606fc22f819c94b7366c1098aa6946b34fc52d816d0559286e50d821f04422a3250dca9f043a2b9a4ebc1ed04691b6e2a089d68b8704e4506457f82be23aa24ac47d11b9031e0638d00855b346c0d740c7818e28f415681cb14810ab60638155148e0ab41618a40855b031c51e857f02aa291c10e84cd098209e402e82ad035e290409a8a39010a291c09e8511059a341c52a8495143515fe06280b902ce05b40f58a3e855b01740638155148e04d451c8a3d01aa0ab410e857f0c7e165c11c8d88855b087409e80c501721b6c2bf85830c7e18c42cb85c3055a0a3451f81e703da08cc5204a2b83da079a50fc47d154d286e10f805d01ae36824ebc315062e01ca317c6470c5e12da2a9c5530b0d159e151878c83af14246d1829f054a23820d3c50910d2248415588ae818f286c4eb808102aa042406a8135027a031c05c805d0a12075c2b385790af618c4312852f0a8a15942ad8a1f00de072c0d381a514ba2b2404280e3015a00641b382d31b05287e084813d00ba1dd600280fe8acf075c08480d500ba287c2b085670c7e18942a085970ab61dd40378039007600fc5158211047128ae05980b9140e28d455e477581aa04d409e805d0396069c52e80850ee9287e09e80d5021205940aa813500ba287c536840f14d5287e09e80e301fd286e50d8a2b03ad286e515813513ae042406a813d00ba29645468a15143615945018631143e170c41c8d55150a08646d2c28d055928ae4eb810901aa28ac5468a1b1406287c41c8d55026a29645468a85043207b4042813d00ba2a1c54f8d8b1a9535560f6805d03fe2a1c5388213039a00f4119806f1a73363c2cd4a1b826a04e452c49d78582275c12a82b7143628ae12d8a2b026a2984071810901aa04f402e8d5500e234e42a04d55816602e401c803b007e282451a8ada945728ac56d8cff863e2b8a515c13514c202cc05c8139145628240278a3586ba027250dc2c113ae095415b8a8d053e0a9409a8a59016602e409c815f143e280c475804f013a2a6c1ae838115220c7c46449d78212035409a813d00ba075c52c8085142a15842b3863f0c4a15042ad89d7015a286c538803d00de07345434a1b81aa02cc05c805d146a01bc01c803b1406026c54381ff143528d61158a8693af275c54e8155151a0b0c5434779821203540e582110a75132e09c8a0483af042406a813d00ba075c0428a150ac2159c31f86250a82156c26581cb039204f40628a75042e1dd605686a3954a2b2a265c10901aa04f4062805d0a7601bc1088217007a29d20ebc10901aa04d409e81d70a76084452e41d7826a072c52e4135818a02e428481530d4604d43ba8a9c826b054c696877903ae341409a41d78a12130426580870112075c55541359a5a054409e805d026a2a9c06a8cff146a02b267fcd2d1b0d28d66aa8109146904d66aa810901aa33fc6aa8151027a02e402e8509026a038407e85670c4a156c0568d9b8432083c55c4a3599fe355409e805d0ab218c42b281028ef334b467f8d5502a6) (ReplayFast.packedGroup 6 0x28e56589d706ea0c3a040c509145100e60e580808013021402e80ad0aae19042ef80ff00720024003803b067627a4509834f03da028a4f4c08500ba02b42ac86310b0603fc0e58d11035a09540eb49d7860a1304264845d0a122ae45438acb15921474223899a83bf021402e8d9b015a156431885d70aae19042b681d301fe34cc0ef416f943605bc56c48d1819202f40f581e702ce07b465e449586ea23444eb89f113d212524f8c37315b927a6284828d0a3a23824ebc37315fd23461b98aa8892b142457e8ab1161a330414684951609206e16c833883f707ec55847759abe02b237ac2171a251756284808f143e1bd22b0c36310350d2e2ea86410bbd0cce048834a83bf3554096417180ba02b42aa863f0a8201cc00382ac81ff03540b8852702e234b419980ff0a122b7455c8cc114b6328446841718a12077c06381710816103408f806b13d2275c0b782b9198216344f880810eea2a9468180e30ef2288c12a8561056e18fc160857702c91dd6042805d015a15542ac863f0c6215042bb85651476089452381cb1b2e01bc3ba8a3e948f29040718a229477031c15d82c102c9275e19980ff0a122b744eb8cc1194127a607f86da93af286c468c0ff010a01745238ae301c6051c0868d248a3702b42aa85590c7e18c42a085d700e200241844333860a0ae2187c36d060a017419982d305b2234457c851b061d2346284834d81220d32199c36d00ba0c24188831d088e2a6a0b8c37503bd05be10a821f150d03fe06a80ff0a12077c1bc80c7081602442848379070e0d2a07fc14903be031c02e850902de0d8c205840d02e2293458180e3021a03fc2b0863f0aee05941618ac282e3077c0b8816f0a12031c1b1840b051a0ccc19b838711a116d616188b682df05c410c8149010a017405685570ab21904318856d0b1e177c2b285b502de293407180ff021a2c0a2dac171043202140a4805d015a1564318856500ba295407180ff021a2c2a157c149010a0aba28dc31d160505be1468219029202140b742578a36323a0b8c14903be0214284825706620244660837906960d341a7803505be05c42da8d2103d207b44eb8abd15262b0457581cb007e282c6848a8093af1424660836d15ee346c364803f0aa2025a2dac61f099505c6284837901220d3416f82d319820a7402e81711a42286c05685550ab218fc31885410bae1b242da8a4b152516d602e830906220c6c2238a9082e314241bc8091069a0b4c198805d1b3e16d42eb86310ab205c40564257829229cc12b836d06d233e40478d211a06362c12d87791585095e53982210292021402e80ad0ab218c42b282571a5a28fc07180ff021a2aba2dac05d06120c74557425794e60fec12b81df02920884042805d015a156431885650b6a20e602e8a3d01c620e22dac08f0442017405685590c6215942aa863f0b2e0a7453e80c114962b940e585b513ae07a22dac5590c62160c2aa863f0a82017401a816702ea06bc0d6843d04b616d451d831713d12b9602e8d89158e290408681029497023c2ac86310b06155431f85970442017456081cb150207b40f48167035a096c5254a81844208d253ec08f018e079c0f68a7d06f6353a53ec5550c7e165c1108ac1039608d212bc221010a052402e80ad0ab218c42c185d7060a095c54a8af91586072c0d780170621095e042805d015a156431885d705b2095c53e830894e3023c2aa863f0a8201740f5817514e200f40e6807314fb0c7454d425785b2017405685590c62175c12b43fb844202140a483fa94e70a7426684c115662c1c0478d21153e29cc19b827914aa096c094886094e72acc0478d21153e0a7450d8149010a0abc52a455d84b614ea222c213043a2a1a1fdca85147e0abe071825b1aad077e28482af03be330457e83fb14fa1574572813f161a111410d836d010a01740b6844714e60ab22aeca7d010a05242ae4a7d819e34f22aecb0d043614246608afd06da024402e80ad0aaa18fc2a68ac90c3e0dc45008a1087f70abc586850903be330457e836d012202145588d21153a087c22383fb03f62b940a4855c87f70abc1fd455d8122348454e855d0a12330457e825d14e7072c564455d8a12330457e831b192a2bca0efc2af03be0fee06b8ac883bf0abc5868b0506d2077c57281fb156211f41fd84458a4e2a721fdc2af161a07ec5588085023e2b240e587f91b2e0fec3d641fb810a031c02e808f1a42089454e81eb057e087c0b3817504aa2a040e481ad0b0e180c2ae813f0159077e1578b0d06d2021402e8149044202b42ab86410ada163c2ef81fb1a5a077c55841fb855e2c341b480850292017411080ad0aae19042c78a9d03f62ac423e828d02da07820fdc2af153a2c341b48085029201741e98ac9039607ea12bc447062107ee0478221015a1564318858309fe343c0f681e902ce05d415681ad15021114220825703f6323a500c1f114e6128a4f4c03d00e51b6e0b18ae68d9b159406382bf04aa27a451f42af898214241578cc119e91b2602e8a9f15fe2b2c57b81cb007e0c6c03944a38076025a157c3d11a0a052c0428b070d92128c55582af15be089c06a8a7c855f0f442518aab0d9208345838d050296021402e828d0a3a2b0c06b80ad0ab618942e282c3055d128e682808502961b24106805d07a22b0c06b80ad0aaa)))) (q (q (ReplayFast.packedGroup 6 0x1a8c032828f008e036c0d382b8851f281c06882af14810a2e04785111a56079a0a5c4cd09820a2a04fc511059a08a4147809f0a5a01940a5808b01b6095e1ba80ca82971444166828f0412132c12b8511059a11140a5452d801227dc4ed847d051a16d2147c4cd098204d4699828e892b009c010800907f6277a12bcd6d1405027e04f8a9d07a2095a1fdc46700f50cfe28488af1176143c58283f5082a22c219ccaab15861444506430f855e2742147c8b704f220620a5c5110412132c517828d02960b0c06c8807116e07c419b81fb855e27fa0efc55b0159027e0308511059a11140a4808503be07ec146828f04ae0b0c06c88b7066e02b42ad86250b8a027c6d242578a220b3426684c104ad0a3e26684c115920a2e1e8825784f2028a0fdc0930a220b3426684c115422814040c2790101077e288820909960a34517814b07a235b4508414b8a12052a0edc50910be04a444641d7804e00840d3c32900f505be145825682c735cc04b40ff80f6031e02480471021027e1e88a5304b62a7203bc80d00ed002600480ff0b1900260638d19018e05bc06a81a701fe027c2848cc102de002402e84c9098229645328a5d039608440b1845d06da111c51a86891b31027e0638d1902de027c06381a7844e0afc136800914bd027e06a80ff02de0a740048a5d14ce296404f83690db5027e0e5800914ce02240b78d99013d05be004816f01fe29820b7c50902de330415c416f82de286c07f800914de027c52e8a6714b202241b481a7029a28e20d3c1cb01ae023c004805d015a156431885831472096c14781ac82df34b407f809e815702ac52a413595862a8423e8aca825b096c08240ff818e346204fc009013d02ae23e8a3e8073174c2a0400981aa03fc063800906c602ac01c81630a4e1a8c1b68d8b03be33e40e5812c8073002407f85110a1200e43518135051a0b340a5c2c3115d04d6004850919421b6c660836d0ac1028e0eb81a68073002407f85110a12133426086a300720db41b48cf9011e34842b082cd198209e456f80818586069a01cc5110a121b6c559808f1a422a7c16681cb05861ed2004c0ff010200240b1852702de028c01c812d80ba01ac28484c909821e943ef87db0926075423e852d0fb1028e004852702de058c04080ff010a047c063805d0a12132426080a303be2a140e587df0fb6124c3ec845d060a367c6a880ad1af6343a051c0090a4e05bc0b1808500ba0dd405180ad029607ea051c0c70012032415f825505760b04040837306ea149c0b785590c621b3405181351525028e02e81cb11a1002604080ff010a0174284813f001234b452d80ad0aae19042b6858f0bbe028c1fd812d0db62b746608adf0baa11f419c833f002e0d3c0ee81ed03e2282406e80a0825b125452d813f010a142414686b3025a004c07181db03da07c40f78a0b1a2a0c3a1fdc0a3027e021402e8081001234b452d80ad0aae19042ef85550c7e153407f850907f61b6c40d8adf0122187c1b88a0114110fee051813f010a017404080091a5a296c05685590c62175c2ab86410b1e15b407f8509051a237447086b3025a005400981db03da07c40f7830f09260c42187ca3714262a0c02a8530814700246968aa7027e020452d80ff0a22028c0eb82cd034d028e696808504aa29aa004c13f010203fc042805d0a12286c05685550aae156431f86410c62165c2b6858f0bbe160c0518009061e2b7454686db1982072c56f8d5b067210f416b8c9f15b50c3e07f81d3092a286c09f80850a120a3446e812d0026076c0f88a0b1b3a04fc04280ff051a1424470805d0396356c3648a6c8013028c09f808500ba286c05685550c7e1504040800915ba2a3455381cb061e327c56d803f19fe01ca187c08f087a0c3a004c13f010a017450d80ad0ab218c42b28839014604fc042805d143602b42aa863f0b2e020407f850903960fec04786c1087a00243ef86c98a12124c46e82a30471002604081cb010a017405685550c7e150455e8aff0012327c0398af7063e2c2a1fdc3fb15651b0604780ad0aaa18fc2cb8775055a09540b381d703d207b411940a3827e021402e8a1b015a156431885830aae19042c7856d0aaa18fc2a08081060a028c360828d151a1b6c0e584471ab51b0626084c908ba03fc042850911ba2384359812d11b6004c24981db146e1b240f681f100ae284c298c0dd0135028e50d813f0102021402e80a3151a2a9c36d81cb011e111c187c2ad051f059c0f481ed1a1d028e09f808500ba286c05685590c62175c04080a3153e2a141878135819229c2051c0ff09821324182845d027e021402e8a1b015a156431885830aaa18fc2cb80810396028c0478d0f047207b40eb81e904aa059c0d640a3860a14245598d95088e236c155899a810303fc063850901462b2c2938a87026a2b04040837303be2a8423e88dd133e1f6c14781c9156e0c944a6806d0eb614c44ce86c10499077e1128d4e826b149c5438acb0a22142426484c1060a111c22e899711b61f640e4813503a611f40ea8ac3106e187c10441359542089453a40a381fe021402e8ab902922b2c11080ad0aae156432086310ada163c2ef8565014602040ef8d2d026a2a820efcab902922b9454340a395720524042805d1596088405685590c62175c07f80a31a5a2a840ef831d158d) (ReplayFast.packedGroup 6 0xfc18d830b0c8f00e4038462d81aa18b2322c0470139190601281368c7f101c1ce83e087bb0f740984639873a0fac20083e085c70b9417184d48147021c10c828d014518c61b983148c5b0344588462b81920e4a314c2d50611189e06f8d348c4b08fc148462381be32aa30ec24d19ce172c162461786e60e4a309c2dd0629184625b85a08c17051c0718d8c8c130b7419183008c0732d46c646018be60f522fdc35f0a3117c616082b48bdf0b7418045eb8b5a16822efc585196a041221dc1090875175e06e809a84ef13bc13c427184e2131c13b45d59ad20c2a0b1c08302c50ab603082ac8ba301843ba45cf8a0233c222ac06908a9171e0318d428b8b05046a643b187620eca2e1c2e11965170604388048b6b0d9c64345b18282288a2d5c1410ef1128e04184a28b2f141c32f458f8a0e19c2004c009148916362808cda80e70174039406f80ba01ba038c05d00e101d602e8074890b140c24244838a06120a240c503090111fe281847e87b314141ec43d58a0a0f520d6c0610359025e041809683bb021c0ee430d80c60c32185c06306150cf6044833c8613018c184431180c60c420d9c061036506be03081ae836301840d8410580be0412080c05f0201040e02f81028677022419d434181120d0228fc5010a3d0a46283829087b714141ed43d78a0a0f5a14bc507052d0a5628382948527141c14945218a021482292c5010a49161e31c85b08b0718e4308451d8c8e14722b8c6470ae1132e31884ca8afb18c42f7457b8c6215f22bbc63f1a0115d62e885ce8ae717442e0456d8ba216aa2b2c5d10ae9158630586088ab7182c2fd45598c1617aa2abc60b0ae5155631586228a8b18ac30e45358c56184a25bc653096d14ce32986168a63171c314452f8c06189a296c6250be114ae312857a89831904260450d8c9e1432294c64d0a191476322850c89ff192c28644fd8c92143225bc62d096d00662998018899714bc00c44c18a56006224ac22503d5111603086f48877038c02f8d3a87fb036c0238d3487f7023c66341e3811e078a1a3c091068d06f603381bc869302441a441c180ce07020dfc067037d070e03381c283d7023c0f541e5811e07920f4c08f03d10f8e28483e287cb14241f243e78a120f9a1f0c50907c10c56034831480ff019403f409d8116027204dc08b0135028604580a087d3136421d407b80ca01ea1e9c4d709f904c60468130825f023409743d18a120fa219fc00915ad0ce606f8d46838b019c0e2430f801227da157c00913d90a3e00489e6851700244ef41fb8012276a0f3c00913b1078600489cc83b700244e441a7801227520b7c5450c62166c11c414b8532081209ac21301b20b0c119412d8292018412d8a1481ff102c1ce83e681fb006429a858680ef01dc35e8d1900ed031e00489e080f311c4142407780f234b403b807900ce002406389e301be03fc004832f13c5031e28882cd00f234b40338009018e27b45618aab06720b0c146804701b622ec45b8b0709260fec45a40c780f2144416680fd018e037c0338ca881fb34b4004852d13bd02b618983b4815702b42ad86250c020ff2051c72303c101e603c8a5900c2299c0448a61088a29740a180d914de0da405685550c7e165c6b2800913aa037c0e38d74813f013464b407980f22b7c042813f19422ae406c8a8d00c2084405685570c82163c36d800913c6019406f832f013e01ec553801d0145027e108800913c605b423e81dd03da07c404f40a381be0194288832f1a8e01ec0108047041607a2040c0650101027e6a98a088103012c03d4079888a05240428511099a13041668079017203140408a9515862c1c03082c301b209e45268d0704b62154439828d092e2aac5158d4a810301e405980c501721444166808103ce07ac14581ff03da1334260827901460f4c2228149010a13fc05582c301b2341c19b80fd08f611d40968a3d04b2027a096c0611a9503f654f8a8300c2071c68840ab899a130413c8a871596362404f881901562194249849503b502ae09480a2813f028c1e984ff0296341a040c4cd098209e428882cd088a02040518149010a0b0c06c8d07066e02ac02f80ad0ab618942e2809f08fa0abc542409f82922a7c559825b1b49020609a8d331a5101e628882cd088a052404280090a1202044f68a9515862c1c03082c301b2027c04780fd160a170c0498375081601e42bd86250ab614a405640fd960e142428e8921025222ea04fcac3058600244f680650a220b341148aab06720a3404580db04ae0cfa040c09f051e020409680fc829711ec23a885502de21ca096c08f088a052404280090a120b0c06c812d153e27646c58375081601e42bd86250ab602b402f8a3c825b0364161808f029202142848061025a0da405685550c7e15dc0a5837500f2102a0a5c0d906d20024187412d80c20364161808f0292002428489f706ea102c03c85790c62159452a80e3025901e620680db008e01940b28107013a0e0403c40fd888a036452b813914260da40fd40818a220b3407e84cb0102052c54e408181b6011c28882cd0102052404280d900c211141b480ad0ab218c42eb8511059a052c03281a706d201846588afc810313342608b0d07a20202265c0090a1227dc52289f30586147449040fd8a220b340a580fc851f111400489df150e)) (q (ReplayFast.packedGroup 6 0xc5c52e81e49533072c3404a5d862e197418d831d18321004014801b181a0bf41ae864113ab2dd409c8bb68cbb0194596865d15222cac18c89d51649197602d8065165a297432e466788ba133c1da465d80ca197418c8b2513aa199c1e586fe93ab019418b80290036100417e835d0c822aba32ec065165515762ec8d6b196a35bc0068d8c80b710341dd855d00b601945a0806716922a4400d8027033e2a6c22f8ad68c5b106c243842e8c23133c26183b48abb016c54883bb00ce01945a48b4f038e2b2a2a9c15f0dad110e1ef813680b718b418e860500b510fe10e855c80b718b418e831b0aa62a44033802708861c2402d8c7b087e10e4326444380ce009c22f864d087f1a3c21f81c9039a315221fcc4101cb072c623405b86da2a4432e831d06360c5c06180b100ce111c21f844318ca0e4c1ab8c5518d2085402d8a950cd5016e0338c5501ae309c54c805b020e050446e89d5047a0394308824e8c5b0eec548806900ce319c3168c7095af1814384469d99ce094a2a9ca910aa60eec0348bef00ce2f4c316c1cb1595154e18b831b063a079606180b1072618b40338bd1181e111c10f836d069e030401381e518160b6419e847d03d62f820f2c06717a22fb40e580d7181e087c1a780c1004e0d6c5b7808315ae07945f081f11aee154c251462d869e0d5c1ae869d182a02241b2862d15af02fc01281ed025e2b5c5b4813917552b5e02d80d70396084468782350b32153c25189d782822d7a34ec06700b62f2c5cc8bd516ca035c4eb836500761a740f6814102c51a760338bd917aa030401381e5179207c423e869c8c5b016c3168ba517ea305c5bc80d703960844084814101120d9401d8d0c8c5b019402d836d15b218b45d08bf116e604240a081cb010600ec56b4ad9888e087c1b680c100b6009c04482d9067a11f40f28b9b16ce2f6c01d80cf039604240a08ad780de363c2f04acb8c0a1a3a564c025003603e2563c4d90a312b0e0848ba29583136c28f4abd84b6087446e45398a720c4255cc2a319d50cee16c833a956f051c6934641817e19022dcc5b90c692ace0c78cd09563298c27c4aaf961e04e458b4aab8322123c21a4aa9802e001c01c461d847a1872553c4650dc9192616a86488da3063c3684aa580d2019c0328b47187e07346294aa188e219f254fc1c703922d3a54eca3f04992a6e034806516ba111c5ac4a8d818602fc0348a8d08152a560338065169204246134a9380ce2e640338065021a2c6a548c267018602fc034840b09ce2a361ce83b4950b2a140878a85150f04246154a8580ca2a0e5aa810b166d2a060848b9c8bbf177c0d94a7d804a006c07b4a79854a163416285750cb529d6511885094e7072c0e48c4494e319f435281a90dc929be64c84ef05c507660ec810294db084415645c78b8e06ba535c16914cf087c0d74a6588ae27a22f0c21501a635ba19ec33d093e14bc2f044f780be053c27b4a6187be329a31fc14d02090d0e1f683430c7d28e606d807a845f018c223808908fa05b411781af14721622117c22f14bf07742ca8a398a62127a117c22f1472127a2fcc5550bf12976032811494b713bc26a4a59809201f252bc2f314ab106c2164a2b895212ac5154a53873a0f8446883b893e30aac4f84a4d8c6a13d2525c24f148f15b431e84f2948b33241274a41885e28fe29a85a6947b022c0478208815b13ac0564a3b812a0cd45c04a398a5e13da51bc17919a128365068634946b106c21747238a5213f42ac8722945f0efc6674a2b874a28a61278a238ada17b250fc03b00dd285627f85350859284e2aa84808d9b1b3424049f18a0e27c2508c5cb141b339c6684a09811627dc5044a0b8a4616ba504c08d175d281e11f85a4940b0fd41eb4a03873a0f9a500c03b00e2154425142d185320b424ffc4e707a527de09c8b6c93e7088c0bd81be93e3122c0ea81838c86361414841818302060c26a49ed810e083c27b49e982e606fa1a0c36505b20c441a5834093cf0da416c84470621278e086810293c3054409749df89c21482328c6510c65276e1cf83ad05ca1352219c41b0865191e323830893b32dd40868b5e84cf01a41db425f84be12ac13349d7842208545ec49d598aa31ac06b83691391128623e84a093a3023c11280ca939b038c5b044c18982150a4e4c05f1a49265e02c8439033d2536107816b03de0772470c0c9016e06fc010807a91a30ddc46848dd8282358408142b582a2089415a46058c0a104246dccc90b9919660d48c568ac3106421740fb8ac2196207ac0fb003e03d2468c2e1062920e62c186208607140427f42fb85f6008c1814837847a15b412646bb810a020c36d86ba9037156429446b3890e1aca14ac2a30529206627783b890230fcc28f4263847a0a94131480d89fe1554241480799922142402c4ef04e51f6625a824e8ef313bc1d9477587ea0f62303c2250575181630286070bca1c8e31b83a5095213ca37ac39d07c51aee04280870d751b6e2df855702751b362aa84fe8d93141c321823f1b0a0a5a35dc6bb0d8308fc14b46b38112021c35946bd86ea0e4406546b38836120a351c39707b51a261128a788ce301842ed8d6b071235bc00781ae8cbf007c0cd465387da0f9a327c0530139193602a819e80730c2c01c80728b6b017c2da8cb70209192e26c819e8c93) (q (ReplayFast.packedGroup 6 0x2cc15d4d6d938a075447e4a5789de295a6b5c3bd103d35a61238d6884e3019c06082709ab720941dd8840969b356c5a64d69849200da6b2c3750725358e15282ab0f41358602d867c95b7018456d4c4b98be312c0e48b549abf23e424988f49ab707340e38b429aab13bc1d0824909a9354e47483bb118d35466a88d529217355448583bb125135561e083bd1205354e4b583bb136535461e083bd12b1353e60b8d4f0a412d366278a731699146e031851a9a9f0a8c4314d4d923e0fd449446578b0e195a075c0e901d61352608ccd10546304242dc23f047a216a506ca0d0975352e0d48cc29a8f1f9c0d489aa84e302fc15d827099eb18dc5604a5585e62952645c19119e91a5602d869497230fcc59645f985ea17e2517cb911899250e51786428bf30bcc4a1453f87e614fa23fc47f0bf20f6254eca9d085d194626d865089e7121c2794a35891e121c427499f8be6267a2c9c20f0b2513ce2798c8b1469350e51183a68c031804306478b83221e2a5fac4a907ad0efe1df84fd0b4a179c5fa4caf965a335c6744a45948a173a1e9c27f07a529562818a54942713fc20d8a1293db06243e2482f93da20ba219c503195e10ca514c23d14510de61bc83329a7b0e7c26a4a2f8be60f5a514ca29145d34ee2808503138934961e2880c998b0fcc1db4a05998a13ca4cfc39707ad25c6281899e907f0e5c5024829907e12242458828907f25c4248883e92af255c6924d33877a0f041e2874a92af0efc1e189569a57225c1dd887e9a5308b41624d27878221da692c76707761d42332c05b0cc9315e62b836085bf0b7c1a44d2199ae093a68dc4a907b5346602f8d629a2b3454244848b1061345642784911305344e0c4824c933f1404282899e9497062467447238e4612942578a4a99eb323425d4a9d89562a7252ec191091e33d2213c4ed084e13523c4c191031e1e220dcc4cf098a06e422e42ff80ae0bfa522c4fd095629124c0c4db09ba260226fc4df14b9344606c8a6c992708b46494ce199c213d2671ccc519c53426152861c8ef706440c7877a94ab32bc52a4c7f8ada31fa683c0590601341624984e10a3d340e1de88929a0328a41d4478b831e1e2a67fc5330c6515862d385350ac133ee11e84e5096d323631a8ce7049a12cc6464cf98312094a67ac419148233a2678ccf10b4e0932678c41b0a6a10ba675c19119d308f41264ae395c6143266dc4ff0aaa331a66accb1135127b624389ec8b07121c2c142e9806a008c1744cc7883e124c23f497985ea10b22c1c2f50836140c27e8583085920de41b850c905f25e4247848d105d25e6422849112f127b6245848910550ba617482df13d932f61f4846d05f932de02d86a49967014404e4cb1877a203263dc2f518f532a625a83a699431224243897a992f137427a4c6594563192647c11f0de9321e0c78560895b16a42b685590a1a12b41d34c7b8a1a14a42b6855917a5206e40d83a8901b28ac4064c7585c20ddc1a44c71831e31ae2818c698836121c633ccaf085d319634e84f298af0df41a64c458952336261fc299174130ae02d86ec984f016c37546cf80b61b3a60cc0df00f52bde0198af6982f138c1528520982713ac22e4a4d8a06107c26e862f1499304666a8624981f141c50346378c6e195a605c3bd07822552604ccd70a412036279863519ce17944064bf5896a0e925f8c5b909f12fbe2808b588c83147427e86351992190427a4bed90360e9a5f0c5a104992f660c7869d8d3a18d252bc3a109a9120e243841b0906295a5e9c7d9074d2f262438922974b008c0cf4ba189ae14625cec05504152e6e3608cd519a1120e41c84828ca319442794485883e124c2424b99854623c25c0c0c1006d0be617c819907d118de31b84ba96bb33246694b598a3a347a46ec05f11b92d4e151859696a30eec1de895e968f0eec1de8966966f136c6464b0b8752288c129433d8a06121c19e480d8fb20e9219ec41b101908be1b4833c8293083c11740a38292028a572c39d0ef1178604185e08b6b053c2da4433890e10ca020c04115c9295e2438a568b8308642e0417d82fa2c2a221c15308852cb6152858c964b037404e44a3819e128a51cc04714712c5e14089fe87bb054c1ee45c7888e171a588c085010e1b02586c1730379191e018801f033d146e28d80030022191a585c26b03812c1e0b981c0960b134c13a4aa981ba028209ac1ef0269171e55485c6960705542054aff80aa03e2219c2f508652bf627782748f830bd417987c095f319cc081464582d208740d640db81b619121fdc17b07f52bde01180f2885b12342164a67888e299a536c16914d92bae0a08aea93db066c1f445938d2e164c4f64af384aa0ad2577ccb706212bae06c89c895cf0a8c54d43b989d60ee2572c1f9012d2b8e2b6825295bf2b7c5a9831f18e92b7e18e831916a1016e02d83f304cd2b76674824e95b7035c0e582110aee27242a0800500dd2b660b682ac95af123c0c88253086b28fc21a4acb842e35da54dc65109752a666c981ae94db071c53642b980d20ae252ecd7f19a5291e523885080b72b2402d46418956093a0f2cce719a5016e032806903ca2c9c609831700b6304418f8c0900d200a400d840105fa19041ae865d976604e45b8405b80b607940328069164e019c5e98a9917dd079632e831d0636) (ReplayFast.packedGroup 6 0x354062817314ca27a45b8843d16f20db4324899716dd17c60bd808716cd177e12a81bc8bb7115c5b845d5844e037c0a08c9b00f62dbc01082d5037e10f457781028367053402f825b0baa35bc6ab8d93002606ca2eac00d001e177a2c2cb7906da0dbc1b48b7116ee2dcc5ba8313198210042328d51092e302c196c967077626ba193c20f03de08d217ec20f03de17c430042d3843e037c19382d316e20dcc19682fd087a16066e28c98865b01942c085851af232d40818d8d04b6038c4e68b6d010205444e88b6316ce34cc5b442fd94d602045b142d3864e087c223836d065a279c6e1831116e62dbc1698357009a0bf2196c5d90bb632d41c48d8d035f004c0d74327862e0c9c1968b7116de0b541b68dc30baa176400986029ba30cbc06f808116c6373e0e38b689a930ca422b88e1062925360978b608433021c10c8d6e8b2b08545bc41d783ae02dc194803508ae0c52250c14d16bd0a9e23e820f010e25340f785951af214c42cc8d4909420a9c11b4dcd961a2d8a52fc21b14bd372e1368b6a95b3021c56c42b5856a2d8216fc1c703962d8c19c8b0e855b0d5c16f41e3842201841568d0f02ce05b40f681e316cd37260e68b629b8f0c745ba4dc58046188a6e1c44705aa0db41884d3382d607bc34b8b9999da19824abcd3312ad22965cc892e90db21b447b829f1149370644f8931053e23ca6dfcdbd10d60aac4594dbd854a0a8c42e4dbb90da0a94151885e9b370e741d94d23809203e2685c023062928060678a009953015c07c44a18436128200ac9c90aba0054184485781ba0d7c6b241f381da04ba0f8c2a510ad03fe3bd87b8812332a42d2408d8a1202f405c8091011a03fa092c1f303e22efa090c121024a348a55fcd0b19a10f461ce83d08ca7063c34e84ba849700d4019824a874700cc1d186531b360f822a8c4d91576182455f44a38aa2128a54ec48d153936e6259824c9b6f063c2cb4db389b2012c0cf8175033a14546d94db5897212f41da4db3947208226d8c211035d36be1ae864e942b106450a4dad880a10526a9cd771aa536ae26b84d91ab606445a8cb51134d36a65a889509b4301342f74d39877a0f143b1451b81ae146a23fc489066a11fa66ec18f1419322e07384428ecb063c54e47618ec2121c3b24a5794ae00da1e4c1a907910906120824e8c0316740e68d3882c3136c2478c8a81470a341b4847d014622dc0b08738885b0e5c20d82f5085a0cd43004cbf855609141484c2983f2034c65f49378b3608d20d8c21d036121b649b88b5055621b22e3c36d0b8d1be627281a90df12fd663e829f19b92ec61fa8c850be62fd428f4b3582722ec2543c18f03121ffa2cec03d1b4114ae295859c95072a0c0878a8696632cc4087810918512cc66d48b348e272cc408787129b53042c5a74b319682042c59840078396001a6d3c03101e534e669c82329b4b114c26a4da38842327a6d0c1cd00dd069e09981a69b3f00ec03842df86e20b7a6cec2450525366e0a9812e948b1404522417b82f6088c0de4c8d864e01ea00bc011002e0ab2132c05f00c2099254ecc8d094e2a72646cc8d09e9360e26984c7076535661d083b4859b0a6416645eb89c617aa650cca1137612344c1401985ae011400c4d3f80ba34fa639c45719393086047822301952f3e1b282d9061104160a78104959303741b8835b013a008c1a347138212308237fc0d700e51a060f286548aa7154c34046fb99ae214236fc28518e5198e14f8661847e0a4a1e4c24504c10afe34082bf0792099c1f984ef0d52198433683bd0ca20aac33146a980ca009400d80f902290f2634082bf00ca009400d8107079203dc56142bf9592139c27784eb0e121aa438980c1017e01a403386c3057e214415585a1179e3004642844713bd1ad6283823f096d130626080728d031a0435a86ff00b611c436f46f9848a0a7c13046b580b61b7c23686f91ab21bec26e84f50c6a339c55986b49ab3016c23386de954b06140e38aa49887363c03840fd82d203f4322404181a6010255ec3eb1b0513a62808c4287a713a41e94ab780c22af2533c05f1ab1157602f855c8bab111c2ea8a66800f16142a3806f000e06ba208c085156d03ee20880fb19b1302e2008c0a9b330fd42c643e7811a02441f34a579ad2295a6cbc4d3100903c626284c701e13656483849312112e0605d8b809b2313bc1da4d8b89a2130c1394d2b86e20e4a1e3c3c71a550cce19980769aeb10946ba4d3d89de34f26c4c19b02e62bf2604c2a3181233426c3c3f30829360e20086f495032a04590412b851604ac0ed43e5847e0f92649c491192531b620084149887141c28188fa94230a8c50842e98a120ba252dca5b18da2e2c0f98c4694b7296c0f781f91711296e5c181f118850f96151829285d335a41ce8a5a81ff03fc1f241a185d20d22095c1a1025607c40fd4d7b82ea07a2315c0b50c55197e018865e9aef0ef41e088be9aeb008401a8cbc95872b0c5954d27840a21de24a82cc85cf0b9c1a343c79a4e0f1c43b4d6d951a099a6b1cafd100a089c0df4b9b858630ca5a6c37b06292cf66b6885284c7138c1314a11942234a243fc0e315d517ae67485eb04c521de43b83bd10fd13b62768d6909a9215e15188568f1f06245cd45679ac6159c3c74a73969a2cf45398c3a9ae706246684d71816a))))) (q (q (q (ReplayFast.packedGroup 6 0x167c1934039825a088c5b38b7916d227f44fc803916e2115c31888d105ca2dcc23e8167160e34f40be8b6a82cf2d9c0268b0f16c6081c0e68170807300e40b382ad16e5059e096822316ce2de401c836d044e2db45b480d9009a2c3c02e8167054e2d8a0b3c173132d00e60268b0f16de0c6c01f8039025a2de41b6822316ce021c1138b6d041a2da40b381cd16c600545b5416781b2013458784a11a7d00e60968b7906da088c5b480d9009a2c3c21e81b702fe2dcc1568b6f007e0b5418d8167007105fe5bc8b67009a2c3c23e81670f920c6c5b7899716c6081c0b8c1ef0f0d059e0268b0f039a2d8c4cb8b6f00e22dd2096c06716d203640268b0f00ba00345698b730112059c5b8812d06ca0b640e68b6316d62de44f48a51042a10f45b68b5f029a14e20b3c067001a0dcc065802f08ae1702096c067001a059c5bb83751842032c0968b6682cf01345878dc706ca02245b480d9009a2c3c5bc821505b6097469f843d007a27a45b1415184b62d7a096cb7908fa1a32082c069019600bc18a410182fe06fa078c07b11c2342a076c2151add01365b4804d16f20cbc06f812d00f6008c6a480ec809b165406c8b79065e2d7c06f812d04b22ddc1b7814116e2188c010804d0aba2dbc6e182d516ca0c4421e81710c91007e18f8b74802b0db45ba821501b20c7400f8b67010e00545b282df0b8d00565ba831d14a22db45af89d9029a005200fc21501b2007c4f982df16c903be18e831f16e2327c5b740ed82a22d9200fc31d0b8e0b4a00bc9e116c10046019810116e203c45b0801106c60dac1b28b7716e60f7c1a64011803e077c0088b77002e2d7c0b380e10282158a00fc01f16ca04045b88b5f02ce03b464c8b79088e06cc5b6822516d22d9c16f8acb0b1217744f38dc316e632545b740ed96f232640788b6100222ddc1ef8b73079e007c5b2810116e22d7c0b3844703660d045b6847d044a2d9a00fc01f01e22d8407780ed0441007e00f8b6901b22d7c1138b6d029a088c5b3808709d5007e0788b6101de00cc00f8025005600c44fe89f9037a06fc22984ec802f0094015800d019a095a008c031002e2d9400882270bbe005c5b28011044e2d7c0a7816701c204146ab80871a5a2d9a082c03103ae10f40df401196da04045b880e116be078c082856b0bba357400b8b65029e017c0b38c991aae086400841e3802e2d9412a810107e603c45b080ef00620ee40e04017802e2da20efc031010e116a00bcb7901b22d7c0a7810116e2059c22382df0ce2005c18840f1823e03c40808d5883af04045b88b5f01c20094015800d019a032c1ba837116ee16d45b9410196be05040ef8b6516d2059c06c86030b8a10f40eb8b0f03962b645b38b5f0202096c5b6825503c608e404282c1056908e606c81e30472003c54c859a83bf115c2e241d78b8a0c4c0ef8033003e075c03d80b719720e841d946038b0a17122eacb6d13a22d9a2e2c0330b830dcc19283148ac727240efca6b16bd04061b9801f064a040460c8b0e82032da406c8033064a0c5421e816713b2040465a800703bd04065af80e113b20402275c16701c200c46ab817184aa070203ac1711a7e10f401f807488b707ac5b3445988b2116c26a422193f227f42758da482cf158c1068031037a158c5bc822102cd158e5b2821716ce083401881ea8373091c0dc84268617072c37f4071807e0b541b68319087a0c2c2ee854b16d2035c4ec8070887f0354087807085b7053c5af42d393e62d9212ccb7516d2326c0eb8b7116de0b5418c859501b22d7c0a085db0aba0c220ebcdc5169a075c0efc45716c906c612d8af90361075e5bc815196be05046e882d2827b08740d94075993a2dba006c07516ca2da410880d903ae2c3c19780b3001a04b6083807e801b01d45b2812d16ee0b6c09e8085001a2d840a88b5f16da096412d81de825b2d7c0a98b6102aa2db403a8b6504b604b40efc67316da01d45b281d7161e0ce45b18dcf0c8904f603a8b6500c204f40ef8cb516be01d45b28259139a054455b8b6c84b304f46c641d783ae2db40a88b5f139a0964186ccb50b6109660eb8b6d02aa2ddc0a880d505b62d84042807516ca018409e825903bd0b6e1b78b7884b301d45b2821116d1075e5af89d900ea2d940eb81f583962da20ebc07516ca04f421f80d716d106060c081ea818b035c2ce40758c062d7c5bc80c50b8a01d2062cb5f14d603120b3cdcb16d903160b38b7916be03142ea8b70818b03140eb8457037d01d65af8603027a031458789d901aa2dd44f18cb50a8e01d4037831d007a2dc45328b6282cf180c09e80b3018a27ec0e181bd02f62c3421e802102ce075c5b38b631a6a01ec5b88107062e2d7c605815502a62db45b089cd051a36343c685630ad610246bc85dd0f4a1704186839703ea0b6c12c4c0b818a06f40eb83b68c072d7c6558c0b161e27643014cab816603140de80211956041c69a89d9161d32ae06281bd004202cc65586029817302c22b8b7916e21754535c10b16e917561b68255065e17545b68a6b193303645b44c0b816603140df80211955176e1b68b788b8b09540bd8b670436021c06281bd02e62d8c01081c3016632ac58785c506da176a301cb0f0c062bbe5b181cd16d129ae09e822106da19262ae88dd010e00460088b67062210f44f94603961e) (ReplayFast.packedGroup 6 0xc340af83278a2e0c9c28b82d308d6225c189c80d08da0f1a169c2ad0c7210041c082d2861b0cec1a68313070e0c34243889502be0d32189c34d06260d021a6c3410a2e0e7414c834d07c60fcc1b1823d0746121c45b82ab06e10e8e11e82c906e334842c6434d86820cec14c834d06c721ac243886e869b0a641a688b3090e22da1a6c11f0a2e0ab41ce82ab0b1e15cc32d858d07e60f841c182d286830a641a083459262121c49d43418682121c479889f19a616846c28663023e057c55e89a886830cec28b83410802057c4d84341855a0e741f0838705a626c42388cb113890cee14c82b5067625f4243891111aa221c11e824f0b423614331811f02be2af44ba433b85320ad428b833b10ce22b411e82ab049e16846428d850b1a163c1f98c8e86770ad428b831302be0c9e63688828627334c188c39d0a2e145428885a1190a2cb41f983e11b060edc19285c2861b057c449430b8d022cb217ec91302be25ca17cc64f040d0b4e1ce83b0856b0ad423582d285d309a415b42d3856a0b4c17c82e908da10046a942f985a60ad424482f905d211b4200832c85f30a6417483f3080211b44858ae71aa10ba61ce851707c20edc1d982e106ee11b465c42df86de297a169c80d091223e416f848905a6259a16fc46d05690b6e511825085b30a8c32842d385de0042164cdbf1b810afe15f8a8c856b0ad42008299091a12244d2815f12590ad61a7839d0a2e0f8463a83b68523238c65888f08303131c25f84cd09a6060210ecd9d0522182c3398aca82fb13840be4075843a01d2156c34507450a9e1b2833a84eb104c42b412b9a6204aa139c0cf1b3d09760338c2084b303746d742578a0220da125c48719e1091e246843282930db40a442398532082a11ac247084d089602a8cde8443044452c4219898a2c120fac2dd19ed078e0ad815f0e89077e27283c883b3051c10541d78252250a0dec3c3181906de14c82c88367326c08a41af885e28fc66841ad825226820bfc1c7185105f620f8493089505d6043872882e7197c57f417184960b8a080c27304ea089c080416f8556203a00ac61b002a35a46c44151831e05420b3cc53063231420a8c4ff0a1a14d42b68db9085d051e0ce8d7d033d04d62438a54825f136417c82e8825b13746c040ef8f821f3c3e082ef0f8903b619286168153100c1b983b6814f123424489bc80e7013c5924071809e0272037c18f003e094a026c18f047e360201cc4871425004e26e84db0956129c4cd8013132a1f7c0c7824d0b4e14d421882f308ce253a00fca3f0861005e28b8dac802b015402581188027136c26e845f1335004653a83a8801f335c2c6400d82f2292a003c2bf1ad9001606c80ec8007000c2ca8b688007000c5b4804d161e072c0078b648007000c0268015000e2dcc2ed8b7116be2c3c0068b65000a15046a08d37071e234421e81af0b61001e1b48b78800b00345b28b5f009a2c3c084801516d2000c2ed8b71019a01bc01c800516de327c21e830d000d00360088015016a37345af804d161e04245b48011002a033405a800d0b3a15242cf801316ce04d417e8b6c802715242cf8b69002a033411a81ed07f5003e5b48003009a2c3c0078dc88023000c12a801116ca2d7c0268b0f0b562da2008c25501522d7c00a80cd009a2c3c0078b6316d204240ec859c801f005405a8a650bb62dc2001c00f00062d940088dcb009a2c3c67e8aee80232d7c0268b0f0212004c5af814716c2003c00889e08027003c0018b6500262d7c00a80cd009a2c3c02e8d0d000a00f45338b6304aa03ba009c011010a005a001c04d161e27640098015019a2da400f82c102de004c00a80cd009a2c3c03789d7000601c200fc013001e2d7c00f814100e32da45af804d15b62c3a00fcb5f002a03340268b0f010e02140538b6716c22bcc29d4013809a07d4587400f96d2007c0268b0f001e07340e5807316c605cc5b2400f802a03340268b0f00ba2d7c5b6814d001e35bc6c98d5d00e22d9412d8075002618fa038c01f009a2c3c038803d16c603be0b98015016a06f2038cb5f16da05340268b0f00ba0054066800f13b2343201cc04d161e00fc038400f803e2db45af8015016a021c001800f16ce00e45b1817500e601c42a08d3700ea2c345b2407584b606b2039c015016a013458781cb037a2d92038c015019a013458789d900dd00e600f8b5f16da013458781cd00722d9412d8674807317c400fcb6d003e02145b08011001a04ba00fc25516be053400a80cd009a2c3c02e8d6f1aba2d7c0268b0f0022003421d894c802b275c00f8b73011200e45b8837300e601a45b4801516ca08440268b0f03960364006807515b201c42ea407596d200545b2821101b2007c5b98089009a2c3c039803916e20dcc0e58075087a03bc5ba407180e62da400a8b650422013458781cb01b205442e8401f80722dc4038843d002a2da400f8b6d00e62d9410880d903662d7a00fc03916e20dcc034804d161e2da400a8b65039600344e88b67064a234421e82ad15962dbc69b803f0a82007c185407380722dc42c28b7906d22dcc038c32511a100e60268b0f1b8e2da400a8b650422013458781cb01b2171c5bc4015825a088c5b38b7916d203640268b0f00720c5c0398b6316d60c941958b7116ea2dbc038801480e700f40e680730a92)) (q (ReplayFast.packedGroup 6 0x12241258c90808b011428a8511036a04540d9812705f21344308842114dd0be609383e901be0e3404041b58132100c27785150a22049c0da838d04460bf418a84211aaa0be217ec3b50c220e8417ccaff07d1088e019802301f106d62778ca9074235546d183b4824f049c0da88ef17de12241c388ce836b194c1918bee824f1ec447d88f3090e1d92022c29905120112023c1b5044600dc0cc82f907d1011628b8dad05fa00640488d17001e03d45d680471642017404280f502ba056409c873b0e66000c1e0812715920804101825917f62f745e08be917ee0b5c0b58045039a1302023c0f50122345c5d68627008e0c3609c800281ab13bc06a42fd8532005c171c2e304920b9a051c01b004a019405142e7822e348c08d42e3900a2bf411382ba8427004c3f241fd969a1842007c0990032024414c83f3001e07f439f83c50786247c238890083fb0b6439783c507860afc45c41d78252084a007c2990032003c1e9809103ae247c1e0838d1201075e1cb81fd001e0f4c14c8019012225c41f9838d070e04a40eb83d70bee17f42f3856505c60f0448982ef074d0b8e47f813b06aa0e9a0fec00f07a60a641718018801f02444b883f3053207f40078855115e0594271823d072e168464285f3096e0f5428f847b116d003e00782d910d1003e155800e85c722e41e0838d11550b660948219872e084e1eb88070bed07f643988bb12420e5c09483d716ba17da0b2ccd310a9050e27882848233329c17383b48207058c48f40e389de019c03480c1076a0aec269827681ab0ed46cb82270431031602c84390c11028e07c81188033024405180171a2e00640628c1d04aa30cc083829903da30d407180d502862cec06b860102ca05340818d450ad1059661a8c3704da30c40e585970f41038e1098211186e09b461840d58122028c00b8d1700320354071414382222eda06ac091002e345c00c80c5183a095461980d5186e09b42d58c3081ab024400b8d1700322e6a062c0a30122005c68b80191866103414c82b7186e30d45cd8213020e07b406280d501c72cec3118111008e275206ac299050a07b406b8601039630b46188465160d031610981070286031200cc13900322e34051801901c6046a062c0d9046614ac0b24019881a028c09c8019020e04fc06a82d916f6182c2b48d5d196a0e242bc854702ca2e2c14c80c505862e0c5c781fd14a20adc5c48b8704aa072c22242d9814600640358115070e01ca00cc0a302720062071c0db070228e200cc10701220b643058cb50032038c0888b130402080c5a5816b1681038e001820104062f9c0b58bc680330b64071805f010a006408882e280332c4c564820304b22d6c5a0801916ad0b8e042811f13aa2b241018259182a2f1c00c8c0c85b32e8c0888b3885a731bc65440cf819e287a051c0910132101468b80f50532028c15b82bb04aa08344ea8ac9176e2e8c5f98c1b182a021409f80e301b20da46ab40a3813210140488d1701ea0a644ea8ac90402080c5db8c051746306c5e38c1517ce017c0b580a282c729d466740d181a2058a04cc5170829024628b8c6d01320b4c5f7809105b20c3447542d98a0e026450342d381220a6416989b302be24f2169c0910532026428084fd199221441b842918c0e081a04bc0d1012d06c60a681b081230244097c4e7073a10041d94091853202640978c0f012222b445d88b10a020a4415fc4711155024660782d309fe14a42d285350ab212cc04882bf07a60b64466897905de238c23788be85b3169425a85290ab20e941df83bb08e21cc2169c5010afd0afe2d2815f10b50ad648682ef12050a4617783bb1035092e25a85a482031344080412f88ca04ba0f9c23f03c7063c125412f8a2e11c41a182ad09ce0e7418a83b4813302642388099064e10041f982b5073a0a6409781e305fa02b44c081f305220ef4486429189ea18cc6428ab906c507ce1de88cc83c70bf4658890d119a0b641b1412f8706026207dc15f12710266193840708020fcc16984ef073a145c1f38299057e078c1e983b503e6280c19882e105c608ec2688d69069204bc04c8291065a0e8c4df89a7114a28ac07d432d96a2121c196429185320a444858d5115ce35da148c29905220d14671831085232fc40c2834d040e0b6467181d3052222fc24188e685c70e7428a85110b8507ce204840709de0e7428a851103e60b8c22a41e383c60c9c2008299076211ac14441e385320c9c20083c703c6121c0ad815f0e810f1e18881590ec10ee60698162876303d44ff895717f90e8e243896711f20dde1798010869b3354243834d047e23ea1b8c8e902be22e21b1ccb112e90d3656e84f88683339c127433b8a2a144422c8278864f2b9416943238f52121c3d643119792249a186ccb111f90b4e15a82990a2e0c34193832306760b4c0af8c6d11990b4e28b82d308d611b411e824f0ada0c4431e88fd1aa2320219dc517115a0b4c235846d1172242c4064323864e0c3414c8517056a0cec1a082ab06460fcc007c00f10a10d0628b891505a611ac236893d1aa2203219dc327061a0a6428b82b7053e0c8c1f98401067611b42358d510dbd0cee37d8b2c86470e7437a83e1023e165c1d98cad076e0614170837719720c8c1f4432785320ad41868327081a0cec235846d10e20f1c406433b856a) (q (ReplayFast.packedGroup 6 0x1cc11f8507001e024442885a10be63614054884d0fca12a400981290b4a1b041ed8479136102a6428856d0c7a320a018c11705ce00c41d080e9015a358a04cccb1001e0a6404c80a912060a64007807308c6249426e823f0fc902a604c800f00e60244428856d0c7a02a4094894708c6325c4c540a9815201cc11f8091042502a603988510b42361411f83e50b52155c2f980990a0e003c2d2813b0126256405483530d4502a603988510b42361411f83e50be6003c1b1851705ee0d841988d1b0fc90266039800f01220a6404c8923131204a442885a11b0a0f944d44099801e0a6404c831101321234039823f001e02440f688510b4e16842d4856d0b1636142ab863d192e02a44c581290fc60564149813b031e0b0c50081d0815301cc42885a11b0a0264243800f012202a40948467128d02a61f289b08133303c039c00f1962011e4068d7708ce11b447288e30f4e2f6464b404582b61cba00cc8cf091223ba00bc395060a2062007c047001e026414f82450032005c022809100e6093c2d08ce7190a16b46c285cb18fa367458881ad09c6353c596826305960dbc10d810b10fd026628b800f008a011c03988fd19a6168420a8c85172101ce26f80478a2e1054007801701220114039886310b221944b883f30c6e2b0404c863519ce1f64023409989762192023c3f30bea011c28e40738a2e02a4151809907e62b9c447812901aa0f92022c0170122145c022807310ca02a620a83f3047e2244094850710a216842f98d8507b21b042d28479115101ce022800f012201cc12280a90fbe04a42db866281530a7c232846b015216bc37c899b137204a46db40a9848a0d02039c045003211ac23888f311921ec40c78ce90b4e162c2a2807308ca23da039c4e503521064226831d039d011628b8d87001e0c2c00b800f008a0a8c3c682a308e207c4232846b10be092c42e4045802e003c27380910a2e0114054841501c621643c68397148a01cc2d085e304a6093c1d3818f04760bb442e812705f9038e42885a1190a361466c83e509c204a4232888c81ab16fc2b9855b0cb631141eb4045802e0a6415b800f012207b460384051a2e2ebc02288590d42048c1cb8a4500e616842e48241058a05744fb8ac90402300c5ef8861066e164a039cc850be61494023c3d508ea2182022c01705320adc0488c07080a345c5d78085001e04a4353885102ba27dc2d08ac90402080c12c8c8518062f7c5e18bff0a4a1e4c1b482d7043606340b58120802f0a6400b80bf01c5005e0238465008a003c06a82a3071a0e441c3837f0a0e13bc00b8149030601cc3bc83b507e6045406d808108be04d2039c465053201cc06581bb08be01fc14482fb17ee2fa45e68b21039603ba0c1c4050ef10526022800f01aa0a8c023839106fe13bc28b80731b5a133c20a80cb075606ec22e4073853202e41914017808e0e441c3837f09de01cc00b814909a60e8407c8aff003a0a4406581bb04f10526023838708be005c06a807308ca011400782a30a0e13bc28a8511046a1de41da83f30c9a04d6148833b040e08ec54d81d31942060a082c45f03e9035628b84150032011c232838d020a0dfc02284ef001e024414c8405036a038c17186bd01aa06ec13481270ccd041637783c10e2903561f9838d070e119435e81bb0452074c22f80d5078227144c389a1137e0cd424140d5929e25844a2842d12d1011e27782990a2e105405484050722011c08282bb076a134c13c825d05d1011e0488019015213bc28b838702320e4420a840507e60e3411180f5008e0114007829901aa089c1da84d304f2181c1368135021e01fc5948b1d027e2c9c58f8b1b02922cba09ac26b08d604a43a4875b026a1d62136c045001e02441364227870e0e343188023164a089a136c15902521d7a135c12915ce1d72113c0f506190836087810b1629035610680910032145c1c88415071a088c0238045001e089c03f826b13fe362c06a8a8308e6327c1f48129030a06d4506875c84d7145c1c6839100fe105420280a904ba13bc1c3811901ea09ac093829705420a3458e8be517c62f6c087826c852f2e7c6018b2318022fac085813f04db0d9418e851a844713bc1c6822304da0ed2111c6310b02088c08a426d8a2e0e3420a83d309de134c1d0826c808f13bc14b83b7076a134c1d0838d008e0f4c136c2d905f211ca023c4ef052e0ed42698299076e1014136804704f2181c0488403070e04641ee80f517562ee45ca8ba717662ea45da8141029109b627783b51b2e035415d4047852e0edc202840309de0ed41c8825d00ce0e341c383dd073e0e84308800f04da0ba405d804708e60f4c07a8baf05862eaa174c0670d7a27a40458206852f0cb404884ef064e101468b8373008a0a6428a8511071a041431889db04760e343188223175a0ba411481d319da0a5a196c09109de0c9c2028d1706e60e34093863104d6088c5d6410587220e34082432787660e341cf86308647007401580bb01f20aec504429185320a4217cc403024e184417e83e90672045216ccca9036506d61f9815905b21d7a022c091003201141e9897108e211ac23281b50e2e1cdc39a873104971064179806e836b0f0c3d188c102a212341c388bc824f145428883ab064a276c22a4045812202641f98971008a237c47c838711a6) (ReplayFast.packedGroup 6 0x60e2808503137904861558d9907ea04a4090865482cb0e5c6a188508287057c3e1405b80b6241a096c66101ef0a7416640f383221df2065ca3f0269001e00381648187001c1124015800e005205fc00713a102c600386bc8147001c0654037800e00da04cc48f03222b8a034c48d090e2502033c18f083208f467d8be080cb2d742dd405b82be254a026c01b140d00a6094847e804f0a7414940258bf2257a00dc5070a062312003c00700b62a84003805b00522a9c01480bf003601340038b17004a03dc013806508d211bc380818f16322e5c0868bc68053019c00389ff087a11c40144067817e006c0268007162e009407b80688053016c026800704fa29c2013c0071522009c00d8007033e118402d802908de1b92014c007004e006c0cf846f0036013400380f3016202641f7809d050229f400180c300520fac1a3805b04fa028c0c280670cfa1a9436e823d035206341a88bd481e727fc00340a3809a001c012801b004e028c140819f01e604b4003846100b601346728a9308de29c2051c0a300ca009400d80f3150204b6003801b004e067c2378664800f001c6138007017e016c1e286af0dda136c52340bf800e1aa43324007871a001a04cc01b004e066c02682990572006c013864b0a3101e65e58b1f03922efa034c06715262f5a026c079009a01a40328099168207d45a74099813201a40e581428133013454a809880f3009c03c801b025a067a026c0790132013405f8065004e07440c1820c83a30264034806700ca2cc4087810b0e26071c59941838c9a11bc1444143813201a40338143021a311c0e48c548287019c60f81c91845026604c804d08e21992096c46f013103062008a528133013414480be80d301a434784711ac101e6026866502b204b2034c0bf09e20a24026c1dd028602fc034827f009a1a3c3418687192e137420c86330cee141c11f84b7072a0742026c079071a01a405f827f0aa6060c013801b00d207740cf805b025a03040338c970c7a15d402684ef03a2134c13c829d1a521a6c04c81eb040901360c184dd0099060e0ee8143017e01a413f87010e12060c31a8ce715661ae20fac06700ca07340e38b48809b01a403c80bf04fe10640c781f5085e12341c186f1009a1ac20fac6150a6a15b431d8ab3192e1b0a0eec46d00f1060e25d870c8287119c03cc05b0cfa01e40c786e108be01a405f827f184e016c33e8079025a019c03286e509ba050c134818319c207340e38b448307016c357812d05461bb20a1c05b025a050c37682a30d5d050e05f806904fe309c02d867d025a1b9464b863b0a8a18d429184dd00f2063c37084d9020e0ae4033806519c208c411581cd154a071c5998b45028209bc0a184d5072a016c357823f149a1ba20a1c25500b6105c225836d030619843574079817e01a413f805b00f2117c3708c6b0dd101e602d8c270dca1a7464b406980b604b400d802700f21a9433e80690d2a066c0c4822d03b901a602d80790d4a050c375805b00d219f20eec067183e187412d8c3880d302fc27d812d00b601a4014801b001e184413383b507e62a4464486ed195e06140c78cbd0dc101e603c80be8287050c05f41d180d2364205fc0bf150a0744051866a83a3099c1f980690c22028c0348067004a006c07b866d17f22f340ee8669088e33d205fc271025a030405f8471057a074423281f5054a30aa0fac05b00ce1b9432c867c83a311c465b412d8d9e119c36981d10dae11b433c86d1025a08fc35541f1839a2d220eec06900ce304a0e8c4710d9d06ee256824f095e12d45f641b5809201ea0d6c00f0415063616d83a88307021468c41659a7a295a025c04b033d053657f8ca907d105260b6821703b903c61948d4908ae00d407880b5037d01d60a6825b15f201d209ac419031e10c2092c1fd1959038e1e08d6a81ab049400140a9810e083c6b740978f2a0ef43ce4093854e0d2c5e74091812225ec24888468123123c246883080e728d4423848b137501160c785611565003e00780730122024c022809711d2263409488510b42361405440938126025e0af80448127024400780d5008a07b4049898b11ae1f5442885a10b5a1be444483d302b21d5a049c09311ca1e9c04b846b11c5025e20c806f05e611c445f409382520e5c42881570b4216a42f98d850aae156435183d707ca04ec1d3836706a2010c04b83ff0bfe1532022c0d500e6003c04882990a2e011445889171252249409480e3124611bc42883970b4216a42f985570ab21a8c09d83a70662024c17683610569038e20c87b7031e33442d3853508e210c41798902808b024414c80d500e6011448f891b115e038c48c87b50832063c66885a70a6a11c421882f31201038e0228091053201cc235891e808b0a6402283bb01c60afc081c12910a2103c4cf85a081c701cc0078091053222e409480e30431011614c809100e604d402283d3020622e2022cccf0bda15b44288044826b058c0b281279446333a091c66314161be2090c5230bea0a4c25a83d681d3054c68b40e39a9a24f206ac29900e6119406a88b90122247c094800f125224f407182991172141c36485290c86156c5d8877508fa24e2071c939090e117c49740d5801e01cc048846501aa057c47440d590a216846c280a90252057c4c640a987ca057c4d940738132)))) (q (q (ReplayFast.packedGroup 6 0x5dc02c40ab81be2d0c62f8c4f042a017406e8b85010603340598c61081e0dbc0a280ab02720f3c0988c2e834b0624508416584360842068c12b00ed010e2878509069e07b40688d2d02ca065c21c81ff092a0d8450d833119820ce419f8d67051e069c14581db061e0db4021813f0771059628884c907d20d7410540d18a220814288820903da187c19c8077034e07ec14582af027e0364187852708fa0da410b81e6804f03444d5802702be24d2068c8f5070e25fc28383270a1a12244e040a386661462013c8f50146228c4e182ab09c606dc0da87f509b20914283829903da009c4cc850903fa2b1c4d583ed19a625fc2d285a1091232142d68d850b1a14841308cbf07ee0692013c0a3114606dc66985a90aae16846c285f3048a07b43838129072e059401386a307ae198409d814506ce0aa406841b5936e27040da8487083606ba0dbc0a3114623d4122884b138227c44e141798ab20ab2051c8f5014625fc0db884b0922141c0bc81b7109623d411f8308836f06dc13d82d0836f23d411f80a312fe1dc442885a10b5236142ab8027023e04a44cc8abd02b626aa013c02706a5028e05189c10562212c0db838706aa26aa158c8f509160a340c487f481470ac4159870b01450d5613d815b0ee10d4e09d8095059a212a184cd130fe9034602180d084b7096c3c840d581aa0c221a6c0211b4d0d2e67c872086931e243f78189108d0d1e0aa80be868b143463f8d1c8687138c13086570b190d062f28ce703a214720efc2ab03bd0cb62448cc6864f15b442840378332065c01b416f82de200a191c33919360fa218dc96312d6124c4b3417f82d205fc0e38db081ff1dec07f81891029086e083821b02b62492029c053041503ce0c780f28197032c5594177875a0eac0bb420d841a2b0a103c17b040d0c461fe820a85cf316c1b58c60842f01840b6c16d042e05d2169c2d913aa0c6432e42cf93e606fc05a822a854f10940cb83e8852f14241f68c3e8447088c6658cce82d7122c0b5405980b200da0dac18f0fe9035600180d503f22f6a08bc11b036a045a0d9c1b315f50a4601a8ba4846f123c1884223825220fa0c1c5010a0a1f7a0c0c183018e06044be81810306031c25d8a63119d060e0c080c7030606040638489137a122442688ee8303060410ec4bb0c6a17946738bef03a3094c2158bd2806300c40e8420f8c82129425787e48407091410e41e98a06080a0d9c31b15e106960d28a5e830306043e985830ff106060c08c711309060e0c18640830312343b2414d947e2aaa080c2f305cd036e1938322818f117c0d98d7503d213c40a682890682003c26c820b0116036c063810107d20604107410189de0402107c4d907d2014c00341818302193a0f4c46d0366003c09283e9054e0b4c08a41b383d206cc278820f08da255a107c20f0e4507a626c814d044611b4406832d03d1088e14d81fc841f088c40641b388da06ca0f4c9710c8106ce09283e905a606ca080c4cf099204020b5c493083e0a5a0a6c46d01a500c613d803081a70a440694113853a0b3a069c34101a60cb40898bef0669044e13d81d081a7117c148834102d6034c6ba8d6309a209241f4814d1936044a0b5c34104f6034e6ba81e905822aa407a8a5b00062f1c5f38bf302d6083c06982370b3235e4558869681830fac06042919aea0a421a0c4df101a0f04236801b0c8221d4244887c82fb12ec67f817c8677350c6694337831228ea067c4a3019d0cd61e083c50ea50cb61e0825c865327cc5394327891a123c3bf43238f0612443e7431391a60cd446f413182620eca188c18b18cd048e0948122804b0bb4012430d812a234a185c8a5137d0c2606a8bbc844f089c4b042fd9abe23f215ec4d305790be66d483c116a10bde1b6830885db0bbc179897a85d7056c0ac892885d31d9c0af874683fb14240fe421184361d0a046c21107da023401b42e785de25ba171c31f155d0b6e32e8aaf06360b6659a800285972c640e38b1a85732b7c15c41f185e62212072c1f1153e03945a041f198aa07c462042c780ae0c02161c3591a550afe06f807e857b134417542b9857231da14bc1d5052d0ae65aa831b18f109be0e68292812f137c04b88a9097618d4673885110c1025e04b838709be140c1378641091221d415ac3c1101909be23684df0a061904243889f109a21720a8ccd110b1025e04b84df09e20c4a04bc4df0a0613c41378d03090e054404b426f89be140c27c86350a3a121c13742ad89620e9a153ca3904150a7e281829e8543063c6744181816a0604102429f89161472092c421024908461f682ac82ff08440bf42978a061b32149c05d1a1903f603080fc84af121c12b42918532349a01cc50300710a362838a3681c7038c6ad4279944e1692138c23d1a0109be658889284db32c44d24219853208640a5426b9b7621b2134c3bd1359099e1cf83b484bb097440e84891045097624584911281096e15287cc848316842d68cc2846b159c290422b84320812113c2ef12f90896163851884470ef4414421b82b2057c3b1421999660822092c4230249028e1c5837d0145080e244833519b50806468881883fb0fac28c41f59ae61f5a0eeccb11079074608b811b009230620e4c29903b101a60e4806912b907260348489127d067e26d83f51409063666888db0595) (q (ReplayFast.packedGroup 6 0x1cd2020cd1f19ce0a7c08184f1081a039414480bd04a6061422f846d12ae14dc02040e5817a13c4072818504a5039614c846d02960c444ab8d2d01c9040e4268724808313c407a840d189601040d1817c81e7140c5ac40eb818e02f4074c2f301cf063c129806f02f216a2069c1030445031e3a78731018e01940f980bc818f11ac3a880bd0ea632c43a5801500ca121c20d818f166d02f638b8507047e169405e80c70e3903462388094819b0644247828c818f121c38f40bd802a02f2061c2ef1a0102f6235872119621c6a059c12719a502c65838206815f06c4101403d807a09ba04ac0af0f66050c3e680af0f66025433d867f003602c438c83d30f22096c66980ab0b42339c0ab815d190a172c2c68c17058a0dbc10f8d0f01320282058c0b1015f025458b80b30f860254672879119a616846c285a70a6a005423280650f8e106405e80af01e610ba057c7cd015e052c0e98cbf0f4502f600a8065090e1f22059c15b0e3102c60ac87b2815f061400d8ae30f92025424380a388d60192050c01500c902563e687cb012a019400a8cb10f8502563e584db00361f242438d1c80cb23040508065120a05643a683d310f225840328905064e196c0508b2d07e61f140af8951082a11941f5895b02462522032c0a100ca33442d085ad19ca02844b088790f8a077c232895a80cb02544b080a310f20aac0c2814b03a6019431240a3830a09f43e284650312208411c814b14720ca2050c961109a257a04ac9ed1041023e2498c088117351c44b408184c207942d740478102011c23888e8810302046bb880c810323a4235808111d235dc04088e911c61e9c0c788eb09b613cc473408188ca22fc47187a70496239201bc2f1091a063c21a82a08067063c3904015870e136400a81fd0c72003c0664029892a08aa00ac03708da117c2358029002a0e1c26c8391018618c421b8033004602740408aff0229020646880d115ee360c69e8287160e2a0401d80970e5a009c0d48720806f00541db402d85de2c2a014c46d00520e440404029802a0c8c261845f08da030c26783ae803b10e415e8036802b00740738015070e0fcc058846b005a03a41bc845f004e0e440508095083e023c04581d5106200a441d40959306267447c884f012a04a45bf408f9a2a107c240862119922144045c313101e0c345c9402d8722100c202838709b2104c051401d870e0de426c801d011602bc236807b005a003c0688ca2805b0e1c1bc846b08da023c00e8971005a117c0cd80c70e161c54379870f01661b62047c0af011e0864045801d005a066c06986f70de61c3c34883370d3d02c605880bd017202bc00e802d070e1364235845f082603ac051819b018d03ae385871509261c3a058c38706f20e441bf841301ce043c0828015880a1364236839106fe0e1c1bc8413021e117c02e80eb018e10e419c81171af6028407480b1045205cc583801502362fbc16d825c82370cd44ea411788260fcc14e822502e604745418a9b05721d4a087c4d9099201dc19181550256028c554410588d6039c22f8413070e017468a8105030a0a3417e410588be039c209805d07220e1c23580a101d2009c17e81050926260c4ce87f7109e04a404a818916f904163fd89a110a62cf4094878e81d7030c30d863081cf104c1bf8391070e136407384050147003c05180bf0455039e236841306fe0e441c384d901ce049419140e781420a6c28c812b014503361bf81a0818718c464f82e507d102ce24984e1091207a467982a311bd024e543877703221e5a038c78b0fe20624424405d89b232ea018c27b006101666048c1116a60634249849b027e08c40b6401584f60052020c0271a722ff201dcbcd0082316c01d8059023603d202cc04919190106020838700b9010661280b318ba0d9401d8071170a016462c835118be0c640208629012617641e78cb50c16329461740b3807601c45c28305184a02cc1738139191630ba059cc5f00b2316418c805d081a010431485d9196a14b430583cd185e06040738afe80b302cc62d8c5f19362d0c18e8c9b168609645c28057008209cc2a08d4101f2039c02c8c24816701741c38c9f00ae041202ec0c3007601741ad807080bb02cc5a1832f00b902ce5c280b318b201741928c5b05aa0c5c02082730a82174c17b8c62818731740598c5900ba0c5c192832f18be316c5a1803f179e17742a5843e81670cac02e40ab847a0904669405d98be27fc4ab803b022d01663058c2e8083317c0858c248077318c62f805918b2313c10a80df1686017406e8b850076020c066831f087e15040208c6106de05142bb404181be03745c2805918b22d0c01d831f087e010409c8c2e80831504627821501be2d0c02e80dd170a020c06680ab019a037c06e8b8500b2316402080b7015e2a24545836d06d2316c62e82e114c20e144688cb9179a0eac22880eb018501062a4859f0a86153c6c78c4f042a2d0c02e8a73187601040fc8bcd06a204e41198c5d185e055c07385e108860dbc6304059989e085406f8b4300ba03745c2803b0106033402c8c5b06da317c18e843f0a8202ae2bb81411849016619080b705ba32e464f8c4f042a037c5a180dd170a00ec0418a891516317c08780ab184a01641b48c5d06ae117c17f8bcc80b3050416e80cd015e0a4c5758a7301c2) (ReplayFast.packedGroup 6 0xbe017800700c900be016801b010e0342016c02d104a02540c488c7051a122c4b3402d800e259c0328487009a231a015c181030a3192014c0670a16039200ecd0700a1005e1c38180800f11ac05b812508be00540458015016e11ac0038125032e06640c2845f003a005c1988029004e13a401585a70ada1554286802d008600bc4d7832d12e5010e4c38489138900be07d832d011e244a016c8f911fa0cb4469402b99a223e447e88d3065a122408d4029830a1a74068401d805600bc05c80bb02460aec00e808d047609da00ec0270d8e1c54387808f0db1005e00a80b708d6001c092818508da117c0f680170476092400e8305011a00a44c3896b1aa2030a014c02709d209342d3856d0a8a14340bc80290636124c4c189af168e00b2014c4e10892113c20f80611272016447c401788be001c0928197001e0b3c05b82771ae200a2003c017024a06140588043086e065c0cc84d9001e023411d8a3d000d02362dc80d0802f11ac09280b1008610dc0cb8199030a11b400a84d9002e231c02386c71aaa001c046823b0776047446f401788be11ac01380b1016e04940c28cd10b4e16842a28c8502e624e420f893d09c2124c68286b508920fcc00b417388d604940c2845f004e00540af89af1366023e270808e816311ac05b812508be0054045cb07050a00ec04b808b016104962368173024a0fa20bcc7d109121fda0b9c00f04b2082a045c027011606a40af8870819328e40d6409d8042027406440b788da0a6400a8173054e05ec3158179016e07ac115417b82e60a9c14c84d9008617ec43b820882f311b414c801507260b340bbc0dd1a5d05ce21c8259047105c651c823882a3305c596836f054a08f42ba856d0a7a0b146748cc301b205140a8416d957e073a02ec3ef00860172068c16d070e03440b884bb09f20f044a2858312d105c60b6801509f20f0403240d188ce13d426e84bb02da00544dc84a5070e03420b6c4f909ea137425d84f11aa2119c1344083868a12942578d80807b020c01e415d81063442002c083000903f604180fc82a3020c536414d81062baa0a5c08315b5050e04184f68273020c46e41318106157a095c0830995049e0418d0e82472e040df4071960e01c208ec12704a1045e4df89a7024223c208ac2ef03e103a6074815b02b2245a074c73f02be1d5a06ac18f0f69027e67481508137026c06a89a08137026c4ca8cb1013d004e12980131afd0356235809b1329027e00a898e8137026c3ef847101d2253a04dc9a10113004c10784f50a16021e1a0863480970324025408587860192019c77300661cac24585030a1a15b41a54033810e01043b98503010a1d1c14c8033030a094c2d4856d0ab21434243876d09b2010c236851912ae0fb4667875c80671dcc28180890eda121c286856d0066094a044c0850e8e0a640438043158e0d7c11c40878ee61d5424481bb0eaa0bd4177876d08da1d42020c0150eda00cc00a876d00821d54123877280830104043872b0ee6122c607408787de021c0428747053203d4044850903fa017404d4089810a1d1c043875d0252022402e8cbb01371db40198a18811304cc50b408780821dcc00a876d0836121c0c281ae810b010411f82c105120b0404f80f504f200543b984870ed9020e04480870136020c04284bb0e21026e04d8089810e020c25d80890e09026e0c78087010612ec34940898106021c22f8c970d75020e31a85710105021631688390d65020e04280830275021e04480870d95022604280830db62c42043c117010a021c04486bf0daa0a542dd8cc902be1bf400a870315661a2a044c0d50112021c588809b067a1ada04dc0d51622045c35680150135035606a8089010e045208dc5550605045e01a80d4822b16f42aa848508ca1aea06ac085010604ec2b78d8516221b12068c181030a129c4c0848d18cd03266be820a816b283446540b18f7e057c3f3409f85d60ba204dc15f008d01f628685a50ada08fc12987af0312203a03cc419046d01c60bd820480a705346754035806a11ac03c89ff050202f40298ce501ea01c414b807d0f2e1f5c0598a2907861f841c0809480fb0bcc068407188e227fc0ce8281017a339426b809507860bcc5198bc70f2e02cc3eb83ed044a01c43d482ab180901e64ff828101ea02f403c8c0d0786034203cc9ff0502027c05e80f50419014e4ff8281017a03d42358471012a0bec07781bc806b119401a405180a60c0201ac47109ce27fc1408ce500a207140e08b070386008401a834d016a032403e8315076a0edc1ca839d07e601e405880d5041a03cc0eb872680f3026c007820480a327fc1408115057e045c03c805102360a642eb411b93fe0a0407a81e1174209d41db407993fe0a0407a82bf00f1045e4ff828101ea0afc03c83b713fe139c14080f504ce046c21c83b507ba045a08dc9ff0502067432382cd1a0e278408bc20d0236031a08ac9ff050203d408a8ce503c2139c26b811682370b6417189d4822f05c4318411580fe01f405b8d0a821f13942998cfb089a0e54677407980f20b2c0e681cb1775041611e8caf054a29e40e383428207115c5834081847a0202079c041017a11ac39a847101d2031a020c0f30e6a1cf439d87390082005402340f38e7a087439d40e588320a840c78a40808303cc2438041109a))) (q (ReplayFast.packedGroup 6 0x155c55e8159023e24bc360813b00aa07dc42340858eda004c4788851025205640b185a1125e02146c28381025a024203fcb9910a2047c2d0853f07c501ee60788f080eb004c4978069854604a45cc4067914e23e415589c480cb312459f82211789017664d80df00f601245e2405b825e004a001c00303f9015e00181b880ab000c65d405180061462022c3ed0025010e06c812680830ad4002403b8a02019a009c09b00ae005403a8041132600ec1e984650fae010c0094041808200ec03a80450fba0f4c3c9818300cd0116022807500a10116009804100760f4c232809b0a02011401f888c808b00ec1e9804101ca011442c4013808200ec03a80570026247c1e98869002a119448c891b01ca1ed2021c88b00d22642020c0750026010448f80650026121c48e404180ea010402d8042808311ac02b804108ca2644246838712d9010604d80410fae121c3ed404180ae00ec1e9838700d201742468880807701d402a8057008200ec02a807500ae010423880ea80f30bcc002407581a2298c02d808911b10156692805480cb11ac48c405d88d6222a02ac055000a11c4009805c80b7005402b405580aa004c02d805d82b2247a02dc3cb1019015608380f5062e015403683c300b1015623587d70786015202cc2bf1655015e00980e900b2015c235805b02be262202dc05707a6026c280805b0ada143402d8ce70b9616842d68c8501360164243848f00ba08f415284e3165a305c1318cc3058a09941b7814f043e0364016812700d2127a02ec05902be222202dccd3013e063c3c940598026015c23589190136140448e848701aa2b8a02bc01300ae245c658891e80af057c4c680d1009f298c0234043809e264a009c05900ae00d402180d1002620cc31a8ce70faa35cc0234057802600d4021809b002a016c068863519ce05840fa88d8802700d4021809b002601740c08185153a02d2009c01300ad01761c38064802700d4021806500ba06040c2801280cb016401a804301a2026c2808635016e0d044c4405b906a202466e878080b300d4658804280af00d402188d9047e084a02ac3770f49010e3ee8043016e264c028c18f11be21442d385350c5a2672027c487133901362708a2b004e0eec23180048087010c013883b11be026c0b5899c808720ec46f845f019a264a01dc46b0eb100be053897d0c5a2612016c5310a5e04c40a1806104bd006e06c8145024d000e001832f0036000c110802f143214540018a39005e082c01684d909ae0d2400b804280370014016800300362b4418c8c9b159d006e00180df009a001400d8373159e0ce455a8a77000603c401d81c702d2041c26c84b9097e145426b84bd15fa290c1d98075159a055405f82051546025c0f782f3108d01360018a59144900b600180df065e000c03f8ad5005a000a017cdb3000500b60888a308037000c26c8da0800736d4192802d0006006c1c38056805b0154002801b063e1364001838705f629240288141009a2bd410a810d01ae0dec25c840102322bb41b4814b027200f45478255020629ea001c4b900aa135c25e800500360ed426c82f9063e000c17d80ed145a037456b80e3009e0162001c055000a006c25c84bd00a20ed41ba831f005a28b4510835d0c260314639843d00062862016c055000a006c18e831f0972135c25e83b509b20be400283c315ae038c0278551005e292457a821500b20d6c02d8aec8037273c4ee805513ea085402883750972006c0168401070e046406c810b13d60da40a6841101c204dc4e9401b80aa272c4ee8005003627944fa8215138e136426b83c305f20f04176809901c6013c02c835b13d6016e07c836901c2053202cc4d90a2a0762027c515009e2e7200dc4d9097212f41da801b139501564f784d91b6a015457882dd058e28c202acac51b6a136428a8059069e016c468835b087a115c5078a97039605fc53f819d028e07b402a820d019d016e6da8059149e2c2410a838b069e035c26c84d716020b5c239836900a20dec21e8457045e2a5c23e813d155a0d1c5704059800a035c0288db506f60fcc25c8b09149e08540848059005a100408c8b0106d210440a68a6901c204da02cc4d909ae0bb4302810080af001426c82fb03660c7c18e8ae880a312e425e83b2809b277418f8aba800728740bf8002808700141e08daa805f1364304402d8a2636b200dc0570bdd001601680350086013400d8907000a0a8c46140058036241c016800510f60f4c04340058036241c02686e3005e103401684f109c6334c0ac85a10b52339c0ab8c850ab2172c0978cd90a420b144a583f9199e00142be83cc809b006c0218964805f00b4232801b005e016a01fc51d0a1a19540a8401b805e006c270803f005a02542358065031e31c44848c09118900fe016846b00ca025400d804d03da10f4249849b1b2a1b9c462818f09c2032c0c68b5300b23044118813f02da0564054803f1885006e01680a312d2006c24384ff0a6a321c04a404d805a11ac03280510036025403c882700d21ff4026808782b2031a034c1a90155019e286856d19a50146017801b10260144032807901290146235802c809b0f4c016404388ca00b2017c035005b00b401780a1003610a406886350a3a0e1c034402f805a00bc00d80d10c6a1474021848b1962207a021ccb112a9) (q (ReplayFast.packedGroup 6 0x1e40308399073608f400a8193025616440a4824f0b42361465f8032802b007c674400f801201e2005ca5d0003009c00081ed09260082000c23d04aa124c24d849d087a00040d48045020e002c15281051a9616bc2c3814519ce148c2e68ce9058a061c1188023004e017c0278015168a003c038405f8d3205d4312880a8017009c02a40018002009c0284001847a127427082a500d2017c000800b014a09942f58587032a17342bd8937058901a602b82a5047a126c24e84e10a02006c66182630882018e03183f30086172c31783950765010e02182c480c729e4021c1410085006e29e85870cb6173466c801b0589001e20c823d054a13841308343028a16bc2d9858719ce15142e682a1089a0b1403180428007000c0034045808a001a01ec079044d0086010803c80cf00840b24065804208d202ec0210591016e010826a800709fc001405789ce000a02ac0211259014e010893280a300843dc404f80420ada026c0210e81012e01087bc809300844954047804221aa022c0210505010601087ba807f008440b4035804224c2019c0210f41009601088b4802f140432185ad054a009401f4011800600cc3f4846b0fe2004405e847107a600ac00b4033870e1f4c01380330fe100c605980308067123417a81ba8023000c2388079006e00443d8403180b6000a013c46b0005008601a8002803b1194001401980f2039a00bc79f00f209c200ac01d000500262388002800f27fc001c0030012020c003807c8027090c07e40038006012c28080070a1a15b4428807a8007057c0038c0f0106001c02384fd002a33240018253031e00c2003c00700fe0084003c0070032000a003c00708da01240208045002e122c01985a30caa004c22f80268027124c21e80131a0a277c1f9808b04020152020c04d008200ca026c04908da0054020804f01c6088a024c04d0083122c00b403d937a2114477892d034a1fb2002c307000900e60368004806f0f0c002402f86320012015c3bb0009004e1ce8012804b1394666402381ae00f2010c00701110076011802508ca1604197800508d600bc1c38021003a11ac06d80ef006a00ac3f887970f7213841528cc50b9d00ae23580db13fe13ec0608183142900862358023004a119464d832f0672188c0108049005e0e1c01a81c11472001401c8bd7008206a402880370055010608a8a87189900e62358023004a119464d8581065e0ce43118021009200bc1c380350382001401c805100821ffc41581a905de2f42020c005193601040d48167045a03fc48782ef1879010600281150081014644c8843137224ac4bb8501054a324a01cc3871936008c0128465065e0ce4311802103820014235806b05e600e4015818b00c900e63118049065e0ce464d80390083024c02e403983522f42017c581005d00de1798a2e805f188c024832f1472001464d84e7076a0edc1ce83750816054c169402b9002210c01b882c804b0cbc19c80c880470f4c29b401d8f0a1e643f582f300a500662438016801300241c382cd00120a641c8822b013a1252004c2cd005602dc239800905320bec00c8025051e01441f8801d0456359430b82c30046015c24a40238d120f4200ec29902ed002614c801d0056006405b800904720a4401183ed002614140c2800318d2005a011c0510a12315a004c37d05320d6c1af80510a1204cc03b80131606002200ec02b053202dc00e802304b2072200cc299016e00640b8402b802e0e0c14c838f0456074c23380b7000600e40138493010a07cc0334017805601d400b815f00e5005e020802f005601d41518017010e004a00bc041005e00ac03480748007005c001407d802e01f2045c01702dd009e00b80268113005c6504025802e0092042c01705f9020e00b8d3a80ff005c68a407b802e22e203ac017127101ce00b89ae80cf005c3fd404f802e2102026c01710a5012e00b893c8083005c47c4033802e203a018c0170f5d00be00b89c48057005c47c802f002600ac09480f7173100be00b850900560a6469d80b7000601441f68983194231ea015c017109e00ac001819111f233442b680731a761432015c0170056345447c823f1a761692015c015002e23e44e289af0056229c03384e30242004c1ce83ed00fd00ae00b89af005623e44e2827b01a60134009839d07da044c03f402b802e00cc00b801502b626ba00cca390095005e00b846d0081005e00b8041071a00c45f78cd4802f005c00c803103ba122c1364019870e20ba00bc01700820e340188cd4802f00ac00b8185070e12ec31a860f0032020a015c02b009e12ea015c07500260ef4284800f00560fb40284019806200bc506801880eb0ef40cf405587c2004a018c0d10c6a179467381d1041d000e03d805500ea24bc04288f1137e000c009812917320aac018889c8007015403a892f00060a6403940558116022400288f1047e01d449789bf0a02142417c85a500220bb41f6805500e5022e04689a68113269c04480ad073a0232044c089134e022c046c01311e2034c4df408b804e13bc47889bf1b360fcc42885a1190a34144dd408991e226fc44e84e30556045c0098089004e1fbc0d4808081130e74056407591e202241608075137d0226160830b11e2057c4d38087957a047c5cc40858eda021428483eb11e221442d085a91b0a) (ReplayFast.packedGroup 5 0x48027000a00040038003003a0042003c001001e0bec07a8079003202f401b8c0c8003001c000801502b20012003c00f000a000c0058cd3001a168401e8c85000e305a006c0050002334c19d85a1072a321400e800d1371003e0008005001e004c0018159002b00743b44013801e00040028013003a057c4d1400b8002002a009c001001e004c018800a802700ac00e83871345003e002801d070e003c00180118032000400880170f31003e0008066800b001400780090031003e000801d00810016000801d00910006013801b001e004c0028cd30b4e16a42a28559006a000400481a909ca005200dc013001e001401380470006013407a801f001200e402c40158896113c25883a5005e0e9a009c00f000a009c00980150006227c27281a900ba020200ac013004e00140ac876e802700140098ce70bca334c1278851096a0e9400d80030029006e013885c802700042708027000a195429082a30026000c6de4015803e03ca009c15901e5003e0028011004e003c3cb8003003602f2007c02700a200043408c16800b0014004800e800b008405e8011002a002400084e1083201e401b83a90bd2178c29a8545190a10c4224844b0326001468080130a410086008800109c2140400183410caa019200ac00900f200540f2800109ca106430c865508920c1419d8057072a20441d7401580f21064008818f0029007e0048036803705640284017854a334c05585a119ce32142d685cb182e2cb413182c500020dbc10a814f01b205740168257093d003602b866f1659001e00e8007000200343f589b50002012447682a5047a005c23b8bf5182218940e385bb0b0e330a006c045020e001c2718001001a07b400f8685008208f415287f30932125c00d82631986010c3d585cb0a4602ba00fc00d0002001c00f848700a60084003401f804207b4000823d0542063c2d385a10a6a32146c281e3085e016c012841d0b1a0b7c65f400d8002001c280801f004200fc247800c80430a94000823d0542063c08285a11a120dbc2d68145042a036401681e3093d007e3c2848f0075001e00080070017007444c4007800200743cc885f03e62282000c009004e124c00080070f36003c44d40078926001c0058009004e23bc007c41900f201ba005c009004e124c003800b00aa10640c78cd10b4e14d400784308017000c013815901d61daa003c0030096056405e4001893612742708501047a000420c800b00ae007c152800700c206a400d806304c5007e000801f0052124c025401f8016000424980570832140400f810f0c1a003c09a804a803f10640d481ab0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22464 : (runProg 6 (evenMask 217) (s22464,get4 s22464 0) p22464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h42 h64 h75 h78 h80 h84 h90 h93 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u42 (R u26 (R u14 Z459 14) 26) 42)
  have u40 := (R u104 Z2030 104)
  have u106 := (R u42 Z2136 42)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u42 (R u14 Z2367 14) 42) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have good : Claims4 f s22464 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5217,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1110,Z6048,Z1110,Z1110⟩,⟨(R u107 Z2428 107),(R Z7138 u10 10),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3754⟩,⟨⟨Z194,Z5456,Z194,Z194⟩,⟨Z1439,Z6392,Z1439,Z1439⟩,Z2741,(R Z4162 u84 84)⟩,⟨⟨(R Z517 u43 43),Z5590,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1762 u106 106),(R Z6658 u108 108),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u62 (R u57 Z3125 57) 62),Z4674⟩,⟨⟨(R u65 Z854 65),(R Z5746 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z2067 104),Z6953,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3500,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z5252,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1149 7),(R (R Z6126 u10 10) u88 88),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2535 121),(R (R Z7211 u75 75) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3805⟩,⟨⟨(R Z297 u78 78),(R Z5499 u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1556,(R Z6452 u88 88),Z1556,Z1556⟩,(R Z2849 u56 56),(R Z4313 u93 93)⟩,⟨⟨(R u14 Z602 14),(R Z5631 u127 127),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u104 Z1845 104),(R (R Z6738 u10 10) u28 28),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z3233 u64 64),(R Z4766 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5837 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7047 u10 10) u75 75),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3563,(R (R Z5102 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5296,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z6192 u75 75) u88 88),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2626,(R Z7497 u108 108),Z2626,Z2626⟩,Z3868⟩,⟨⟨(R u71 Z328 71),(R Z5526 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1606,(R Z6508 u88 88),Z1606,Z1606⟩,(R u121 Z2954 121),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5659 u117 117),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1897,(R Z6802 u108 108),Z1897,Z1897⟩,Z3351,Z4832⟩,⟨⟨(R Z967 u84 84),(R Z5864 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2256 42),(R (R Z7085 u10 10) u28 28),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3596,(R Z5127 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5427 u93 93) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1363 u28 28),Z6260,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u116 Z2694 116),(R Z7594 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3990⟩,⟨⟨Z387,(R (R Z5565 u93 93) u127 127),Z387,Z387⟩,⟨(R u65 Z1698 65),(R Z6586 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3029 57),Z4490⟩,⟨⟨(R u16 Z775 16),(R Z5697 u127 127),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R Z1975 u118 118),(R Z6885 u10 10),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3422,Z4883⟩,⟨⟨Z1049,(R Z5992 u28 28),Z1049,Z1049⟩,⟨Z2342,(R Z7110 u10 10),Z2342,Z2342⟩,Z3668,(R Z5172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5227 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z6068,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u107 Z2440 107),(R Z7145 u10 10),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3762⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5481,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6410 u28 28),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u62 Z2780 62),(R Z4171 u84 84)⟩,⟨⟨(R u16 Z551 16),(R Z5594 u117 117),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R Z1787 u43 43),(R (R Z6698 u108 108) u119 119),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u126 (R u121 Z3156 121) 126),Z4702⟩,⟨⟨(R u26 Z875 26),Z5817,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u104 Z2071 104),(R Z6978 u108 108),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3506,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5261,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R Z6132 u10 10) u28 28),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2560,(R (R (R Z7244 u75 75) u88 88) u108 108),Z2560,Z2560⟩,Z3825⟩,⟨⟨(R u7 Z315 7),(R (R Z5505 u117 117) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1564,Z6468,Z1564,Z1564⟩,(R u57 Z2940 57),Z4362⟩,⟨⟨(R u14 Z609 14),Z5636,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u116 Z1854 116),(R Z6742 u10 10),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3318,Z4778⟩,⟨⟨Z926,(R Z5842 u127 127),Z926,Z926⟩,⟨(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58),(R Z7056 u10 10),(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58)⟩,Z3569,(R (R Z5109 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5302 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1277 121),(R Z6202 u75 75),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2634 u52 52),(R Z7523 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3876⟩,⟨⟨(R u71 Z332 71),(R (R Z5531 u93 93) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6524 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u121 Z2958 121),(R (R Z4418 u93 93) u127 127)⟩,⟨⟨(R u7 Z719 7),Z5681,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1920 u117 117),(R Z6814 u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3357,Z4841⟩,⟨⟨Z973,Z5956,Z973,Z973⟩,⟨Z2261,(R Z7095 u10 10),Z2261,Z2261⟩,Z3614,(R (R Z5134 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5435,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1368,(R Z6278 u108 108),Z1368,Z1368⟩,⟨(R u116 Z2700 116),(R Z7619 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z4030⟩,⟨⟨(R u65 Z421 65),(R Z5570 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1704 65),Z6602,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z3048 121),(R Z4498 u117 117)⟩,⟨⟨(R u1 Z814 1),(R (R Z5704 u117 117) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),(R (R Z6890 u10 10) u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3428,Z4889⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z6004,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2347,(R (R (R Z7118 u10 10) u28 28) u88 88),Z2347,Z2347⟩,Z3712,(R (R Z5177 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5234 u93 93) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1135 7),Z6092,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z7154 u10 10) u108 108),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3778⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5487 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1469 u30 30),Z6420,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u62 Z2792 62),(R Z4184 u84 84)⟩,⟨⟨Z586,(R Z5604 u117 117),Z586,Z586⟩,⟨(R Z1791 u43 43),Z6725,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 Z3199 126),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R u26 Z882 26),Z5823,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z7012 u108 108),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3521,(R Z5090 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5266,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1199,(R (R Z6154 u10 10) u108 108),Z1199,Z1199⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7328 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3854⟩,⟨⟨(R u71 Z319 71),(R Z5514 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1584,Z6484,Z1584,Z1584⟩,(R u57 Z2945 57),(R Z4378 u93 93)⟩,⟨⟨(R Z647 u78 78),(R Z5642 u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1871,(R Z6750 u75 75),Z1871,Z1871⟩,Z3322,(R Z4814 u93 93)⟩,⟨⟨Z942,(R (R Z5849 u117 117) u127 127),Z942,Z942⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z7060 u10 10),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,Z3575,(R (R (R Z5114 u84 84) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5309 u117 117) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R Z6220 u75 75) u108 108),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨(R u116 Z2642 116),(R Z7580 u88 88),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3880⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z5538 u93 93) u117 117),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z6542 u28 28),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R u121 Z2962 121),Z4446⟩,⟨⟨(R u71 Z745 71),Z5687,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1931,(R Z6840 u28 28),Z1931,Z1931⟩,Z3375,Z4847⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5964 u75 75),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2310,(R Z7099 u10 10),Z2310,Z2310⟩,Z3620,(R Z5146 u84 84)⟩⟩,⟨⟨⟨Z163,Z5441,Z163,Z163⟩,⟨(R Z1388 u75 75),Z6352,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z7714 u88 88) u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R Z4123 u84 84)⟩,⟨⟨(R Z436 u75 75),(R Z5575 u93 93),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1724,(R Z6614 u108 108),Z1724,Z1724⟩,Z3071,Z4546⟩,⟨⟨(R u1 Z830 1),(R Z5734 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6894 u10 10),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3452,Z4896⟩,⟨⟨Z1079,(R Z6016 u108 108),Z1079,Z1079⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z7122 u10 10) u88 88),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3729,(R (R Z5182 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5243 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1143 7),(R Z6114 u10 10),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2509 57),(R (R Z7167 u10 10) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3786⟩,⟨⟨Z292,Z5494,Z292,Z292⟩,⟨(R u126 Z1541 126),(R Z6435 u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2840,Z4229⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z5626,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1820,(R Z6734 u10 10),Z1820,Z1820⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z4756 u84 84)⟩,⟨⟨Z909,Z5830,Z909,Z909⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z7040 u10 10) u75 75),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,Z3546,(R Z5097 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5288 u117 117),Z35,Z35⟩,⟨(R Z1207 u56 56),(R Z6172 u75 75),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u116 Z2602 116),(R Z7490 u88 88),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3861⟩,⟨⟨(R u71 Z324 71),(R Z5519 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6500 u88 88),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u121 Z2949 121),(R Z4402 u93 93)⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z5648 u117 117),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1888,(R (R Z6760 u75 75) u108 108),Z1888,Z1888⟩,Z3328,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨Z958,(R Z5856 u127 127),Z958,Z958⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z7067 u10 10) u119 119),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3591,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5423 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1353,Z6244,Z1353,Z1353⟩,⟨Z2655,(R Z7589 u28 28),Z2655,Z2655⟩,Z3885⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z5560 u93 93),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u1 Z1672 1),(R (R Z6568 u28 28) u119 119),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R u121 Z2996 121) 126),Z4464⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z5692 u127 127),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R u104 Z1952 104),(R Z6865 u108 108),(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3385,Z4877⟩,⟨⟨Z1041,Z5980,Z1041,Z1041⟩,⟨(R Z2319 u46 46),(R (R Z7106 u10 10) u119 119),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3647,(R Z5167 u84 84)⟩⟩,⟨⟨⟨Z189,Z5448,Z189,Z189⟩,⟨(R Z1393 u75 75),(R Z6364 u28 28),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2729,(R (R Z7750 u28 28) u108 108),Z2729,Z2729⟩,(R Z4138 u84 84)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z5582 u93 93) u117 117),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1757,Z6632,Z1757,Z1757⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4650⟩,⟨⟨(R u65 Z847 65),(R Z5739 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2018 71),(R (R Z6900 u10 10) u119 119),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3471,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨Z1088,(R Z6030 u10 10),Z1088,Z1088⟩,⟨Z2415,(R (R Z7130 u10 10) u28 28),Z2415,Z2415⟩,Z3738,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5220,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1119,Z6052,Z1119,Z1119⟩,⟨(R u107 Z2432 107),(R Z7139 u10 10),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3756⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5457,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6400 u119 119),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,Z2744,(R Z4166 u84 84)⟩,⟨⟨(R Z518 u43 43),Z5591,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1764 u106 106),(R Z6660 u108 108),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4679 u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z5748 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6955 u108 108),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,Z3501,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5254 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1167 71),(R (R Z6128 u10 10) u88 88),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2541 121),(R (R Z7216 u75 75) u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3806⟩,⟨⟨(R Z298 u78 78),Z5501,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1557,(R Z6454 u28 28),Z1557,Z1557⟩,(R Z2850 u56 56),Z4319⟩,⟨⟨(R u14 Z603 14),Z5632,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u116 Z1847 116),(R Z6739 u10 10),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R Z3234 u64 64),(R (R Z4767 u84 84) u127 127)⟩,⟨⟨Z917,Z5838,Z917,Z917⟩,⟨(R u121 Z2126 121),(R (R (R Z7049 u10 10) u75 75) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3564,(R (R Z5103 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5298,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z6194 u28 28) u75 75),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2630,(R Z7508 u108 108),Z2630,Z2630⟩,Z3873⟩,⟨⟨(R u71 Z329 71),(R Z5527 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u16 Z1614 16),(R Z6512 u88 88),(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u121 Z2955 121),(R Z4414 u93 93)⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5661,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1899,(R Z6808 u28 28),Z1899,Z1899⟩,Z3352,Z4833⟩,⟨⟨(R Z968 u84 84),(R Z5868 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u42 Z2257 42),(R Z7086 u10 10),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3609,(R Z5131 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5429 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1364 u28 28),Z6264,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u116 Z2695 116),(R (R Z7596 u28 28) u119 119),(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R Z3994 u93 93)⟩,⟨⟨(R u1 Z398 1),(R Z5566 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1700 65),(R Z6588 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3031 57),Z4493⟩,⟨⟨(R u16 Z777 16),Z5700,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1977,(R Z6887 u10 10),Z1977,Z1977⟩,Z3424,Z4884⟩,⟨⟨(R Z1070 u93 93),Z5996,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2344,(R Z7111 u10 10),Z2344,Z2344⟩,Z3707,(R Z5173 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5229 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1128 u88 88) u118 118),Z6076,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R Z2451 u127 127),(R Z7146 u10 10),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3763⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5482,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1459,(R Z6412 u28 28),Z1459,Z1459⟩,(R u62 Z2781 62),(R (R Z4175 u84 84) u117 117)⟩,⟨⟨(R u16 Z553 16),Z5596,(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1788,(R (R Z6700 u108 108) u119 119),Z1788,Z1788⟩,(R u62 Z3181 62),Z4704⟩,⟨⟨Z877,Z5818,Z877,Z877⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z6988 u88 88) u108 108),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3512,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5262,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1187,(R Z6136 u10 10),Z1187,Z1187⟩,⟨Z2579,(R (R (R Z7253 u28 28) u75 75) u108 108),Z2579,Z2579⟩,Z3830⟩,⟨⟨(R u7 Z316 7),(R Z5509 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1566,Z6472,Z1566,Z1566⟩,(R u57 Z2941 57),(R Z4370 u93 93)⟩,⟨⟨Z615,Z5638,Z615,Z615⟩,⟨(R u116 (R u104 Z1856 104) 116),(R (R Z6744 u10 10) u108 108),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,Z3319,Z4782⟩,⟨⟨Z932,Z5845,Z932,Z932⟩,⟨(R u107 Z2226 107),(R (R Z7057 u10 10) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3570,(R (R Z5110 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5305,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6208 u75 75),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2635 u52 52),(R (R Z7527 u28 28) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3877⟩,⟨⟨(R u71 Z333 71),(R Z5534 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6532 u88 88) u119 119),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u121 Z2959 121),(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u7 Z720 7),Z5682,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1921 u117 117),(R Z6825 u108 108),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3359,Z4842⟩,⟨⟨Z976,(R Z5958 u10 10),Z976,Z976⟩,⟨Z2262,(R (R Z7096 u10 10) u88 88),Z2262,Z2262⟩,Z3615,(R Z5136 u84 84)⟩⟩,⟨⟨⟨Z141,Z5437,Z141,Z141⟩,⟨Z1369,(R Z6280 u108 108),Z1369,Z1369⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z7629 u108 108) u119 119),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z4042⟩,⟨⟨(R u65 Z422 65),(R (R Z5571 u93 93) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1706,Z6604,Z1706,Z1706⟩,(R u121 (R u107 Z3058 107) 121),Z4506⟩,⟨⟨(R u1 Z817 1),(R Z5707 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),(R (R Z6891 u10 10) u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3430,(R Z4890 u117 117)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z6006,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u126 Z2377 126),(R (R Z7119 u10 10) u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3713,(R Z5178 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5235,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1137 7),(R Z6100 u119 119),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2482 104),(R Z7155 u10 10),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3780⟩,⟨⟨Z247,Z5488,Z247,Z247⟩,⟨(R Z1470 u30 30),Z6424,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2836,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z5606,(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R u107 Z1799 107),(R Z6727 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u126 Z3205 126),(R Z4730 u127 127)⟩,⟨⟨(R u26 Z884 26),Z5826,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u104 Z2078 104),(R Z7026 u119 119),(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3524,(R Z5094 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5285,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1203,(R (R Z6156 u10 10) u108 108),Z1203,Z1203⟩,⟨(R Z2585 u58 58),(R (R Z7349 u88 88) u108 108),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3858⟩,⟨⟨(R u71 Z320 71),(R Z5515 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1585,(R Z6492 u119 119),Z1585,Z1585⟩,(R u57 Z2946 57),(R Z4392 u93 93)⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5643 u117 117),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1873,(R Z6751 u75 75),Z1873,Z1873⟩,Z3323,(R Z4818 u93 93)⟩,⟨⟨Z943,(R Z5852 u127 127),Z943,Z943⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z7061 u10 10),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,Z3577,(R Z5115 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5312 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R Z6224 u75 75),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u116 Z2643 116),(R Z7581 u88 88),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3881⟩,⟨⟨(R u7 Z337 7),(R Z5540 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1659,(R Z6548 u28 28),Z1659,Z1659⟩,(R u121 Z2963 121),Z4450⟩,⟨⟨(R u71 Z746 71),Z5688,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1934,(R Z6841 u28 28),Z1934,Z1934⟩,Z3378,(R Z4848 u127 127)⟩,⟨⟨Z1023,Z5966,Z1023,Z1023⟩,⟨Z2313,(R Z7100 u10 10),Z2313,Z2313⟩,Z3642,(R (R Z5147 u84 84) u127 127)⟩⟩,⟨⟨⟨Z164,(R Z5442 u127 127),Z164,Z164⟩,⟨(R Z1390 u75 75),Z6356,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z7737 u28 28) u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5576 u93 93) u127 127),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u42 Z1726 42),Z6620,(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4548⟩,⟨⟨(R u65 Z840 65),Z5736,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6895 u10 10),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3456,(R Z4899 u117 117)⟩,⟨⟨Z1082,Z6020,Z1082,Z1082⟩,⟨Z2401,(R (R (R Z7124 u10 10) u88 88) u108 108),Z2401,Z2401⟩,Z3733,(R (R Z5183 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5246 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1145 7),(R Z6116 u10 10),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2512 57),(R (R (R Z7169 u10 10) u108 108) u119 119),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3787⟩,⟨⟨(R Z294 u78 78),(R Z5495 u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z6436 u108 108),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,Z2842,Z4230⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z5627,(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨Z1822,(R Z6735 u10 10),Z1822,Z1822⟩,Z3229,(R Z4761 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5831 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z7041 u10 10) u75 75),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z3547,(R (R Z5098 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5290,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1235,(R Z6180 u75 75),Z1235,Z1235⟩,⟨(R Z2611 u118 118),(R Z7491 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3862⟩,⟨⟨(R u71 Z325 71),(R (R Z5520 u93 93) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6502 u88 88),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u121 Z2950 121),(R Z4403 u93 93)⟩,⟨⟨(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R (R Z5649 u117 117) u127 127),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46)⟩,⟨Z1893,(R Z6775 u108 108),Z1893,Z1893⟩,Z3333,(R Z4824 u93 93)⟩,⟨⟨Z961,(R Z5858 u117 117),Z961,Z961⟩,⟨(R u42 Z2253 42),(R Z7082 u10 10),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3593,(R Z5122 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5424 u93 93),Z88,Z88⟩,⟨Z1358,Z6248,Z1358,Z1358⟩,⟨Z2659,(R Z7590 u28 28),Z2659,Z2659⟩,Z3886⟩,⟨⟨(R u71 Z361 71),(R Z5561 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1675 1),Z6572,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z3019 57),(R Z4467 u127 127)⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z5693,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u104 Z1954 104),(R Z6870 u108 108),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3386,(R Z4879 u117 117)⟩,⟨⟨Z1044,Z5984,Z1044,Z1044⟩,⟨(R Z2320 u46 46),(R (R Z7107 u10 10) u88 88),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3649,(R (R Z5168 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5449,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1426,Z6370,Z1426,Z1426⟩,⟨Z2731,(R (R Z7814 u108 108) u119 119),Z2731,Z2731⟩,(R Z4141 u84 84)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1759 u106 106),(R Z6638 u108 108),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u116 Z3106 116),Z4654⟩,⟨⟨(R u65 Z849 65),Z5741,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),(R (R Z6913 u75 75) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3472,(R Z5060 u84 84)⟩,⟨⟨Z1089,(R Z6031 u10 10),Z1089,Z1089⟩,⟨Z2417,(R (R Z7131 u10 10) u28 28),Z2417,Z2417⟩,Z3739,(R (R Z5192 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5221 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z6056,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u107 Z2434 107),(R (R Z7141 u10 10) u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3759⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5458,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6404,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2745,(R Z4169 u84 84)⟩,⟨⟨(R Z519 u43 43),Z5592,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1765,Z6664,Z1765,Z1765⟩,(R u62 (R u57 Z3130 57) 62),(R Z4691 u127 127)⟩,⟨⟨Z864,(R (R Z5749 u117 117) u127 127),Z864,Z864⟩,⟨(R u104 Z2069 104),(R Z6961 u28 28),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3503,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5256,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1169 71),(R (R Z6130 u10 10) u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2542 121),(R (R Z7217 u28 28) u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3823⟩,⟨⟨(R u7 Z303 7),(R Z5502 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1560,(R Z6456 u28 28),Z1560,Z1560⟩,(R u57 Z2938 57),Z4322⟩,⟨⟨(R u14 Z605 14),Z5633,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z6740 u10 10),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,(R Z3235 u64 64),(R Z4770 u93 93)⟩,⟨⟨Z919,(R Z5839 u117 117),Z919,Z919⟩,⟨(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58),(R (R (R Z7052 u10 10) u75 75) u119 119),(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58)⟩,Z3566,(R (R Z5107 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5299 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1248 57),(R (R Z6196 u28 28) u75 75),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2631,(R (R Z7512 u28 28) u88 88),Z2631,Z2631⟩,Z3874⟩,⟨⟨(R u71 Z330 71),(R (R Z5528 u93 93) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6518 u88 88) u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2956 121),(R Z4415 u93 93)⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5662 u127 127),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1902,Z6809,Z1902,Z1902⟩,Z3353,(R Z4834 u117 117)⟩,⟨⟨Z969,(R (R Z5871 u117 117) u127 127),Z969,Z969⟩,⟨(R u42 Z2258 42),(R Z7087 u10 10),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3610,(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5430 u93 93) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1365 u28 28),Z6268,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7608 u108 108),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z4002⟩,⟨⟨(R u1 Z402 1),(R Z5567 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1701 65),Z6592,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3033 57),Z4494⟩,⟨⟨(R u16 Z783 16),(R Z5701 u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u7 Z1990 7),(R Z6888 u10 10),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3425,(R Z4885 u117 117)⟩,⟨⟨(R Z1072 u117 117),Z5998,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2345,(R Z7112 u10 10),Z2345,Z2345⟩,Z3708,(R (R Z5174 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5231 u93 93) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1129,Z6080,Z1129,Z1129⟩,⟨Z2454,(R (R Z7148 u10 10) u108 108),Z2454,Z2454⟩,Z3775⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5483,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1461,Z6416,Z1461,Z1461⟩,(R u62 Z2789 62),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z555,Z5601,Z555,Z555⟩,⟨(R Z1789 u43 43),(R Z6708 u119 119),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z4706 u127 127)⟩,⟨⟨(R u26 Z878 26),Z5821,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z6997 u28 28) u108 108),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3517,(R (R Z5088 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5263,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,(R Z6138 u10 10),Z1193,Z1193⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7316 u108 108),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3833⟩,⟨⟨(R u7 Z317 7),(R Z5510 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1574,(R Z6478 u108 108),Z1574,Z1574⟩,(R u57 Z2943 57),(R Z4371 u93 93)⟩,⟨⟨Z625,(R Z5639 u117 117),Z625,Z625⟩,⟨(R u104 Z1857 104),(R Z6745 u10 10),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3320,Z4811⟩,⟨⟨Z938,(R Z5846 u127 127),Z938,Z938⟩,⟨(R u107 Z2232 107),(R (R Z7058 u10 10) u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3572,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5306 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6212 u75 75),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2637 u52 52),(R Z7542 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3878⟩,⟨⟨Z334,(R Z5535 u93 93),Z334,Z334⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z6534 u28 28),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u121 Z2960 121),(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z5683 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1923 u117 117),(R (R Z6829 u28 28) u88 88),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3372,Z4843⟩,⟨⟨Z982,(R Z5960 u10 10),Z982,Z982⟩,⟨(R Z2267 u43 43),(R (R Z7097 u10 10) u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3616,(R (R Z5137 u84 84) u127 127)⟩⟩,⟨⟨⟨Z161,Z5438,Z161,Z161⟩,⟨Z1372,Z6284,Z1372,Z1372⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z7639 u88 88) u108 108),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R Z4046 u127 127)⟩,⟨⟨(R u65 Z430 65),(R Z5572 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1712,Z6606,Z1712,Z1712⟩,(R u121 Z3059 121),(R Z4510 u127 127)⟩,⟨⟨(R u1 Z823 1),Z5727,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),(R Z6892 u10 10),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3443,Z4892⟩,⟨⟨Z1076,Z6008,Z1076,Z1076⟩,⟨(R u126 Z2382 126),(R (R Z7120 u10 10) u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3715,(R (R Z5179 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5241,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1139 7),(R (R Z6104 u10 10) u75 75),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R Z7159 u10 10) u108 108),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3783⟩,⟨⟨(R u14 Z267 14),(R Z5490 u117 117),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1471 u30 30),Z6428,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2837,Z4206⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R Z5607 u127 127),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1814,(R (R Z6731 u10 10) u75 75),Z1814,Z1814⟩,(R u126 Z3206 126),(R Z4732 u127 127)⟩,⟨⟨Z887,(R Z5827 u127 127),Z887,Z887⟩,⟨Z2083,(R (R Z7037 u10 10) u75 75),Z2083,Z2083⟩,Z3525,(R Z5095 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5286,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1205 u56 56),(R Z6160 u10 10),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2586 u52 52) u58 58),(R (R Z7358 u28 28) u108 108),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3859⟩,⟨⟨(R u71 Z321 71),(R Z5516 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1600 u93 93),(R (R Z6494 u28 28) u88 88),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u57 Z2947 57),(R Z4394 u93 93)⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5645,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1879,(R (R Z6753 u75 75) u88 88),Z1879,Z1879⟩,Z3325,(R Z4820 u93 93)⟩,⟨⟨Z954,(R Z5853 u117 117),Z954,Z954⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z7062 u10 10),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,Z3579,(R Z5119 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5418 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1341,(R (R Z6232 u75 75) u119 119),Z1341,Z1341⟩,⟨(R u116 Z2647 116),(R (R Z7584 u88 88) u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3882⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z5541 u93 93) u127 127),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u1 Z1663 1),(R (R Z6554 u28 28) u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2964 121),(R Z4455 u117 117)⟩,⟨⟨(R u71 Z751 71),(R Z5689 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1943,(R (R Z6844 u28 28) u108 108),Z1943,Z1943⟩,Z3382,Z4857⟩,⟨⟨Z1032,Z5968,Z1032,Z1032⟩,⟨(R Z2316 u46 46),(R Z7101 u10 10),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3644,(R Z5165 u84 84)⟩⟩,⟨⟨⟨Z166,Z5443,Z166,Z166⟩,⟨(R Z1391 u75 75),(R Z6360 u88 88),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2722,(R Z7741 u28 28),Z2722,Z2722⟩,(R Z4131 u84 84)⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z5579 u93 93),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R u42 Z1729 42),(R Z6626 u119 119),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4636 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z5737 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z6897 u10 10) u108 108),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3458,(R (R Z4900 u117 117) u127 127)⟩,⟨⟨Z1083,(R Z6026 u119 119),Z1083,Z1083⟩,⟨Z2404,(R (R (R Z7127 u10 10) u88 88) u119 119),Z2404,Z2404⟩,Z3735,(R Z5185 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5247,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1146 7),(R Z6118 u10 10),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2516 57),(R (R Z7184 u75 75) u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3789⟩,⟨⟨(R Z295 u78 78),Z5497,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1553,Z6440,Z1553,Z1553⟩,Z2843,(R Z4238 u117 117)⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5628 u117 117),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1827,(R Z6736 u10 10),Z1827,Z1827⟩,Z3231,(R Z4762 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5833 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R (R Z7043 u10 10) u28 28) u75 75),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3548,(R Z5100 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5292,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z6184 u75 75),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2613,Z7493,Z2613,Z2613⟩,Z3864⟩,⟨⟨(R u71 Z326 71),(R Z5521 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1604 u127 127),(R Z6504 u88 88),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2952 121),(R (R Z4406 u93 93) u117 117)⟩,⟨⟨Z705,(R Z5652 u127 127),Z705,Z705⟩,⟨Z1894,(R Z6796 u28 28),Z1894,Z1894⟩,Z3339,(R (R Z4825 u93 93) u127 127)⟩,⟨⟨(R Z964 u84 84),(R (R Z5859 u117 117) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u42 Z2254 42),(R Z7083 u10 10),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3594,(R (R Z5123 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5425 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1360,(R Z6252 u88 88),Z1360,Z1360⟩,⟨(R Z2665 u119 119),(R Z7591 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3967⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5562 u93 93) u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u65 Z1689 65),Z6576,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3020 57),Z4470⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z5694 u117 117),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R u104 Z1963 104),(R (R Z6880 u108 108) u119 119),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3388,Z4881⟩,⟨⟨Z1046,(R Z5986 u88 88),Z1046,Z1046⟩,⟨Z2334,(R (R Z7108 u10 10) u28 28),Z2334,Z2334⟩,Z3651,(R Z5170 u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5450 u117 117),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1427,Z6380,Z1427,Z1427⟩,Z2735,(R Z4142 u84 84)⟩,⟨⟨Z514,(R (R Z5586 u93 93) u127 127),Z514,Z514⟩,⟨(R Z1760 u106 106),Z6644,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R Z3120 u108 108) u128 128),(R Z4659 u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5742 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6918,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3491,(R Z5061 u84 84)⟩,⟨⟨Z1107,(R Z6032 u10 10),Z1107,Z1107⟩,⟨(R Z2423 u43 43),(R (R (R Z7133 u10 10) u28 28) u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3741,Z5210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5222 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z6060 u88 88),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u107 Z2438 107),(R Z7142 u10 10),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3760⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5463 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6408 u88 88),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u62 Z2777 62),(R Z4170 u84 84)⟩,⟨⟨Z546,Z5593,Z546,Z546⟩,⟨Z1768,(R Z6672 u119 119),Z1768,Z1768⟩,(R u62 (R u57 Z3131 57) 62),Z4701⟩,⟨⟨(R u26 Z866 26),(R Z5752 u127 127),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6967 u108 108),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3505,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5257 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1172 71),(R (R Z6131 u10 10) u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2548 121),(R (R Z7223 u75 75) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩,⟨⟨(R u7 Z308 7),(R Z5504 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1563,Z6460,Z1563,Z1563⟩,(R u57 Z2939 57),Z4337⟩,⟨⟨(R u14 Z606 14),(R Z5634 u117 117),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u104 Z1851 104),(R Z6741 u10 10),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3317,Z4776⟩,⟨⟨Z922,Z5841,Z922,Z922⟩,⟨(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58),(R Z7055 u10 10),(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58)⟩,Z3568,(R (R Z5108 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5301,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1276 121),(R Z6200 u75 75),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2632,(R (R Z7518 u88 88) u108 108),Z2632,Z2632⟩,Z3875⟩,⟨⟨(R u71 Z331 71),(R Z5530 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1633,(R (R Z6520 u88 88) u108 108),Z1633,Z1633⟩,(R u121 Z2957 121),(R Z4416 u93 93)⟩,⟨⟨(R u7 Z716 7),Z5680,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1919,Z6811,Z1919,Z1919⟩,Z3355,Z4836⟩,⟨⟨Z971,Z5875,Z971,Z971⟩,⟨Z2259,(R (R Z7091 u10 10) u108 108),Z2259,Z2259⟩,Z3613,(R Z5133 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5432,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1366 u28 28),Z6272,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7614 u108 108),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z4022⟩,⟨⟨(R u65 Z418 65),(R (R Z5568 u93 93) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1703 65),(R Z6600 u119 119),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4497 u117 117)⟩,⟨⟨Z811,(R Z5703 u117 117),Z811,Z811⟩,⟨(R u7 Z1992 7),(R Z6889 u10 10),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3427,Z4887⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z6000,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2346,(R (R Z7114 u10 10) u108 108),Z2346,Z2346⟩,Z3710,(R Z5176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5233 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1132 7),(R Z6086 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u16 Z2461 16),(R (R Z7151 u10 10) u119 119),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3776⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5486,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1464,Z6418,Z1464,Z1464⟩,(R u62 Z2790 62),(R Z4182 u84 84)⟩,⟨⟨(R u16 Z564 16),Z5602,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R Z1790 u43 43),(R Z6713 u10 10),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u126 Z3198 126),(R Z4716 u117 117)⟩,⟨⟨(R u26 Z879 26),(R Z5822 u127 127),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z7005 u108 108),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z3519,(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5264 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1194,(R Z6148 u10 10),Z1194,Z1194⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7322 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3835⟩,⟨⟨(R u71 Z318 71),(R Z5513 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1577,(R Z6480 u108 108),Z1577,Z1577⟩,(R u57 Z2944 57),(R Z4374 u93 93)⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z5641,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R Z6747 u10 10) u119 119),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,Z3321,(R Z4813 u93 93)⟩,⟨⟨Z940,(R Z5848 u117 117),Z940,Z940⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7059 u10 10),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3574,(R (R Z5113 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5308 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R Z6218 u75 75) u108 108),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2638 u52 52),(R (R Z7578 u28 28) u88 88),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3879⟩,⟨⟨(R u7 Z335 7),(R Z5536 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6538 u28 28),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,(R u121 Z2961 121),Z4422⟩,⟨⟨(R u7 Z723 7),(R Z5686 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1924,(R (R Z6835 u88 88) u108 108),Z1924,Z1924⟩,Z3373,(R Z4845 u117 117)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5962 u75 75),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2295,(R Z7098 u10 10),Z2295,Z2295⟩,Z3619,(R Z5142 u84 84)⟩⟩,⟨⟨⟨Z162,(R Z5439 u117 117),Z162,Z162⟩,⟨Z1374,(R Z6292 u119 119),Z1374,Z1374⟩,⟨(R u116 Z2706 116),(R (R Z7708 u88 88) u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R Z4121 u84 84)⟩,⟨⟨(R u65 Z431 65),(R (R Z5573 u93 93) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u42 Z1723 42),Z6608,(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4512 u127 127)⟩,⟨⟨(R u1 Z828 1),Z5732,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1997 7),(R Z6893 u10 10),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3451,(R Z4893 u127 127)⟩,⟨⟨Z1077,(R Z6014 u108 108),Z1077,Z1077⟩,⟨(R u126 Z2388 126),(R (R Z7121 u10 10) u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3727,(R Z5181 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5242,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1141 7),(R Z6108 u10 10),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2507,(R (R Z7162 u10 10) u119 119),Z2507,Z2507⟩,Z3784⟩,⟨⟨Z270,Z5492,Z270,Z270⟩,⟨(R Z1472 u30 30),(R Z6434 u108 108),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2839,Z4224⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),Z5625,(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1818,(R Z6732 u10 10),Z1818,Z1818⟩,(R u126 Z3209 126),(R (R Z4754 u84 84) u93 93)⟩,⟨⟨Z897,(R Z5828 u117 117),Z897,Z897⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z7039 u10 10) u75 75),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,Z3545,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5287,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1206 u56 56),(R (R Z6168 u10 10) u119 119),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u116 Z2590 116),(R Z7366 u108 108),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3860⟩,⟨⟨(R u71 Z322 71),(R (R Z5517 u93 93) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z6496 u28 28) u88 88),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R (R u57 Z2948 57) u58 58),(R Z4399 u93 93)⟩,⟨⟨(R Z651 u93 93),(R Z5646 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1885,(R (R Z6754 u28 28) u75 75),Z1885,Z1885⟩,Z3326,(R Z4821 u93 93)⟩,⟨⟨Z956,Z5855,Z956,Z956⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R Z7064 u10 10) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,Z3589,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5419 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1352,Z6240,Z1352,Z1352⟩,⟨(R u116 Z2649 116),(R Z7588 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3883⟩,⟨⟨(R u7 Z340 7),(R Z5559 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1666 1),(R Z6560 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 (R u121 Z2992 121) 126),Z4462⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z5691,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R u104 Z1951 104),(R Z6859 u108 108),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3384,Z4876⟩,⟨⟨Z1038,Z5976,Z1038,Z1038⟩,⟨(R Z2318 u46 46),(R (R Z7103 u10 10) u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3645,(R Z5166 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5447,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1392 u75 75),(R Z6362 u28 28),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2723,(R (R Z7744 u28 28) u108 108),Z2723,Z2723⟩,(R (R Z4134 u84 84) u93 93)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z5580 u93 93) u127 127),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1750,(R Z6628 u119 119),Z1750,Z1750⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4644⟩,⟨⟨(R u65 Z845 65),Z5738,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2016 71),(R Z6898 u10 10),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3469,(R Z5058 u84 84)⟩,⟨⟨Z1086,(R Z6028 u119 119),Z1086,Z1086⟩,⟨Z2409,(R (R Z7129 u10 10) u28 28),Z2409,Z2409⟩,Z3737,(R (R Z5188 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5251,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1148 7),(R Z6120 u10 10),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2518 57),(R (R Z7204 u75 75) u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3803⟩,⟨⟨Z296,(R Z5498 u127 127),Z296,Z296⟩,⟨Z1554,(R Z6448 u119 119),Z1554,Z1554⟩,(R Z2848 u56 56),Z4248⟩,⟨⟨Z599,Z5630,Z599,Z599⟩,⟨Z1833,(R (R Z6737 u10 10) u88 88),Z1833,Z1833⟩,(R Z3232 u64 64),(R (R Z4764 u84 84) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5834 u117 117) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z7044 u10 10) u75 75),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3550,(R (R Z5101 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5294 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6188 u75 75),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2625,Z7494,Z2625,Z2625⟩,Z3866⟩,⟨⟨(R u71 Z327 71),(R Z5525 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6506 u88 88),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u121 Z2953 121),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5657,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1895,Z6798,Z1895,Z1895⟩,Z3341,Z4830⟩,⟨⟨(R Z966 u84 84),(R Z5862 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u42 Z2255 42),(R (R Z7084 u10 10) u88 88),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3595,(R Z5125 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5426 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1362 u28 28),(R Z6256 u28 28),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z7593 u28 28) u108 108),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R Z3979 u84 84)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5564 u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u65 Z1692 65),Z6580,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3022 57),Z4486⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z5696,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R u104 Z1965 104),(R (R Z6884 u10 10) u75 75),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3390,(R Z4882 u127 127)⟩,⟨⟨Z1047,(R Z5988 u88 88),Z1047,Z1047⟩,⟨Z2336,(R Z7109 u10 10),Z2336,Z2336⟩,Z3663,(R (R Z5171 u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z5452,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1430,(R Z6386 u108 108),Z1430,Z1430⟩,Z2740,(R Z4143 u84 84)⟩,⟨⟨(R Z515 u43 43),Z5587,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1761,(R Z6652 u119 119),Z1761,Z1761⟩,Z3124,Z4666⟩,⟨⟨(R u65 Z853 65),Z5745,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6931 u119 119),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3498,(R Z5062 u84 84)⟩,⟨⟨Z1108,(R Z6036 u75 75),Z1108,Z1108⟩,⟨(R Z2426 u43 43),(R Z7137 u10 10),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3750,Z5216⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22464 ok22464)
