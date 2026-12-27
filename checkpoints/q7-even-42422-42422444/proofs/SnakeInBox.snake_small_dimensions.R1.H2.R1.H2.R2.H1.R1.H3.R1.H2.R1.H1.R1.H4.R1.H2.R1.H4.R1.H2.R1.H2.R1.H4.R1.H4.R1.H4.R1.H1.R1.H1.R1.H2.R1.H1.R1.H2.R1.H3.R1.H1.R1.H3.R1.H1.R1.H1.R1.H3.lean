import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s39828 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 6272640667264605274138) (lf 57349)) (node (lf 2885984291) (lf 126450682773528) (lf 2885984291) (lf 2885984291)) (node (lf 118760746287240) (lf 136347495432250) (lf 118760746287240) (lf 118760746287240)) (node (lf 66527500509225) (lf 1130525565817438282) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 79791760605864921497911300) (lf 100059182333963) (lf 130852622024808) (lf 79791760605864921497911300)) (node (lf 783720904639398026) (lf 8486322014807327686684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 1117019159478976576) (lf 1712209) (lf 1712209)) (node (lf 1126035161941164210) (lf 6125057697579801018376) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5435957257) (lf 126453166161978) (lf 101166881488944) (lf 5435957257)) (node (lf 12416491669) (lf 116553870213160) (lf 12416491669) (lf 12416491669)) (node (lf 66526426882133) (lf 1130511267736879112) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 666609715362562060) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 1117010364661170262) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042054213) (lf 900814490588217388) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967029918) (lf 137999850668070) (lf 14967029918) (lf 14967029918)) (node (lf 3227973) (lf 6493992585651732906004) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597573) (lf 3383707) (lf 972867690203643940) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1035937872303685656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112163810721930) (lf 116555346772026) (lf 112163810721930) (lf 112163810721930)) (node (lf 7315742797) (lf 6272523563778688778248) (lf 7315742797) (lf 7315742797))) (node (node (lf 1269899) (lf 126452897726504) (lf 972867686445547556) (lf 1269899)) (node (lf 90673421238057828838834188) (lf 85769021030428) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107619411) (lf 1117002666804461640) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 8781397851398063046664) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 9328869440) (lf 130854232637510) (lf 1812127763)) (node (lf 828762948696850582) (lf 112157300195368) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8120901657) (lf 1130496974353940492) (lf 8120901657) (lf 8120901657)) (node (lf 3162391) (lf 8191048000041778364428) (lf 3162391) (lf 3162391))) (node (node (lf 711654513434574986) (lf 819740897712504856) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377215173) (lf 1026915280154820652) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 137999715713060) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 936830091722801172) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 109960491499544) (lf 96767761236016) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 1117010363385823256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 918844280247222336) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 7674512142180183867400) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552835717) (lf 94567328989228) (lf 101166210678822) (lf 112711552835717)) (node (lf 401455) (lf 9150620974244193681436) (lf 401455) (lf 401455)) (node (lf 119311307530389) (lf 963886874530332756) (lf 119311307530389) (lf 119311307530389)) (node (lf 893021) (lf 999900281473581064) (lf 893021) (lf 893021))) (node (node (lf 46731190542357) (lf 109960223211592) (lf 1071964470836527172) (lf 46731190542357)) (node (lf 4094124061) (lf 136347495776296) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 137998641971220) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 6494019602851450667020) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230797) (lf 117653515862040) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821732469624815622) (lf 918834384642506806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 129757741858980) (lf 1130500274902138922) (lf 129757741858980) (lf 129757741858980)) (node (lf 3391835) (lf 936836693490270230) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 85771235573788) (lf 107762877792324) (lf 1105927)) (node (lf 57727649128487) (lf 1035913683047612444) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465223) (lf 1035944469373550656) (lf 5436465223) (lf 5436465223)) (node (lf 974965) (lf 6272586614173472079880) (lf 974965) (lf 974965))) (node (node (lf 1695889) (lf 9328656442) (lf 792726997603581994) (lf 1695889)) (node (lf 35737416605737) (lf 100061598367784) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 137999716098084) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 936823496263729160) (lf 3162371) (lf 3162371))) (node (node (lf 47830836387863) (lf 1117004867103031372) (lf 972891875701358672) (lf 47830836387863)) (node (lf 11732417493144888000542) (lf 1116987273641410604) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 6241755165) (lf 137998776467478) (lf 6241755165) (lf 6241755165)) (node (lf 3391789) (lf 936825695286984716) (lf 3391789) (lf 3391789))) (node (node (lf 778271) (lf 100059450884120) (lf 778271) (lf 778271)) (node (lf 44535120437257) (lf 963870381855916086) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941351) (lf 138000521297968) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424615) (lf 936831191234428950) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548869) (lf 3506553) (lf 8191102050933888303130) (lf 548869)) (node (lf 11208532131) (lf 112155286831128) (lf 11208532131) (lf 11208532131)) (node (lf 58829174317131) (lf 109957203165242) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030211084363) (lf 138002668781648) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 79174032212100) (lf 9328607272) (lf 8781397866791225835556) (lf 79174032212100)) (node (lf 1417261) (lf 954848888547131420) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 918844282260521032) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 7453223270889304653832) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 136347495383047) (lf 972874282441424944) (lf 11879456909)) (node (lf 11946721428) (lf 126450682822696) (lf 11946721428) (lf 11946721428)) (node (lf 5973401625) (lf 1130522262853320712) (lf 5973401625) (lf 5973401625)) (node (lf 3293453) (lf 8191020978444014092300) (lf 3293453) (lf 3293453))) (node (node (lf 1261056275853246472) (lf 9329000538) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 97926681079912863791333380) (lf 8412634126500250615852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376071249) (lf 138001863934020) (lf 6376071249) (lf 6376071249)) (node (lf 3227975) (lf 747678908983590932) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 9328607239) (lf 101166211137574) (lf 1597575)) (node (lf 125905692565667) (lf 112156226453528) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928820162635) (lf 1035945568885194810) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315497005) (lf 7453115184498247565320) (lf 7315497005) (lf 7315497005))) (node (node (lf 24740957921293) (lf 136348502523944) (lf 828755801064947750) (lf 24740957921293)) (node (lf 95119232770189) (lf 9150485866255372320796) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134467) (lf 9150620998433449492552) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466164312) (lf 8191120055436793167880) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10134659219) (lf 125353654517824) (lf 114361558171728) (lf 10134659219)) (node (lf 1107986675685179542) (lf 116555346772008) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 136903762043093) (lf 1130514566540247052) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293463) (lf 101165808320524) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 963856087935844376) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 1116987273641803820) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 1130534359360454692) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 7674755343157132083220) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 117657073008664) (lf 107764488863812) (lf 4630683653)) (node (lf 100617059360931) (lf 136347495645208) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724033677) (lf 1035937872303685696) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960177) (lf 720658412878348296) (lf 16040960177) (lf 16040960177))) (node (node (lf 7527046280383705464964) (lf 100064886734902) (lf 972868784883286054) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 900814488306286632) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237781) (lf 9150611997831264501844) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105595) (lf 7674728314962298044424) (lf 2105595) (lf 2105595))) (node (node (lf 10182981044251920580612) (lf 1035937874518523976) (lf 972891874627551302) (lf 10182981044251920580612)) (node (lf 4362559543) (lf 819749696221659180) (lf 4362559543) (lf 4362559543)) (node (lf 12765570287955624935450) (lf 1130525562193559572) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227941) (lf 7969759128750899150860) (lf 3227941) (lf 3227941))) (node (node (lf 121506572181645) (lf 7113867288) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120453701) (lf 1026920777310011446) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1130514568553513002) (lf 1892455) (lf 1892455)) (node (lf 3375457) (lf 6494001593950499291158) (lf 3375457) (lf 3375457)))) (node (node (node (lf 581639) (lf 900805696709787676) (lf 122056528871494) (lf 581639)) (node (lf 57727112224777) (lf 774704901707366428) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 1026938369496236096) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 7674539163777948139528) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 116553870163979) (lf 909828291207708714) (lf 1302663)) (node (lf 11215908654132681310224) (lf 1116992771199516712) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311441748119) (lf 138003608412254) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 8781623031379431981064) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546404981246148614) (lf 1026937272333533268) (lf 1071975465952804952) (lf 84023517546404981246148614)) (node (lf 4765294659) (lf 963864884029161516) (lf 4765294659) (lf 4765294659)) (node (lf 121510263619740) (lf 1130494776270176282) (lf 121510263619740) (lf 121510263619740)) (node (lf 3309873) (lf 693635713455046676) (lf 3309873) (lf 3309873))) (node (node (lf 10671579287) (lf 963870381587218456) (lf 10671579287) (lf 10671579287)) (node (lf 57730333810761) (lf 8486529194683838267446) (lf 57730333810761) (lf 57730333810761)) (node (lf 135255434215590) (lf 138001863196740) (lf 135255434215590) (lf 135255434215590)) (node (lf 3342697) (lf 936831192845123606) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 286739) (lf 3375485) (lf 8781415875692177211418) (lf 286739)) (node (lf 11476983971) (lf 125351036977176) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 112156226453562) (lf 58829979607107) (lf 58829979607107)) (node (lf 58830516477995) (lf 138003608305758) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 109960827576454) (lf 109960223064104) (lf 7969786163542802956324) (lf 109960827576454)) (node (lf 59926672416811) (lf 85769020981276) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027432137) (lf 8412670170690432434248) (lf 14027432137) (lf 14027432137)) (node (lf 8121147447) (lf 6272640657369000624136) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940553) (lf 112159246352448) (lf 1071953475720249392) (lf 14026940553)) (node (lf 3691307031) (lf 954873077803057192) (lf 3691307031) (lf 3691307031)) (node (lf 5973385289) (lf 666609718516678668) (lf 5973385289) (lf 5973385289)) (node (lf 3244303) (lf 7231799293808627335180) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 1117018060974129252) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853827) (lf 954857685043019820) (lf 117111478853827) (lf 117111478853827)) (node (lf 193520355442768) (lf 118757994176600) (lf 193520355442768) (lf 193520355442768)) (node (lf 3457353) (lf 101165002440724) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335443) (lf 100064618266648) (lf 972868789715271718) (lf 1335443)) (node (lf 125905692565637) (lf 116554273030168) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928820162573) (lf 7114276922) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676941) (lf 5534689829625983565832) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 94567328596012) (lf 7969786164642314584102) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 8486421093999130017820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 954875278302806092) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956299961) (lf 7969786148149640167432) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10403111059) (lf 7114063883) (lf 972885277557702724) (lf 10403111059)) (node (lf 4094124075) (lf 1035945568885194792) (lf 4094124075) (lf 4094124075)) (node (lf 119311374647496) (lf 137998105378828) (lf 119311374647496) (lf 119311374647496)) (node (lf 3522841) (lf 936836692819181580) (lf 3522841) (lf 3522841))) (node (node (lf 10478164980977407000588) (lf 1116978477548142616) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7822338331541218279556) (lf 954863182198292534) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304280644) (lf 138001058676774) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490133) (lf 972858890352525332) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 126452897726488) (lf 118759605141592) (lf 11074084997)) (node (lf 1035923583015338118) (lf 136347495776280) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 112156226453568) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906513073) (lf 675614715594063880) (lf 15906513073) (lf 15906513073))) (node (node (lf 385041) (lf 900819990360948790) (lf 8191291208715307974694) (lf 385041)) (node (lf 11879702699) (lf 1026915279751708712) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573217428) (lf 1117010363385856086) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2105565) (lf 972852292208869384) (lf 2105565) (lf 2105565))) (node (node (lf 10537312389) (lf 954875276826345479) (lf 999917870841004102) (lf 10537312389)) (node (lf 532535) (lf 9150404810258172526636) (lf 532535) (lf 532535)) (node (lf 6241869909) (lf 1130493676490096662) (lf 6241869909) (lf 6241869909)) (node (lf 3260711) (lf 792710507210866700) (lf 3260711) (lf 3260711))) (node (node (lf 990878240020267148) (lf 900814488306286616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933703852103) (lf 9150485880549023481910) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808365607) (lf 1130534359763107882) (lf 61029808365607) (lf 61029808365607)) (node (lf 3514795) (lf 7674638250666331865110) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 1026906486007955484) (lf 111061412675658) (lf 1122313)) (node (lf 58826892337187) (lf 8412490002516081475612) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449862223) (lf 125351037190208) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 792721504474628104) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 9060433978) (lf 882798992432857130) (lf 1695903)) (node (lf 1499315) (lf 117653516009512) (lf 1499315) (lf 1499315)) (node (lf 1108007568621101266) (lf 1130485978969063432) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3514795) (lf 5682263784414951669772) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145171) (lf 1117009264881107028) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161584323) (lf 94565114052652) (lf 14161584323) (lf 14161584323)) (node (lf 6376087583) (lf 1130511268944838682) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 882793497827508244) (lf 3350935) (lf 3350935))) (node (node (lf 88521290514576) (lf 100062672109592) (lf 88521290514576) (lf 88521290514576)) (node (lf 99135754527523827993837576) (lf 109955995140154) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731273498697) (lf 1130534361507938372) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457387) (lf 765699907918315546) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 747687708834709540) (lf 1106053)) (node (lf 15235113123) (lf 918844280247222296) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 963886874261880890) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355929156955920744490) (lf 5534653800828964536328) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 221195) (lf 116557292929064) (lf 972867685371658276) (lf 221195)) (node (lf 59926403964941) (lf 954848888547180572) (lf 59926403964941) (lf 59926403964941)) (node (lf 941365585509941392) (lf 8412679177889687191624) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986667575) (lf 7453232278088559411208) (lf 7986667575) (lf 7986667575))) (node (node (lf 7674638256168252833928) (lf 117656804573248) (lf 107764488405060) (lf 7674638256168252833928)) (node (lf 101717107859607) (lf 1117002666804314152) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 87970326421516) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178773) (lf 6125012663782550487052) (lf 3178773) (lf 3178773))) (node (node (lf 85232590831888008332066826) (lf 1117019160754192486) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182403) (lf 8412679162496524402732) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 1130494776941264932) (lf 7181475939) (lf 7181475939)) (node (lf 3293515) (lf 882786895523250196) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1089541) (lf 9328607256) (lf 909820593955225642) (lf 1089541)) (node (lf 56627600613411) (lf 1117009263874179096) (lf 56627600613411) (lf 56627600613411)) (node (lf 114912724082885) (lf 1117018059967332410) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960551) (lf 6493920521460625080328) (lf 7449960551) (lf 7449960551))) (node (node (lf 95117487743109) (lf 918828891312324652) (lf 909828290939273254) (lf 95117487743109)) (node (lf 1062946280693858444) (lf 954848890023739420) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762974708232082422267924) (lf 1026932872340865100) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140754200477880) (lf 101164197134344) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14161240211) (lf 136348770959424) (lf 936856481612562500) (lf 14161240211)) (node (lf 3959775259) (lf 1035953265466703912) (lf 3959775259) (lf 3959775259)) (node (lf 136354006204616) (lf 137999447916564) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277083) (lf 738667311682322444) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397525) (lf 4295295000) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670172896167501956) (lf 1035927976698921014) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076773038304034852) (lf 999890384593862694) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3490135) (lf 8191048005539336503318) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 85770966990876) (lf 107762877513796) (lf 13221601413)) (node (lf 26940786663461) (lf 85766202261532) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854107422429315212) (lf 1117004865827602496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130857723101360) (lf 8191029983444245594120) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1187979) (lf 1035927979182309430) (lf 972868785957175334) (lf 1187979)) (node (lf 16040452267) (lf 100059450884136) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 137997837049864) (lf 1761367) (lf 1761367)) (node (lf 974943) (lf 7969903241739952013320) (lf 974943) (lf 974943))) (node (node (lf 954848892909928580) (lf 1026932874555457612) (lf 130849266532422) (lf 954848892909928580)) (node (lf 483383) (lf 954857684640153644) (lf 483383) (lf 483383)) (node (lf 761933) (lf 137998776188950) (lf 761933) (lf 761933)) (node (lf 3195179) (lf 909804095509413900) (lf 3195179) (lf 3195179))) (node (node (lf 253979) (lf 94564040146968) (lf 253979) (lf 253979)) (node (lf 48933166964745) (lf 8486421108292781178934) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118798918) (lf 1130517867491098672) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424613) (lf 999900282413105174) (lf 3424613) (lf 3424613)))) (node (node (node (lf 40134926016521) (lf 1116978478555529244) (lf 999917875270238296) (lf 40134926016521)) (node (lf 90067113590792198824411146) (lf 819740898383806492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 1035953265466703936) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 936836692550746120) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 125351036928011) (lf 8191327239711350259754) (lf 1140957193)) (node (lf 12282388627) (lf 7114014760) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568621101206) (lf 1130494775062216712) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3227913) (lf 6272559594774731063308) (lf 3227913) (lf 3227913))) (node (node (lf 963870385950048390) (lf 1026938371845161046) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1017928978064244931) (lf 7896107278036934131756) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6376087639) (lf 1130525562596212762) (lf 6376087639) (lf 6376087639)) (node (lf 3522881) (lf 972865490375082004) (lf 3522881) (lf 3522881))) (node (node (lf 10805821584) (lf 116553870163992) (lf 10805821584) (lf 10805821584)) (node (lf 119311039013001) (lf 6040322106) (lf 119311039013001) (lf 119311039013001)) (node (lf 57731273269289) (lf 16845176902) (lf 57731273269289) (lf 57731273269289)) (node (lf 3482023) (lf 909815095994433562) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 828753601236353050) (lf 90117)) (node (lf 2886000675) (lf 7114014744) (lf 2886000675) (lf 2886000675)) (node (lf 118761216090248) (lf 918844280247222330) (lf 118761216090248) (lf 118761216090248)) (node (lf 13282196222757368004680) (lf 138002266128458) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 79791760605869319544422404) (lf 100064886702120) (lf 6494001601647080685604) (lf 79791760605869319544422404)) (node (lf 95669055742090) (lf 85766202408988) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465229) (lf 136347495776320) (lf 5436465229) (lf 5436465229)) (node (lf 991349) (lf 6272631650169745866760) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 7114014727) (lf 972878686393663536) (lf 5436219409)) (node (lf 12349489316) (lf 117653516058664) (lf 12349489316) (lf 12349489316)) (node (lf 48934106603545) (lf 137997836664840) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 7453151215494289850380) (lf 3195149) (lf 3195149))) (node (node (lf 48929945329673) (lf 125353654517850) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042086981) (lf 9150485875051465343020) (lf 55531042086981) (lf 55531042086981)) (node (lf 14966964382) (lf 138000119103530) (lf 14966964382) (lf 14966964382)) (node (lf 3342661) (lf 6494001592850987663380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138823) (lf 3408255) (lf 999889287967916068) (lf 1138823)) (node (lf 10773348921001831055364) (lf 1117002666804314136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113263322349706) (lf 1117009263874179130) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315742765) (lf 6493884492663606050824) (lf 7315742765) (lf 7315742765))) (node (node (lf 1400971) (lf 126453166161960) (lf 8781623046772594769956) (lf 1400971)) (node (lf 90673421238059478307602444) (lf 1116978477548437532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430150867) (lf 8486529204579442917448) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 6494019600652427411464) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 125351036977159) (lf 972888582535184458) (lf 5570224147)) (node (lf 1107986675685277862) (lf 1117004865827602472) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526426767385) (lf 1130500272888872972) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211543) (lf 8781343810401557757964) (lf 3211543) (lf 3211543))) (node (node (lf 86871888846986) (lf 85765799510040) (lf 86871888846986) (lf 86871888846986)) (node (lf 117111478853765) (lf 9150611975841031946284) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 1130514568150859812) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 972858889278636052) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 112159514787864) (lf 936845490254381104) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 125351037190168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871693) (lf 954873077803057216) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911023) (lf 7969660047360073564168) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552966797) (lf 1116987274916986924) (lf 1071957877524906022) (lf 112711552966797)) (node (lf 7449485359) (lf 819749693805658152) (lf 7449485359) (lf 7449485359)) (node (lf 121510330785941) (lf 9150548947436481200212) (lf 121510330785941) (lf 121510330785941)) (node (lf 892989) (lf 101164197412872) (lf 892989) (lf 892989))) (node (node (lf 46730922074117) (lf 109960491647048) (lf 972888576092618822) (lf 46730922074117)) (node (lf 4362575917) (lf 819749694074175532) (lf 4362575917) (lf 4362575917)) (node (lf 50033349713947) (lf 1130514567077117972) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522845) (lf 828755799320117260) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 6040125464) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768226848774) (lf 954863182198341686) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 125909249589412) (lf 138001058709546) (lf 125909249589412) (lf 125909249589412)) (node (lf 3440987) (lf 972865490509299734) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 85766202163211) (lf 111061412429894) (lf 73735)) (node (lf 57727112241161) (lf 85769020833820) (lf 57727112241161) (lf 57727112241161)) (node (lf 6376005711) (lf 116555346772032) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 6493947543058389352456) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 109960223064122) (lf 7453277332776530870314) (lf 1302667)) (node (lf 35737416572945) (lf 1026920777309929512) (lf 35737416572945) (lf 35737416572945)) (node (lf 103367511432038939215151174) (lf 138000118751274) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 8781587002582412951560) (lf 3187075) (lf 3187075))) (node (node (lf 47832447000599) (lf 963886877550231636) (lf 999913473465630800) (lf 47832447000599)) (node (lf 4362575921) (lf 900814488306450476) (lf 4362575921) (lf 4362575921)) (node (lf 14832804045) (lf 1130534358420930582) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 972854492306014220) (lf 3457325) (lf 3457325))) (node (node (lf 10805829787) (lf 100059853537304) (lf 10805829787) (lf 10805829787)) (node (lf 57730333745221) (lf 8412679167994082541622) (lf 57730333745221) (lf 57730333745221)) (node (lf 135255904018658) (lf 1130534360165761072) (lf 135255904018658) (lf 135255904018658)) (node (lf 3457383) (lf 972859988790263830) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155659) (lf 3539321) (lf 6494019610548032061466) (lf 155659)) (node (lf 11476967587) (lf 116553870213144) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 1026930672914726970) (lf 50032947060803) (lf 50032947060803)) (node (lf 59930564976683) (lf 1130534362313244752) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 900799099506311300) (lf 9060220968) (lf 7969759141945038684196) (lf 900799099506311300)) (node (lf 26941055131685) (lf 963856087936090140) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396576851988690042896) (lf 9150503904843137646664) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 991351) (lf 7674584199774221926408) (lf 991351) (lf 991351))) (node (node (lf 14026940557) (lf 136347495383051) (lf 7969930285327948841008) (lf 14026940557)) (node (lf 12349374612) (lf 7114063912) (lf 12349374612) (lf 12349374612)) (node (lf 66526426882121) (lf 1130525561388253192) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 666609717644263436) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 136348770959450) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 8486421102795223040044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585318752055656528) (lf 16845635654) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3260743) (lf 6494019607249497178132) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204363) (lf 85771235328024) (lf 882796797167697958) (lf 1204363)) (node (lf 15369281699) (lf 112157300195352) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921869) (lf 1117010363385823290) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 7674476113383164837896) (lf 1941733) (lf 1941733))) (node (node (lf 42333143965709) (lf 136348770959400) (lf 7453250308979743342630) (lf 42333143965709)) (node (lf 97318390243469) (lf 7822338307344378200092) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1117002666804592712) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264583272) (lf 765686710423339016) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10403094675) (lf 126452897726528) (lf 118759604682840) (lf 10403094675)) (node (lf 1107986125593821334) (lf 1117009263874179112) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136903762043081) (lf 1130517865075179532) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326231) (lf 882793497290637324) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 85767946993688) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 100059853570102) (lf 125907840311429) (lf 125907840311429)) (node (lf 1035953273856082082) (lf 1130496976098770982) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391829) (lf 909808495569223700) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 9328869400) (lf 12349341766) (lf 4630814725)) (node (lf 127005875298467) (lf 1035953265466703896) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301325) (lf 109958276907072) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248936145) (lf 6272568599774962565128) (lf 17248936145) (lf 17248936145))) (node (node (lf 7527046286980976582794) (lf 100059853537291) (lf 999890383050162214) (lf 7527046286980976582794)) (node (lf 385063) (lf 918828887084204072) (lf 385063) (lf 385063)) (node (lf 119311307415701) (lf 1026938369496268886) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056429) (lf 7969876220142187741192) (lf 2056429) (lf 2056429))) (node (node (lf 10537312403) (lf 1035937874786959432) (lf 999913472794427462) (lf 10537312403)) (node (lf 4362559535) (lf 8412535047308448284716) (lf 4362559535) (lf 4362559535)) (node (lf 12765561280206010400794) (lf 1130534358286712852) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162407) (lf 8191120057635816423436) (lf 3162407) (lf 3162407))) (node (node (lf 720662262378037388) (lf 136347495235608) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933166964805) (lf 1035927976698970166) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616135) (lf 1130517867088445482) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408225) (lf 828753600967917590) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122439) (lf 918820095219302428) (lf 10738270278) (lf 1122439)) (node (lf 57727649128457) (lf 774704902110019612) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731147) (lf 1035945568885194816) (lf 7449731147) (lf 7449731147)) (node (lf 13651122103079349665842) (lf 693629116385280008) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1433735) (lf 116557561364538) (lf 972878685991010346) (lf 1433735)) (node (lf 11879702701) (lf 4295442472) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881943) (lf 138004682154094) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293443) (lf 999873891047030792) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279848181766) (lf 1026937272601968724) (lf 1071978764487688286) (lf 84023517546408279848181766)) (node (lf 5033730115) (lf 94564040310828) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 1130496975293464602) (lf 1826911) (lf 1826911)) (node (lf 3326257) (lf 747685509006147604) (lf 3326257) (lf 3326257))) (node (node (lf 14966579355) (lf 100061598367768) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 1026920777712959542) (lf 48933703852041) (lf 48933703852041)) (node (lf 135255904018598) (lf 1130514570298343492) (lf 135255904018598) (lf 135255904018598)) (node (lf 3359083) (lf 972859989864153110) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3391869) (lf 909828290133966874) (lf 548883)) (node (lf 12013854883) (lf 126450682822680) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 1026932871938015290) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164705535475786) (lf 1130534363252768862) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 109960827576452) (lf 109960491499560) (lf 792723701350400036) (lf 109960827576452)) (node (lf 33538124898341) (lf 1116978477548388380) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724066449) (lf 8486457146985404858440) (lf 114912724066449) (lf 114912724066449)) (node (lf 974951) (lf 6494001586253917896712) (lf 974951) (lf 974951))) (node (node (lf 11879587985) (lf 116557292929088) (lf 107764488126532) (lf 11879587985)) (node (lf 7986405415) (lf 963880277192015912) (lf 7986405415) (lf 7986405415)) (node (lf 8120901717) (lf 1130484879725854732) (lf 8120901717) (lf 8120901717)) (node (lf 3260687) (lf 7453160222693544607756) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 1117018061242564708) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907571876035) (lf 954857686116761644) (lf 125907571876035) (lf 125907571876035)) (node (lf 193520221225040) (lf 138003608764510) (lf 193520221225040) (lf 193520221225040)) (node (lf 3162443) (lf 972878684514615316) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 100064886702104) (lf 999890387479543846) (lf 1597587)) (node (lf 15369281669) (lf 1026937269984591896) (lf 15369281669) (lf 15369281669)) (node (lf 59928551661581) (lf 136347495645242) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676909) (lf 5682263782215928414216) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 94562295316491) (lf 792724800862027814) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 918820093004709916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 9150539935839179931724) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775325369) (lf 792708308187611144) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013723795) (lf 9329000512) (lf 107759119417412) (lf 12013723795)) (node (lf 4094124059) (lf 1117010363385823272) (lf 4094124059) (lf 4094124059)) (node (lf 136354006221012) (lf 1130534357749841932) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162395) (lf 972865489838211084) (lf 3162395) (lf 3162395))) (node (node (lf 10478164998020038606868) (lf 94560953106456) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8412634141899923931268) (lf 963870381587251254) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 137999849930790) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3539285) (lf 999880488116797460) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221568645) (lf 9329000472) (lf 122058140024926) (lf 13221568645)) (node (lf 1035927981061849222) (lf 774704900767809564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8117504253868195217548) (lf 1026932871938015296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248690353) (lf 7453160220494521352200) (lf 17248690353) (lf 17248690353))) (node (node (lf 647185) (lf 954863185621057590) (lf 936839988938145830) (lf 647185)) (node (lf 11879702695) (lf 1035922479140667432) (lf 11879702695) (lf 11879702695)) (node (lf 972894631594852500) (lf 1035953265466703962) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1941725) (lf 999873890375745544) (lf 1941725) (lf 1941725))) (node (node (lf 117108525670533) (lf 954875280517398604) (lf 118754235842630) (lf 117108525670533)) (node (lf 532527) (lf 94562295431212) (lf 532527) (lf 532527)) (node (lf 6241869901) (lf 1130494776001740822) (lf 6241869901) (lf 6241869901)) (node (lf 3309863) (lf 909828289194442764) (lf 3309863) (lf 3309863))) (node (node (lf 990879889489035404) (lf 918828887084204056) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57729796874311) (lf 7822338321638029361206) (lf 57729796874311) (lf 57729796874311)) (node (lf 56631493189671) (lf 1130511270421233712) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539297) (lf 792716004769005590) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40133852209157) (lf 1026906486276390940) (lf 972891879459455056) (lf 40133852209157)) (node (lf 58827831877675) (lf 8486276978811053899804) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 126450683035712) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 101165808287752) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 6040272907) (lf 972870983906541610) (lf 1695919)) (node (lf 1466531) (lf 6040272936) (lf 1466531) (lf 1466531)) (node (lf 999917878962176150) (lf 1130488177992351752) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3383707) (lf 720657313635139596) (lf 3383707) (lf 3383707))) (node (node (lf 118209782210711) (lf 1117009265149542484) (lf 118209782210711) (lf 118209782210711)) (node (lf 15235326147) (lf 1116987273641459756) (lf 15235326147) (lf 15235326147)) (node (lf 778327) (lf 137999044624410) (lf 778327) (lf 778327)) (node (lf 3408193) (lf 87970862907412) (lf 3408193) (lf 3408193))) (node (node (lf 88521290514576) (lf 4295442456) (lf 88521290514576) (lf 88521290514576)) (node (lf 119311039013061) (lf 112155286831162) (lf 119311039013061) (lf 119311039013061)) (node (lf 57731273498665) (lf 138002265882694) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211631) (lf 101165808435226) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 792723705108496420) (lf 1138821)) (node (lf 1351717) (lf 954873077803057176) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 116554273030202) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355938164155175485482) (lf 5682227753418909384712) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 352267) (lf 117656804573224) (lf 7969930278730879074340) (lf 352267)) (node (lf 26941055082509) (lf 963856087936139292) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 9150548940839411433544) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 7674593206973476683784) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 117653516058635) (lf 114361557975110) (lf 1204243)) (node (lf 135802102669479) (lf 954875276826345512) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865689) (lf 137999447851020) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195157) (lf 6272586616372495335436) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897477251082) (lf 136348770959466) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747322053) (lf 9150548925446248644652) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778806339) (lf 1130496975964553252) (lf 6778806339) (lf 6778806339)) (node (lf 3342667) (lf 7453367392674450538516) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 9060220952) (lf 936842191719497770) (lf 872488965)) (node (lf 30239724216359) (lf 117653784674328) (lf 30239724216359) (lf 30239724216359)) (node (lf 121510062301387) (lf 126450951569466) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449960527) (lf 828743704423596040) (lf 7449960527) (lf 7449960527))) (node (node (lf 95118293082253) (lf 954857688331354156) (lf 936849888703545382) (lf 95118293082253)) (node (lf 1433647) (lf 963856088204754972) (lf 1433647) (lf 1433647)) (node (lf 102762974726246480931749908) (lf 9150611993433217990732) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153058410315055288) (lf 909828288926007304) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7748434236364146507923) (lf 954873081225707592) (lf 8191327254005001420868) (lf 7748434236364146507923)) (node (lf 11584825526706189451290) (lf 125351439925288) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52233044189259) (lf 1130494775867523092) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293467) (lf 828753600296828940) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397517) (lf 109955994943512) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687899719) (lf 100062672142390) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909316706469) (lf 1130525563401519142) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178841) (lf 747685509140365334) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074183301) (lf 85771235426332) (lf 936856485370658884) (lf 11074183301)) (node (lf 22542605918217) (lf 900805692213231644) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898083468) (lf 963886874261880896) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153052362329948336) (lf 675614717875765256) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1187975) (lf 100064887128118) (lf 999890383721447462) (lf 1187975)) (node (lf 16040452263) (lf 100059853537320) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 137998105485324) (lf 52232775721031) (lf 52232775721031)) (node (lf 909407) (lf 909801898499457032) (lf 909407) (lf 909407))) (node (node (lf 1237015) (lf 1035940073541779532) (lf 8191327257303536304202) (lf 1237015)) (node (lf 483375) (lf 94564040261676) (lf 483375) (lf 483375)) (node (lf 761885) (lf 1130514567211335702) (lf 761885) (lf 761885)) (node (lf 3244331) (lf 972854491232124940) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 1026915279751708696) (lf 6375596059) (lf 6375596059)) (node (lf 57729259986953) (lf 7896161326730020814902) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118798886) (lf 972874284387729456) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457381) (lf 101165136936982) (lf 3457381) (lf 3457381)))) (node (node (node (lf 40134926082057) (lf 1116978478823964700) (lf 118757994070104) (lf 40134926082057)) (node (lf 90068884478223274941366282) (lf 7822239228152575868956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 125351439925312) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 972865489569775624) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 125353654517818) (lf 972870984980430890) (lf 3288473613)) (node (lf 12416606373) (lf 136347495383080) (lf 12416606373) (lf 12416606373)) (node (lf 1108007568553951382) (lf 1130496974085505032) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260681) (lf 6493920523659648335884) (lf 3260681) (lf 3260681))) (node (node (lf 963870386419851398) (lf 1035945571099918422) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1613893) (lf 900814489514475564) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 137999044902938) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 999887088139354132) (lf 3547567) (lf 3547567))) (node (node (lf 10805805200) (lf 117653516009496) (lf 10805805200) (lf 10805805200)) (node (lf 118761216090308) (lf 125351036977210) (lf 118761216090308) (lf 118761216090308)) (node (lf 66527500738633) (lf 138004682096710) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359091) (lf 936836693758705690) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 747682205236772890) (lf 155653)) (node (lf 3422904355) (lf 136347495383064) (lf 3422904355) (lf 3422904355)) (node (lf 972891882211803272) (lf 954873077803057210) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13282128667113555558440) (lf 1130534361910591562) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79791760605869320014209030) (lf 9060171816) (lf 828753601907441700) (lf 79791760605869320014209030)) (node (lf 94569476931722) (lf 900805692213379100) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436448841) (lf 7822338331533634011208) (lf 5436448841) (lf 5436448841)) (node (lf 958565) (lf 6493992579054663139336) (lf 958565) (lf 958565))) (node (node (lf 9731940489) (lf 7114014731) (lf 101166881767472) (lf 9731940489)) (node (lf 12349489300) (lf 6040322088) (lf 12349489300) (lf 12349489300)) (node (lf 5973401673) (lf 1130514566271811592) (lf 5973401673) (lf 5973401673)) (node (lf 3244301) (lf 7674512144379207122956) (lf 3244301) (lf 3244301))) (node (node (lf 1261056275853262868) (lf 126452897726554) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 55531042021381) (lf 7822338316140471222316) (lf 55531042021381) (lf 55531042021381)) (node (lf 122609909481630) (lf 138000521756720) (lf 122609909481630) (lf 122609909481630)) (node (lf 3162439) (lf 828753600833699860) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 3441023) (lf 90170691747876) (lf 1204359)) (node (lf 10773348923201055662084) (lf 954875276826345496) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1679437) (lf 117653784674362) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 828739306377019400) (lf 7315693645) (lf 7315693645))) (node (node (lf 1663115) (lf 9329000488) (lf 1071946878650482724) (lf 1663115)) (node (lf 97318390292645) (lf 7527172387765978988572) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 1026930673317609544) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 828755799051681800) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422773267) (lf 125353386082368) (lf 111063023288394) (lf 3422773267)) (node (lf 1107986675685277846) (lf 1026937269984591912) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 103972048106303450790821912) (lf 1130511268005314572) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3227927) (lf 747685508469276684) (lf 3227927) (lf 3227927))) (node (node (lf 85772310036618) (lf 85766202163224) (lf 85772310036618) (lf 85772310036618)) (node (lf 125907571875973) (lf 1035922479409578028) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 1130517866685792292) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 81370840350740) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483134469) (lf 116557292929048) (lf 972874287273410608) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 126450683035672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301381) (lf 963880277192015936) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407076245678) (lf 666607518621007880) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 100064618299446) (lf 909818389160575014) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 94561892663336) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1117009263874228308) (lf 117112149942421) (lf 117112149942421)) (node (lf 761917) (lf 882780298453483528) (lf 761917) (lf 761917))) (node (node (lf 10182728842672787832836) (lf 1026930675263766600) (lf 111057654333510) (lf 10182728842672787832836)) (node (lf 4362575901) (lf 819749694476828716) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955625001034) (lf 1130517865612050452) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178789) (lf 765688907164893196) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682645) (lf 125351036780568) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768159698950) (lf 963870381587300406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062975421309026468) (lf 1130511270018580522) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539291) (lf 999887088273571862) (lf 3539291) (lf 3539291)))) (node (node (node (lf 188423) (lf 85771235622940) (lf 114359947362374) (lf 188423)) (node (lf 26940786647049) (lf 1116978477548240924) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 1117009263874179136) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 828747002958528520) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 109960491499578) (lf 7969786166841337839658) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 1035927976698888232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151126) (lf 16845283398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 8191327221019652587528) (lf 3195139) (lf 3195139))) (node (node (lf 84022336846697872777953286) (lf 116554273030155) (lf 1071971067906293840) (lf 84022336846697872777953286)) (node (lf 175926223011888) (lf 918828887084367916) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832803997) (lf 137999447965722) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 999876090070286348) (lf 3178801) (lf 3178801))) (node (node (lf 10805829783) (lf 918834384642424856) (lf 10805829783) (lf 10805829783)) (node (lf 48933166948361) (lf 1026920777310224438) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720846502) (lf 138003608961118) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3228009) (lf 7674755344256643710998) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286731) (lf 3187075) (lf 828755800259641370) (lf 286731)) (node (lf 12013838499) (lf 117653516058648) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 109958276907066) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076801099) (lf 1130525566756962392) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 900799099506311300) (lf 4295294987) (lf 765702103586127908) (lf 900799099506311300)) (node (lf 33538393350187) (lf 85767947239452) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448525) (lf 7896161336625625464904) (lf 14027448525) (lf 14027448525)) (node (lf 8121147495) (lf 738665112659066888) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715081) (lf 136348770959418) (lf 8191327243009885143088) (lf 10805715081)) (node (lf 1499191) (lf 136347495432232) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 137997836943368) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162383) (lf 8781316788803793485836) (lf 3162383) (lf 3162383))) (node (node (lf 50029859676187) (lf 1035953267681312868) (lf 50029859676187) (lf 50029859676187)) (node (lf 97926681115943860034904068) (lf 918828889097732140) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 193520355475544) (lf 138002266587210) (lf 193520355475544) (lf 193520355475544)) (node (lf 3293511) (lf 7674638249566820237332) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 9060024344) (lf 91270203097126) (lf 1335435)) (node (lf 11611185285) (lf 1117004865827602456) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 125351037190202) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941709) (lf 7969624018563054534664) (lf 1941709) (lf 1941709))) (node (node (lf 42333143932933) (lf 94561892663303) (lf 8191120071929467584550) (lf 42333143932933)) (node (lf 130304007577741) (lf 918820091930968092) (lf 130304007577741) (lf 130304007577741)) (node (lf 963886882651390098) (lf 954875277229064268) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1693419988264583256) (lf 828759097586614280) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013707411) (lf 126450682822667) (lf 130854232637544) (lf 12013707411)) (node (lf 16711622839) (lf 117653784674344) (lf 16711622839) (lf 16711622839)) (node (lf 136903762026697) (lf 999876090942701580) (lf 136903762026697) (lf 136903762026697)) (node (lf 3424537) (lf 87970326036492) (lf 3424537) (lf 3424537))) (node (node (lf 51129237069837) (lf 1026906483658555416) (lf 51129237069837) (lf 51129237069837)) (node (lf 125908377182341) (lf 900819985864540214) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 1130500274633703462) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 7969930269934786052116) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 125353386082328) (lf 111063023747146) (lf 9463472261)) (node (lf 127005875364007) (lf 1117018059967332376) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323533) (lf 1117002666804314176) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248936113) (lf 828744803935240200) (lf 17248936113) (lf 17248936113))) (node (node (lf 7527046286980775231620) (lf 100064886784054) (lf 8781559997477323096102) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 954857684640038952) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 1035945568885227606) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056413) (lf 882780300735184904) (lf 2056413) (lf 2056413))) (node (node (lf 117108525670547) (lf 109960223342664) (lf 114356189265990) (lf 117108525670547)) (node (lf 4362559519) (lf 8486322023603420708908) (lf 4362559519) (lf 4362559519)) (node (lf 1810525) (lf 1130488178931875862) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 765688909446594572) (lf 3211559) (lf 3211559))) (node (node (lf 990879889489084564) (lf 94561892663320) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259987013) (lf 100062672191542) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616103) (lf 1130525563669954602) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440993) (lf 747680008495218710) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1237127) (lf 954848892238331932) (lf 936859783905542218) (lf 1237127)) (node (lf 10920940892388331929636) (lf 7379472334386467536924) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989319) (lf 117654858416192) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 738678308946083848) (lf 2056439) (lf 2056439))) (node (node (lf 1695879) (lf 117653516009483) (lf 101166479114282) (lf 1695879)) (node (lf 11879686289) (lf 109955995090984) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 1130480481410842632) (lf 135804250415255) (lf 135804250415255)) (node (lf 3318163) (lf 1071931485487693832) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 1035944471588290644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 1026915279751872556) (lf 5033746499) (lf 5033746499)) (node (lf 6376087639) (lf 1130500273828397082) (lf 6376087639) (lf 6376087639)) (node (lf 3391803) (lf 765699907515662356) (lf 3391803) (lf 3391803))) (node (node (lf 14966579351) (lf 1026920777309929496) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874249) (lf 9150611981338590085174) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720846502) (lf 999906877268279364) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391851) (lf 999881587628425238) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 101165405372442) (lf 548899)) (node (lf 15235080355) (lf 7114063896) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 112157300195386) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164705535475754) (lf 138004682096744) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1138699) (lf 112159246352424) (lf 8781442902787499622436) (lf 1138699)) (node (lf 24741897609229) (lf 900805692213428252) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 954873079279550536) (lf 14027432081) (lf 14027432081)) (node (lf 974935) (lf 828753600028393480) (lf 974935) (lf 974935))) (node (node (lf 14027071633) (lf 116553870213131) (lf 936856486981271620) (lf 14027071633)) (node (lf 101717107957927) (lf 1026930672914726952) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385241) (lf 1130485979237498892) (lf 5973385241) (lf 5973385241)) (node (lf 3293455) (lf 7674521151578461880332) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 126453166194790) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747289283) (lf 9150539918246993887276) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 16845635688) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 999900282278887444) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 9060171800) (lf 91270203375654) (lf 1597603)) (node (lf 1026915284114751620) (lf 1035944469373550616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 1035953265466703930) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906480301) (lf 720657313366704136) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 900814492534374444) (lf 882806693175001126) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 9150503880653881835548) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632900) (lf 112157300310092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956054201) (lf 8781442887394336833544) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161207443) (lf 136348502523968) (lf 909834883848290372) (lf 14161207443)) (node (lf 3959840811) (lf 125351037190184) (lf 3959840811) (lf 3959840811)) (node (lf 1117012018962530504) (lf 1130485979774369812) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195163) (lf 87970326315020) (lf 3195163) (lf 3195163))) (node (node (lf 10478164998020038606860) (lf 100059182333976) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412670170696942895236) (lf 100061598400566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678058756990325784612) (lf 1130514568285077542) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359063) (lf 720660612841160726) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 136348502523928) (lf 12349341800) (lf 10000375941)) (node (lf 1035927981531652230) (lf 819740897712603164) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707800064226900869260) (lf 1035940071326974016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140753462198480) (lf 7674521149379438624776) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 647199) (lf 100064886997046) (lf 8781587019075087368230) (lf 647199)) (node (lf 16040468655) (lf 94565113888808) (lf 16040468655) (lf 16040468655)) (node (lf 990909030104334484) (lf 9150621013826612281444) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754267504860) (lf 74773770584072) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 14295474325) (lf 112156226453515) (lf 122052770775110) (lf 14295474325)) (node (lf 532511) (lf 900814488306401324) (lf 532511) (lf 532511)) (node (lf 6241869853) (lf 1130496975025029142) (lf 6241869853) (lf 6241869853)) (node (lf 3326247) (lf 972878683977744396) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 954857684640038936) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 7896125297933001785398) (lf 44535120453641) (lf 44535120453641)) (node (lf 65428391780391) (lf 138000521019440) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375461) (lf 101165136658454) (lf 3375461) (lf 3375461)))) (node (node (node (lf 22541666230281) (lf 1035913685262712860) (lf 114359947558992) (lf 22541666230281)) (node (lf 58827831894059) (lf 9150359765465805717532) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966989007) (lf 7114276928) (lf 14966989007) (lf 14966989007)) (node (lf 2056419) (lf 882793497022201864) (lf 2056419) (lf 2056419))) (node (node (lf 7600842271574581133446) (lf 9328869434) (lf 93465468256298) (lf 7600842271574581133446)) (node (lf 1466515) (lf 125351036928040) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571222) (lf 137999447818248) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178761) (lf 6051198665889813790732) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 117656804606038) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161633475) (lf 7527172396562072010796) (lf 14161633475) (lf 14161633475)) (node (lf 778319) (lf 1130514567479771162) (lf 778319) (lf 778319)) (node (lf 3440961) (lf 909815095591780372) (lf 3440961) (lf 3440961))) (node (node (lf 10805821596) (lf 109955995090968) (lf 10805821596) (lf 10805821596)) (node (lf 114912455598217) (lf 116553870213178) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500755017) (lf 138002668585030) (lf 66527500755017) (lf 66527500755017)) (node (lf 3285391) (lf 882793498230161434) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 90170691469348) (lf 1204357)) (node (lf 55528357437477) (lf 963880277192015896) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 1026937269984591930) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941613) (lf 720652915320127496) (lf 1941613) (lf 1941613))) (node (node (lf 614411) (lf 9328869416) (lf 936838889426518052) (lf 614411)) (node (lf 59926672416805) (lf 85767947288604) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 1035937872303833160) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 7969741112153366380552) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 9060433984) (lf 118759604551750) (lf 1543675923)) (node (lf 135802102669463) (lf 1026932871938015272) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901705) (lf 1130493675819008012) (lf 8120901705) (lf 8120901705)) (node (lf 3227925) (lf 828747003226963980) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 85764591550488) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840344261) (lf 94565114265644) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778806307) (lf 1130500274499485732) (lf 6778806307) (lf 6778806307)) (node (lf 3375437) (lf 7674728321559367811092) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409359877) (lf 4295163915) (lf 972870988738527274) (lf 1409359877)) (node (lf 56628540153895) (lf 1026938369496236056) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323595) (lf 1117019159478976570) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449927759) (lf 666607516339306504) (lf 7449927759) (lf 7449927759))) (node (node (lf 112710479126669) (lf 94564040146955) (lf 972878685722574886) (lf 112710479126669)) (node (lf 3288719403) (lf 1116978477548650524) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400518164) (lf 1035940071595622476) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905708208312) (lf 936849886690279432) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1220629) (lf 963880280480464968) (lf 972885278631592004) (lf 1220629)) (node (lf 4362575931) (lf 1117018059967332392) (lf 4362575931) (lf 4362575931)) (node (lf 51133398212635) (lf 1130496974890811412) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375389) (lf 7453232280287582666764) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682651) (lf 112155286634520) (lf 121506840682651) (lf 121506840682651)) (node (lf 98530627489893313900199942) (lf 1116992771199549494) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497435301) (lf 137999850209318) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277145) (lf 101165808402454) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221666949) (lf 774704907143184412) (lf 972885282389688388) (lf 13221666949)) (node (lf 57727112241189) (lf 918820090991149084) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 116554273030208) (lf 1695823) (lf 1695823)) (node (lf 140753461969072) (lf 8781325793804024987656) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1302673) (lf 1116992772475125814) (lf 8781650069469870669862) (lf 1302673)) (node (lf 1450033) (lf 954863182198259752) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 137999045009434) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640652382) (lf 7969930263337716285448) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 30238247673875) (lf 1035940073810214988) (lf 972888577166475338) (lf 30238247673875)) (node (lf 483359) (lf 1026915279751823404) (lf 483359) (lf 483359)) (node (lf 6241820749) (lf 1130517865746268182) (lf 6241820749) (lf 6241820749)) (node (lf 3260715) (lf 8191264172823892541452) (lf 3260715) (lf 3260715))) (node (node (lf 253975) (lf 94565113888792) (lf 253975) (lf 253975)) (node (lf 48933703852101) (lf 954863182601158710) (lf 48933703852101) (lf 48933703852101)) (node (lf 108203214755541699262988326) (lf 1130522265537675312) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3506533) (lf 7453367393773962166294) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79790579942186610048679940) (lf 94567328481320) (lf 1071975469308297304) (lf 79790579942186610048679940)) (node (lf 90068884532267570048622602) (lf 819740900128636956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 1117018059967332416) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 999887087334047752) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 126452897726522) (lf 8781623050071129653290) (lf 5435957261)) (node (lf 12416606357) (lf 109955995140136) (lf 12416606357) (lf 12416606357)) (node (lf 1777753) (lf 1130500272620437512) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 828743704692031500) (lf 3293449) (lf 3293449))) (node (node (lf 13745439023113) (lf 1035945568885194763) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 8412616112101741101100) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967029966) (lf 1130534358689366042) (lf 14967029966) (lf 14967029966)) (node (lf 3178821) (lf 87970863185940) (lf 3178821) (lf 3178821))) (node (node (lf 1335331) (lf 6040272920) (lf 1335331) (lf 1335331)) (node (lf 972891882211803272) (lf 126450682822714) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66527500738601) (lf 1130517869235929162) (lf 66527500738601) (lf 66527500738601)) (node (lf 3252619) (lf 972865490777735194) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 7453232287984164061210) (lf 286725)) (node (lf 6644129827) (lf 109955995140120) (lf 6644129827) (lf 6644129827)) (node (lf 1663051) (lf 963880277192015930) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 1130525566220091472) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 110510650499205) (lf 3892641803) (lf 747687705076613156) (lf 110510650499205)) (node (lf 95668988559498) (lf 918820090991296540) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436448785) (lf 8412634141893413404744) (lf 5436448785) (lf 5436448785)) (node (lf 958549) (lf 828752500516749320) (lf 958549) (lf 958549))) (node (node (lf 10805715085) (lf 9329000506) (lf 936845484885590064) (lf 10805715085)) (node (lf 101167016476820) (lf 125351036977192) (lf 101167016476820) (lf 101167016476820)) (node (lf 8120901719) (lf 1130517864806744072) (lf 8120901719) (lf 8120901719)) (node (lf 3260685) (lf 7969660049559096819724) (lf 3260685) (lf 3260685))) (node (node (lf 1261056275853262856) (lf 7114276875) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 97926090784102505085681668) (lf 918828888023990316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122609909481630) (lf 16845832352) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211591) (lf 747678906701889556) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 3506559) (lf 792724804620124198) (lf 1335431)) (node (lf 11611185315) (lf 963882476215304216) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 1026938369496236090) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 7231754255613330292744) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 136347495235591) (lf 6494019617145101828134) (lf 1155085)) (node (lf 97318390292621) (lf 8486403079600620503068) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 9150611991234194735176) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 7453250292487068925960) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 125351036977163) (lf 972891881070067792) (lf 5570256915)) (node (lf 9076626847213796245654) (lf 1035944469373550632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764553) (lf 137998105100300) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277079) (lf 765699906978791436) (lf 3277079) (lf 3277079))) (node (node (lf 86871821664394) (lf 954848888546885656) (lf 86871821664394) (lf 86871821664394)) (node (lf 125908377247941) (lf 9150620983040286703660) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 1130525563267301412) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 1071938082557181972) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 117656804573208) (lf 96767761514544) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 7114276888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323589) (lf 1026930672914726976) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960209) (lf 5682272789415183171592) (lf 16040960209) (lf 16040960209))) (node (node (lf 7526974222789667537028) (lf 100059450884107) (lf 936839987327451174) (lf 7526974222789667537028)) (node (lf 385067) (lf 94562295316520) (lf 385067) (lf 385067)) (node (lf 121510599237829) (lf 1026937270387376212) (lf 121510599237829) (lf 121510599237829)) (node (lf 1711431637323710524) (lf 7453367386077380771848) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 83418980732527781374738436) (lf 1026930675532202056) (lf 1071967769371164742) (lf 83418980732527781374738436)) (node (lf 4094009373) (lf 7527091331768779194412) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955625000986) (lf 999880488989212692) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195173) (lf 7453250294686092181516) (lf 3195173) (lf 3195173))) (node (node (lf 121506840682637) (lf 126450682626072) (lf 121506840682637) (lf 121506840682637)) (node (lf 1646665) (lf 100061598449718) (lf 1646665) (lf 1646665)) (node (lf 129757741613220) (lf 138000118366250) (lf 129757741613220) (lf 129757741613220)) (node (lf 3318163) (lf 87970997403670) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 900805696441352220) (lf 118757993939014) (lf 319495)) (node (lf 57727649128485) (lf 6715389547731715719196) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302214727) (lf 117653784674368) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 7453178234893030866952) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 112159514787898) (lf 792726999885283370) (lf 1695883)) (node (lf 11215841098488869093392) (lf 100062672109608) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110882003) (lf 138002668888144) (lf 122610110882003) (lf 122610110882003)) (node (lf 3252619) (lf 972852293282758664) (lf 3252619) (lf 3252619))) (node (node (lf 84023517438318590189256710) (lf 116557561413716) (lf 999917871512141912) (lf 84023517438318590189256710)) (node (lf 1597507) (lf 954857684640202796) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 1130493676758532122) (lf 14832738461) (lf 14832738461)) (node (lf 3244337) (lf 720658413683654676) (lf 3244337) (lf 3244337))) (node (node (lf 14966595743) (lf 954863182198259736) (lf 14966595743) (lf 14966595743)) (node (lf 57729259970569) (lf 1035927976699183158) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857387704486) (lf 16845832296) (lf 130857387704486) (lf 130857387704486)) (node (lf 3309929) (lf 7969930271034297679894) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 8191120065332397817882) (lf 548875)) (node (lf 15235063971) (lf 6040322072) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 1117002666804314170) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 138003205652568) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 109960357789828) (lf 9328656424) (lf 828759099465662500) (lf 109960357789828)) (node (lf 26941055131661) (lf 1026906483658801180) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448521) (lf 954873078205808712) (lf 14027448521) (lf 14027448521)) (node (lf 8121147479) (lf 8781388844198808289288) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 109960223064128) (lf 972874283515314224) (lf 11879456905)) (node (lf 3691405351) (lf 918844280247222312) (lf 3691405351) (lf 3691405351)) (node (lf 66526426882073) (lf 1130534357481406472) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211535) (lf 6272568601973985820684) (lf 3211535) (lf 3211535))) (node (node (lf 50029725442067) (lf 125353654567012) (lf 50029725442067) (lf 50029725442067)) (node (lf 112713432342723) (lf 9150503889449974857772) (lf 112713432342723) (lf 112713432342723)) (node (lf 193520355475536) (lf 138002669240400) (lf 193520355475536) (lf 193520355475536)) (node (lf 3342663) (lf 792714905257377812) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 94567328481304) (lf 936839992696242214) (lf 1597579)) (node (lf 15369347237) (lf 963886874261880856) (lf 15369347237) (lf 15369347237)) (node (lf 44535388872717) (lf 126450683035706) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941677) (lf 630578721601978376) (lf 1941677) (lf 1941677))) (node (node (lf 42334217805837) (lf 94561892663307) (lf 828759099599880230) (lf 42334217805837)) (node (lf 130303739076749) (lf 8412634117704157593628) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 8486457149184428113996) (lf 1744981) (lf 1744981)) (node (lf 1693419988130267224) (lf 7674638242969750470664) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14161191059) (lf 7114063879) (lf 936856480001867844) (lf 14161191059)) (node (lf 16644513974) (lf 1026938369496236072) (lf 16644513974) (lf 16644513974)) (node (lf 1117012018962530504) (lf 1130525561656688652) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3490073) (lf 909815095054909452) (lf 3490073) (lf 3490073))) (node (node (lf 33537050976269) (lf 85769020735512) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670172896167502018) (lf 918834384642457654) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731139018789) (lf 101166210785318) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473749) (lf 936830093333495828) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000343173) (lf 125353654517784) (lf 114361558630480) (lf 10000343173)) (node (lf 819750800901554310) (lf 126450951569432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 963882476215304256) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040730801) (lf 7231799291609604079624) (lf 16040730801) (lf 16040730801))) (node (node (lf 253969) (lf 900819990092513334) (lf 7969930279830390702118) (lf 253969)) (node (lf 909359) (lf 963864884028997672) (lf 909359) (lf 909359)) (node (lf 990910679573217476) (lf 117654858448982) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2105581) (lf 936823494653034504) (lf 2105581) (lf 2105581))) (node (node (lf 14295408787) (lf 1117002667811340360) (lf 1071971067906097222) (lf 14295408787)) (node (lf 532539) (lf 819749697295401004) (lf 532539) (lf 532539)) (node (lf 761947) (lf 137999447932950) (lf 761947) (lf 761947)) (node (lf 3227943) (lf 7969786150348663422988) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489084556) (lf 94562295316504) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 40136939708425) (lf 1116992771199598646) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273252903) (lf 138000118644778) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490145) (lf 7453250300183650320406) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 85771235835932) (lf 972888580924571722) (lf 1368199)) (node (lf 1400875) (lf 7527046286976412385308) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1117010363385823296) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 747685508200841224) (lf 2023651) (lf 2023651))) (node (node (lf 1433759) (lf 6040272903) (lf 7453367404769078444074) (lf 1433759)) (node (lf 97318457409680) (lf 116553870164008) (lf 97318457409680) (lf 97318457409680)) (node (lf 122609976631447) (lf 1130484879457419272) (lf 122609976631447) (lf 122609976631447)) (node (lf 3350935) (lf 5534689831825006821388) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 116557561544788) (lf 100615985488019) (lf 100615985488019)) (node (lf 13624713411) (lf 1035922479140831276) (lf 13624713411) (lf 13624713411)) (node (lf 778331) (lf 138001058578458) (lf 778331) (lf 778331)) (node (lf 3277119) (lf 101165808386068) (lf 3277119) (lf 3277119))) (node (node (lf 999887088878043286) (lf 1035927976698888216) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 57730333745161) (lf 1035927976967716918) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 1130525565414785092) (lf 66527500755045) (lf 66527500755045)) (node (lf 3441003) (lf 747685509408800794) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 972862188887408666) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 136347495432216) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 1117004865827602490) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355938164705535279146) (lf 5460866824533992112136) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 106507) (lf 112159514787880) (lf 101166076461092) (lf 106507)) (node (lf 59926403964965) (lf 918820090991345692) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027399313) (lf 9150539933640156676168) (lf 14027399313) (lf 14027399313)) (node (lf 974903) (lf 747672309632122888) (lf 974903) (lf 974903))) (node (node (lf 14027202705) (lf 116557561364544) (lf 972885284000301124) (lf 14027202705)) (node (lf 101717107957911) (lf 1035937872303685672) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 1130488178260787212) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 720660612170072076) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 1117019160485757030) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311491) (lf 963864884297777196) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 138004682506350) (lf 6913040483) (lf 6913040483)) (node (lf 3260747) (lf 101165002719252) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7158066364012550996100) (lf 3892510731) (lf 792727003643379754) (lf 7158066364012550996100)) (node (lf 1368103) (lf 116555346771992) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 125351439925306) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 6124985639985762959368) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136196747268) (lf 900814492802809900) (lf 101166210400294) (lf 81000834017453136196747268)) (node (lf 1062944631225090188) (lf 954848888949997596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632852) (lf 1117004865827717196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754200477912) (lf 882806691161735176) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12013756563) (lf 136347495432203) (lf 7969930296323065118788) (lf 12013756563)) (node (lf 3959840795) (lf 136347495645224) (lf 3959840795) (lf 3959840795)) (node (lf 136354006221000) (lf 1130488178797658132) (lf 136354006221000) (lf 136354006221000)) (node (lf 3244315) (lf 7969732107153134878732) (lf 3244315) (lf 3244315))) (node (node (lf 10478164998020038557708) (lf 3892641816) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8412670172895966150788) (lf 1026920777309962294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076771388835266596) (lf 1130517866820010022) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424599) (lf 6125012669280108625942) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 136348770959384) (lf 130854233047150) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 85765799608348) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132620) (lf 112157300195392) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140753462198448) (lf 7969669054559328321544) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 81605370723245044590002182) (lf 1035927978913873974) (lf 8191327237512327004198) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1116987273641295912) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573102740) (lf 1117018059967381604) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 974959) (lf 7674755336560062316552) (lf 974959) (lf 974959))) (node (node (lf 14295408773) (lf 112159514902604) (lf 1071978764487606342) (lf 14295408773)) (node (lf 3959873583) (lf 918828887084318764) (lf 3959873583) (lf 3959873583)) (node (lf 761941) (lf 1130500273559961622) (lf 761941) (lf 761941)) (node (lf 3457321) (lf 101164465848332) (lf 3457321) (lf 3457321))) (node (node (lf 2080595991) (lf 963864884028997656) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745223) (lf 918834385582129206) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029808136231) (lf 1130514568956166192) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 972878684648833046) (lf 3391845) (lf 3391845)))) (node (node (node (lf 40133852274697) (lf 85771235967004) (lf 1071971071261786192) (lf 40133852274697)) (node (lf 58827831861283) (lf 819740897981153308) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040730831) (lf 136347495645248) (lf 16040730831) (lf 16040730831)) (node (lf 2056403) (lf 87970057601032) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 125351036928007) (lf 909820590197129258) (lf 1187857)) (node (lf 12282388643) (lf 126450682773544) (lf 12282388643) (lf 12282388643)) (node (lf 1108004270019068054) (lf 1130493675550572552) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211529) (lf 6124985642184786214924) (lf 3211529) (lf 3211529))) (node (node (lf 963857191810515078) (lf 117657073041494) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15235375299) (lf 7822320301741961707564) (lf 15235375299) (lf 15235375299)) (node (lf 778271) (lf 1130517866014703642) (lf 778271) (lf 778271)) (node (lf 3506497) (lf 936836693356052500) (lf 3506497) (lf 3506497))) (node (node (lf 88521290514576) (lf 112155286781976) (lf 88521290514576) (lf 88521290514576)) (node (lf 119310502109321) (lf 117653516058682) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500754985) (lf 138003608223814) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309935) (lf 87971265560602) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 936838893184614436) (lf 1335429)) (node (lf 10773096719422698307588) (lf 109957203165208) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 113263389532298) (lf 1035944469373550650) (lf 113263389532298) (lf 113263389532298)) (node (lf 7315742821) (lf 6051162634893771505672) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155211) (lf 125353386082344) (lf 8191327236412815376420) (lf 1155211)) (node (lf 90673421238059478307651620) (lf 1026906483658850332) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107603027) (lf 109958277054536) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 747672311913824264) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 6040322059) (lf 12348883014) (lf 1812111379)) (node (lf 100617327796375) (lf 1035940071326973992) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973286937) (lf 1130494775330652172) (lf 5973286937) (lf 5973286937)) (node (lf 3326229) (lf 7453178237092054122508) (lf 3326229) (lf 3326229))) (node (node (lf 87421711769747) (lf 774704900767711256) (lf 87421711769747) (lf 87421711769747)) (node (lf 112713432342661) (lf 1116987273641672748) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181492323) (lf 1130511269615927332) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 7969876226739257507860) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 109960223064088) (lf 101166882226224) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 117654858416152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082829) (lf 136347495776314) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503516619794991923246) (lf 7453151213295266594824) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112710479093893) (lf 94567328858156) (lf 999900283486847014) (lf 112710479093893)) (node (lf 3288719399) (lf 1026906484061798428) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 1117004865827848268) (lf 119311307530437) (lf 119311307530437)) (node (lf 140754200232120) (lf 972878683709308936) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 15944596496403) (lf 963880280748900424) (lf 8781623064364780814404) (lf 15944596496403)) (node (lf 4094124077) (lf 1117019159478976552) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905995) (lf 1130500273425743892) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391773) (lf 747674510937079820) (lf 3391773) (lf 3391773))) (node (node (lf 86322065875085) (lf 116553870016536) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 900819985864589366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757741859012) (lf 1130534359494672422) (lf 129757741859012) (lf 129757741859012)) (node (lf 3359067) (lf 87970997125142) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 85765799510027) (lf 999906880153960516) (lf 13221798021)) (node (lf 26940786663433) (lf 1026906483658653724) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 1026937269984591936) (lf 5436465227) (lf 5436465227)) (node (lf 140753327751344) (lf 720660611901636616) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1433745) (lf 4295442443) (lf 1071947978162110502) (lf 1433745)) (node (lf 35737416622121) (lf 963870381587218472) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106488855) (lf 16845635701) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105593) (lf 8191291192222633558024) (lf 2105593) (lf 2105593))) (node (node (lf 30238650343447) (lf 112159515033676) (lf 8191327260602071187536) (lf 30238650343447)) (node (lf 450607) (lf 94565114003500) (lf 450607) (lf 450607)) (node (lf 6241820701) (lf 1130525562327777302) (lf 6241820701) (lf 6241820701)) (node (lf 3309867) (lf 8781559983183671934988) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 1116987273641295896) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874309) (lf 8412670160794827784246) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526567) (lf 1130525564072607792) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539301) (lf 7674728322658879438870) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79791760533807327459983364) (lf 100064618266664) (lf 122056528953438) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 8412535038512355262492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071978771065200842) (lf 126450951569472) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1728691) (lf 87970057879560) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 126450682773515) (lf 999892582744703018) (lf 3288473609)) (node (lf 12013838485) (lf 112155286831144) (lf 12013838485) (lf 12013838485)) (node (lf 5973401685) (lf 138001058430984) (lf 5973401685) (lf 5973401685)) (node (lf 3326217) (lf 7231790286609372577804) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346069) (lf 1117010364392734806) (lf 48929945346069) (lf 48929945346069)) (node (lf 55530505183301) (lf 8486403088396713525292) (lf 55530505183301) (lf 55530505183301)) (node (lf 122609909481630) (lf 137999716450340) (lf 122609909481630) (lf 122609909481630)) (node (lf 3195205) (lf 6272631656766815633428) (lf 3195205) (lf 3195205))) (node (node (lf 2617548835) (lf 125351036928024) (lf 2617548835) (lf 2617548835)) (node (lf 114362699776136) (lf 7114063930) (lf 114362699776136) (lf 114362699776136)) (node (lf 57731139051561) (lf 999910175803162698) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375481) (lf 87971265839130) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p39828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4c12753158d564c4e3638801102a204a3abc7f90ead487e06b921f00fd4c4600e804d261f074c0d2530d8602359a985c0dd01d249da984c56f0a8d4c1e97592f4a3ff1a0c24f851b0aa247fa378c6f10f614c161699214a607474c2c653018d161aaa97fc8230f8320543e052fd95f20d3c58552fb900a200a97cc71501ad1ee63dc87d1104d1eae40a87aaa5db043c93b52eba5da4baa97bcb5f069e2dc297ad2ed17fd4bce6be92f18db635e2977c067244e08fc9418d6aa5db0d641a78bcca5d70d445dd52e981420a14141803101de4822973c1e324a94b962f79182a44b07a491252e3814204ac0df81a4a4bb041c92e52e1846a0c2238dc71b101e1bda96fcd6b0c1e35d28c9d19319e52e7e5cf857917354b7636486cb2322197a96dc47d0b054b661b68016a5af11b46d952d584ca3662969c1052529486e06e80e324354b4669c8d650356346a960c06b0d921b2c04481110cbd49a608681f08c7b49a403387130ea2035c31e82469a3b4b0468e8d20a59f1b2c36484810cb54b360339227048a175c6e352cb8ffa1d3a964cd551a7a33ec963c17d02c94b1607f80fb19d94b0e12c825f19ed4b0614d828f1b354afe9188d1a8df31ff437c52ab80ce097c95552bd8c1e36d295dc10501114ae603280d724de05b295bc4d909c2161c6dd52b58206035a959c5cd0bae37e2958c11503f14abe052841f1a4e10fc6fa52ad81fe33d268ec28b1a394aae01e807ca55336d4953c5d71be54a964078702a443488417352a39ad2175c6b951858cd61b1c8c287faa543042c94fc05701894a764078758a4db49b43a7529b80ce4a0294cc70d101a1c0294bc05901914a5604f804d01894a4e036808b25231b343c2c04d009e0742371c03b0dda020412086f5002a1b8c3c283bea46b11cc91a526388d611bc6f946ef8f1e035c37787168ddb1d2c3a986e30dda1bd43c69262a51f1c4406b46e781ae1c3438886e30dce1bd43c49263a4c60202946c0d7077e1c44945c7fd0f114a263a987c70f194a1e03380691b654a1623c8586a50707f414352818406090291ac09f246949fe1b684e1078949f60188286a4f749546c2527980fa00140b25277809e022293ac47301e949ae93580d6a4e71ff4392527180de0222937c72524db1ff4388526b8e2649a68df81648ed31bb43b45267a322196a932c1d703b6357a931c009077d498604c809b1ad5497e08180ff1a0d497604f81c324351c864068720a43f487c37a525b8fea1ce26cfcd9f19ee0f3c6d0525984220a1a91cc4f102ed48ae91c874aa43b48749118e0b243248aa92bc1d702c949560dd9242a4a720343a55251901e1cd2927c2b9249b082c143524b88f2160a924c80d0f09491e230806903b6035c38886e70f1215b41de5245901e1c3a921c0a10345490637186f500f948fe0948174a47b1c9c3fa8750a477059403e87212473203437a5237901e1c6a91ac43f083d46de05291b6a4671bb43a95231809a0222917c8230fdb20543f6522d8ea6035c3768714a4574644709522987ee023a912c0a12449489e101823ea44b04c40d3522385ca488606b8765243f2034386521d82060b943b286e30e1a035c2308dfaa4370154062521988da37ea90bcda9242b0824127408f80d6023a909c32d0d714846365867500a2014c2e2520f80a64632906c10d0111482e2408450a41302840d35207873648162b184cea40714a435d52018426085434051ff896e1ec435686f18de220228fec55b0b1947ee05e845aa3f31a342fa86a8a3ef0bc418251e58d8e163c8f28812903f1a7c40f51f58d3e1b7c40fc32d0d751bce40f86f30f9216328f9c6df0d6d47c61068036a3df082c02b8234a3db128c2b2815509a147ae0798584a3d3162c8f3c7ab23cb20543e551e38d061ab28f0c62d0da91eb640287aca3bf0624397c6f10e5d1efe41087bea3bb044c17747b590421ed28edc681006200cc2d551d984320b6414051d785ae0a028eac58b23a7200c40287cca3a316fc36984cea39f007401983b0a39b01ac0878088a397472c76e83d31da1472e1f48ee107ae3b3a8e4c74b101a1d928e3c0dd01c2160a8e2d1b50d790fa61f483d11da9470e035810d011500060048005000211841e884df077a059c8e0c78b237f1fd439351bd83ce160a8ddc0e701da00da8dcc6c70fb2201440b420d841a083c34051b788f2108a8dac69d0af946ce035811507f2022a8d8c6550cbe0b5423e80f4a35f04bc25644f58cde19ec27a51ad88ea46ae0f3857ea353002400083d3077a13e424551a78d361af28d2c56f0b1d468e08691a183ca07ca8cfc10d233b01ac044519b821a01ac1fb808aa33346448c941fb825205620fac1fb01ba07d28cbc0ef03ed4656035810f011913e63c2880d0f4113ce27c867109e5464e68285411a1516060f381f2883702941b7841a8afb1604078857ca323079c8c7c4750b054636035811107ea022a20dc43908e6106a8c5c233045600da8c4c6910a421ab28c3c5670da946164108810a3071a0c35585b3230320043ebc8150fad0a7e14f87638d8e1d8c3fc8818a2ff19fc0a88304a2fb153c2a3517b8ffe45e6410881ea2ef1a0c347850f0d5945d633d86710bd2178c16d824ea2e71a0c300851d0d5d45c634186910d5945be25284a7006d45b62a7856d09421512354c6830d51) (ReplayFast.packedGroup 6 0xb2c188938d01fe4724977809902d6075407780e324f24e6c36d921d269a0a2414151c981e203bc32285c923920912977c2cb02d603bc071938325de1d4c3a587c7101a1c5437e87650db635f49ce8d6d01fe0ba29cec16b03aa018c3278d771af6040423183ed01ae000c040538d84c636540f3938d0ade4dea9cdc56f17694e6607880ef272f191433a866d0bd147268e482e8a72b0a1c6c1539382aa13529c8c7530f8e1ca42b9816ca4f3018c09081d524f21d4c3e3872902da13846c55381a6e6056c0b586790cda0c44195938127064e1c9c6938e8e13026416580ef01c6018c19c81911b9a0a1c141934903fa0a24697823f01f200ec05887090ea54e3e1a78ad8a71b098c708538786220b2c9c3538b84060ce49c4c28904f14e1e0f3812103aa018c2be84d902da1c9c3fa875124f24e161318d94a70735e40f38d64a7030c449b3c56f26cd4dce0ad816b01e203bc07186790cda19dc6b48d8103ce0cac6dd937326fa15046da84231b6613ec01a84e1050e36ac19c937f86a22eca9bec35126cd4dce6c081e71b7603bc0ad86790cda0cac0b58d6901e2038c9b98dab050e00d42118db50a824dee5e3835917f14dce6c081e71b76056c0b58d690cda19dc19c8bf90af213ec5fb536f8df21d9a9b4c44909314d8626c857ca6bf374499c8da8a66b19146f15327a64e35b20b5c1e326c236040f1934126f64ab49ba816aa55b026c6c1416ba682078c6c181e3244a07540718063255a05ac99a8d87270234e4163803b0256035c0d2870d0352203438080b1052a0c046bf416ba55a4dbc9af81d500c605ac002936882d74ab49b7935f03aa038c031816b034a046c9b4c1650e4e1fd4389937ca55b078c03892ad01f24dcc6c2416b83c601c49bf9369058e4dec0ea806302d6035a9bfd37b03aa018c9bf937326fa05ae9b7935f03aa018c38887fd0e4a05aa9c0cd1b25c634e29b9c18b0d5a078c0808d8f1a3648d49b98d8ca6ff06a40f1937f0512068a9bfc0f903aa018c0588703101e1c3c9bec2c701ad4dee0f181eb1b254dbe0f181eb26de364a9bcc60f1c014dbe9b081e326de36029bbc03b007a347c9718d3aa6df078c9b7937588da362a9b7d34103c64dbc6c15371859e37429b7d36f0f121ff4388818b0d5a078c0ea806300e2026c16380d7255a04046c28d8f26e24dce307864f1b2d367e07880e300c601c46d184231b420d9c1b784e11b3e0ef29b7d36f26e30c340f180f101de03a4071824f006a108c6c6536fa682062c35681e326de183c6c1521581de03a490a5217861a03bc0749216a6df4d7c0f180f101de365c32280630b9249fc6c5536d879e0efa9b5c5c904a14da69568d84a4f303bc0719227047e4a0c6c1523b80c649e43e38753047e0044003923aa6c3078c0f593611b2549e603186fd0e5249e29b1c47124314d862b79360a4db49b41225361a6c64d8491286790cda08dc1958ae082d715cc0b55367869e2ed29b1c26326c54d9636d8dd0a6c7078c6ca536186224d7e0f192251a9d4d761ac88dea6b70a241775359a69234529abc46d1ab14d561888d56a6a749cc39b52eba5d62ffa922c01701ae491437253518e2a09e43afc7c70ebd4936051924ca69f0b54322534da69a35f299cc20b26714d3619c8dd0a697108c6eb47818ffa1e023c7c7710f1d4d2604f82a705054a6694c80d6a68f1c3c06b534585aa19529a1c3391b814d06051931aa67f4ca41b2533d82120bba99cc0a3054a0a1299ac17d1a9d4cce07c8d851afe4a7c68d53218df21c12980c33904f14bf62a784a10ada151a3abc1130ead496603793048eaf078c90480250062489405086790cda4bf419546f1813609e2356d3071a6e1ab499a86f126024962136d2f704da1d5c4035301a44a028433c866d0d96078c9049255004a0cac98d82b502264bf616980f51006094297bc6832601200e32087758cea19b42f141a381421b3416982ef01ba04240d192090256074a356cd37266634dc05093070cf24ce437882350d5a49640f181a303720c141968c83069e30fa378d2250cf219b4104832a8d5b496497e8d370d16489405086750d96078c0d181b90b7e1bc43ba880510061ab2378c6f125ed1ab634586830d5a4c840c181811a691bc61bd8683264201ec99d8c7518960e84631851b093e154435686f109694cee1a182e106c94ce605086cd003a016c02b81a5034e078c0e9533785a60bba99acd372667028433c925903c6068c0dc8308a63b1b2c15c82b7261b0b44143476d902a1db23aec7f50eb9496669b9225260e19e433683251a6e4c1c97e9321244a4c3491280a10cf219b43658d851a9e05f469c92e302560cac0d382d301ba49641778301056d4c361328d4f1afe05f41808d389a6f359498e8d37261a33cc998c06b009e4832976c06b25d94cbe3d387710e154c369868d7aa65b1d7c384c7c70e114cae01d803f1a2e4c9e6b3932382120aac177530da63a34dc97e8269261a35ba94fc09f02120aac94f531d9ade4c8c6b3813d264e33cc035931d00a24aec8cf92d115420d3c5485327a60e4bf49939320a6534bec3ba532782fa35346b281e5063235a412f8d6d264b044c0fc5323827a19e410d8308a643280c98fc34f14294c7603586cd03a24a4495d531b84220b5c14346eb8ebe005c3e386eaa633357c36d8d62a62f)) (q (ReplayFast.packedGroup 6 0xb1c9b8536da7020d7c0b58709268249840ea80f101de03a40718063080e107c2118439246a10949b68dd11b8a0b3c9b580d6a6db0d9c0108033006a4e041af816b0e124d0493081d501de03a403182c701ae4db49b586db1be14dae38887fd0f120d9c01a8063079e4dac1df536d82d61c249a092612702075403182c701ae1c443fe878901de03a49ce81e726d64db29cec16b0e124d04930938103aa018c16380d70e1a20343be87010d9a073c6c48d1b00820f3c1c380b3095e05649685385861a093a9c0c35f08de11b470981e71b2d0d7e1b0864f06be11b42308e0703ce363a1afc36101e203bc32786450b921c240b5934124c20754071806306be373c70482c707aa035c9c0871109161ff42128789083e0efc1b68e0286bf03c407786450b9205ac384934101c6018c1ed938506be0f0c1df84e106ce0db42118d5b03ca36321afd26103aa1e243c587fd0fea1c4439380d7058e360c6b581e51aaa0484270835f02d94e1603180f103aa1c249a0816b24c203bc32285c907b64e740f393851b994e7603180f103aa1c249a0816b24c203bc32285c907b6360c9c2c2c701ae1c5c3c7806307860efc26c836d0afa4db29c0c7a50f4e1ff43b887890e2e0efc06b836706da0b1c9a5c4231b91485e37c87a486c30d8490b8dd508da377c0f38d84a42f0d8490b8dd4a66b0d1c8c25219858e0ce40098015033a104413f521782d61c249a0926106c2370416381d500c6035c38887fd0f1203c40718de107b6485c1df836706da4d2a90bc0f101de17242e593348edf1b6c6ef436182d61c249a0926103aa03c407780e300c61b2436583610c8a172432f84810582485c0f281e70ede035c38887fd0f12486490e8e111ac249fc2708e03078a0d9c211521d84d60f6c373521982d61c249a092610582075403180d70e1e203c39a80f11ae637dc6e38d591bf20ce4090826b033a48842a0828f255e37ca3b7c6c90d96197c2408709268205ac07880e30ede35cc6fb8dc71bf211a419c8df3083e4abc91a841b09220a3c15a8de907ce2d523b7c6c90d96197c384934102d603c4071846d08ce4e0c6e68e111c020ce41ed841f246a124469782b50edd485e16086c901e203bc1b086cb0e12197c32285c902d64d0493081d501c635946c18d951b160ce413583db0dce119c6c6841f246a124415a8d1b0edf0a3c5aa46e780c61b9a1b0d3810e124d04160816b24c207540319217243a035c1b087111aca360c3fe833917fe1e24307938486c3079c384934105824e0490b816b24c2075403180d70e1a1c4c40687f50eca1dbc36d93831b9a0ce41b0830d242a4e746d3521782d61c249a0926103aa018c6cb8dd1269a079c709921901ae1c34389880d0fea1d943b78361242e4e76132828b05c94e063849341058205ac93081d501e2038c03193811afa365c9a681e503ce358c70981212432035c3878711101e1ff439a8789033a150470284231bf60d9c1b784e1077a0f3c6f8538180c605ac3849341058249840ea93812736183c90e80d70e221ff43c49385a43a03c407180630db618e49b681e71b1a108c6c5836706de0efc1e78d88a6db03c407180631c02108c6fb836706de4db290ed21d08e24e129c0d2611a6e4e049cdcd83272b079c9c6c6db1b994e060ea83390db64e043ac880f0e1e035c90e938588de079c6fb538184fa0b8457c52ef89c24ae2931d2631bf6119c70251c98e1a035a384c70903ca360438481e525de364c38481e502d647246b25375a4c235ac1018752a3934e149c080f101de472432285c90e1207940ea806301324e349c893750ea54e4607f81011b0a193c6c7538d81de038c0fe820327294e1638481e527094e06165870903ca36028e4d1c926e70b3c1658dbea3931c240f28d9723924bbc0b586db1b7635e49b98dcd06724e042378df6a7034dcc6e6820302d635e404c81d501e2038c03180d70e1e1c4440787fd0eb21e2413f860f1c02108c6fb836706de175c9b6d36d1bdd4dce0b58d790132075407880ef01c6018c143803503fa082c2118da71c02096c23587530bae37da9acc5411bad0c4e189830f23094d5e3078c30a3931c240f292ef02d603bc07f80f9020235946c98d971b0a346c6c79349246a360c38acd8d0672183c2a08c308e134bbc384816b03aa03bc07180631a9a354c6af809923924d5c38a8d55050e082c6a8825b26e6358c16693810ea603fc07c93591aad4e062e68d60a6e71c240b58d4d25de357c07180f101de1c546aa82871aa6082c6a8825b26ae472404c81d500c619142e4938705961d4e91682408e2b1c249778d5f26ae354c8e4816b1a9a02640ea80f101de018c16293811ac619142e4937304821d4c3e3871501ae4e1e07f81011aae193c6ae53818e124bbc36d8d5ea6e7098c6b052ef8e1207b40f38d4ea4f30d4411f51c981de038c0fe8203050e3552384c6790cda056c9b9938106220cac9c692ef23924e1c188870902420c4416580f101de038c031939b067249e4122823f0b9207f4322828726c949e60ea9390a43b11bc6c547099bbe4dec3848baaa3934dcc9c0831102b619e4336832b271a4bbc165806301fe472490e938724f2384a9c3c311271a4e1c977527981320b2c93c8dcd06722b6293cc1d501e203bc0718287050600d41448423244611ac700521d80c6) (q (ReplayFast.packedGroup 6 0x6440c9809901a2018c2368d890e12120408a847726ae37246fc80a5083e03e401d80f5084a02cc15d92988e1311b42a0809901a21b343658361014a11ec20f8423006a0d9c1b7845b0e12041c68a80f505b2372a1b0c0631b9237f4051931b05b204041b04d899b12360c9abc4770cea19b4051931b05b2491e2f486449b13150406886cd0d963634052847b083e108c01a836706de116c05387091a2a37e416c82869a2b026408083d5248d1c2615d82c101ea0a1c0848dc086c30a1c1ea8db504160b2c6d1835f81ae096c01f816b8e221be404040d182d60d7c07f80f9020203446b68d171aee48d432793a481a30d7c08080f901fe03c41b081e701a24abc68a8d250e1236247008e1306724d5a6c4c6db1b114cce2b98c249b130d7c07f810101a234946fd47098e120d7c07f810101a234941b081e726824f02692cdd50c9e37d268ac35f01f2040407880d1255e0d840f380ff1a2a37ec9ca80d106c2079c2a08df69a2b36246fa40d186c2079c0f2835f020203e438493410cda19dc27d8d2501a24f0419c8c31184a4c143078d150dd54c1670984e11ac50346692836103ce0d7c08080f901fe3454375854101a2377a68acd150db6486e69792351c0d345669992351c151bae9ca8e0481a31c249a0835f01f204041b081e71bf20ce40f28d1502423494068816b24c203bc1b685411c2634bc30786eb2646369a68ad36d1a2a48d46ae4df99b9a34846e58541246a3722692c67706c2079c33681e509f60d7c08080ff0e124d049c387151a4a37e432793431b3e377a6fcce070672367e2708c249a4b1c249a0835f01fe040438a836103ce03e46c483391a4936263278d231bbe48d49ac4d2586c207941af80f1270e19dc0f3866d09f6040407c80e300e2381c6958e090a8213841ed8dfd180e107c22083fe8e2b37043278dca86c30d7c07c8d1b0202363c91a8d8d0e124d046c183611b2e183c38a833906d630c46c4840b0892305238ac35f01f2346c0808d8f246a363438493411b060d846cb860f01fe3614068816b24c203a436686790cda1c5419c8d9303da353c09086eb266635fc98281cc8dd7018c01f82010dd609fa1b0d39106bf05ac1af8d7306be0d840b58709268249840ea80631bf234940f281e72436367c06b870f101e1cd49d653a7a74e358a9d6cd591b8e4e9e090833903394de636d93788e2f1c5c06b4df986be34940f38df926d54e5636d8e00a703155419c860f0a82150c90c827d04fe105467486d7068e4e9a9b6cd5f0a82356a9b5cdfb26331b6c6fb4df982d61c249a0926101e20d7c692921b03aa018c1b081e71b3e035c386880d0f42038c3278df91bee37d41f6854109164ecc6f9521b858e4d046e34d9f9a724d8c6fb4d398c9e37dc2318df49a4b362c1afd38106be0d840b58709268249840ea80e900c64dc406b870f101e1cd43ac936b1a7207940f38d491a4a367c0cb93c10022047c09082791a6a0a249da925d1aa20a5468a4d9f8e124d040b5934d06724e526a4d2611a92067409093189a934d3419c938c9a4b06a40b58709268249849c081d500c60d7c9b880d726d634e40f381e526da1c443fe87890e1e203c3ac873506c206449e08d2524364eb46a493af051209e46cf82011aa14ebe07880dd01c61b3436580c50196008402c842308a14eb694f8d499a921b6c699521b814e06ac6a486db1a95349607480ef01ba0754384816b268249841b0938106be4dc403180d726d634e40f281e727824ea49b687110ffa1e24387880f0eb203c407186cd0d964ed49d693b7277a4ee46cf8289243634949d784569b3f05ac384934124c209e413e82011b52369c3078d9ea75b03a4384836106be05ac9a0926127020754031937101ae4dac69c81e5276a1b2c05382b727594f0e2658530a7834e346e853b58cf219b4982d30506020c929b5d38106be1c240b580f101de03a407193a508464dac1b78d709a731c249a08d831a7205ac384934124c24e040ea806306be4dc406b870f101e1d6439a8339276a065a9ddc4cb0a714ece212841e9a7334e40b58709268249849c081d500c60d7c9b880d70e1e203c3ac873527660ce40ce93b580224ed29d9c70927374d046c1538987aa05f403f4d398e124d040b5926106be4dc49c081d500c6035c387880f0eb2064438887fd27364eec0c781a90e4a4ecc0f6857d09b24e246a78d39277f05f40b3538982d61c249a092611a36360c9c48d7ea77b355468a8d512713486c1009388a777360c6bf8201052a09e29d9c19127654ee607880dd01c6107c0638d290a8234ba9dbc70926820d7c9b8938106c205ac93081d501ba03bc074805d00aa34849d48d24a7671c249a0835f26e24e041b0816b24c2075407880dd01de03a40718d971b06364c9d487151b124ebe1b78422a7371c2407780e90cea19b410493aea6db1c249a0835f26da4e6c6e8536d86be4db49d2816b0e124d04930938103aa018c9b880d70e1e203c3ac833927664ed613c828927594ece1af870901de03a40fe93b18cea19b49d7c5e304a14eb61b093ab81ba03bc17753a980c6035c38887fd0f121c3c4078759079e0da41df85c904a207f49ad82789a93357c6a48d2f024206ac0cb53a7840e08143149184a74b1c249a0816b27471ab49d0d2df1af94e7e6948d330a824e763078418a6e3) (ReplayFast.packedGroup 6 0x19b415d9246a7c70d9c1b68dfd27c3029421153df817611f423a93dd8d921b2c32a53db80760db421580b30e0a1ff43c493b8a7b3183c5dd53d788ea37d29eac06f05a603d29e9cd85232237629e8d3cf2322360c14e8d1aa79f34ac14e8dcaa797374414e8d32840b1cd43ac87950409338633a866d2795336e068845d0b0517460ec80990ba1081e23e8dfa840b0ce416381d90132150c29e92190c1e105413f890704fa109431480110402081c10282890dae065c0d48347015e461466d8ce100ae03329e6c8230db94f2e16a9246a79311d423e8e0aa773018c9dc53c781a2492a9ded3bd278b03442c153bd86da4d0403184751b964ee61ea936107794ece051870d101a1d141418287051207f41058d99007e099410f538186da028c03180d70e221ff43c480d10bae06341e284d90b0e03cc23a82871bb207f49d2535f80c6175c12d8752a6b30b3c04c81d900c6035c38887fd0f1237246d58dc701a2018c1b685d7078a063426c8dcb269311d42c3531b89b24ae2967c7110ffa1d3c6e880a3263636fc9b980d100c64d7c168825b03fe0a1c11f802700620c3418881751ac5486e188923a9bf337bc6f98dc708be4d5c6fa4def88ce11846e493571bf9369e16082cb1b5923f636486cb05b2362432f43619b924d5c1b045d18242063e18892b8817702ec2b7818f0ba2175647e809903b20ce42ea48fd81f2040490d45d59c260b246fb846f014a018c06b870d101a1c042ea8ddf259e381c91a847326b234ba2eac5d51c2637dc23782c900c6035c386880d0e221ff43c4874f11fa01bc387880f0eb21e8406882d3252e381c6d393b50b9209440fe863904fd369e0528367084233a6212848a91fb384c1648df708de034403186750cda36ec2f682030bae091c47e83c3061a0c4426c817b1abd174605d856f1c26063c6fb846f014a02646e6931b1b760b342eb8ce903b21742674c56f1b9a063c07f8df905a2377a2e8c0a5263636ec2ea8df70ba21b9c12f8dde8bab37dc1e783d51bde106c70345d19bee029406882d106be4a5c1ea8e06831f02ec2b78e130cea19b4700818f01fe03e46ef8d2f053a373430783391bee178c708840b8b9630ea1b1cdbb1c2619d43368df70bda0c3e2eb8c3a853b0b449a4418f8ade380405d856f1c2611ac04c806303b20b3c06b870f101e1cd43ac8795031e4d046e6860f06724e0413f8011032d063e05d856f1c2611ac04c81d900c60b3c06b870f101e1d646dd818f1b9a183c19c820304fd063e2b78dbb0176384c235809903b2018c16780d70a7a150c0c78ddf04be028c16780d70e221ff43a7870d101a1d9467482e924420d8c144828503fa082c3a9823f1b4e17542e8830f053a46120c7c0a30e1e203c372870d101a1c042b7809900c60b449a48283050e34bc14481fd00760a44058840b031e005a9acc28f27660a4294bc0a5252d4d2e1b7810908b54a5e23981172696108a932c0631b7e37ec6f18df104be01041e780809bf3029406880f701fe03e40808df9050e009c07a84731bb24d246954291807602d20c9c6db1c0902ee04c80d100c6064c2b780bb014a11ec20f8d15084637dc2128dcd06ce0dbc6f78041079e0a4470392351a5e03e418982bb05aa0b6c6ef8dbb051e080c12f8279010213e637c875a8627029423d935885230264031810108c20a4415d82d505b6377c6dd825f03b205aa148c461020219142e4848b09f24ed205dc56f0132018c70080bb05760b5416d82d91bbe36ec6e680ff0406097c0ec8df708ce1d4c2e78e10817702ec23b856f1c02064c04c80d10c9e377c6c48e1104d63734148926500da364c08a888901e90a4615e86450b9237dc146c0ff08ce487205dc56f1c0214f42a18ce9032602640318e070202117c05d82bb05aa0b6c16c8ddf1b76373412f820303b2035c3878711101e1ff43ac874f244209fc9138291051a184418940bb8ade3804703845f252e02ec6e681d90ade4edc700418d88be018c1b6818ca76f19142e4845f0202026403182c701ae1c3c388880f0ffa1cd43ac8789243237dc9dac063031b0f541df40bb8ade381c08081930132034403186cb01464c6c14182871b760a24013820b01ea369c176825b1bbe0ae415f92210176063452b52978ade3804703856f1bee0f5407080e708be04040c9809900c607641af8dcd058e035c386870f101a203c3d08759091610942068427085609f46f78d2f05124a5a1afc06326360a1c6dd820b05960d7c6d353af81fe03e4691416b82d6035a9d6c80d0f42122a9d2c25f0ea54e4636486cb0cbd221606884770c9e36246eb93911c0609ac9d2888501e94e966eb86cb274936260518287004e36229d2c09f1a520ad414788b0a72304546c65387814a4e1c20f4d898d96028c141828701ea082c6c452d988c6018c1ea856d07851c261de819589b205da0c9c193032a1c249c880eb25b14e4619c92d91b9a009c0118286a6b3107c2118495269700a407a47098a820ce43848027004600a407580ed050e4d2a96cc09901a21b2c19c8dcd01464c6c16c82831a2a0a1c6dd8e0103fa082c1658da7007e4b64703847726b14b66031810108be035c387880f0dca4b646fb5387892a03d2384c54106721c246e38d151be54d6607a864f1b13042c15c4d1581460b64143803508f6108a384c3390a82)))) (q (q (ReplayFast.packedGroup 6 0x2ec04c92cf0baa11d423c93c9266a37f21afc47d08ee381a0c9c361035a4d0405d806319ce4dc404c806301ae1c3c40787950eb21cd40708361035a0b4c03780bb1bca0ce461893a9033a066c36d86d91be2004c0088127024a33ac705841b04f2064c1a386230c220d7c2094ce7813211ec23b8dfd19ce372c1b682c70672035c618870f0c16184436c880f0e6a1d643ca819d2506066a1b0c1d906c133969e28df686c30d8467281ad05a64d0403780bb01a2371c19c8d8b11ea4fea1b0cce5035a4d0404c806306c24e2c9b880d7276f1c3c4078795035a4d0406885830bab02ec04c8e131b9a175499a8e00a7170f540d682d326824f1424080bb00e237349db8339271638021b0c36119ca06b4169934100de02ec0c580d1277a044c07a88f50db64d329dec6db1b2d4e76215895686c306b41698ce50c8a17249a0806f017602640688063273a044c07a80a511ea0d841ad80d6a73b0f5424080bb0132018c03893b91b06035c19c8361271723d4604841f08460e3c1ff533586da4e72672cce509024f72967d3411b9a11e438887fd0f124d049de8dc89bcb1b6c9674ce5835a4d0405d809900c611f423d81d91bca33946e38df71be60ce41638c3101ae182c30886d90e1e203c39a87590f2a066c0ce92192507104c2b08011024e049499a82789bcb02640318de501ae0b1c0d693412506370a6f2d28308fa379423d83d50ae64fb2941c47b08fa03840d682d3268201bc05d809900c619b433b938b01ae190412a82510632082427d9283058e373c6aa8d9b09c209a459653b9858e360a9c5c1ad07aa0b4c03780d106c2172412a831903f2364c6a784e127d94a0e1638dcc86c31c443fe87890e1e203c39a8361276937a622e84610b0637a2936d26d01ad3546162922686bf15848c241ad81a206b422e858306be4d8c709846f26d50d7e22e8ce0835b06b41af93c5017619d4336847508fa4f249eb8db70bda175c617834f18e506b69418ce12716076404c8063250633849b981ad01ad174e36d8e071b9a045c6a841ada6e602ec06886750cda17b49b581ad0bae261461783390db64fe46e641ad8e1e203c3ac873503b202ec04c8e1319d64b3c19c82031862066c0ce8279185e1b646cb811f024e049414483470c46174c8c28d4b035a4974699528386be4ee49b9928326d54ffe70386db1c154a0e33a866d0bda4e2c0ec809900c6035c38887fd0e9e03cc07380bb27fe175c617833906b21b6c6e69283048d4ffe0ec809900c6035c387880f0f2a1d6439a80bb1c2633ac70592cf08e6064c19c8203243230c40cd819d04f24ff6209860b0c221b642b08127024a4cd29dcc1d906be0264031847b08ee37f46db8df506da0b2c06b87110ffa1e249ac83bf07b638229acc5cf1c1136863c38417901e1e521afc35f08ba11842328ce11bf50d7e1af80d1082e160a6a8c0a305a203d26a4c0a5083d105e0ec835f0132018c23e847926e6035c38887fd0f12105c6d98db506da4ee220bc09903b2018c06b870f101e1e543ac870d101a1c0423c80f301ce02ec6a483d5040e37cc6a884170826183c0048da09a9302640ec806301ae1c3c40787950eb21cd4386880d0dea19b423e86750bda11e407680bb26b237cc6a88d4908254d6604c81d900c6035c38887fd0f121c3c4078735017603449ac8339033a30bc08d80130242175c1de81951ac54d6604c81d900c6035c38887fd0f124b3c9ac85d726721b9c0c6825b1b4537a62318df686bf37a41af8ce126d54fee08980f4a7f30b449f553f580c6035c386880d0dea02040038752a7d7028c14193e985da03d26f4c35f0176018c6f4936aa71736ec36d8dbe9bd3076422e80f301ce026423d8df31b660b2c06b870d0e1e203440787010e6a1d643ca8d510826002490c8da19b8e0a741418d27051202d26a8c2cb01c2039c04c8425084e10ac6f48d27053a01646e3938b019135260ec809900c6002490c80811b8e096c99c8da086bf0d7c670937307aa118405d80990316034403181d901ae1c3c388880f0ffa1cd43c48d5109b24fa408993eb014a108c014803301ea0b440bb8d48a7d71c443fe87890e1e203c3ca8461017602649f593b527ea4aa42eb8413273a10ac9fbcdab053a347a9fac7110ffa1e2423093eb276a4fce6df93f18b9e38529f5c36d0dd54fa623083d519c21c443fe87890e1a20343d08d9727d20294674841ea7d311849f493b50bae36029f4c36d1b1935461de83c306ce0db49f092a91c090d7e1ea84610132034403181d927d64dcc06b870f101e1cd49f884d906be4fbc07680bb01a24fa21afc09903b2018c06b870f101e1cd407980e70176062c6a4930506be4ce414384e11aa207f49af8d52a7e31c443fe87890e1e203c39a81d901c20f5423080bb0132034403183bd0786004c0ce8199067206a496785d703e636029f5d3eb01a24fbe07081f8a7db018c3878711101e1ff439a878906c20ef29f5c1d908c2026403193eb01ae0b2c6c053eb88f603b41ea846101760344031870f0e22203c3fe87350f120d841de93b509b24fa46b0cd610b9e36ec2708d529ac338442708d60a7d305dc0ec80f301ce0264018811b050e06749f3c3391b050d860ec80bb0132004c1b6819d06720d829efc0d724de059a05dc0bb01a24f7c2c153e58d921b2c32d52478cea) (q (ReplayFast.packedGroup 6 0x2ec03180d70e221ff43c483611aee0d7c9ac922524fe35722e9c0bb01a235cc2e98dc68edf02ec0688d690ba636aa31dc0bb01a235d46e485d3a4fa069a1b0c0bb0d5a10340d6431383ba07846af92251af106b604e83d500c6065606b93ad0e19064e031809d0dde063205dc0bb032a064c07f8101035a0c4c9e9876e8627064c07c8101035a4f2c9e8831326824e32189c19301f24fdc08093d1035a4f2c06880bb06264dac33a866d0bae17b44c285d28627034405d819301fe03e408081ad062619d433685ed26d6175c1b086db07b638421b0c48f19390c4e6ec8e0b279e0ce436d8c311c0e183c6fe847906c106b618984770c9e064c07f80d1017604040ca81ac881349443c343138326040407c80ff017637649e7819586722bcc0c980bb00ea27f20c9c195017623c40c9936311fa0ce4618863b1a49064e47881952506064c03782db08ba034418980bb0672221461888f5081203d424a8c108327064c9418cdb2322362a66dccdb017623c419c8ce71b76097c5794cdb832a339c96b825f11e20ce405d8af283274a0c67388f1032a11b4233819301760ce466d826f0d96380491a82b51a5e34c61478b5a99cf064c6ea81950326119c2368dd7278e377a478c19511e24d8c47e8d2508de339a692ce132322365a47ec19526c64b3c66d8e0691e306540c980d105ca371c2368def278e3732172c45d11f906b66ec8dc105b236220cac195259e064c05d809900c6076416080d70e1e203c39a875905ca23c40d68de50582076404c8339186223d40ce819b27ca004408f81a904f20a24147828b255e34c42eac60f1be506b647882e503b202640318195032606b49a082c101ae1c443fe87890e1e203c3ca87590e6a02ec0688339186223d40ce819b0026004408f81a904f20a24147828b27ca349469886db0c7217541e28d9989b2161a698cd4b1a6636a402d8d989a4b02ec19c88f50132038423a84730baa4e7c36d80c51a96016c6d448f1835a4d046e18dc711e206b417281d9032a0b0405d80d11a4a349e9be937a9a4b4d0404c830d06324f046aa858702424c6a478c1ad26824b3c6e582e51ba2076404c8063032a0b0406b870f101e1e5423a86db0ba90b9696781d90132018c0ca81ad0582035c387880f0eb21cd417282db00de064c05d809901a20ce447a819d002209e4147939108ee0c4c32280f5110a17240858d31051a349a172c2db2682372c23b86450b92371c90e8dce835b07640ca809900c606b49b980d70e1a1c3c388880d101e1ff43b287350eb21d3c69282e501764b3c6f2937303b2026419c8c31033a004413c828f255e23c46f0d2bd1b7d23c60ec809901760ce40ce811b11e20344031825f244e4a041868df102ea4e9a172cd251b6634940ec809900c606b49b980d70e1a20343b281950176097c6f082e51bf637c631c8c31069e0ba26f0cd251b8d0b9605180d70e1a20343b2926d0ea60c340fe937d050a0a241724d2583b2026403181ad26e6035c387880f0eb21cd4386880d0dea06540c993e51a4a0ce433686750bda064c05d8099186223d40ce819b185e004408f81a90c7209e46a5926505120a3c02e8d331b33042c0624d25835a076404c806326e6035c0ca8d251b7e36ac6cc93c52715366607993b29a4b02ec0d6866d0cea17b40ec809900c64dcc06b87110ffa1d3c386880d0eca065412f8d2501464884174828926fa0a1418681fd047d34966e892cd0bae1c561ac8c2e835b07640d682c71b324b3c0ec809900c606b416380d70e221ff43a7870d101a1d940ca80bb1be236da0d6cd25259e07640d68715032603449b292b11b0506b66f081ad058e36660ca80bb0132018c06b870f101e1cd43ac9223067223d40ce819b002206a413c8289051e0a2c68f92a11b31488e38887fd0e9e1c34406876500c637c612f9227061a4df417441ad832a4b3c05d81ad1b6d37860ca8d2508ee4d5c92381d91be20f6c6e74d25832a4b3c6db8dcb0596028c16c8287050607640fe8289244506560c98195259e37643b78475278906560c981d9259e4d0c9a08d251b8206541ed8de0a687064c0ec809900c6369c06b870f101e1cd46ea819303b24b3c6ec80bb01324d5c6e09343032a06740cd83d9079e046c08f81a91bba374c69f805d099605629d4c33906222ed20d6c25f03594e2e36d8dbaa447026403180d70e221ff43a780bb04be488c11f830d26f94d9606888fc8edf1dbc6f152cf89024a0e0c99390832b02640318193058e035c38887fd0f121c3c407873504de02ec068934311e2067408d801302420ef40ca8d569be3026403180d70e221ff43a7870f101e1cd4386880d0eca1bd405d8dab04be02040028007033a08fc1a482e899cb377c2708d56835b0ce4579419381a20b740d681931bd23394692936319cf336c6fb4ce59bd21174169846d06c24a5c327926286c3160c703419383b2064c1b081ad05a64d0403782dd017603446f28d2519ca339c9b24de5a7ae4c64675cdfb0e2b11dc6fa419386c206b416993410132018c0c9871526e2035c9db809900c606b49a082d306c2064c38a937101ae01bc05d80d11bca339e19c88f50db603d408b8e0a8e2b0b7403186450c9e1c542e493e31c120b1c1ed928c83270d840d693410132018c0c9835f26e2035c387880f0f2a0d841af81ad2682) (ReplayFast.packedGroup 6 0x7746f44d8980c6358c6e88dbf03ba0c446c487270fea1d4491382631c2937be16893191bc137a605080d1034e04ac08d922501761ab4031809d08d6183c6d58d3d1aaa05f418881650e4e1fd438980d701f2360c92a8d209bc302ec18980a101a2069c095811b244a018c6e88e131b12026c9b187270fea1c4c6f080d69bcb06b40688583031a06b405d80d11bca0294211803324124bca6f2c18d26e606b405d86ad01a2498c0d1876f05a24f0404d9379014203440d3811b244a02ec1898d63260a36fc18892b91bc303e431e476f8d9a1dba103c0bb274506b60d6820701e603b40c693410baa039c06881a700624ec2675c09b2571175605d86ad01a235dc6be929725bd081e05d81ad0ba603cc07386ad01a2081c6758d73034e00c41438dc70c1e37cc94b8df48ba703cc07380bb0d5a034423a93c908f235dc6fe81a70c1e00c41438dca840f06340d680f301a2081c94b93fe840f02ec189818d26e603cc07386ad01a2081c91281a70062046c09582871b8603e49e0863d0c1e363492a8d28840f117407980e701761ab46be8d691aea4b7c04e9339053a0a1c6b38d1703fa03e49af41ad81ce063406881ad040e174c3719225034e04ac9a0937101760c4c080845d00c64f0404d80d70e1a203437a93190202018c6b18d4b1c2a00f40be83ed00fd174e05d81ad040e0c4c0c693731bc1081e07980e701761ab410384790baa174a6f0c10108ba03cc07380d100c61b8c91281a70062046c09582871b8e36cc6ac8d4101360c440be926a9b87117405d86ad00c618ec04d80d70e221ff43928d890c1e36d46ad88f11a8536260318d631a9623c46df463b88ba03cc073806300e218ec6d58d55013a0c4406b926f25911b8e05d8d72835b03cc07680e7031a02ec35680d1035a48940d3803102560a1c9b8836104a21724371847919b634ce1ea810108ba03cc0738063032618ec6ad8d43013600f40be921e8dc7063437181ac86c303cc07380d1034e00c4143812b0236489405d86ad0dc611e41b08cdb83ba358c6ad8c9d8c1e35521b0d3710202117405d86ad00c60d841af809b01ae1c443fe87251bc2018c2eb8d631a9623c618892c686c3040422e80f301ce018c0c98e051b6a18ec6ad83611a851b8e07980e701a2069c018828726e200cc1ea81010902117405d8063062611fc21084252782026c0ca463d9b2e495469943618136080c188817d0c790d7e6e885d71b5506b605d86ad1afa06b49a0835e835b02ec6be82cf07aa040422e86ad1ad2175c0d6835fa5be11e497841ad8176018c99c829d1ace345c12d86e2834702ec979418d8c9e0b5405d80d10d9a063464e818d06c2193c05d81ad034633820d6c6cd0d96028404f80a51a2e115c9ce8d74834702ec06893d502260bb40d18d64831b0d84327888501760344336867701ce117423d847d062623c40c68d7706be37f491281a7013a357427d811b09c230941ad81ac91e302ec23e831308ba03b4073864f110a0b5406880630ba635cc04d82c7244a069c06b8d59023604ac3888d410ffa05f4392816519b60c446d9418d817611f4189847b08ba039c1b0864f110a0b54068866d0cee063431d8d751c02026c1639225034e356c27d811b09c230940d6c359257106364789341017611f4189845d01da039c327888505aa034403181ad244a069c018811b025609442e4818d03261e2c16387f51b9a355469e87271ac313849df41ad813a23c49a083d5017611f4189845d0c9e221416a82dd00c635ac16381ad01ae10ac3868d17101a1bd46bd932b264e09a404048f1817611f4189847b08ba039c327888505aa03446b08db50c7635d470082cb013623c26b0c0bb08fa0c4c22e80e705aa03446c49225034e00c41438d611b530b1c1658daa9ac30db404e83d50c9e2214031819301ae1c443fe87891ac20ef26c4c0bb08fa0c4c22e864f110a35a416581930823173c6bd43618c9e221416a80bb01a21b342088361193b35dc3b7c0a12486069c012812b193a03d21b0c64f110a104405d80d10d9a0d843b78d730142490c0d393d5025632723b7c64f110a1044670436185aa193c44284110c8a17243b782c7013602ec031846107aa4f1418980d706c21c34388880d0ffa1e843c492d9091635e470084250142107a442c0bb01a203e40808d8f1a5649546bb4411817611f4189847b08ba03b4073876f058e026c32780d100c6035c38887fd0e4a104466d88851aee0d7c91281a71aba046c0958ce789c24efc6a24cdb817603440318d73244a069c6ac8031023604ac6a0817d02ca0c3498b48858176034403183611aea380491281a71ab6046c09584e1277e350a208c76f01360b1c05d847d0626117403180d70e1e203c372847b01ce193c20889851b6e22146fe4411813602ec35680d100c635cc6d98df3034e080c208811b0256005c01e8d40930b02ec23e831308f6117407380d106c235d47008db511e348940d38d5b02360c44977476f8c9e0b5405d80d10d9a23c43b793411b9635ac6f480a12486069c095898527aa3276084811303a5261605d8d6b244a355405080d1034e04ac69e817d007a1ab4031847b08fa18ec6e685d308220f54270807f077a23f692486f48edf338447882d50176039c23d847d0ede174c31d831305962212478c0f902024f3a442c09d08ba))) (q (ReplayFast.packedGroup 6 0x1c9c019811b0256108c210845d08e611e4212841f01ae026c04b8d2124aa4ab220fc0630e1a1c4440687fd0f421c9420f8d5d19ce381a20fc3d50915068e05d80d100c635b46a692611afa03fc23780d70e221ff43c481a327c20d9c1b78d71079e0ef426c84e10b0e35e2208c0bb01a2018c9128d6d24c235f407f846f01ae1c443fe878903464f84019836706de35c41e7870886c301bc23d82db270e4e42103c1ad0176081c18984790e9d081e0c68da7035a029405d80d1040e37546b98db301fe48940d3825f02561dba103c18d035a369c10380a501a210440d3803308460d84239847927fd10466d382070176018c6be8d6d1ad24a8c23780ff04be068c9f0836f1ae20f3c9fa86ed001a09020d1c4790345081e05d80d100c611ec68a93e100660dbc9048d711ada35cc6b48d6b00820f3c07f825f01021bd4406874b08224a020d6c0bb0d5a06b42e99341040e489466d841f1be606b42e99341040e028406881a702560634393922501761ab429f9371083e018c04e85d50c76035a2eac0bb0d5a4d043b285d50c1e371a2eac70d101a1bd40318d4b007a05f403e826b1c29174e20f81ad031a02ec36486cb0dc648942e981dd0626499c6a745d3831a06b420f93730dc6028406881a702561c9c91285d3110a37522e9c1ad26e6063420f86e30ba6175431dc46908d6117c6928e0a8bab4ba4144809d014203440d3812b0236490c0d48727244a018c06b870d0e2220343fe87010dea1c942ea863b26ee354c69d80b102fa347c03e82a925a918ee04e8ce48bab018c6ab8d3f11e236b22e9c0a101a2069c095811b244a37a46c4441f835a063405d86ad083e4d0410392250e4e336c10380a101a2069c095922526e2498c03185d50c7637246ad8d43013600f40be80d70e1a203437a807f07aa174c2c1463b81a2160c9b88063013a035c386880d0dea02ec3569225014203440d3812b248606a423a85d30c764f6c307863c8bab081c05080d1034e04ac08d922524c602ec35680630baa027406b87110ffa1c943b2897d0c1e4c149df8d4a92fb018c69e8d611b991d9664e8d628bab018c6e48d5b1a86380404d817d09c24f7a29fcdd71b82183c6f1441f835a063405d9373083e14fc189874f06c2174a29fc18d035a4dcc20f80a101a2069c095811b00624894393853f0b0606b49b9818d083e0284912872701a2069c018811b025614fc931806312fa035c38887fd0e4a1d940d6818d26e6107c912897d014203440d3811b0e4e498c2ea898525d233961448ce492fb19dc33684fb0cea17b404e8e051ab6380495484e112f9339612f8063244126166eb93551aae339404e92b88bab107c05092250e4e03440d38031023604ac29f926300c617549e08de11bae026c10192a9274914fe07982871b85107e93180bb0d921b2c6be82071aea35a420f831324ce359220fc09d017635b407f938125e106b60c680bb01a206b420f898500de4e4416d8d730142490c0d380f5025614fa4c2c1ad0e9e06b40688583130934ce563834f158926160c681ad083e1b8c050922501a2490c39381a7004a04ac4c282d91b4e018c6998dad1b564ddc6a98d3b1b76026c0be92d701ae36f4386826b248134ce0c6841f0dc6028491280d10e4e069c0958da71a66097c3b7cd590ede3502699c18d1ba9261606886c90d9603d432f853f8d9a34ca29dc53f0a76461220fc1ad031a0344366841f0142490c0d38025025626149c882db01ea34ce08a810b03a526160d6841f244a1d3c0c68727014203440d3812b1b4e4e5c16c85d51bae22166da8d5b1a86097c3b7c31102fa48ea3a7c0bb01a2160c189472781a203fc93d93ae8bab0db4233809d1b4e028406881a70256046c912806301ae1c343878711101a203c3fe86f50dca1c943a785d50e4e1d966a98d3b256e4efa393c0a101a2069c095811b244a018c1018017007a34fc69a825f0622489a2eac0a101a2069c09592251b8234f46aa85d51b55107e0d6818d017635b46ba82c1013a107c9c882db0c8a17246bd828d062646446b2441f831a02ec6b680d10b0602ec6b4825f272e0b646b5820308ce027416080ff00c60c4c06b870d0e2220343fe87650e9e49e417441ad831a02ec068806301ce03b4079845d08ee11f44428313035a48940d38031023604ac1438751083e37546f98d591a8202740be80d70e1a1c4440687fd0dea1c949558165270a36ca20fc18d01e6039c06881ad034e00c414387510256489405d847d062611dc076841f04a217243934751858e0b046e047279a6638246e58dfd1bb2026c146463b910a018c69e8d551b9600f49c4441f81e6039c068818d035a069c01882870256046c91280bb08fa0c4c23b888508ba018c6d3863b0136035c386880d0dea107c4428db71aba35146ec85d582fa4aaa20fc18d1b4e02ec23e831308ee221407980e701a206b40d38031050e489408d812b0c76026c33c866d0656261469341ad8176038406881f91ac906360c680d10d9a1b2c0d6872726820b4c3b785d5040e1204052841f08464d2c9ea4727835a02ec0688de50e4e02942118d730066069a393cde5031a4dcc0d680bb0d5a034403186e3014248940d3876f023604ac1688def0b0e13646c48df10c1e36d46ad8d4304060c440be81690e4e1fd43a892a7048d37c69128dc91aaa) (q (ReplayFast.packedGroup 6 0x33ec08a81f32522467a14ec18d08ee160c14e441f8e26035a14ec1250822184436582b51b060ce46c2841f16b60a3c68d418d824a063414e8dab06721ab431d8dad1b5636dc36686cb056a115c68f842b051e2d5a356cd81053b04940c6829d25b6108a31ec45f2569108e211863b809a467a308c04d00d64aea211c6cd0d960ad422b84230672102c3088dd91c0e0a3c2a08b5a88171b2c15a8d231a5e15042058b5a8c2310ac5ab8c11051e15046ef44238d960ad46e08d211b9a372c2a0842b170e102e68e836180a2467a14ec125031a369c14e92db020a019c0ec80991b060ce4101840b0e1e203c39a875904f20a2494a83610352066c0cb812126d9102e6c7845f01ae040c6c24361809a041404f806b0d9a19b43658677252a03240e6929308a204a41fb9238853b049436686cb08ae073c96d86cb056a360c19c8d930a822a346088b5b015e346a0c6cda703b2026405d8cf91a0e33ec67e80670206117c19c820301ae1c3c40787350eb209e4144828f051633b467b809f00ae104492e810719de031408f81a9032d0496092818d053a35f436d9382853b35a416580671aea02740ea80f101de038c32786451af635dc2e4845f06c24ce414e82871ace345c0fe825d08150d866ba864f1aee117c07780f10c8a17246bd8d69017633cc0ea842301fa0d8468b44238596019c05d8cf326ea09741b18d66881703f43a9436380a247321b0c04d23990d7e6c986db06c50c3e9c78ada840f2eec5da840d175d0636336812501e2338433a85ed0cf2108c09280f119c219b433a85ed0d9a19e40c6832b040e079c308830f053a073c1af8d810622353a1afc35f06c24acc1afcbb917ce0644540430f8cda19d42f6835f061e36cc6d58dbd0672183c20546118cda19d42f686cd1b7e358c6fd83111c2a173c5dc8be7269a064414e81cf1501081e09280f119c2037407780e901c6081c29f93c106260a1a211cdb51c0a4aa4211832b1ab60c445dc834f1795108e0f69394861f0c4418783391aa90d7e1af81ad86724f620c6c12501e2338407780e303da14fc10381ad278104960c680bb19e6049405182d1035b108c143418d824a028c1688287004e4ce414e82830512063404c81d9035a043c1894337866e0ccc36b9184835b498c94380bb1a0a06b429f85d5822e174e23a80f48847043c211453f8176343c244c6db1a15063609280a305a20a1c05d848901c206342118cf28913028c1688287004e4faa0c6c099031a193c09280a305a20a0c144829d267209bc9438df90912338407080a305a2108c1434489817606b46824423804e0c4e00f8088835b02ec67c8d0719ee33b41658045085603f40d1d29901690496092818d03b206b20c6c1d9031a0c4a092c66d034619d42f68423035a19e4092832b067212246da8d5b1c0a4aa41888bb88913108c0d181ad0cf219b4092832b091114ee53b83511505122619c84890cda19d42f6830f1b7e183c975430f862235646b18765061d122633686750bda2eec5dc860f1b7e4fc46fd4423834606b433c866d024a0cac6e48dab1aaa0c441afcdd119c619d43368dc70bda0d7c5dc8be717de0cdc19985430a7a1b5c30686092309068e33c866d024a0cac0d18d751ad635a46a683111a6e18443058cdd0cda19dc0c68d7309f635e42708bb317c21b6419883350a75068e09281a30cf219b4195818d084619dc336818d09f6193c19c84891a4e4db429f8db51be6380418884e1176514fe33b866d09f61b34365936d0a8236ec6fb831117762ecc20684df175e383422b8451009a466a244c6770cda13ec244841f1b1912265da93331b760c446af44238cf219b419580bb19f233c48c993a8834719e4336832b1b9236ac6aa83111aaa19b433b818d1b8e13ec6e684e10a822f82092c125034606b220fc5411b250d8e9de8e1286c336cc2e58dbc840f0ce4103860f0db60d8a103c66d0cea17b46fd8e130a82081a0d6d3a11a6d068e0928361083e06b403681a2883f36340928361067219b433a85ed1b2e183c61d8d810bae362a103c3390db64fcc61741ad817619d43368cf91a0a343c19c860f0bda0c3c6814125a64a04920d1d1a325224832093c7950eb21cd42a080bb19f233641018339243209fc0d6819d27fa066a092cd6519c2193c1b08da924c2117423e82071b1a364c9438125101e15cc3c38d8b1b1e0db424483bc824b1e543ac87350a820ce490c81a304f209fc0ce819b08261b643118611024e04942b0834719be4612208c0bb19e90d8693083611b0602ec67d8dc91ba211ac6d5806700da36a420f80d7278246442088dca883f02ec67d8dd108d636ac033810f00da1c443fe87891b8e0db41af83bf078a0f1c26c808b003a05da049c05301250d860368ce11b92193c6e5845f1b56019c05d8cfb1b52498423e836101ae104607e8d21009a4aea1b0cdc91b8e0db46b58dcd0a82117c05d8cfb24c21c3c40787950826109c2158dc51a42014c95d4207a4c2360c6b2845d250e035c387880f0eb21cd423e80e105aa0bbc1448339035b09e40d1c011040606746da85411b75063623e8ce081a3018c06b80630e221ff4392938502c902ee0c680bb01a206b4103806f26821d441b081a324960c4a0d1c0a5017603440d18dfb1ae6069c019842308f24c620d1c0a501a2018c20881a3034e) (ReplayFast.packedGroup 6 0x4ac9859208824b049c037808b014204940f181a700621d5c98b442380660eda207c0a103d61752093c08b014204940f181a700624c340458125244a19e4336832b0142078c0d3801d004a49549839225024d0c4e05d8cfe824f044c0448d2701761b343658cf91a0a33c467d8311081a183c0938d0f0c9e115a13ec04f01421b3498841ad83a6490a092c1250115049e0938bc0824b1044087806b01421b340449231003a013c987408b811604946ba8d7300d2119c0d68d651ada35bc05d8cf3021a4d046b582c724c201bc1b080891ace007401c804d00a60a2c13c8d171ae2353407d842d03ba068a0d6c125011602ec679806f021e103c6b24125835a0494086808b00de19e41b08089009e0c2213cc06f03ca0c640ba412584fa0ce409281ad01164d0405d86cb19fa09e42118af317f20b845ad8cff056608241894423817646649c8427981761b243658d0f24ce09e2189c0bb1a060b6c037866d0cee093c18c92dd19e2464c68584fb1b3d09f60d6808b2682049403780bb19f604346e48dc10d9a1b2c1b080890566013c026929100a634f46908d1d1b8a11640d5842d14dd04960d6808b268201bc365811304fa108c189812502264cda211c0bb1a1e09e48c893dc853b13441db427d835a044c045806f017609f42078d0484fb022c0d6811300de09f414e840fa462044c16993410d960d8415b82ee8817079407a431380de0144906429d8672193c20580bb1a060a741b680bb1a06193c6838d0d07a601a419c82c702260b4c9a092610cea1b2c1779323051233dc2e0820126021d6c3fe8789077e1724322847d23262bcc2f98c2c853b02ec3278d0702261b343658ced08ae10ac4738c112326079c23e93d484fb193c04581ad268202ec36686cb19f6372c13e804f00a20134948921100a634f46cd84571a42371421581ab1b9e16bc557427d81764d0467d811324e106b60d68d8c840b082411a41ad811610449a0806f035a360c19c82050d9a1b2c027804d2522014c9688459151a2a442068a86840b044404441ada72206b404582d3268201bc05d86750cda1b2c1028d051b92381419c840f1be6178c70182510b96007c104918d1b4617046f585af186908160d6808b082209f49cd833901a6043c9a0937105a601bc6cb860f1862081440787f30c7e1724189427d81164d0493081ad0822043c0ec937105a601bc14e833904fa1c3c4078759276207f49ad9300853b043c9a0937105a64d046e78dd108d601bc33a866d1b8e178c034836d0b96094406b801f0539103e0d693dc84fb498c06b80691206183c6fd41ad9b1a022c16981ad08fa19142e4864f26824984208810f08160bbc144939b058e0ce4207827d1b1e362c6ca80fd06da0f4c68d83bf26461e1c6bf880f04021d64980427d86720b1c144840b03b2035c386870f101a203c3d087350eb209f49808011000e08040ce840d0346108c2458d8b07a63652211cda5055634aa207c47d00ca01a44148d5903da4f52205c46708be37d21afc3d3251906b66c6808b035a14fc08782d300de19d433685e306270c4c12841ad81164d04930864f0822102c6c382d3021e0bbc1449341277206b40ec835f01ae1c34387880d101e1e8439a8759081e381c6e5854106724c04008819c881f07649a0840f1b9a38446fb833926020f4c13e8011091610340ce440fa68219b433b85411a4e0c6427d93e72665102e2338d3886bf363c087806f01fa4afa0d6c0691b15049691882b681170d7c04581251ad235b405d8cf30d960d840d68d671ad60acc12c828b1a650d7e0458d64866f0b64322420780d60144046418d821a07e2093c34f040d022e0928127031a022c36486cb24cd022e09386eb031a049c05d833701161b6c68581ad821a01ac0518361035a022219bc0bb0cf219b46878e13021a1504693832b05cb07940fc4279817612220d6c01f009a4c74142408b824e0634045863b0a7d022e092818d0116049c20593c0811702ec67e8dc10116108a0c6cd8d031a03bc0718125024e19e433682e503da0cac0d6828304f20aa46c08cdf1b0a365c6a78d7f062209649c78d270a7a150c19b92f4835b19e4336832b1b02360c6cb8d4f062206b20c6c125024e063417243378c1a182419b8baa831b160c36486cb03190b96093835e853b1c443fe8789011a0f1c1df427981461b2c9278282831b11d432d4127831a049c16c80f1272d06363658125024e028c16c8283050e082c15c818d020e009c00f8da703b2026417280f508ee4a1c13c92bb05b2028c143820b05060a2405d8cf924be4b0c910427981764aec67e418d824a049c36580a305b20a0c143820b0572009c00f92bb0821049e9cc81251b4e076404c80bb024e34146da8dc900ce080c19c8d8d0c7637246eb86cb056a34a414780fb16b609e43ac880f0e1e035c2bd8e01232237f42308df2824f04940c6829d23221ab4045840b0c760ce48c881251b4e076404c80bb19f2464c685806708d2049c407870f0e9a035c6938bf9061a0b8c913440b867204946d381d901321b2c15a86d708160a3c07d8b5b115a2d7c2a0840f1b76035c10193508daf02ec8c98d3119d9022e19c8115232202ec365867719fa377c035854111ea0d841598d9d16b60a54691804d01924974045918d2366481c69f8dd31bba12cc60d46ad8176))))) (q (q (q (ReplayFast.packedGroup 6 0xda6bbd30323c535c62b785489adf1f0c3d684b69adb1a2c8f147a38ede1e8a6b3c7cb0f9a1eac332d2fb096e19948f14d6582a613526b1c5a50b4600da6a6c55b1a9935863d087589abf12042c54d5d8a2612d41bd845b0902164a6adc2eb27d135660aa83089aaf4c4c3544d558a5a47ca6a9c20b0501354604e809b1a85353e97d87ee9a9b026404b83450369352e3e18d45a5f6478a6a1c5990c313506033878d251648cc947800d048134fe04f810701e934f602c80c69a7707740ec81e11f7134e695287869a6f09ac69ac36d07b634ce1df8d3191fa02022e9c1e7022a174a697c06509c21f948e0816c9a571c843804d25808203fc13583e70101348e02083cf077e23f403f4d1f9ebe175c7ac4d1d809a031a68dc1e90262068268bc63508b1343e2e5863e9a1b04dc0d04d0b83d205d213dc0ff04be0b14101827a9a1304ac0f181b90341341e11a82f30609341607e8047085e02d2324c6490da9340e08982e49a030fe40484cff807e020267ec5ab0d0133ee04f81d099f303bc0fc4cf78aca1b5267ac78f077933ce9158240972f20141d8444d838e2e5a156c2ad089933c616a932299df48ac11f48f191e2090a676c2f10605339e01d83e1085e01fc672d3210165338e0f6817499c318b432686d499bf00748ce4cdd8036467266dc54f0dd1336616a82ee881701b420546518ca6194436a4c9d85924a3a61dc11705de30be079849897df158c36a4bb5867207640cb4bb38c5e0ada5cbc6530da929de0ac812d0605261629384a3240d25f61b483bc920720141da48f1a5120f0a456c11f0289221621780b29053158c268482185f61a0200bc167237e005a40ec10b0392112c063481b806a0eca303c7930e2e1bd43c786069033083411a4607810200241de438b84821d343aa876f0f1e1dc41c583c10a02181a40bc4e102d920562598146902713ac0bd427b851e00ec13d475b80a246723a8c7510eb520461b483be889b1134064480f8922197a406d1b90b6d13e60858449019109ee13d84f900f920161b983710d011ff60ed87928ff71b7c35f47f9809e46720d3c1ab034d1fde3b287cf0b150ca619481768feb045424c463b860218ea3a8d2cb0ea1150e0e185428fe70ce47fc43298d4a0c8a0d3c11f034d0c861908673065109161229289077d034603780d08347025c0d1475380ce1d4a3f8c06724d90a3604e828c8327119c0c946ed80d21bb23f5c4612351069e16381a68fd3026c98047e7813a4cd22e8c2cb0ba11f96234927e8fc711849da4291812e0a421f4c3eb07d10206031808080fb018c03e408380c6020a03fc06300fd021603180848b6b1a142da45b78d0a16da0cbc099032d08fe033823e816b025c05a40b7812e02da13dc09b04f5066604c8198833b02640ce43c180d20f021dfc069077d02c604b80b0882b027420a43bd80d20ef21e2c06907890f0e03483c2833702640cd424380ce090a123c067048d09060338240848b019c122416d80ca05b20b3c06502cd05a6032816882cb01940b24413813a104a059c097016512e634384b8897b1a1c25e44bb8d0e12ea25bc687096d09fe04d827e8833027420c46ab8d061aaa357c6830d5d12d634384b48b731a142dc45b18d0a16c22d9c6850b651f8603692768fb720143f047b7900a1eda396c8050e591f6640287d88ebb20543ae4761902a1d8239fc8150e7d1f463fe87e48e931ff43a4471d8ffa1c723c9c80d23911b8640686e08ef720343c947798ef61de23a1c77b0e851cc63bd87308f9f1f443e747b18fa21ec23a0c7d10e811f1e3fc87f08f7b1fe43f1479f8ff21e7a3c8c7f90f211e9e3fc87da8cd7208433547a190421faa3b8c7710fd11e6e3b887a68f071dc43c147958f8e1fda3c4c7c70fcd1dfe3fa87bc8dcb203c372476f901e1dfa3a3c80f0e8d1b1e40e86c68ecb206c363475d90261b1a3acc8110d8d1d5e40c86c68dd3205c363466b8ff619aa00bc6e9002d1b9637280168dc31b8400b475180ce35423a7c12100ca495a3a5c69d24051ce605191d88e6b028c8eb40cd813e0332064c09f0191093e037824e883b029420e4421814a108212bc06f04ad094e037825284a301bc128425580de0952143c0a3050d0a0605182808507028c141428581460a120bac06d02e905ee036817a812301ac04840c7813e031a062c09f0189032e04f80ca82f301b40bc417780da05da046c06b0119068605081a0834b02840d247338d3647ca393c05123291c96029919a8e2702ec685471181763422387c0bb1a0d1c3605d8d028e1302ec6804703817633ea375c0bb19f11b8e05d8cf68db302ec67846d7817633ca356c0bb1a1911ae036846a8c7b0c04874463b9c7e06ac714460d83ca1826036923e8bab03fc955457b820e07e22a1c10703e514fe03681e502e914f6295869d0d6d122679781ab1ee9069e04d81d90672069c0cb446b809a483213ec63508a106b60e181f4834f09fc3ae8738824f15cc5cb41258ee21e6a06bc80d0e65022e04b80fb053601140584089824a022c05080bb0112078c0d38025003a4834682809d03c6490c0dc81a924aa489405d8cfd19e24b146768cef058201940ee8043024e02c4381880f0e1e18f406b8d0708d24644685412781760a2414792e919f502260458411024e09f403586cd01124aec06e81ac824f) (q (ReplayFast.packedGroup 6 0x4b5274bc06f00d60f441f58e96a60f13fc288893ca60b4dbc17350cba60a4bc496a90ca911743444455305a5e220fc96a851110894c060379030a5e34bc4284851f12794bc641f8505108d4b5603684a309ed432e28a851f1275222e44590cb01d2036c0fc9078a4cb098c8b350cba5aa499426f888b25e20604416806f2196098c8aa52f180da01ac7728e5909be3b4a932d26501d2036c03592eb83f239f2932d26525ab03a406d806d03f23f12932c06d111613cc07480db03f2211c0c09078a2d71614760488ba1a2222a8b1c06d229601ac739514b9ede05f47de50dd848e48f40b64875a30e21d2868c0ed01d2160a834c0ed01b618b424c488b91163e547ec92d520fe41a41ed88909fb301ac73e4f9581d2235e06d81f8911703b407480db0a56161444581f900da458c7e2488b8dbe4bac07480ed0a56161486e92f125de235c868914b0c8e3e5496a888a9f2b01ac38980e901b601b40f986d5038a3b047ec817d1f29235e07480ed0b0a01b446b926512f5458e07480db03f24b54196887ea1bb03a406d806f03f240ca86dd14b21b6432c2e590dca297452c8aa85cd22ad452e2e785d722d5434603791632296173c86852ff9bb21f22979c351121d4bbe34d8dcea5d74bbc9788831a5d620c2978c06f00da0c82977d2eb065a20c2975c35110754ba612c8eb2a5bf111436a52dda58e213296cce6f04c239c296bc26304d6409a96ac06f00d640cc73e826320fd4876037806b243938e67c78e3904c63e0a968c851107e0eec423487f905a226c0b1887ea59f097c12d908ea59b18cc1178dab06054b26037806d05e20c9a963c06f258b16842f4510180d63ae412f91009117222c35c869f25870d4443f52bfa33a007c12746fb8df61e2c1ea83bd001201fa95ec2bf1a814aee3768240a56f0da41e583bca56b07fc959c2cd04814a5e0269296a453014c91452afa08e097c81a52ab81e24fba954c0e101be191239dc4410e0f0dbc20e42bda402093a002c339051e1c1c0cb800500220af2383c73b24b61d7c38387e9000e02c2378c54103390af615e86f0a54f075c090816ca5470ddc34052a1858a091a32ec05d07660edc26584028cb31964367865ca53307740b65297820a02324b4c969028221c294ac06f04a200b407a529390021f5c2d8529189464a263528680a50f013c04752838a5a481a940c5990b6116de1c08da48963199c25885b6a4fb0d1c93e527f8b4216fa6d9c5c10b7e017c6d9527d8c5202bc21bc7570f3e10da93dc6a509e149e617a814f061115162a7856f0a8949de31a80c3056949c61c983a5006d108e00e8422a4df0164066526d9d2a42d41e790b68bb718e42ed4cf399e60202933d0ed1eae0a3c8824fdf8b8219f418149778ade25da78ac52b0d753c467ef8f15084e3c427efc42b085a3f7a932c1631fb1498e0729261805a093a92fc67f0609489e6f8858c9b5336a4913525d8c4621da92bc56708ad48ae314922aa4ab1d74927c8010d5d491e31088c0a483027c05191d78c66475a7f7cf6d06723fba91fc6d3056948ee04f80a10aca05540e852398d4213da66ec0d919b93fbe0508fee9a8b351437452038b3216ca7b6c0a3240648e40d58f6ca473027c0518f26a46b029404446658aae1992918c6e925f635b2332c6830a261d9437487b10cc948ae311895ea44f1454911c49f096d487e24e8503096d48767b58e3504c63df290cc30103953f3e139840d1f9e0c4485552178da6073a7f7cfef06223ed27f7c0a11fdd484631782b4a41b1d5c3d385b0a407028c0508ff0a3b30d641a788cc9a6b119c69a51d7845e0ada8e8c67d061147263d8880922e146a6289896e8d771a7435d51a38056038c0ba519b9b5212d26abc6831aad46660d58f32a32b0b5c1088250a3270f9c13485af1629463602c80c8a30b2c9458d837f1621085e10b82190d0143a610482508833119c1b683c51b4210627dcc5d707853dd613590c09ebf03ec70e421f84b607fc10f4f5982120a9c0644e158226384e0f380f49c2300cc6f2916f02b1382e8c086aa9c1301b42794e078b3216da702c05f1205380e21584271dfd380697f85468e37051438d807e9bfb04540838f049a6311841ea8d31078537ee01d8df9885602ca378c28f01624cb43784df783ae04840cb4df5a42e122a6f9d321016137c63e78764902b012440a4def823a04847784137826e48226f5c05f006d37a610082950de137962d38de38d461a026f0c46f0b960efa6efc10901910abe15781c3061137762b380c303a537668bc86dc9baf2a241a28bf49bab165c2d94dd3893a13fc25b4dd18f9e209a6e7c6df0d71373634591fe9b971cfc3e54dc9899e371e33d85be9b8b1f046e1c7cb0b19370631786d49b7f1f643f74dbd9b5212f21dcc62b0cbd0ebe1d78021077136ee36f86d49b6f042c0644db580b211046d9c36f076136b635b866f0b8136ae33e85c49b531ec43b24da78c5616fc33786b69aa315bc2a7858c925b187c6a848ff91fe24b26d2c7ab0fae16c433384b49b4718ac36a48ff869e23fa6cfc22f0611367611785c09b371a9427d4d978d4a0c926c9c3a11b1b128c26947c78eae1f1c30c4d8b8cf617042df805f06e20ec26c4c4a309a136164008d6c9b070e9c2e24d818b4616fa3cec7a10f3935fe3e5858a9af70e848e84d798b4a) (ReplayFast.packedGroup 6 0x395e9dd86b525bd38ee1e3806f00d60c4c74b8e5721ae38ec75c934d0daa1b7c325911f1152179c9bb4e3b9cae0f1c74e8e9700d617ac76c8e3b00d600a400c83b108723aec22484251d860db4035806d1c9a077c0378e9508da0c4c0748061004a173c3f28787082e104c2a08e65034219440dc8ead1ebe098495e4ed9878e00a400c8e9d076201ac189896326a24b7c36f85389d3b01ac4b184cb26aa38ea72bc06b1d3a3b6472b8ebc9db33a741ea8dc29d3b01ac75c911b07da447a74bc06b06260f1c4b186d1098e3a7474b936b1f213a760358313098e1b449b58e3a9d2f0f1c014801912c6131c1d8844507aa395e1ed91289c8719fc33984fa9c7b38f475c83e5222538f61ec83cb1d6d38b634791e292c7258c71685eb0ad638241e380ed01b612642228e3d25e201ac7218fa3079e3e7a71ece2d0d9a1b4c1e3896301da036c24c86d126b1258e71685eb0ad638249bc8e3d1cae3a5c9c19067078e01b498383e507d644bc7f084cd09ba258a74bc56b1cae38241e3806b1d2e4c1c1ec83d109b60f2c4b184cd1d913a5e2b58e0900de01b49c283d5219e3f9c18084e12136096c44d4e5781d2036c0e281f29c5b17ac9c38e2d1cae4e0403593889caf15ac704806d26f63a5c72b83eb1fc2441c26e8e9c9caf3e548334e2d8bd64e1c7168e570ad6382498c806f00da3d6c1ed910f21b23b647f54f5b8ad6382498c83c701da036c24c806f00da01847d191091fc643249b180ff03be097c15f84390892450c7ad809d08d2488414d90989caf38b49c385eb0ad63824037806d1cae44747eb90bd22063b662708e9d84be226a72bc5eb0ad63824037806d07b23f5485b910109ba226a716d3870bd615ac70483c725e20f1c07680db093201bc036806b00c23ac47688e571d3a11b40ef8ee7079a173c1308ecb0872112476c8e2d0fca03ec95e43e387ae0f8c7625319878e4bc271ece3d26323e8c1f58fa0a6330f641ea8fac9c7b01ac98c8e3ca6f34de49c683d9224f0f54893538da23a4e2e1f5911aa70f01ac9c3938126be4e268e58ed4a70301ac9bd91cb27020f447705387a6e219429b1d36322620fbc899536387ca4d8a89ec3cf07b60f6489e537b87b24dea9c2c06b1cf54e0e0358e76a70301ac8e58ee6a6f70f541ed9160a537080c3a942c5858a4a6a84cc30121314dae014801926d54de60358eb91d7e0f4475e53778bea22829baced507963b3296fc4cb25be4dce265936ea6e303b40148ed7a7c20222715ced7085a38aa911c55124454dbe0148019076a18c41d8536da09e0f54825536b876a0ec431892dea6cb3b0c1e68eb69bb31aa46ec87fea6c70f9c8a94e9780de432474b90c6a6bf4d7c1f583ed22a54d7e8a483ef22993e9671e83ed1f494c6672183d11c814c4e1e68ec8a5bb166430f85b2a3f321548f191f90d5e1a2442885fb25b917ae2f5931302be4c642c887cd25f61cb40c4882d22e621529adc5a10b8126362fa85fb13194d662b192dea5d319ec33784f69d3f4ba474f52df804a00648c38158a5ab165c2d8521b8596486a834c97f12e21a8496a47138c964b7a2f5c5eb078e03a406d87131f320fbc1f3906903f2419a834c15f27763e9e7ca90589f333e548354713879e0f6c3898f879f2a4182389c3d907b617ac1e3815f01d2036c9dd81f920f517ae2f583db21a23eca2f5d313078e1c4c07680db00de3e847c38fa5093241a41f382631f3211142f58fa70c961b522f5cfa500de3e1c31b85cd1142179e2f5866f0bcd4d5e2b18d88a6ab3e449a8c3db1f2d446688c83e7079e447a88cd11307b6446288ac3cf22294d3603790b704c6447a11dc097007602cc38287010df249cc3c9807d047605927fbcff703563cb29a5c6af0b32187c949533380da3efc995c17d1ee54c9e3a38222a63b1a2c36e53198a3a147c42a52f381d2036c964c1f91ced458e31a80c308b5435e01480190c5a18ac1d94ed38aca4e4a72fc36d08251c4e07680e900d6160c3894e1d9c6a38740d58e5e919f03a406d81f922c5222e9328eb882bf435c445815f0a564b2446792f311a703a406d81f911a5370e0358eb907a63b0a25cc06b0971233e07480db03f2233c469d31d263112e672283d31c79057e6e190d71da64cac9998163097214b40af44b9a656370c9998163264e05f486b84fd11161204035853107fe0dec25c92c911a512e624e84b926871eac3e593358aae1632999d3271b864cac0be8ed321ae13f4445848100d624f429683ff12c60dec2ab932d8b1a479c25e4d33802a001c699532b81d2036c0fc80ed00da16147e2532781d2036c0fc80ed00d6161473e4ed381d2222c07685851da54c761f6931b87aa41aa98cc06b1cfe0f4c73b4dc39116370c989d0d11da5370e86b84fd11161204035883f0a5614b41ff8847108a0dec24e8557096a1eac6e153118c5616fa987c04100fe49161c4876f0ded057e96488ce82bb057c0ae9244a4cb0f541f09112a2ab1bd492483bc9da701ac932915507da3b4a932c3d507a63baa86bd31911161204035931321a24c3c988806f24ca435a98cd311111643440358ee507aa454298bc49d09694c4e2018890a6234c3c44583eb090201ac9888181080620fa964c69f065a4b22988c0e901b607e403690d11f894c3e07480db00d607e48688e7c9a470da4691530d8d3a))) (q (ReplayFast.packedGroup 6 0x34ba687c46f1a1d064e08081929fc3187c7f04fa189023e827c8c11f1f21432e27e90ca9c77011471d516385a64afa718c3db1c6144f689e93628de3076c378421f807e087a7dcc46f1f71221607e88849ae3153c6b8480f8c5a203a673c0fd19cd1fa616387e88fcf119c3f347e580d21f92703c54f2349374e0f5924a9afb159c8b14d7583ca05da6b9c61f1c0d35ae2ab8dd29a1704c468542ad82160ab2148c0f9052135a604c809d1aea35cc04d8d6b268235a468a8d7d0cea19b48e552bb834a00cc92192b381e23b5a8c4c68323114a860f58ec0a52714a498652478c52491a40ec055103943462eb90d0a3f311f416c80f4a397175c2f688fea3330824127460da4f618328bdc527099d45ae2f9821d0c4e37528a1c2d304a905262598148a2334d5c1d951138412094a884c0f901664c8404051078cfa17a2880c0ff21a1435e1b483c08197042c06550d19a664aea864c2032541375e6eb833d06822a62820c33d06822a6a556c55115593f8e892912d0c1e43b27f0c3831c0d2ab62af855d15593f568cc8ffc934f28c42aa89a69f430f547194f998d4616842f14f959f2a472a1f4cf951dc20fa47734f95a6f64d7a587c38307022c3a03ec03b00f934760828d1c9ebf082c11a4f2d8d0220146f9c5a9006d37663458dd88e6b084439a407d81f237cc03e4ec18272482275dc04b07be16bc1c44ea58c5e0bba74bc2d304a1399631285b09caf1a342cb92930d5539362cb87cb0f921f5c8bc85b10b961b724c6c625230525ee2eb92b2804f01b403580271e5a25ec7ca8e4892f70f6c0368f951f8d1d262b381d284431c143a4822090eb0bc418440279f2a21d479683db079e009c83048d38ac6135243acf2d004e3a5a418c1bb018d12e60b38723246e052211dc551093e12d2013c8d3078e08ec0138f2d097203b406d806f00d620c40be8e4d10ea25ec72b8f951cde39e42e78997131a0e9c24c4e5782fa0f1c03785e71cca435c72b4e6580d63e543258e789caf05f41e38875098e4dc436a4875a6e200a400c83b507624dbc73288750b424b1c72086b30a6921d6037806b1c9a21d42e78f951cdd21d64b6814110e925ee35983c70a52057c270897b12f239342ff889a9c9b01ac72b497b81da036c037806b074e4b1c24c897b1dc2173c74d483184763cb44188e4d0a523f540af4e4d804e08ec41886b311a60f1c1bd84fd1e5a01b40148019076a211496392d102be155c2b584fb093612d43d587cb0b2520c61e3823b0a72234c11d84fd078e01b425f853723f220243e785910ad613ec35288309c4b1b748bd91e29be337c42c948cf879e44e2423c7ab096917562568680847712e4423817d1e5a08ec2b584e11f3108ee11d8847097205f40af885484770f1c07680db119e12642128f2d108e0f6425c817d07b60f5408e806f00c21abc40487cf227a436420d85d522ba3d8c23380f90b22164c0ef855b0475233e9c08f2c908f12e44678f2d02fe137c036884709e615ac0af851d10a9370e3e78776919f01ac7ca8e7a80f319c433f832a804f009c25c813d119d009e0358079004e370c75e40279e5a01ac013807926c9009e25c806b00da01e4726811d1e5a0f1c2ea8e2500863d7c21284391d760db401387231fc2077c8688ec0804f025c037806b1d2a03ac0308027254a1b947d081ff1d4a3a1c1408289054a02d407d8eac9fc301e403584b900da3934796811d01da03a40b384d909c245aa7afc3c701da036c24c45d581da036c9b440798baa01e441645d59e5a0f6c1ea91291e5a0f6c7f084b900de43042ea910500d60c4c1e3905501da036c24c8f5f0ca13f8679683db07aa12e401e83c701da03ac06d806f00da018401386f7254a44648608fdb2252047424c8425087211248928f5706da02d47d08289050243b27eac4e1108d3e9e0ef84e102cd3cb67ca8f2c9c6738cc1f083e722993d7e07480db0ace07da796cf5f09723e9c8208f2d1faa41ac1e380ed01b60fb424c90649fab3f548354f2d807a3cb407c8fe31fc21c140588289213303ac06d82ee9fc33cb407c806f205a04f4999803d1fc13f8e0748025035206847fb4fe18df201f4131906a9f4f12e47af813d00de40b412f8fa69fab0fb41f39065089241627d3d33310593e9695280b09f43026c10186e49f3f1a941954f999c12211a7c8c0430356051a7c3c5bf0bd719ec26a44b9897217ac74b8f5f80d64bca74bc06b1d2e3e5473a4e9780d60f3472bcf951cfd390603786a10bd138c61e993128bd738c41f385eb1f3138fe35084fa9c770a6c05a4e33a25e0fb48994e31897217ac7d349638c5649fa2f5c3db079e3e1c25cc963078e03b406d80290032395c2f583b1099612e41ea83db09323eba25cc06b078e00a400c83b1099603b406d84b9093239022f5ce3b12c617ac2b583c70052006471884cb26e60ed418085c1099619d476c92df0d6a14d2718ce970bd6395c71883db1f2a3df2718c06b084a11b4074806f00da01840128e411c6238dc2228439089238fc1b68e450b9e1f943c384170826150471981a11f2a074a74bce5700d60f541e98e449caf01ac74b8e571f4a3e827adc1ff047d395e035870d1c76258c1e380290032132c72b83b09db301b474ec67b0cde13ea74bc3c700d61c3471d896301da036c24c8e571f2a3dca732c6b50a71) (q (ReplayFast.packedGroup 6 0x3f0a34cc69902c650e2a55c32f060950e62b69438a9534e347f05439a872151a6e7c32d1b9d529e05f8748a94b14a46c454a3870608eaa50c69d0a5647ca909c6df0d3e484aa4fd1e7047552762b39496a93714ac35e52ffa5fe16329ffc55727fd049e2b78126a93315bc2b98a3aa89315bca2454978c5a36ea30ac5990c29323e8dc92808fa7155c2a78c8e8e631cc43e954958a9e5212a49c10d03a550e6a1c84e4a92311ec9e5d2a327c145f63d6917c886b103421a4ba197421ba25c6d3cb1719523e5b5821d1609523632f836307fd522e09e84fd096d51de16d82bc991b51dc64685091435325e28f8c96a4170dec905548981e21262a43c4a9231550a63438515285152161a193e70d8d520e23c8d48a90312a4340547f88e63522a3ed2370f0d51ee19691f6a8f31efc2a354778a0a147c517547582a208cc18451e98d721afc34e85308f870df4242851123d208ea3d6c7c30f5a08eaa39d45f00b20742a38c485289551be93885bea8db0e942e1546b841217a29e6c75d279951a623c841ca8cf16849d7546585b6093a370c6e10efa0e22a31c5a10b855186315935aa6e718ac2e347af8aae4dca3cfc49f081a14441be8485096a10d43cf87aea3ab47548f14b93a8c218a43108b92a8c332c43118b84a2fb127c8be545f839a074408380c8a8bb007c01a83b0a6e715642a78cac9bc716846f14c858ab232126a5c40d1a954c2624f9308964f2c9c2fa85f71621324e28a92fc964f324c3008b269887147462152fd9446144451c483f804e20fa968d2d126e64bf29acc55726b1516e24a8456a8b304548fd52fd9986141464b4d7fa5fa15b46bf54578d0635129c9c5650c5616fc33d93929737277c2848b9aa8ab29242848cd0943b1484283851d1439514e070857e99f7028467d545183f2073a514c5590a9e28a22bdc1cd0af607429d2d3a508b1513e1688280a89b038c2c1544b8a3e37c25d4cba90c42188c5c74ba9975218a465f54498ae6319aa23c671097e1adaa22c57926394e063189380a887062c2a554418eba50fe3b98364a68713fc9a152d3a5a60ffaa1ec57323f950ee1b78420a71f128c9c754398f6e1f0aa1bc55b036550d63138e56a0af415c36d9052a74315bc9d0538f8a524e3aa19c6df0c86179ca18c2d30cad50be2a78559196d372e6e581b6a85b1a8c2d48680957b153c2ad8abca85701ec0c4541f8cf619c4a0f54278ac6509aa14c3431be1509e05f83a908b550962a7855918a1508e2fd8afca843153c54e541f849617b2a0ec37b09a9506e1bd8e0aa8330dbca0bc05d076550562ad8878a827156c55154118d0648c2a07c6a10d014fde30f93f6a81b11ec32c4aaf8ab2156c557540b8ab2156c54b54098d463cb2a03c05f00b613529e9c62b27a54ffe2a78b90a79f153c2ad8ab69c17187c7059280a45f4f3c91793fea80b189c3ae5403893a33428fdc56723f5500602f83b4a7ff18e434986dca7fb127c8cd53fb870636928c1c21d23054fe62488d7ca7ef188c5b653f38c6e19629f8c4e11e11458e0879162a7df1e243c647b18f621f729f6c5730db94fae1778658a7d3165c972c68d25c917662cf86390bb135e62e385c1075635e29a2d3450cbd4d3e9a7865ea7cf1de499d53e58d3a47ca9f1c113232e0bba8cdc68723354f7e05381b68f671ecc3988188a7bb1a8427853db892219529ecc6370ca94ec634693b0a7af015c06652a386ea4a8a9e9c6df0ca94f469ad85e70cb23e6492c53cb8c3e4f2a9e7c59f0c72184a65cc11705dd2e863ec8fe0971b2e84313862517192e865d0862919714f2e311862117110a863b182a0a793155c2ad855915554f1e02b80c6a78b188430f8cbaa783042c06353bfa3021aba3d8c7b109794ef66d2924ea7730ddc2d553b788e611ec32d53b588e610729d9c0a705714ec62f786aaa68715cc9a18d6aa75f1a842f153ad87f6014c20153a9a37216ca306c60d09e54e1e06f80e1270d4e9e30085f51671455e31c91569ba337442c553a5a7c211cc22d53a38b1a474c35453a18ae6332a6b2c563075235924a7c027129d243e013890e929b009c4a6539f806200cc14380f327c14e7607780f1270d370e6e183649aff1f046bf539b8cf6178a9ccc4a9006d4e5e99f91e29a87187c6a1539586ee4f826aec567100220243d587cf1ab94e3e34e84f0a71b1ec43ee538986ee0dbc2df42198432082c2e05387850e4e1601a93e09a971a2c2898d4b26dd4c369868824a70719ec33784f0a7030e7493f537b90021aaa6b7d36f093e144c6b753798b424dda8abc57922ad4dde34d85e2a2af0eec8ab4cc18ade15cc66052c78a2a4b1a9b9c5070a3a32329b7c49f0a894dae25586809f2b14e427843e99f2a0fa29b4c4ab02e2366a9b2d19d07fd4d8e0818194a6bf05048ff53598a2612f29aad1d30d5d4d468e985928bb30eec2ec534d8b3e18e430d53338ae6163261cc34f18714c661cf845aa62712441ce83fea61b4bec97b530783c603d2979c75d10024bda978c5110a26329a96fc68b23054b5e40086a89277009c49d52d18a22144c27f8c9aa58f144427f8a1ca57f141c51752bd83c607da002c2c1000949f62b0927c9a6f119c69b41498092052272bc5ef1cad1bee08086faa55f043404851cba5ae4aba174c10305d134c60808d30a34b07ac2c14d2f83be) (ReplayFast.packedGroup 6 0x4d6c72086a1231654542558cb781121a0264fcdb516ee049c14484f913a218ac9ad8059013e00a4019839706e2463406e81070212197c04486d1193e4b44904945f0602414264fc6a109ee3cb427882f119c52dde093828909f227442d0862b00b2027c27e85390aca0e9c1cc84cb097e463406d81090cb2197c31b86c928be062ca8a86811bc61a243508b77285e53546378cb718ed2dde8f187ff22f24d9ca78412793a218ac9ad8059013e049c6688b77181b0e9c1cc918d01b608aca774b91a31654546064b779b6a049c66889d10c5613e402c929716ee0ec45c88567011233849e84b91824e334445a862b13a24d6c04f929709f22ddc8c5814b00b25454182837b0cb2197c31b86c929f20cbc6f1849b07d22e445c14b77872e0fa45b18b7717022dd45c18b550d0e144c2ab86210d160cf46a24b918d16478c71288010f562e42093c9d10b4218ac02c809f09fa14e41d38399097e334427c918d01b6042432c865f0c6e1b24a8a86811bc61a840938b7306a22d42093c1271c49303e351950f0d012f3e315822f26b52ef65de8bce981b052c18249d193a20a2404f805909f2546c2dd822b2a4236d429c821b252e029c60782dd02120bbc06480eb01120e5ca8a803702960fa4182876125a2432c19747618ec235b49674761aa4620043b082a30c46312c1a78c0c981f2744144809f00b213e4a8d85bb045654846da853906f64a5c32c86372552541c04480c9084a0e5c1f48c9f25a214448658bac97a32f441ac8c0e975b0d441a78bacaa4b144c59350cb85e22e9c35290cb2315327e64f9523867e0d0c5f8552189f20e9c8c6951f821254769548658aa3718aca8c80db01d603b432293eaaa0715cc6155501807a01fa64fcc9f259f31341a78c0e993f4a5c341868b1c4a478c40087ab03c24b3c593823b0aae1d743118c9ea9cf51241a794e6a59f4574773916121b2443c04e845f00c603fc1658194861f542c1874ead9d5a3a1c9679084a9cb14746024b7b98ca0d3c6114b79826a1a024e8c059252e027c3158cd109f22de408480c905de159c22083a7072e03ac07780892a2a54642dd918b02960c144e8832e95a72dec3008ad293a3052c5d3853903f215ec1f4813129ca27426bfc3d307da3ae25d3c6a526d52de666884f90cb22de423d873a95a717d45694b798c56334427c865f0da2196402c9297013e22d4a8c92a901920e9c1cb918b2a2a052ca81830516f20cba5bdcba70bf22b5a5bcc14b26d214dca7c950107d2062c5bc8b771afe2deaa8cc5c10cfa168c2d283092a2f052c01b551585e60bd401b54ff873253faa87c2f72a1d13e602c84f8a7ff0c5c3404b91a7fe15bc25a8b90a9f327546494eada9f23ab2a89d1690db6459aa88c4770931543e17c8036aa1b11d424c4cd1845e3342598c57316662c4c2fa8b30aa170d441ac8aeaaa0307342bd92ab2a0154260138890aa0f0b6c1285505a1f60ce480b550388fa160ca80c0ef0c89320636e8693187b30f41a78c809c4b1a2c71254ff82aa53f2668ccd129fe14dc0aa85650c56134433d85c0a9ff33448f684cb29d54bf62ac92fca9b7536c2bd4bcf98020d645e752fd890a164a668c059018618ac1d885a30b81325e2b98cd09927324c64b92fca9ab0d3ca6a54fda4f20c241798036a9f72f3431c8bca8f3f18843cf54f984ca096474a54f782aa0c2a64ac219050d316e62d8c949a6f3d548819123217a447475f80fb0b9e00ec69b54f59d86441412f90c0a9e71a9425582f90d0153c6a2486dca6cf4d9c36e54ef8aca45bc01b814d09a11f0e3d787c2a9db160c2be81ed1f3d53ae185830905e20cbaa74d4e918454d9e1a89366a9d3305c1be8c0ea4af030c92b407d9d7e01f47aa54e7981215e4603537f869e4dfa621c513176114466218c4d0a223192621c51318851f0ea6e87c2a9cb3234963d4391ef132369638c8c9d5b42bc9678eaca9c7071c36a54e197ea0d645e14bbd86a20d3c5de54df82e6366aa6ec56f18ed5356a6a8c3291c70d3c471412d825a04bc34054cfa99e42bc1318eaca9b7079c0e654d98ace345aa6bd2090395535665b8c2aa9a707e40e547c398b231dc63287c31899534609984f6a99f09841358e94a61b4c3498e4c95992a319262dcc5b0a02316c28d8a0c98b7316c2878a0a992b31bc2818a1693ab275428b851b13a127565bb852313a928de2898c950a4628da21ec43d0da9323e1c08c8ea99b1a842f254cb89ee338c27854c988064eb48ce48b5804e22d2a63c26f080e1862309c5990c2553160aa94aaa2fb1a2c8be52318c3e1a1491854798d461792700c49f093a319a662d4790eb1139634a84e50db932de34a85790942380436e4cb3996e15442a98cb2996f33142ae8cb6a987127c2508cc2a983159426854bd8a0e52f2a5fc6a5042d52f62908a3ca9771a843408df38b4e37caa5cd42d006d1ee61ca84d489cb1ee42724f2d8d423cb28bec61f043a45f28c1c5990c3e460a9dfd3bf0b6552b630f94ac8fab141c2908a3a8a9335cc20687d50f7e1522a5bc5271b111a662508698a96b017c40c51838bfa460aa59c62d08b552c61c187b11fc152be2548de4a71b4e3411d54a38f56528a905c5fd15b9480e10e92030d5d45f62fe94ac9aff15b42ab8d7f241645f25d0c685174152b63549203a302480aa1cce7b02fa)))) (q (q (ReplayFast.packedGroup 6 0x11cc24c40bd8d4617a203ec0bd00fa08bc10c508b875a53fa7aad0992145376e21080888453169411485c09b6f4d042f28d898c860a1a67cc0df19f1325e2b78c969a6f352404442198c560adc10c8b7e99f716947004ce18d4a5202649d0a11dce096c86c4b91a552196a5bfc2b705720bac14348e38ae61fda3d6c23317211e7e3d6936e8a23074c0e7814b0f3d0a361788de480fb01f427e828d0a2205546c488e3129e009c283893c8a2301f4649807d16fe1442659c31d0d0131262fb8c489593452c73949d18caa336432f43f180f60fc246bc68b23c620043d588d7069e2d6411d8b5a91af2d9c11d8b6a80fb01f414680bd02aa07440e981e311ae238e315828d02aa33ec47188b7017a074c4e881d091c7135433d88e293a3078c1d694ff04562e448c5916f29de04c4197853725561a942c184fa91c722dc26a85c5094e462a45bc399094a135245ac6290c4630523e1c54f0ab230423a4c6290c46315a19ac6a126d501f614680bd0c561d2403e845908b611cc6db407d8e9201f414680bd0c5616fc6c5866f06691e7e0508036866b14e44718ba90f861e7c1a1814b03a204c427b83348e9301f44a7828d017a18ac4718ac9075632cc51b88b708ae483c29c84950e22194445a830103a227443a448b78c5622dc14f8db69967546405190fd19c12b2605e807d11c60a348e7879f99662ea43e18ac90f3e0b8429c8ddb2909338629c8f3695934eac90490ca91c72d841a78b72916b43ac881828f1ea901f605e828d1a6e22d447188b70c5601f422c8457072e1254564814b231602846704ac983a2074c4e8c1e303f101f605e85391a6e22d445b8a370d0606a44e88301250e44ac89190eb22063d5475f828f04d62b545658ac500fa2b1c564860b0ab20cf4a3849d1817a0a3469b81d103a6078c4a691cf12c64aac0fc87f52a3925360f19208916f18ac45b8f4f1b6d238e487802711c522de6d985a3084122d6315935b0b8219f42d185a528ea14e418489d102964a1c45a894d006e3b9c417887d00f622da7a4c0d919c3038ca284ad3814a33824e8cf490b812536569894d13a13d3e246940c9e9316941428f379e6e43947a7829521213cde79b828b05363d2279bcf37051e422a84fc351069e2d0a84cc6db213d3cb62ab85929a6f0a3405e862b053e34dc04486512756432c87e845721323cb40199208a1974c940e74f2da1963cb287ec0d901ca0bba865d18b02964c940e94f2d8b82171c33e9475076134de3158d371b6f4f842d183970b7d34de20e85a31b6530ee89d86db227d0a7e0798db6851b0a7c2b386d10c5630ec14681150cbd30ee14f8113275607e25bbc053011d0a7e2b2829f0fa714445bf8c92853f43f4315829f0ace2ddc86582330aca1b3436880bd1b160a3432f86571876036406d80df01ba04444b185a10fa6473c1d888051e5a48242f0852f03960c0469b50fda19608cc14f85670aca1b3436880bd0c5643f44b185a1239e0ec46c5828d005e00a406f80dd0fa6482479681cb0a5e0c0489550fd8c561b442b3829f187543e6180831d258d432e14f85670da218ac9ad8c3a96ff0d3c5bf4f9581ba522261dc28d2552195a5a0c1e902ed0a7e2b385650a9a2d0461d829f1b693ac617a94d698774eac5a085650ace30ec36880bd0c560c040e59209239e258c66c86549683159436880bd0c564d6c5a08cd9a5523362700c62b0b8136de07082ee910b011c4424a3784160a1214fd4f91926144c5bf833f0d06086c16e8a37172609cc14f4d81a58e5262670c36f006d2dfe28994e49683159c31585c10b8e195432b85a3239e045c24c83b101e20174a6b4b27823a059a3cfcb2b0f3e2d02093c03500624acc90440bd824e02f42b2815509aa135c3b0c4a30a6d19ae8868ba7290d194e06e9452866b32cc5bd834f16fe53a48cd40bd9b02338409389630c564d9c6db8567017a16fc33a867d26da1b54329864b091a0cd427e92d125123e5219ac67d0b2a19ec1158285252e027c3b0890f2316052c59885831f2a14bca89833529ba313489e8ee4866b1a0c3458d6d164e432c3ff8e010cd60cd475850cb97fa17d45f84eb1a1fa1b6c87c4b31833e4e540e647618cfa19ec10d9297013e029c3b0918b219606ec0cf85831f2a14bca89907929ce2cc4569913d05c23ac2865c14b219604ea3b0c8b5004e54241708760a1970b94865539583ca04ea9b6c66f0cea11449ca949101e64faa6dbd36700ae338409389631b6e547c0645367824e4dca7cac66f0cf63e52944d2e903da160a93dc68324a93606093862b1b014436178928886530ca419050cb839a0c046dac53920a1351629c927a99c74db47394ce1824e33463158c9f845e171a606c3cd1da12dfea61940296ef1b4459bd3b71a911e7e59b8b190f3e2c8a4e8cad3159125362fb8b7e851b197ca888656824f2744315935b00b2027c093828916ee303414647d38ce60bc415e85e8851b36d409389d100b20dec04f8c9f19a24b44146893b129a009c49e86232a4612743e9919a851b2ddc94b809f00b22744093828909f236d464f83b119a24b4438885a10c564d6c1158285017a462ca8a8ce30ce204d409c85e90afa34ec14693370cb10a362be87110ace172467083e929ce43e48a8915b1dca459c88682c70519338e0a583051bc60cba668c5a10c56) (q (ReplayFast.packedGroup 6 0x1d7e072862b0b421a6c2f4919926b518ee339910688333bd42d78efe8153337405441259d4a1952054c1250152106490989988833049420485f3242622aa204c8fb069e24a2092c0a9024a4b221afc339033723841a888c8824b049446d8359120d04968d180e5005a095c07380a30c8a04940cd85cf11b20d64480419b9d22183c750412581ca00b412b80a51ca63a647fa831111b102b626583b4815317249648069014a027c04a802f0036028c0508e831b9e468c0ae8d3b015a391c70c8e4b1cb2394c2a082c708da0db413b8e5501521f9c2098e5d084a10b4acc8e4f07e60eca054c2c70a820ce43cc8797024a1d7c92d87170de2066c05480110fd109de03480fd06bd02b66e792ef234602b407180d925d502b62e480a5005e006c05180a108da13840568e671d4e0ce41638277078a0f0c1b483c71d8e0ed49c7897684ef02840528e6701463a9c04f8e290f0e4a749288de91bee18ec74440ad8b92027c05087e50f0e494413b80ad1c360ce409086f084ef1f943c591bf09c2028c0508e6102424a9c1ac8408815b17243f2928b08da0774034809501420b1c056928f01f603f47318e6924c6193c2f3415d81ce5132056c1d702420db423384e10a8234bc3f284190f0e1e2c9288417237e1bc40cc841302ce09d413b80ab015a05726e7c69b1b9d3a0e486834f1271102605180a11cc2392c75487e508121bc2710ce211d060a6c75152c981c60364964559981ce039439986449af318c46bc55978ce60c0aacac6310b7d564e3178dba8bd7158c1d385eb1b05564631085610eb92a262ad855715112a662ad8a98ab1f153c2ad8a8ca843156ca10558d856e0424063558b868e156c3ae5181a30216d2ac4c11d02d11eee92487ba91fb23f4a88558791fa020aac2d2490ef9560e2248d3cab030774593557f8b2e4832a06c10128194bc69788c90946b148451a557d892e197aa7fc04929fd55ee351832aaaf34e2420e54d1a9a2532aabbc05f00ba53aa40dc01f10354dae01a824ea29718cc2e050878ac60e9c2674e9fa29600da63fc47d26d52ff65b78c7f04e62ff2746d0871d3e3a32843d08704be096c8495087a10e09948594e5180c63942abac0ff020639e2728c06500d23942ab9c56f263954ce2b29532820b013408255719dae0dbc044556f80ba133a110c2211e5155b631885c6aad7159426a517b894645eaab4c1110fc1559e15f85cf2a8909162e782cb048949165fe83591795434623790d0a28f01041b5842d248a441607c8080a19b0b64143508fa11e425c88282592181423e847826704ba42ba847d08f04c24212862c56309ad3fd67fa90c50b9643327fac5cf0b9a451a7f9cff503563caa110c1ab1fe50116022829b044238ea930d26101e955961358084aac70954128831b2401558601783b2aabf00ec058555d8076011474645498aa61522aadc12102cd0a0610b8280aab30db423383beaaaf00ec03f5555815e277aaa8c01d2aa107b60f6817aaaa7026c04c8f1aaaa300cc1d9470b8f061c2a680c1111a01553e31985beaa9b0434172554b83da463aaa4c21105ae093aaa3d19900a24ad606f919c839b15ec0f281cc968304c45a047718b9a4ad43aa87710c0955166a083bf0ea7003c00a8752aa87188c31f554186de51a2a9fc12902f154f616d8254a937146c2af9456a60b03fc98280809717117c2454b898ab6489a5c2c69d29352b2e2af81410979235e46b8b4706a22d9246bc8d724262e3a46bcacb0bee2e2c35188d71b9e2e3a46bc9d3159617dc2fe860117162e245ba896306f60e845c2851b11ad54ee2d385e8aa7305548fb55378d1a18e436e47b38f6612f2a9ac56308b554ce8b784ceaa6312ac27b552f86821d7292ac6830ac20d1492a552da36e13c2a95c05f15a554a61a08df0a203175c2e6911e99af0afc8804cbf99ae189465f527583c6028408a9274aa4f040c245416b80c605aaa91d20104a521f6051809f056221f275dc4271d7554860ef84dd164d546e23692b6aa23119c1b683bc902f077c40b54ff86d20f2c2598386a9f3042c239843f29e3031ca74c02108393f6607f80808f031e041c44f7b80da3f647bd817d1f8953969198246a9bb15cc48c54d98ab21d72091c123023a12da4c6c5971319535624e84e2a9a718dc71249758ae615bc4ba54c387424c428dcd1b91cc935de2ab85131aed522685b84e1217d521e0be8e7ea9031a042608308a62f1eac98b54718c56514e1d0927ea8a3085c1435437868a50da37dc4610df50ba616182e8a34b11d48d2542f81865362309c61f0c25185630f8614a79f155c9e752818dbe203a935c61f2501360e3188d829c7703ec71d42298c6608a2708c0351c210576032815c9c9b1a4c726445580ca49aa229c4550da6114aa06c3e1008201faa02c6852809500e2a986e8a7fb01748e78158a7d7013c046450f8d1e143c354539580ba0ec29b6c21b0b714dae16a8e14a69f4d3c32a4f498142027c7a45367813e029422c4c0da27a3b2c6068ee6a56705c4974528982e213da193c171064d45468b3915107b63b928a5d50f174d44fe050809f01b2038ca69513b8c824eba881c6710ce604ea082c105019143ae2d183990b7d001607d8004a1cb15449fe50cb8a3a148442050a38a1e148c49f50998bc21a02848c34f13c132162ab8c848433) (ReplayFast.packedGroup 6 0x1fca44ec05f076d225e2138b8a91270b3413193f4911f144c5884889a65e122a43bc013077921ce43790972182096c761486f90de098c12e8e8690df42141348e9490db533ca7a486ba122278a42ed1cb25b239fa42dcd010699214e12e82631d1d1fae81a825b1cfd1f9e3f3901904c639b23f3c26904ba39ba3e3ce390f8e391412f8f888f8f1f9c1308e36869b3a343f5834d0f8e3a343f5834d1d09213e08893ea908712cc1e58a1a8fd73a34133826904ba3a4a3e3c2611d011d7e1a2833d150918f66e1858c8c170d0c1a28a6c8ae30d3c5dc454587aa0f24766435f821e0242149cdb3075d09de4a5827512b9066e251940e815318c4480402384ee2624054819b0036232404f802d004600bc28882770ace02840e58155027a251c34182932482241c4b7885311aa230419f8da8852709dc054898f0bfa229213bc5450336006c464809f005a008c01785110ace251c0548277112e027c05081cb027a055400d802d004600bc288856705260cf43108571013e02840e5813d02aa006c0168023005e14442b38293081a0d7a149c01b005e0edc05280a311d620e447a88e711f6146c24f83830c4a52c420690ef2336086c14988d9116115160cd801b1192027c0168023005e14442b380a10396055409e89470152151447588f50c16239a2a2c19b0036232404f802d004600bc2888567248202840e58155027a251c0548545117e235c45d860b881a35ba2a2c19b0036232404f802d004600bc28885672482235405081cb02aa04f44a380a90d060cfc2b88545108636a44a945718cca259a2a2c273067e066c00d88c9013e00b4011802f0a22159c92088d5128e02a43418d6111920294051840d013e066c00d802d004600bc28885672482235405081cb242e18642ca863d0b8109de44780a88337066c13b80a9112e24a446480a9014a02842a285fd113a229430588888a8b0294050898311f6182c4c7448984e6122213bc19b1192251c05486832482235413b857110c221ac43b885d04e6103419f87590f8e1efc33385448ae3232405280a10ae2235c46088b10c1710340c88ff88ae32324052809f0ae2182c057875f120e1034797475f9192027c05081911e2d182e473827312bd15c605180a10912239c0c88ff08913029404f80a3014202bc7a38f1b081a06444834277813e028c4378957117e02bc3af8f2684eb1244455419b8c5a02a4052809f0056006c42d845708a6158c1bd815910e60e7413a884f124202a48d4861f1192251c34188930eae1e9c6b9821b06120bc40cd4275814a027c42d84530c5a115c2b18873073a006c0158159084a232405486a7014209d4425886f12ce260c0a08959091217f42f78f771de60fdc29980fd0fca38d426c87eb1a6909d6052809f08a60e741e3801b005618b422b856302b21b4432a837b084a23244a380a90d4e028443689591eda122429987e509b2119c1b695110f0e105c20a860b112623240548683013e0254050875d21ca1f2c475896b23fa54a40c882750bde15c413b8f1691270d141a088e090db18dc054886d04761ea48bc957290e7006c015815906f6232405486a7013e00bc05090cb0a720ed44ac924110de218442e886d067e4974872485b919202a43538491219621cc4a186010bf6216c4c1487381521244865862d11921a9c050887310d223940c88ffd0a72240444948738152124486584811192251c3538683014a028c05086010bf6216c43988fb2a5206444c78ff90c163fc242dc62d013e00ac00d80a11202056429c885b12b33f547bc49478046027c017801b005a15342ad85110a9e21ba244c0a5013e02842448ff8925321cc2fe885a924320ac28d886c909f213c28d896a9203158c1d3936691bb23d4473840d120d236e2ac854f12ad225e05489590bfa225a46cc09f01462eca449c0a9128e17f444948d5a456491c46b48c981c603640fc488f925217f444748ab814a027c1ce84528fe70b1c22a47e784c609ac7c14797a46a039406c8ea51b75066e8ec819a8ddf0a541478f8088d318d48c3435f814a028c05087f320710d2e339867d0bc505761ed8e32815302a41a5921302ba22240ae88830692223a0aec15d0046038c07380d901ca49841318797014a028c050835f200242ac2a088f512420d2446a435f8046038c07380d901ca498413187972346028469d8063014a027c04a835f200e401478c8fb708d20f6c07c84e1058e1bbca88479781460284856835f20110d36131826b04d2420a1a5c93906961e5c46e434b92721f9c455899b015209ac131806301ca0364052809f012a028c016890d11920bbc4618273214e438c8708f4104a20f6c233836d01f20d341a585c92519232649c890d067a22ac4cd826901ca038c06c809f005a02844648ea516fe490446c9325243123664c9861f23ee3d240aa854d0ace25cc5d089609193027c05192108fcf243443d88ab015209ac3f3899b01ca038c06c80a303ee490417788c304e640da3f3c8ab133602a413589930d0a187c49c855b068251023afc8f504e62622054c0a90ebe1f9c66e92410146484c4cd88ab121a230c1398ea305c224e23afc75f0fcf43f492080a88fcb3fdc7b947999c421e6470f828b1c451e6614782951d091d7e3af88dd12721e5e1a4890c8ebf02a407380e50ebe191436f862b0cad))) (q (ReplayFast.packedGroup 6 0x5442568c3d515a2385a70dc2bb00620a1c70d4e378bbe4262719c03902ed388e3078ef89c4336a407a4e1f85ee507ca164db3859a13842eb8db29c370b1c77c4d1188de175c1df4cb384be3f62621c2f9026a32ca4ccc11101210ba691990c880730ba470b8039078e3442174c03918863c14109c3ed1e1500e66218f050072118c4cc40399de6310c7828e0305d2084c77b81d50072078c70b8ef101320b2c9fa8e1984c63c2a701c1010fd10ba63f485c904263bdc0ea80f101de3c2c17486451e1937be1e4897c9887310c3f44d1181ba0242621cf0b1a2203fc77d8c430c9e3c32122c31104c6173c1ed84e1048a00544784d119a22084c77b826303aa3c042e783db05965512174c263059a0ba2688cd111e1211b47804cf38da6197a449c0ff0fd33bcc0078e1684271fa460e82128fd31fa46218f0c8fd33bbc0778893049e0c3478084191c2e3bcc0f181e71de237bc78487e9102d224e06e801f233a385c779889304123bd401f82111df2026c67981d51de6078c7788339058e380c3278f0b1e0a0fb4080846302d5380e77c8ef51df60ac41458ac48fd31c8c395929d0f1e380c0fe820904223bd477c87e905120a2c8ee8efa9c0709442e48f011e1611b41ed8bb899e7380c77780dd01de33cc70b919d003e30741274cf39c063bbc0778efd19e60c648cc4e0381de386418684191c2e380c03d8ef319e6078c0f390e91bde3c242e48f01102e1384236872b0f1e0f0a70cc0dd01de093c00f8209233a33cc70b4e039e16385c0778d131a2209a41358f091dea3bf477d919906320c54186831b1dde3bcc0f191dd1de237bc152874f1df21c8c19c92510de21b6c78194911e1934460f38ef299e73bd41348f0a98873bcc0f38982977313841e1421381de084c12747a3aa92026c77c4789861a093a3b8d19d1c2d12b66d48efa8833003c779438b8226102a13cc06f063e1a04402813522de12b212ec36d077d003e12e8f0100723c2c011806b001e3c1c6798f05241e3bfc1b48efd06c2467c20c801f003a09e477784df07161dc4a838bb91e191dc612694630ba613cc597438ba33e007c785825d001e3c1c6798f05241e0d8420c80392a92458c12994630f45097678080391e16008c03583611dea099c3c48efb1e0a0b4c32785d313063c3201ccef71e1604341c58f0d00723bec1b18091233a3bd41e3805304ba10643b8438b9dee310c77d80399e023c2c130800f1e0e33cc782920f1dfe0da41eb85cf057e04348ce836100723bd420c81ff0715003e7858d0106c23c1477a800f1e01310e785864f1e0a3444780400f801e33cc6214deb85b63c3407980ef0db635ba008c1dd00ca0c446e7928f25724b2c00882469b9f002c00690dc9b870aec1698ef704060c446d9c247247a4a9a5bcc13316f136a60898ef29adf16147844d6187860f6c7854d3b80d6043c07a4c3981360b1c9474bb3900a37aa568c3c91dfe014c1e3808e912f173c78542138412084c18447a39df23bd477d82b10516099c5684605803a470a007c36919ba1184011800f1a2216bc77d81031766173c77b82db0c0a0ef461c847b1e06225c3d18eba98730434035840b01ea3bbc0f393f08c0b16bc02583690f0e1dbc75d86051e051e2613482671c2e344477d46058f1e1bfc3c6878919ba34d470b800f1a2211ec77d8c390c0934d608080809873172c78685cf1dee0b6c037878f0dfe4a2c011846100d2040c6928c391c2e043407a81d505824a3a5d9cbb3077d34466798f070e4a3bfc1b18ef50096003c035802318fe3c241b48cdd08c201a499281e303ca3bc47778099024213841de87870ede1b9475d82011e06345477c400f99e63c1c3928eff06d23374786800f0b96378477d878d06c61e2420c86031a1f1a9ca754cf3821a120427e8cf307f60242679c053233d33761ea83d10792385c621cf070e4a3bfa61cc5c9013a3c0c04d8ef9001e3c3416c847b0c89307618c8efc9773172c77f8419079a37845d9d3ef0c092e8604d929a971709847854a858bae11bc94592cb077e00544bd4a1b82060b3412f83d521a12666779889383ce3c223b5c5d31de50ba62e682e911251d9e6fe8ef285d3000c0068cf2801f1d9c007876b05d1003e007876b84d6099c70b8ef506c23bca007c7670b960f4c161810308c201a468882e70686003c1df878d25161e243ca87a50c0a343caa195270ab21d643d0892d1331003e00782c302061184034876b13330d54947476b86d23bfc00a80090586040c3b382e70512172c1e986f925961f4404082410c0a385c77b85ad00a6081477a828b0e6a3be23b3c5cb07a611843b3876b25161e6c6f083c32a4e0d9c1b68573084a3c0ca348f088a7f3bcc29f899382620764778498f823614fa4c4cf0b04ba0d8c77a49838db63c224bbd2a726a637da4b7c96f1d960f5489b496f87920f3c76e496b860647dc4b3c05b02b1257e2898c5e92bb09ac13290a092af30e463e495398be0d3c60e492992522f244a5c35917f524a61a88921869e2eda2b8d24506a215c2480d09f168a0d645a948fb9f8216247e248eba0a239cc0c08fbc91c323841a783511885238628994e091ab06040c18f669193543c6cb48c18ace1142110c2211edd22fe7018f9c917722ec7d4842d1e0922ee21784271e0522ae1638f40914b0da46f047f38136) (q (ReplayFast.packedGroup 6 0x3c24012802b1de6003c63f8e1704be3bea099cef302da00440c78f09004a091c77881331df6103c782819301a23bdc70d8f010bae00ac0078e1519ba385c23c829f1f72096c781878d1dea1e541528e230c7d05b6008818f1e1200941238ef102663bec2078f051e02034477b82571c363bcc00786f082673c040688ef7031e3c24008802500563bcc00785d31c2e286c78240118326034477b8f0102663bbc70d816d05ae3c342eb801082db03cc0c980d11dee3c040998eef0236033c70188931e0a3bec3c482d505a205b47868ef90e52175c17442d78326034477b81331dde386c08d82d91df207741888cea83273c0426c80d11dee063c784802500563bcc00787171c2e3c340c985d31e0a286c77d92ab1c29064e07991aa81a3063c784803901a203cc6cc8ef3001e385c0c985c902663bbc03280d105a63bec4498e1b05ae3be404d81dd251e4a2c6b08f008327063c78480d105ae3be404d8e1b05a63bec44981331dde0774079811b006200e46cc847081a303441df8f0102663bbc08d80310832385c1ea8e470b920f0c3c591bf049e0c3494c40d1877e063c7848f0102663bbc70d803109b203440b084191c2e3bcc3738f030a7e064a068c7e902663bbc26c818f1e12095c70d811b0062107c0ee80d08e2f11f48d546e788f246aa20fc18f1e1200e404e92851e050efe0c78f09004a00ac3b58f0484af0094015803901ee380c07a84751e09063e0c78ef70062095c1df88931df60b4c20f853f8b9209421dfcf01023604cc7778257102e49cc0c78ef703be13840328e1b257230e477c82d7077d095e0c78ef7061a04cc2b582471de204e40188253049e38fc6f5418f82663bbc18882571df63c040c78f0d0bae14fc0998eef03be138470d811b083e373c95c453f9e0204cc777811b05a23be418886e7102d063e12b8efb02663bbc0ef8f0109c2386c08d82d51c96063c1dfc0310136393a12bc7e9112604cc77781df1e02138470d825f112e35043a983c4848f095c1238f0d004a00ac01c82d51c9638841238f0d02663bbc0eb80991e02019470d845d08f611f423b87171e063c24782878f06da138456883bc84af04cc77782571dee0c4477d83bf1e02009401580390a7e3bec44982471e1a04cc77781d701323c0470d811b00724ae426c84e112f63c221dfc893048e3c34780803905b23be4409846d25b63c22123c2571dee04cc77783bf1df6224c12343bf877e03cc78082571dee175c0998eef00720b4477c82031b860c446d984d91add0efe78082571dee175c0998eef077e0c4420f43bf82663bbc12b8ef7048f0c44780846f02663bbc0eb8e1b0132019438b878f25f248cc12b8ef70bae046c22a87f1048e2e2c00a81ff1df60efc77a83c700f61c9c70b441f9e0204cc777811b004a00ac01c80f71c0603d4782847508e63c246978f0284af00c420f825711263a5c77d42578316107c12b898305ae204c77c4983883e391a12bcf0102660094015803100721174237846d1e1a3c2416d825701ea0be409d84ab0ca5204e0998eef0132075c08d8e1b00ca4d1c9288bb5035207d4779441f83163c040998025005600e440982db083e14fe22e84611ca5107e099818b10260b6c7258eef03ae026478080651c36046c01c841f237e14fc40b92a71e1213644bdc47d0b0d204e881834b0bc619ec09d478982663bbc0158039022e4f541888ef68ee33c1401c92b11de509fe13f8efe8e9b097c6598007047d1b9e91e90c88a7f00c43c44471a5720c3412942c59c2e09fe6928f0a82673c0437381331e1a0b6c77b827f05b23be41018e1b003a037c16a8efb058a225c12042c584be1dc213fc6e702663c3416d8ef700ce04c477882d51df6224c4c980f30132386c01992cb1cc24a3a099c6e702663bec16882d31df23bdc13f874d08e2172416289891c32385a238c27f0e9a1b9c0998efb05a63bdc03381311de20b4477c83390406264c04c8e1b1c8a4d1c78085d712f6262470b8075140109fe0988ef10dce04cc77d82d11df20ce41698ef7040603cc70d8033253a09fc3078e5c82673c042388ef71126204c70b89831dfa04c47788133026a386c01883190a7e094a4c1c26b1e15204e37380df19bd11c65c5889310263c24238899300ce04c477880991c364a3c94592f9246600e478085d712f61fc400a830d078a13640bd48139c8a224c3f4899300ce04c477880991c364a3c01c8f010bae2a143f883d9061a204c78346f199ba434470b46e782623bc408d80311306395492d86e708fa11ec3788f088dcf260c72581311de21b9c77b802b006239642e48f011e1634ec72781d91c3600cc5d08e6188ce39769f08f029a7700e413082631df634ec70b4e598c8a260a378cf030de20ce47274e559306392c0988ef103b21b9c77b80670132386c20f8e5508c23c0272ac98302623bc40ec80991c361b9c77b80671c96107c015802500721174729c76701e9392e012802b007203dc70180f508ee3c124c1c025005600e47868e4b01ee380c07a8f0508ea260a727c2871df1392e78681311de207643738ef700ce386c0198031050e3be410183391c9609fc3078f03236e260a725c0991c364a749a38e4588de3c02373cc1d1c8914fe6898e371e1a11bc2e480991e160f6c29f86e69c8f00c41284e458062093a71cc16d2382) (ReplayFast.packedGroup 6 0x37ca663c52126aa47f2594cb290bfa331a70dc68d23c5386634e85290d6d33de3178cf69c2f4a0c3388d549c2718acabe4e0382821eca6fed3031c5937ae34d9379258a4d6c16d91989bc3145499a4cc58aaa06446624dcf8aba4fea6e2c6a1094613c26e1c68325e51d8e1d38962883f107c8a445db8c3e189c5b8459f8b3e176a151c347015e15843b182a29b7b16a41434db3845e53aa6d5c6292b1536a61ce9310815b01740564d6f8b42503a6b0c4f70252532a6a0c32d19d9130e26186d48cd70bc4335448b88c2122a385c047070e1c2c0594d3b80ca018c0c34d2f8a4235b2689c5071c5909fe27f827e99eb0bc434046498c9a1922675c4eb03d9337e33e82f905ee49c49884c8f8c3e323a541c39d2ad929a65418a6b067a29a2541c343067e2a0a66ec34706822d82393c4790e4d33363438dbc963b3b242158ec6961f3c447ee437d961e0df458e4cc3803e00c40ac4cb381be465a60ec031006a51746bc83b486fb4614587837d16292f160a8814b1be52e9e02e8902961f2c3c8c24ba1a7c2114a5c5c7870dee0ef4069807e85a30b44230915495a3016c02b81d0950b04bc9cc4a3585e20a34a5c474b8dbe1d2a512cd632a9d286e02a93c09403041c4c9c055018d0f0636983c11b560c22410c8210d712626a8a8ed70d01260e9bf8bc492f715bc97f45478a9e15bc6e28546912f144c6ab48939126225c738825b204d225e13282591cdd224e80d8e6d04be4062440c031003a08d2435c051011d214e81085af20b9205e1bb84209027158ca4b48118c4a187c65a47f18fe2437c852825b1dd91fc64298ea104d242223f5c7e70fd640923f4d51506111f7e8e885c28f470e0c73247958752234a3c4c5a128d91dc6368845a8ed708b43b4c15106111d9e17883031b2e08b40b880368eab17f410e86270b664f9c3ef47538b4e178a3a6c315049655c45d38bb28e6b43b419c90148e530bc42d0866b28c11c9e1b793e08e3b2fe41a08a9c8e2f0d1419e8a8c8de3148437846fd8a2628d2145c0a508f2384a006c00d1ea23ce41458f4c8de3142428a8cc28c7f15cc666460783c649a22e9c4ef147213fc520453f83d64a12277c513257d13b65128513145912b6338867f064911c677286db1dd1107e4b783e11da110660378192881f128c84343c187320eb426694fc877f0d1c31480af0ac20a82188c39b21890ba61d084d30cf64c42173c6330b89051e38e814685ab0c24162c37b26d90afe1bd93f8852b159426883f32ad509fe24e83830aba12d212bc3630cbd090600e814b28bd08fe11681570611084e06d9459022a54ac22b4211821603120b6c565017e0ea422c416b8c6a495a08cc67d0cde0c8a040c46303c21e4a039c441287500e64358351001f0d644f9400d801a439c14a9092801b0a6c147908c80171b440e940039de6000c16a811305823bea001c0031e020b54230876680070b5425680030832385c005826504be05ac77a82091ded002e16a80f70832385c03180391dde0774005928f25961e4c37a800d1dee0c4490d874d0ee201cc040400d8006106470b800d007e3bd410482d501be093a006c00300723bbc0ee84191c2e018c16a80f700161e4c37a80df1de637f48cc82131de9002e00180391dde0b5406f80db001e026c04e800d1df23c0c0058ef5041654ac77f816b02321bd4929816d23323bda0b6c311047d05ae16a80df0832385c12f824f1ded046616a84191c2e103c3b3400b800600e477784191c2e09940058ef706222202005c7a300070b540b68ef702d6090477f8767001e026c77c8211013a3c0c16a80db2a563bd40058003061a00e477784190902095c77d811904261bd4390929909b23c0440b86e71e11084e20c8e1704ca020616a80f704260202120c2d5095a05ac04d8ef905aa03dc20c8e1704821bf43b48f0b04d60b9c144873484831064162416b80723bbc0ee82d501ee106470b80630f261bd43b8825702d609fc77d416b80723bbc0ee84191c2e0b5407b80db01b2003c68982571df63bf418a831b03263bd401f8265042605aa0c9c209176505b618680391dde077416a80f70832385c7798dfd02263bec12f8f0107aa0ba4001800d19de32ca01cc2d51b523c0477d84711dee0afc20c8e1704be064c26c80390dea4924929816d112e090400a83c082db00e437a84711dee064c26c84191c2e0f64783889709d6107c7844039801e00e40ba84191c2e3bec2388ef704be064c26c82d501ee036c06c800f1a260c3435284ed1e1213bc2758f0707b205b40408ef500820efc1068bb31dfd13b615f84191c2e097c16a846d1de637f466e82d10e9a002467a875488e3003c01c8c1d02e9107e236924905aa106470b83c307aa1d9a207c04107c234d21dfc00f007205d418b8efc85d3018c3c9928f02d6181c37a92cb000e02140b1823e85af0bec5d942d5807207e477942d187aa34d2152d20104a1095e01c93251de5091e029919c8327003c719418f88c20f24408416d807e03dc0408ef304ca044c77d413382ee05d427484ed27fd03461ed8de080230f9c4dd400f9e02091c778800f08da119c7848dd31e05003e012802b0072063c784801102663c3423e80f50ece3bcc78080d11dee3374015802502663c340c78f0918fe3bec0b6800f1c2e225c66b416d82663c340688ef7031e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10f2002c0052a8e0c7c7a28051233a037c87480d906c6082403583050252365401b92c1295d0016aa392132a8e064c18a8051233a037c874811101b20d8c104806b258210a40028051233a044403583632a8e036406f90e903260c540ad820925820fec12e81390bc10a361ba828c82b7551c0c9831500a2467406f90e9022203641b18005041201ac0ad92c11c6e0fec8b784550bc300dca57853288ab0014028919d0222037c874815b07f60364104806b06c64b04aa38193062a38dc8b7830105fe53cc29942ff8cf63bba0b4cf11161e05a47894193aa8e01448ce80df21d2044406c8363000a0824035815b25820fec1788e3722de0c14542853282d310bc7f2415b80a2467408883630cb10016028806b241e05a401183632a8e467406f90e90d460bc4960819302b605a40118051233a037c87482ff000a551c03580e101ba0d841fb920f08aa3c9c2bf445591f63f0a214d16f04bb38dc32c415b825a177c32c400580a208248ce80df050e551c028919d01be43a43518169004601ac17880e12ae2064c0ad861106c60d841fb87f30bbe04b400285e104ba118422f906284bb551c028919d01c255c406f90e90d4605a4011806b05e2064c1fb83630c22056c3f985df025a0c9422a822f065a38dc09c85e10b5a396400284a702363c9c0ee80650b9203dc1868361078e0974214903705824a3c378928b20de556487944298396077403280f7058e30e495c87d1032a180c2838d130ab21a0c8378959100210a4534875c88ab014479a425d80d601441fb816900460d8caa38611233a037c874815b01c255c43f9830d03ba059439192a501ee09743518e37032604bc09c80051cb2115416088ab2016438c6fc8f8a8fe71a8c1a58f990bc60c940c982050cf60c0491f84d1056a18d421140058fe60fdc90783c700a20d841b19547233a18441868d8f05fe00147e04f278d4648e4974874d09590016793811d1ff641cc83290431e6206ac26f80051c7240ec9c3906c9b1f0d849078f768fe7483c3f983611eed1fce17f816900460fdc907805100d60d841b19547233a18446c78fc120e641947989043061a0bc48fb80df01ee01940bf84df012e0c6c8749589032649cc0ee82c102724a3c71b846f20ed0bfe1048f4523ee0c14127911305b60d2a14ec2ab266d05a60b482ff053a0b6c8cc83610fe647da6fcc043035637e27b6cfa50f0d0a760288209053a0bfc0b491131eda0d2c1824f6d86c21fce7a28fc6853b0a743f945e186de01440358209014a483ca8382db0bc246649c8950f29213cd679a820482d3551c907816906c241d20b4c20900a205a43f9d2b504a109760ee87f282d30fdc1e3806b0b9209347b6846102d21cac3c7825d17720f0c26f907b22ce04341454169861a0bfc1fb83611efa41ec08e817f09be05a27b6c36120d50976230825c9e6b43a43518051041201ac178919d0c224b0406c82b5100a38dc31a916f076d0a7635182ff07ee01447cc8f6d0bc6081436986350cf6169c14e425d8786097426f915c9b2b04a4985817685ff4cc4835920f20ea11841fb907b1b2a0144104806b06c6551c8ce8611208e0c3406c80df01ee3cd487480970d460bfc08d82f9025204ac0978fc71ffe38dc26f81d721020b0c95c42ff85fe2eca7b6cf9904120144102824d06c618447a8c28705693d1618c95469e830eec3f24f2783ba07647da4f1b8d064c5269ccdef1a72341278cc0a323f11ff604c87fc95832b0453285ef14c12b062f985fd15813c368a090f10c1e44d2785c053076d3c2623293628ddf1bbc0014da1879e3682511c4d9143a14245114da192fa0104ac34cbb8136025c7a24c9b9cbe3684a8847b18aba0e0c3d887a297472874520851f19352e3e5c78cbb0c522e8a5c7c6270c4a2e3a783c47b0e0d3c160d28d1b027213ea781c1eb24853c0628f942a9dff144c9114efd803655820d1c0fd03453bee128919505a60ac277cc67d0cf63bde0b8813a9deb3bd42fe8601188d3bd6a118b069de3100c48748c981ca232229dcef10a753bce0d580049de30d3c1ac8a78834710ac22f81a29ddf04ec6f94a89951215643ca8ee98ab62a1a772cf7d1da3521c7e34d0d9a1a476c0d04a998aae2a62765c67d05f251ba763cc610c72318a75dcaf50c3e2be261acc35069e31e2754d55109a93a9e21981b69d470fcc9744ea18ce619e433f94509b6f19f433986790cfe085c6db4e99894215e42714e938ac647826e7c6251b9d167e349859e89df14842774bb988da2ee2748c69527d915161e985449d1b03fcab24e8983ce07e2743c4652a4d00160ec80049d0b097c7ba4e5f88ce397a4b7c3ed12dd37be2308dee8ea71a843a94e81855247ba738c1e525611ee62b187b89cdb03e4aab4e6980764412733c6a12a75398e0bf95209cc3136ca8d4d938a4e364a723c62d1c8d28060e18a009cbb0fe44274e59812e554a72ac10b2b0538460178e1099034c746404e538c5e2dfa727c47d29d91f563ea94549c9715449844e478dbe4f6a722c5fb274d38fe0838d3c9063041c4184e3380b647c2716c1d72ab5388e147955e92df00fc1348d3485b30b646a948a5879a229220fc48f0c5619049e843eb87d625bc1ec83d107963b221f5c41f07d60f941ee8ece87d744bc1f58ec4883f107c898488b9116446a710c153029a) (ReplayFast.packedGroup 6 0x1e41685d104860184a848245005213f407480db03f2001c24080190a4e00fc09e80ed0b261f346b392fb1c3625b2076c557113100fe03582d1007e164c2ab896d0b9e087a01fc7cd25f600fc357401981d2036c0fc824300c21a9c00c802901da211444d857f05a1001e07480db03f2090c03086a7003200a427e8007108a226c68988090f9e0b4427081610b210b46035932b1ced0586030883b000e00a400c86a7108a226c689880b0ef2090c0b080e901b607e42e884fd004e01ac23084e11bfa1b141b295752ace087ea438f7c800f03a406d81f90ba2091403580071cee39fc01fc5cf1141001e26c86ed01d2036c0fc8243004e03b40be80070e8a1d1c92486f71cd200fc832905b1e62544439d906c807f136446280271a6a002401f81e11ee60c0480e41e188c20ef2003c24302fa00a4a84852709b203a406d81f90ba22314013866503c2005400381ff05a23ddc180901e83c3174407480db03f21bb401495090a4e090c0be8665118a087c42883011eee11840f0884c90a3407c230884d0b9e4092426c0292a12149c26c8061048a009c478891912d9087e2e880e901b607e441d86ed00525424293824302fa199426c8061048a00fc10f82230c4e50d4698896d0aae50a2332c061048a231441d8f73060241ac80e81ff007e087c11183430c4e17bc332896c8ddb5424035837b07fd15fe2bf84e11ef5174612180610d4e0064014802701d2036c037806b03f240b4737817d1ed6174481786ed205601041b482d109b221160aa85328ddb03a406d81f900de01ac737902d00c21a9c01488c5004e132c81a85330602136480c803f12de34c416886f70bde005499345d181d2036c0fc806f00d639bc81680612a12091401484fd004e12041f99035205601041b485d10dea1bdc924876f09221bb434685ef23c622441c446ed804e256c86b8bb90ab237f22e8c0e901b607e4037950900520fcc815903500d639bc00c802726e239a46928f25204e0724328424380de01b412180e901b607e47dd4243848a228407480db00da090c0fc8fbe848703a406d85cf03f201b47e34061848a22844549509005214ac29680e901b607e401488c500de01b4299832d10fe3eec7df85cf1f8d0066a848245005203a406d806f004a00640f888450a56149c0ac885900c2265c42a897102823dac7b981e18b9e3df2030d5090052211442c855b10760d14293824509fa009c030868304861744346939723c62004404873f0f9e35348fe859308c6040c16081e1244236ac0ca45d190a205044b64243aa1200a442288590ab620ec1a280250032149c0ac84d901d2036c0f884fd004e01bc036806b1ece38d47b58f73109a359c8fe859308da04042e88cd70dda34cc9cb86910485174634691e31002174439f9436909b542401488450a4e2262422c859004a0064422815901d2036c0f88029118a01b4299832d10fe20b444c81411ecd211601495090a5a13f444d88a910b2156c492483f8cfe1352122c8c51076091419692c2848b22a446286a7121d00a6422884d108a009c07480db00de01b403581f90052253c41f89490a42179c980907b1f8639ec83386371c4a11b41224029908a03b4037806b0052100c240849111aa179c20e864f105a03a406d81f9108a009c59e85210a2a14248344b3d80d64c0473d906720de41142338cd691ab21444cb895b0a4234bc448c55926a12136013873311222522422c8450dbe1adc34e884c908b2114454489f80da01ac44ac8d51c9205fc71a4891a94221360af85731135211644a868d00d6224440091e32a1210042898521109a0e844224891804e1eac44f889100d6100244fc895105a542444f83a111320dec28d80e901b601b403581f928724d6244ad3b110121f3c4168b3d11292cfe0aa8d8e912b01aca8483fd0902124444a85210ab2164a59ec5ef0b2e23149d888010fae20b43d586a706f616d472b8e6504361b041979509112a0bc41cd8309113204f428d84bc926b19fc6ac418f818618d415c4145828a51f40c7491d819e01fa48cc51323924d62489c6250b2e46e2462c83b00de01b4190834f06a22312488c15524be55aa487c06f00da0cbc178957a907720ec2b7891c9077243c48889350d1620ec59f8919167a149c6bb8912967f24ac2a7891c9257141c492c5731bf92446a5094dd02bd20ee487849112221564240868b1076244c28991e323aa20042b585731232382476c83f31c824c4449589250bde373a41dc68b121e20ec8ea856b0ae624642938e089077148441d4b3d80d63bc258cc33f068229d2467c8cf163233542ff8ca8963317e42f98ca6919f2c6459e85f1167d15162a28ee1119e4532788c67d0ce619e433f85e928ee0d2a777c05f1a0d300e60185fb18253a7e2fd860115e915167d085451da938e624685829bf318c41d385631f0d37261d0852d0d6e1b3c3688dc89b1f159426b4d7b8cde19c42968d7a9993195432b8cc91971338609684c51c65332606f80f309324d12587c5a50412170247dc42b052122ae9358dbf0c251fce79881ab1eed1f4605093068de30ed41d8863126b5180e002886a8bc310bc02383c906d2063cac283888ba7025c04e8f1e88ab1a9427b92e90cee19fc12e443d89c238e2214c6850d0e33221bad16f09a909766708e9e83271bc42e9415b8876)) (q (ReplayFast.packedGroup 6 0x140436a8dc10c3a18b44164a898bf64aac83c482d9dea1a2c1a78df318061574a2b8343105a1804562488f82ae356a433cc8710ce32923e8c5650cf62b4c26842d180461b4c36885631bfa19547ca82d08bf7539c2fd93a08a2f11c41d78c3b06fa0f9c2fe8c0a8a03145c3e885fd1932140464847d196261404588429d853a18dc3e884a3111e3bd43518e250ad60d3c70d8a891c2213ea544c64105e2128c35186830046399c1958ed702e225e40ab823f0f2a2e3474f8c08853b1f443a98d450bce4ebc2d486751dea0bc4251888f0d4e008c345834f1c2a2a244bc814f1df207ac8db8e2b09aa0ecc3168e390cb2115ca758109053938ae36986d1234a1952544c157047e1e545c68a8928ae389e1a28a689c2b05542b28d5909aa536c02f81eb236e0ecc11a8e3902d535163e884a30d4635142f3831909f535163e887530bce092c251802326d200dc6a281f520ad35162b2815309aa016437647d1911e1f442b594d3111e179c12586a327361d4c35380230a7248e418c8d790ba247da3e8c88f0d4e008c1788e150fa2092c2ef8d450cee09743538d450a7213cc18c917f1af307d482847d18d4e35e46a242138ba2159c05f94a729d62b4410987d09c2b223c3538e151c4e38a6353853903ea41f436d90789c4f092c3a980230ba214e48fb831909e5385635394cd0cf614e470a4e21a2fe25aa708c2f109d20c6471b8305250e0c4a05cc62f017208b415b4ab7ab22500c55b4cc98cf613ea447c4fd111e33242518e111c37128c70a4cc9911e13f43a9802305e2332470d814f132e15fc01b4e1b894644642694e158d4613c2664c4a302ae08fc59293570da61b446644c8790ce18846434e11a47205cc96d4b25aade1342447c6a70a2e4bc42fe888e8a2f18042fd851716493826345854f0ade47526fec6d30da2195a6f9c9530bf630126d5c9f50bf627fa6bcc67b0179359e58e84d49ac719042f34b89868a2e2243cc54f10f10a8e31482a29ab7053c01b4d3f82a62512511c2f1004605444c48a231a67092c05e4d318a421a2c6979397101209ac8ef4bf18ae6141c7124a239446503a4c8c4a9132104ae0958158977f22643464ba397461342428c56710a12eb65d68bbf175a0d645f84d25842e0a12689c685241930265768b55292a3022670c6272909337e2ad8f1a99af017c44c48798a0e21e2651c5f719451a660c8869899ab16646254ca989462642653c89909a12a962ad8559154921c626a80eb094e12941168227006d1d7e3af887117e1326eaa8897498ff07940bd4c1d8aca134425386ec981f150464d4243848638ac213842f1c511bb637681d08ec313543b08d8e978b089c44c4bb998160cf46234bb396820732416c82d17e20d0c5aa4ba382aa2e8a21ec1df023a10f25d1c67f29552de66618308800f001c6704375800e0dd259ec0071e311f4600387d088ab001c22a42ff800e0bfa12ec00704b92c760038e329193001c4644b17800e3b2a569c0071c412a160038cde8e53001c39447e9800e1fa2512c00714490a2e003828a946b001c60e474d800e1d323b3c0070ecd288e0038a84932f001c6f94991800e52ea4c4c00717890f0600383c092ff001c4c44979800e28d24bac00717650b5e00382d692e3001ca95496f800e303a4b6c0071ac525a6003953292b7001c93a494f800e31fa4a6c0072a3125260038ad28a23001c28847ad800e1eb2335c0070cd5251600394ee9283001ca8a493d800e422a49dc00729f92496003950e9233001c6bc490f800e5022478c00724e123560038e10918b001c70a48a9800e356a450c0071a7d227e00391b09137001c8c540f5800e03d201bc007006d2266003916e9123001c8ba487f868a0d9243cc56d1bf9182e3058a95068e2d8a438c33d06822a52433c6250c3e322242cc007018637746be942f24ea074242acdcf25ad146e28d883490a3030ca1781d1080e510a426c6270c3e2e0240fc81f291651ea422c63501860ada41fc6911e3520ee2fe85ef162d20d66e7924e905b0cfc19e8b628e8b288c5d1473b8a0e4752376c94d03a51a361ca92048ccb138469c45d1800e0544a8b45918186159c6ee81d11ca600c44a6457f849651e2168c11727a909165bc817684872c74713421f86d20e1a0b0c22f0c663f7a0afc625280503b609e8efe81d720fc18440e982aa356433f956a81b705546ac867f09a101be12f8fcc80db46fc37d406b8d1a3c6a014c68b0ac23c6a013c5f325a900962b486d4800f03ac06d800705de03b2003c02901da001c074932500de087c90e8161004a08bc0af802712d217f443c814112e1009e0af800701da03a4992806f045e0094036802900d6087c44f92c705ba009c41d8243128a21c44c88527068a4e5c3478978848700a4076800701d24c94037821f243a0584012806d00d6227c963883b05ba17f44a78879282a149c1a2897f0ae618f20b0c06d00d63b420afc06d005203b400380e9264a01ac037821f113e4b1c46280270d66057c0b092931aaa24f42b6894082c3057c076800701d24c94037821f004a48740b094a112e9009600380eb01da03a4992806f043e4c8c01294d6843f0c04462406f80de01ac3f541618052009c4338141127503b600380e901b601bc035806183f2217201fc32b0cfe13da014c83b069e20d200cc2f11f3d) (q (ReplayFast.packedGroup 6 0xd4010823487f727142fb8a4a85ff128c27d42139c8a20ec7228ca31629021e32085e2804b0094109808705fe15f41fd84a30a4e552c91c43fb85e2008c0ab814f132e15f4293819b227655c41fd42ff810e0bc401282130d460bfc2be84a30a4e02e217fc087004a084c33d82ff08ff134c293857c85ff0094109867b0cea021c17880230746243c2be8527256507be11f8bc481731a0436684d0810f0bc401282130d46021c0f780b905fe130426584c90d021b2c40180890ece352217fc025010e084c17f834b8c5a158c1cd876685ff1a8c01282f10172084c0f780870d4e0d2c6a480890d0212fca75800501790a761a28a8a8173008c01285a90b4e223c10981ef0a4e1a2c27e80870d4e0a742ef865929d60d8c1ff839b0c76478c40487cf2666354405c429d80460bc435186a71ac60cac274829d0cb107be0438213004a37140f782f10d46008c17f815708fe131444c840504963654195447fa40e1a041a58d3685ff1a8c01282f1010e084c6e281ef0d4e008c188834b1a92022434082ff1a66226217fc3a3080a0144a7541ef85e2009410986a30d4e008c2d484b70a02358c19586d30da213a432f4087804a084c0f78527010e0a7631b8bf10bf507be0118213010e190c21186470c96123c24882f1004a1a8c6a48089053a1a0426180250426123c24880871a920224011864308460a7469980250d460bc4109848f0922021c6a480890046190c211829d0d0212942538899074611fc0fa81a5060a07bc18c80bc853b0bc4351867b0b52169c2ef888f0656134c0b783a3121d021e109848f0902009435180230bce092c17f808707e61a2c2f1867b0b4e1d34447829d09a90bfe01182130d4600942f3824b0902371434585e30e9a140414ec54d1bfa0b742c7873b053a0bfc82083450a42268a2c7c58f0e7715cc39d458f853a02e42b783650eee1f3c2c7476787fe184422d44e78746139c202474d8cf62b4c14a463b8f860d3ca124517913225ba273c04f09a511fe69f8d8e800b00141ff4423891e125c07a4419a62e208a1a5c6410696205c2f140b98172332a1a5c64108fd0bfe70491d5274202e62fe8b2c804b084c35180b9004a03cc070848f0c82200c6b184790cb2387c2f1834b1d4a169c25b865509fa1b4407980e11d4a0a7c247837d237646741ff837b0846115c0b593230e990096012857d0171009617882130a2e092c05c8023004a0bfc2c180dd08324eac1be825d233a55c41ff44198d46178c125802327221d9c12e84e727590bfe10980250a2e12dc27e85df0cb202e420c86750046160c06e81eb27560df48ce82ff07fe04f4511837b0c751d36184813d0c774f3c6b688010f5612f45948dd72462254a012c2130a2e092c12680b90d46008c24884971d1203d40b981eb1a92022431d825d0bc6192c3238025144625ac02b81ca8c77084c24880b9090215ac97484fd0f5e1a2c8ea45178172179c31d8e4e8833008c0b884eb275a265a05cc2130d461a9c05c85330832123c3208d63096e178a20cc6a7017214cc10986a308320bc428b84b70e9a100c1fd93ad0c06467408795710ece20148d794ea8e9b1a8c2f1437d803e0df228bc6a70172084c29984190a2e02f22fdc29d069e309c2fe8af08a2f169c20183fb275a1844785919d0c5a043c32f86d127c2115a274c5a905e213a49d5816f06fa265a274c177115204a444094ea896f177c20193ad239a196220cc2130922120405c868b0d4e064c8f188090f9e1ebc2c9439fa35e36021bec22d0612015472940b984261a8c01180b9091e44ec3208d630cb216a42d38cc90a2e0a7a05cc21326d21a8c01185fb049a092c41680870bbe106433b825d1c42084c2fd86a3105a021c2ef80230496093420c867704ba524444f839f06fa13a4254849b09fa36249b4874d12d607d40d281ef01ea02e43418023096e36124b5ca2306110e7e1cf845311ab18441ff44b78f561ebc5c6875d061204f42e884b71bad1d363518023000a1d341ff489f8bf6093410986a3105a021c2ef84910f5e092c1be8859890213f43a9d3511ad91066416936929be13ec88680f506321b2cab88089092e25ac8fd8d48810f1a8c416824b049a4da401187750ea64ebc01b867b1992537c18c80f5092e021c1ff841919d920b633f831f09f51d9e9c88e3686fb008c9ee84f30cee05cc12e837d01e917ee10993690d4e008c2f380bd0c8619ec4cb94df01ea125c043957707fd145e18c876686fb125c9d642d18042235214ecb030bfa31a2109c213053a1a9c29b8a1d06fa15aca6986a30046179c126824b05a2038407884750cb2178c75285010da2227a1bec29d143a145c31b837c8a2f0a7450e86a70a6e084c2f38a8905a3092c351802305a2178c280c67b0b4e223c268421384260a7431b850106fb17ec7124213853a084c2b585011dea35b41a788091be636ac3e78de084273bd4353829d0a5e140410986d30da237f432a81171c520d3c04885670a2d084e14e882d0d4e14bc28080230bce092c714821301c24aac048837d091a196414f816b1bba0a342e8482d8d4e14bc28085fb1c19084e14e85010bce38a4125824d0d4e14bc17886a30046178c2d3898929d621ac41686cf06fa084c42c822d1205084e440821304090df634583af181a30ec642886706fa515c2fe8bb8905b) (ReplayFast.packedGroup 6 0x1eb252dcb0115ba0d245774087a8c208ac4b180230b421a8478880872ae21a04255897494430d1c1a28ac693a30d6457c496b867a0d0c5ae48d7800e2eb244fc5a1004616fc2f4824b052d04fe2dd813e90b30e5caca441fa32a107a2fac12d02b1064652c8aeb03222c122efc74911ae18845b845c39b520e742d185de852f0e6414b45179132133a218c5a3073d0466337867d064a04a40bb80ef0231107e12882d30565001600285c2852f16841d6851684af11dc7cc4245911e13520e5d0eb004616fc33d86750cde359a0b7c75d2b22188c46b40259d461962003c007004a18ac011841f02de0e84a6190eb26e619ec2d2822f111e135436889d1004a18ac003816f298616941d0867b004643ac44784d50a9a2164269416f883e009400386a712d617d43158023052e08cc117822b093600cc44f8533086217443d6825716820c740e6816f0d9a09142dd84010c220d840e542578c56296c51082570c22100a510c3610805095e00582571441296e2478497233a100451081f901de078c9d586451bfa51ca510c57d258e526483c4431804a0a5c119822f0d4e001c2fa80cd083e07d444f85330d1625ac52d84c3146e515c3a9903d1e660a64218489f804a18ac20f86a50046001c5428297046608ac24d817112d617d452d87530902227a24dc02314d10a5e01180250c56001c2e383a5129a0e4c2fa8cfb083e0a5c3f48e531436126a14bc6a7004a001c20f8a210a661a2c011862b0b8e0e944a681f50bea33ec4b58a5b019a130c1429457207a3ccc8108753052e10c621888d694430094003841f144233ec0b8862b0b82171c751866f00462a1444f4a6991e225b42df4a5b8e76155c2ac85f71635227e52d889f0cb1296ea83832a94670944a839430944318ac01185c719f623c24b5c6fd0bee243e2898521137d227e74b832a8233169412881188937547c69e441f8d4e009400385f500462a14315927f28e21a8ca30841f06f6254c3d7889f0a66064c3888de309363e6431b890e8bcb1a8c321824d0bc9254e30192c4908f35b4a088801108e2e4a487cd6d1c4a20044238cc08beb36a42d1839d09222a0c11785df0c224c4a2efc45317420a7c7a74317818a4a7ca8e42798d4a4a22118ca730c522ac209fc4bf0d01001e18b82790d4e009403e862b061a1a2c4b58007144214848f188090f9e17d44a985df121e08c42fb88ff027e2a9a487c02514662884290871105e243ac01192910b4a4ba4447817111360c222efc68b23c6202c3bc88010e7e0bc4012830d121e367c53485df1a9a04fa487c4cb087b0c049b9423194b650f45894007804a25ac13c868b062e1a9c03e8a2103ea001c2909050800f2884012862b14660c4c0fa90eb0d4e008c27e853723c61a94251880910161f3c3bc85f5000e05c44878b1d041a00dc02b82311a36088453440078c5643ac011843d08e22b2400393108beb18042fa92fd163d25ae13c868b062e1a9c012807d0c56008c6c5952512d6478c4058779144228cc0fa853905e229b42d18a71258e367c184889b046616ec09880cd12b230345344a7186024e542e34a6d85e21c442e090f90d0125ae13c95250d4e009403e81f51b69254e6248afc81731a9425180b8921f008c2e385c1075a25b2238c5c1087b19f44b5431792a6287421e82790d4e009403e862b03ea28cc3888471168235b440587791af20c5c18e890f060208bc1158233144604d434085bb181a29a44ac80c5253e1254a8e4a69952a29b499d8a5a9447008c4b689752621243e4a984710d4e0094315807d087a28746bc8317121e1616094830888e300943158a3304f22884353807d03ea10f45118953143a23ac963943919860bf46b683011002171c2e087ab06f60eac33d866f0e220cacab191952a0e037c07780f305a60acc06285851e6e3d5423893cf04d212f45664a3390d62ddc2e34a21946617dc3008a20946726ec2fa89c694470e9c6e3908692d719bc1924953887a1a9c012840f0fa618ac011895302e2243c43587111136168c33549538c56008c97493110b822ddc388866a921f008c2e38397123110f635380250c56008c29c90eb074e37e42df839f8b4a223a18fc2d32ac50a4e24a848d01e909e635380250c56008c351896328c2168402f890f0a6e287413c90eb0bd2092c30187110a2d09e648786a7004a18ac03e896328c209e450e853700be1684351830d0526362c8e7808f02b21c449628f991bc618dc18a831f223a448c75f8f931fae38941ed843c84f3243c353802512c6518402f85a10d4601f401183a7072e14bc96885e9124a092c30187110afa378c13c81f5073e41e2487c0250d461684043896328c2227eab885a1004619aa41dc4451b4520b60bb83248f870d0c1a28a708eef49bc08284048ecf180c200474d96da0cfc5fd473b8aae1564657463b8b064b6c23a86548bbf35342ef45fb8a2628ca2f7c3911289061e31294d8827f34bc405877910121f3c397834523fa21fc69885770aea15cc13582df05c604fc95c81868bbf34bc404872f1a761f3c345855b068a47f4a2b8593272e15dc2ba810306a606543149220804b00942c7c5010b1e17dc61a458f95ea0d3c58345018bde17f457b834f16110fee1fd85ef0bfa14844e343fb8a420fea274cc790bee2c1a261ca691c4e0d041a38b52896f)))) (q (q (ReplayFast.packedGroup 6 0x29ac10e8a588323215430f8087032245c440487cf0692563c41f8d510e2d064642a861f0d221a9c19780870d52200440487d70e7e1cbc96e821b29d60c0c09e82f31ca6029c02a8a771572031ca108f1b16a62f4c4c28bad1e02508452c819103612d4e0fa857d20a615cc14e4ab98c5e037c1768ea1056521561a886910d4e0cbc04386a910aa20043eb87ab25ba086ca75813d010e4b7410d94f716a6488ca474855810e1a9c19786911572166430f86a910021f5c3f692dd24d6086c1bd8c090d222b5442a835917e52ae655c94f6995b156c93d4ca584e618e430a4ca398122f0264cc55919613246043855717723c6a5b2c62116c9322619e834316ad321e5b2833f17e52b163398ac4929b490431985c10cfa2532642c21b06f630224a6d4751299299e1a2834314cd3126311958a8bd7360c05485ea950b22d45af45eb886217aa512d279144a0b9c33e823e919f18b454248358a2620d2109c213119d30ee34a8e98986b03e47114a35805a28d248cc859123124f649e9392974b48ec5d24a8ba4762a2a2bfc5a90afd036e2b280da90b3168c42c45d38132174a214c68308511ee625287b8984f155c6ae497b8a9e25ea44bc557112d30761618f08946b007c51a4a25a48228923d6c7ad02a1302642294c7285d2f1602e8a76853b410414e8bc498070d0c19e89cc96b32d645b3833f17e92d661a1833d16b12f4e5e98345067a268a5f5c9a5068e273a5ebca79068e2d125e9c9a5068227ca5e2d04117ed24f691d893c97732ee45b8833f17fd2ee61a1833d16bd18c631885c094df29bc54b834716c929be1a1834514dd2a1e5438bf306822a5a5bccb7917fe0d045504b79868a0cf45484a87868a0cf45434b4f8042030402e93a4964305f401c4b11832644aa1dbc05d076d2bc635084a30a4e532a56cc681100a13149ca4ad5a9c20d441a78bb0959b14dc895494781b2038c0fc8946858b0b144884ab9843652b2553d23b01d21ebc6ac4a9582fa3faa540c21b060250742dc472781121c9c27d4a7b94f6157c2a88a7c94f72f742aa8a7a8f2b19fc3dc879494ff155c5ef479585e6223c3ca894094db153c60d4a69810e370a531cbcb068a2a02428c37b10a1297652e8a8f068a2fea52ec33d06822a7a002c5a128fe3524002847b0bcd0e7e2b2839e94a72be4a32946694430e6c438496b87420554074956b04662a52470c2ab1bbd224609c889b006a22422bcc4a10af233123e1c5271b891e268f1939710020b7439f93df05711dde11987888ea7144c29089e68e9b155465646658cca2ae42ae8ab28ccb157c2b08cb08c7f1a3c3488be28c03149c6c645df87424dca2e1d053209e3ca4824904b0cca3ef2280c88f29d5021e04380070d4e058458841cb92d61d32043c087039618ac00386010d4e008c2809475129a08ac24d803314d1163e2b7863e8a0319f417982f509d323c49884087810e163a1fdc1550eed0e7e0aa94b685d31f0c5368a9e846318b4248856316f1072e2ef80870c02072c27e83fb004618aca6190eb073e0ba20e5c5df010e1a2c30084e90c56530c1d0867b26e6170c0e5854d098608c20e5c1cb09a913a6043850109d21f0c003835114fe2d3a2fbca2114b20d0c52945c38922170a118d411046217dc3a98aa7164218a456a475394ba188453145df800e238426180870c022b643a985c32792021c00394110bbe0d4418785f7159a2f622e1c5c3062e2a0a3a9c601090212449e4875295b3130c003868b15e22b6218bc057062d17ee29085fa846308c45668aa719792e8e0aa8ba28eef363c8c68c1c810f001c3bb80870c021a9c011832f174b05544888b7d860a1ebe1d1839112811dde588860127021ebc3bb400f801e278a5bac55d17812c7e2ac855717a52bd619f89ce958b19fca68415186060c2c0a889409297174418448478ba225041824777800e238442380870c02001c35380230eee258ca30839314d11dde5c687770d22515c5628b1f12960cfc57a4aef95de0d0c19e8b4295df2eac19f8b4495b3515c5a78b2c958b0d0c19e8ac4908f18049c08b108eef1ddc56c833f15dd021e043854d0c022dd4a3888470c5a12445bcc39b25a6116a5bac0870c022dd49c093c896eb021c578ca9906a2155c5784847955e17f40b7c5590ab62972043c4c31622001c04386012702258c1bd947111c21a0ca0888471ada2e4c24f849d1002333c0b78aba969f0d44a088b4b96ea2d2c30f8b4e96eb188c3138bea96a70d645fa4b2d8bb64fdc63d4b2984e62b1a588c00716220c3a58fcaeb0bfa2fea588c5fd1251190e32185e695df2bbc3bb8af10c462c42562cac50bfa2d7258ec2f316f12c4ea35889095b3001c56c85fd176d2c4628994109613108c32c4af98d424b1257bcc530ac22a7a53fc0070ab629fa57ac5fd158d1dde0038b4b0bfa2b0a065c0cb0eed2bc6003920b17bd2bbe0038beb0bfa2b9a0b0c32f02c1072e0a781ca959b18a43108ba495632bdc1a48b08954f1a0c8f1816f10012a561158898951715940aa88b701b61344253889a91af235c5ba86211701235e31186291911180630088d6909b21345be862319492a2631a8bee950b158ca2d415d82ba38c476283df1d9d29ce6bf8ebd07b6446a085c10b278d29c62b0855517ad18063008007061d24864908bc894db0d1c5b64a69865e) (q (ReplayFast.packedGroup 6 0x502a28bc14f02ae00dc4028516984f01645e4499f8ab6267a60ac0af1a3130362f88ee497fb1a14abf48bb8c5a12441cd9534848732ac645840d194105a645d824302fa05a25f9c391111d2fc62658bd6923300e40bc92c68eaf24643ab4beb92ea0c1a5ebcab715b9145e0ab8516907f0eb441f4baf975e2f061ac835117e52ebe5d7834f17812f265e486ec977739cc5dd90489793032406e920892330cfc1a18c008f4f285c19e8a048e771cec31c89188eaf2d8419e8b7289631d5c666919b0f4e12c20e4c2b703921b525e2cc89190d260e4c1835926fe2fda5e1d58d056522e6915924711712eee1e7904a93c71a149d4488391062faa4d3c9e31ce5157e2b78a0e8aa3269c2af855113551d9e40287670bd12ede33c8bb190d64a1c18442b1a8a20ac25d1c151044e08b44234ac38d9a1b2c044957115852c6658c8cdd152522de44d90eb0da622da279d50d09e52e562b78a1e952b3ec454a8ee696eb128c7694b578e120f343564b53a99600cca96460fa2ba183c87d4b4b9b3e08bc33e914a9557150476d4991a63641d21f1cc0d227a0f8c55548bfa21e405c87d8fb11de63d8a3ccc7e51c3a0f3c7f98798866b0cd44c880368973047425c48bb917622fc7cd47999ee20f3c7b943ef801a0fbc3cc49d593aa2e5428c89de878300cc1da40eb878203aa2e2c62b0b892d1e59683af1dfa206c0aa80db19ae134208cc5a102312cb62b28567075d2c4e74983b295cf0d1c6e14a7f94fe2c4a4f8c51f22551d165738e948a3f147c3a24941928227c228fca1d0a3d11662b18458965342f40c08fca8e9b38f43a64b1f963e17342e79120963f42dc2e590c2959f2b5c5f88ace962744748938ebe95cf42dc1ea90ba8beb01742fa4add80ba0ed221dc445172d086621d821893c7278c82749d193a22b9a56dc43b276915e61a085789587116c6a4460f8c1e45a255bc03300420562533cab71e1a0f3c533497192e20dbc11583b48a8b00f401d800282bb05742a24ab980ba017c1854ab79db63aac3078eec955744f49ba4a738cf619c45894a67a2b2451430790f493cb29cc533488b9116279488a8ebc8a3f147c2828a4094ff29fc75e83d11d7129fe1ec938a94f34a1c435830a94d70c2433f84d294cf3b0c89483d5223d295633e85a70b5227c644783048e9b1d3488b49e5a4ca0f2475b49e387c241224ebc685191d26a6181830500b607ea424d1212186173c896474d9d7e0f3c88e4731a59a08bc5e2830a8d8b1cc40c4450ba14621242858840881f1b14207874d1555268677485610aa62a3249dcde5132e25ba3cac5210f29248628e92fd23a645ca48cc557193121462898f2c8f63488c11d813d10a11d4e051809f056d15562cc8e0b190a4b72207c621156d0e5e2898b5884eb18845ab40eb916e03ac1d6893a8323089c3f4402990b2226c48c400f832200a4007852113e100a60c8800f0ea6003c1cb89e3032213f404382750aaa103c4f286210f6226841a280288aab003c1cb81910a0e27a213ac00f072e278c0c884fd010e27b413a89a1068a1a2c30f8f1b0aaa27aa007c351072e003a466c6230c42274a44bc50713ad220e1a28343133d1ec627e82758d4e09d23cac51314151a4628389a88b6f08bc1d08a24872f14840c842758aca2e8a0c8c19104ea2f34162c34f177509d60438a6b06a209d215fc34f182909d634881910d4e0cbc15f8bb905e6318c5b886a7058a324413a8748858b31ec59682c485e7244417942bf83221a9c15f816118f50afe0c886a7065e0afc31781911266021c34886a90d4e0cbc162862518ae030c1cb8c63184e127c63a439782aa1e54a6242c5810e1aa440087d7058a225c63142bf810e1a4435488010fae1b0c36282c518c6373c2db8da518ae0afc62542c5858a53da0c8c087119a1abc405877903220e5c44187b112420b8443f853a92430e5c48047b1810e299c56186230f6123360438191072e220c53c8bd7168a188c6564883872e0644353832f010e233444186a71242188c5a58621168e09d613a807c9243021c353892112222bbc93d807d04ea2c7a490c08705e624041a1892114fe49ea441c6a711062b0c1a1862324f629543d6807d006a00cc2d184e894ab0bcc2ab8adc919b0e5c0c886a7065e2b6c5a288cd010e24845e487ad006a0a145d5827321d9248631192028f6332b452a43978d4e0cbc04388550d4e0584043839703221a9c19786af10021f5c3d889210c3e24a2490c92114fe49ec19e8bb692431abc40087ed0fae16649df926b04360dec6048b1f24f60cf45d88dcf175d1ec6a7b821b25ba24821cbc1910d4e0cbc04388cd0d5e1ec44008bc90f5624446d992cd0f5a2f0c09e837b072e2dd425e47b18b32187c353832f0d5e4efc400821b0fae1fb4a7594f724d604f45e1837b0f62328a0cdc5a103352446488923b07321eb253bc091252e4a1ca494a6b8d4e0cbc42a41918d4e0cbc0c8808710ab07d482a483f873225020c8c1910d4e01f4353832f03222e940b0883f146e08ac043912b21da14cc529911321820d4442a427590b209d43d6485597fa08f45948aea907f18ac353832f1fbd05360a9814d12d90d266be894902d50bcea7b81551dde24420c8c9290c3e0bcc04388550322130c41f83492b1d0bce0c888550c3e1a4404386a910021f5c96e84c3195a) (ReplayFast.packedGroup 6 0x35ac8f38ad089631a1425846ef869e2bb2001c0030dde0a6c7c5468d937a0e0c4df432785f20c9a256c17303ce12b46cd43a98d0a157448941538d1a25141d4815309ad253641483b309a5106620c8e908a8f085c5e144a18942151a4a5c6a70a3a153c5148a1f130a1f523a4c5570e91251eac2821e925712ac77b42b58146027c15a49218222116a416c2f10056038c416434982960d22466c0ef01e2191245cc67f04b917be2f789689073159c05f93188f130fcc89547498a9e3172347c567247605545104493892647ea276c6a70a4213b231fc627184d146e2ad8dc28a1f222468245078ae62aea137c06b04de141c629834f1825141e035826f0a0e146c557873b04de01ac28d8aaf0a0e143c31f86a71359146e035826f14b9141e28786290a3609bc03586c10a0e0bc430e86c30d161d2418494bd027a0d3c3c48a8e8a0f001c634868f0a0e15cc9d147498d8209bc035892b1731146e035826f1251143e287806b04de2abc043851a8a1f003c17880870a1e09bc03586c30c3a1b043108b8d157e4bdc1848801101604f439f87790c3321fc41c81b68a3729746e1450f80d609bc3538b070a1e28440fa89210a42311c2939051065e001c83d450f84de01ac52e806b04de2bdc3458c5f153e28444af81412936478c400873f0f563a9c25e426f8e922a1c3a4800f05e20c2428d81570a1e22e42618bd3053a45dc40087ed16f218bc5e1826f1a86103438b450f8e92003c17883090a36055c45c86c3000e130c5e9829d0a1e20043f68b790b3218bc5e1826f0c32103438e48b99172146c007874905e20c240ab84a30d4a001c2618bd316f2148435788010fae49ac1bd917b0da61b345e1821707570eac5bf451b8e92003c0038bd30a36375a45cc00f0e92001c5e9875f16f214841bf934a89770e0c25d47498e92003c0038ac68e93003c178874900d61874360861f171a315c5598a2b0d161484184813d0f1122d669592a68e93156400786250e77001c6e145eb8a1217aa0c8c01f03211cc61788f108dfb08bc4a646a9845e2892346c4a50d191a666bd8dc88c1b4aec68645eb8ab61a6217bc2f7162d1766251860c8b8b006c37e45238a0e148451f44f58066052c3f4440f870616e21f8c17106490eae02a83aa84f31d245b28b70829b19ec0a6956a821f043c15c412f93062eb41dd857080d701ac920823b025d09d63528cb6825f1a9c09782f100d6490433e82e7107e1cc2097c06b06121a9c20785eb15060df40078159025e09d4035830906fa103c2f581590c66518454180870b8e4bdc40087ab025e003c09e86a706f64eec9e78279097a33041f8440f80d60c24319837d0452394c1d5cbc31326037c143427589fa09e4968423b84763802035d46100d508ee33e85a30b4a252a035c06b0d4e003c17894750612052c03e8e0119f613a487e86fd12d901aea309373075609d43538087074a0e7411d84fd1c02064c6878159025213d42b5930d0e761e54542806a84770eac0438275073a0dec261868b0d5220043d5823a87e3376435788070f7a1a2c763834f1842306460285d9183d0eae9b98523001e09d435383f10756343c0ac812f0a7209e211dc40f13162e4c11d8b870c422e72291c6a706f609d4043853525a2343c09e81f50d5e20043d5857d279e12f4660907887e31a9c9fe94ea84eb177c00782f104ea0c240ab814f0bd61a9c04385c512da22e426190cb128d09d600783a10bd60bc435382750d461684a1d8089116909d626183a10bd6021c1f88ac711ae09d429188cd263d0fc604384c30bd60fc4563c9a11b850fc65638087001e0e841d6837b0bd60bc445c827507e22b6493c896c95b34a443c8d43b01110fc697b88070f220d3c1f84ac7810e130c2f5816f1b862b1c542c34f04e90fc6542862916d22dbc4e783f116c52a1662a8c4f18820fc450449a19896268245acad929d50fc61dd83f084eb2a1445a827495a31424a1e49ad9e36515ca5e85fd13590e5e13190b080af220456886ed00ae2f22035c087072e01ac93d46fd81c6028c06c80e501ce4a548ce86fc958f2b1c3118b0a997f201464c4cbd842a25b40728250996b028c37e487d813e394a37ec023013e21f2035c06b0df92e6e998840290fb00341a6887c912f225c5cd4947928e49ec2444cb189220ff2657c61106c60ad21dbc805076d2cce71b9506939729242068a2c935b26b44e585091665328e5328b23015e2b5a650cd1d0216057264cc20d19f92b46568945e992348ec0aa887107460e4449ec191006d238602b88e0922324f44888a8b27260bec09f489da78a32fa1dbc3b7113a0c22613c21d13c51cc619787308d23148434849138706244a5bec23f0606089c4a04a4b8a42141c4fd4a3d845613a244bc521112d26b629085071381096686c90a119260964976910e822f045c24c44e992da13a24c5cb930c52188c11d8cb492c3055c654490d8dda309ca3946658cca2a8c1a08c009187265ca40487b935a292c7a08a3c90730b749d9480d8d0a2032419c52709462df42694489933621ec48688c312c212244c5482b906620ac7f78838991f128ca5b8ea8955b3fcc7b84665868a0cf4549440f8d06355c3548665155a200497d840e99130e644474c878dde3dfa2eac8050ba92efe0ab8bbf111d32162998400962314cc5884c4b869e))) (q (ReplayFast.packedGroup 6 0x53ac02b86a702aa003ca75821b05e248ec11389c1047e22641bd94c109fa48a435686810b2a0e520b6c16d0cf6165433a867d1aca48ec3e88ad309fa234c1bd83790b22086c1cad1810d5d0de62d688191ab105b60b685dd092a12341bc923b1aca25bc0074379872a0de2246c16d0bba125424693e1051a003a24ac4911aca125404686ac8bbb05b46b2862d0bba05b467a800e8bbb1b2435691cd0cbd129632085ec82db18b42b2816d284e115c0078899049617a222bc09f014a115a0b6c4a50c5a12349f0816d0bba48ec44c45dd9a66003a0c0c1811cfd0eee1dd83cd07ce39da286c39d00f9131e27f85730aae13063798e9089170e849c9446d843a2ba221ec5f30b2e1772127c6a11ac1083e34e86bc834b1b7c8f4416f8792122a0aec7212492138423688771f4d054e197816f0d36054c33a808926ee17a423d82db26d64f820a9c32f02de1a6c260815d227e054c48885a1049e0bec2f585e90d021b4490a88910af5054e260832f02ba05bc26381a5227e1a6c21e805f02a608d4102820f0bd110f6ab5843d0cf61ad42f541a59e2235620aec32f02de1a6c0d286b50a1a17ac33d85a10b4e131c0ae805f07662a2440c415d89820cbc0b781a50d6a14342f5867b098e234c0fa886b175a05746508f952486271a2f5c69b14e62082286c4c102de3c4418444c78a620692127c69b0fbe4b1451a824f05b64de2260c4c1034a055429844c1a50e0c040b7832f098200b400d802b01ca0564127873309921e5c65a44c186020bf4197816f0d360694298927902ae230a1ddd05907b639d20d2c32f0e6605be0b78679176204bc386416f82de069489f83010423171446c90fc834b05bc071802b02f2006c047802d04a6008c06c81f1034a0cbc0b7802d04a6006c047821106020eec26487970b890eee197816f005a094c00d808f0422204c07380d909320fa44688841127e250c47285eb10d1084606c80e303e200ac0bc8023003605640d2cee5105505be19782110dbe05bc18081a5293a0eec67b84598aca015a1ddc53102de0cbc0d2949d04220ebc43589bc85cf417483383cf1cf506960b7830105f6084419781a50d660b9c02f88051206204c1d942e790d614c440981f5175a0b9c0ae41a582de0c04435832f042206941dd8813175a07d4286891887770f040bc81f505df225401c41a582de0c04435832f05de204c26984a703ea06945d683eb0216256429d42ef82de0c041dd8bac82df0cbc36f86b102de5274074815519ee159493c890c82df2eb40b792870c2202445bb80dd02220434921845882df05bc177832f03ea1ac45d6821110260b9e7ca817b007215c4606892882df0bbc197816f0d6607d43588bad0dbe084417e84c917e2130434088131b76370432895230c8e0d346928653102e25a417389d10b1e17c453342ef865e05bc35981f50d622eb436f82110bee05741bd84c7097e3704a9189b30c5a197c32a9345275618dc177933d02f6233c203860d0fca26d44dd887b135e1f9c45549b583ea3b9455d8a5f0be229824d9c15d24de55440fa81a50fca14ea2fbcbf102b905be0fa86b1065e1b7c108816f14d626cc2fb8919aaa224624d9c50d175917dea2388288a1b143401c416f936a12043588bad065e1b7c108953f10263e544de84cd282e206c6e08dbb0ca20dbc129861d0c8e0d349a485f702de25a41428685289626ca4dec3e3175926d61f48bac8a1b14344c149b3936626dc4da89bd13863f3c4e449d393b2274c20689dc8d632eb4197821115b6527445b83af0d61194e329950c95b72b6c19785310ce52b6e5d68211250e2f5c3584ad9a50e0f8a358c53107c519ce36f83090ce61ada0a9c2fb00be089c0a986b50d6611a464d4153965a2d1c0a984690d62240a4d6c1d3135a07424e0c56510e126fe54a817f0306396a45bd2870c22024418480dd021a3ac21e0c01d0781135e951841c88b326fc29d443d89a6135c33883b98da21ada173d05f204639f48c9907e84230cbc108862b0dbe0b9ca4e86fd1b7615942988dad060215948e786df077213e47ca94d7075b4aac3fa42e7865e084417386b3278614c45a586df107e0eb41d384bf0d0225b456c83b885cf0cbc36f862b042236b4180862b1b761b7c6d6822f0d6e19cc33883b9088a15a456c88b6842308449c985311381084621e82e7065e270435a87df04660bec3158dbb262219ec2d1896d0772084456d853108b22b667ca817b248604ea563c0df185d0ee69e98cd90771271e3cc853a93830cbc36f8da6877714ec01c857115aa260c1dd81410a323e8a173cd9f045e19f41734895912a4b1a4ddc9bb1382271c7a0899c957f3ddc73c817d1f811f9e0fa87e6957707d43f38ee48fcb38743f983d50fc92ace03180691d712ab6368800b03a2078c0c64a8785f2476a514d0b708da42fa512c60306450fc68fb805b04560fc433542a385c20a8a510c22f19d905361d0814d0b7d26fe55687e507921fce3f98ffa92b32ab44ac83cb0fc90fc62d183f08a0f15bc28343f18d4a24941f880369317262c6a849ad83c64c924c5d1e724450c9e352832692570be4495496996762c5459c8b2f22ae2cd24b0c37b1019257e586834514c925160a789608f3f1a8c19141878d0a061a0b5cd7d02d60dec203879e905b1a7c41685290d7920b634f882c9227) (q (ReplayFast.packedGroup 6 0xa3c257801b01ee4fac74a821f8082503437b876f043e42da147c3c9216d06b60d684cb216a004485d801b01ee149c513842f1e7605544c941ad802242ec26c828f03590a6e265829b21690a3e29684cb216a4304147829b885e0e22147c01b010e28b20d6d0b7099642d4264801121760f2400d80f71b62286429b842f1e760154ac980c88023006c07b8011035a42d4147950d217e0a6c72e926d17290a6e85f90b7217a0f2c26d85eb0bb240a2147c1ad051e42e404583c7216a0dac25784d922f6207479d8047085a0e1c3be92492a2242da147c28f217a397400d81ad002203dc23984992182168c2968527080e021c44e8a2d14a21564520852d090215cc367922f0c6e179c61e408b803615f4045428f802203dc2398499035a13f42009331205106b620d829b21820fd474a83c7002242dc26590bd099a42e414790bf26c2006c6d895110f1e1bfc74681ac851f006c26d828f071340a45008f3a86731eec292429b802203dc265849908ee43043fd85e7163e021c61e428f87b202c2105ce2d200505fe1ec84df016323f47364011a05200444c2801b235a022ea4c90be8023158c00d8011099610e485e90b9232242fc68490030a82287c28e850514921d2c51d4011909e3a5400d8db1216a1944860886d0021006e814817f1d2a006c07b82e51651006e81481f502fe3a54860801b07b642da00dc0b10352022c00d41ad8ca242ba00dd0c3003642ec81486db232242fa045c08b1e7605fc74a803b01f2006c85d90290c9e11dc85787f511a2109467240b181163cec0bf8e950076006c85d83c707e602c432790af10da0b049828289051e0a6c8548a37210902c600d90bb092242d485b90c1078e06a40458f3b02fe3a5401d80f9218622943c3878f254a1bfc05980b11cd210b4144886f2172168c25b93b482ff006c85d8d01205205fc9988f8482ff42f4814817f2a9a3f2a045d0290116070c7c281ad1d2a05f47e5801b1ce242ea0d6d029011606ec0e18f85038e006c85d929707f242f40bf81cd1f95022e81480f703e6184474a902903ca3f2c0be81ad1f09006e81481f5003640a407b81c31f0a022c74a817d05ca3f2a045c61100373cec814833903c6400c0f390bf216e143c240874504163f2c270845f2172006c85a8e95165205f47c284cb011603c46d883890c0e1c2e0e286488c0f2adc9f0450f803642d407b824688bf10ac60743898db6430a19cc08b264a40a2105d0291a06022e07b801b216a091c74a808b07da4302045c29103523cec07b801b216a091c74a803b215e082c8428ead01164c8469a420b852206a479d80f7003642d41238e95215e017c19c90b9014a0dbc46886f7254a30d410590a886730a440d48f3b01ee006c85a82471d2a00ec215845f0089082e1058846852307d4814404581fa2224059401b81ee006c1e383e101223a5200dcf3b085e0dec240801b008a40a43bd842f01fa0a44144850e852340a43bd842f01fa0a440d4888911090a469f19028808b028405180a5200642a4229833911cd006e00d8e95215e3cec472842f0e0a1e941488e3b1d0e0a241479085116e430a00dcf3b085e011c385801b003a014484290c10b5e0e24857908f1c76011438280150f010e261c490b68bc306a40d5860720050e26217804720520da42f08389163e1df44a79249217e37bc27084d910ef35d47e5477b88ca118c861894f217d1c2e07b919c8aef10bc38544138c223cea16cd2491bde42da086d229217903de46182d91e7621dc85d90b708c2043407080df01b23a5481488c5215e03dc212810d05b23cec43b90bb085642e4217954121690b66083902881ef233c43b90bb01ee37d4468410da16e037406f80e1217e40a44508f3b082642e448680dd01be038443b90bb2052228479d8097021a3a540318113215e233c3bd828905360a3c84290a905b2430c2bb8c1c8ef7037406f80e110ee42ec81488a11e76043474a8463119e03dc4448290882721dc85d9029022642bc06e80df01c2228479d810d1d2a118c467836d0856246447d87050e024a2c3bd95110ada104a48cc0df05120a6c14790851aa642a2486c87721760384212842f0e0e42d2472c6f911a33a1473448cf90ee42ec86083ed1d2a230e08690289123224474a48b785b242a2455cdd32005224685b887b87b6430243bc115205121a62758fca90832c3ca32434989220d22415c30d001d20860f393248e931d242ab8a6c8e930d3c3a448138cf219b41968d41144a0c4a3f3c69b0d6d1f4633a87d08fcb4e749044619868a1de43a186188fbf15940aa88708fa308bc70047979a6e1b520a6c14d00f91dc62b6854f244d128628484a08e1b003c5de46f3a70255e2367c5731ba23a4209dc67b0cfa04ea35ec4bf07691ace2ad85928007000c64346b1813632722f4c5e90d620f6c1e98e788d6341941f68e768d4300843508bad01120084019803512922d5c38646a1a52e023407081111585194e28a898a8c1b08bc03545f7865a054a2f6c08725bd17ae622834f180d10863159389084115162a2807e8bd3264473f45dd961a0d3c57d45a3a622168c9da83fe862b0b6cab18e37062a3c422c8c069013a119c947403f8d4a00fa24ac6cf0ee1123643588b6872b021c00786a302d90de62b294c11b1e129c486416d82aa05b42b285ad0d4e) (ReplayFast.packedGroup 6 0x12cc19c8e608083035c79d94830082030c07b902919660a2a020c0111f0a42f406b8f3b2906110485a84b3009210fc85d83dd084a0434801811f003603dc02080c50352205438f8783071a16b4683801101ae3ceca418441216a03dc7c2810d2006047c212843f2176010406281a9003642f440a804907ba12cc38f8783070e0d9c0528150808300447c290bd00360134020410d81ae3cec0a390bf021a3c0a0a3c1470339052674a81010109051e06b8f3b29f204360dd902881af40a4203814701ae043485f4147829242d420d8146829342dc85e81a5035a3f2c26f80111f0a12cc1e5821f029106b685e80111f0a006c07b81e5011a00740298177216a363442141a5a16e42f40088f8500360f1c0a38481083642d486084b302923f2c8c890bf09b639843c3878b246e1dfc7c885252006001c6854149a16e0da40088f850966010c00d8daf023a137c0a481a5256e035425c41a58966010c3c3876f246e0e1c40a8559086606bc8f241499cc647047304147a17a42ec0d6810d88f246f206bce9501f2021685e90b9010a42f40088f851d2a00f400d80f708e6035c24c83c700fe1bd4924841b217a42d473090b681af00447c2803d003603dc212843f08723cec85a83e500aa06a40d59029257a400a049c8ad2005004e85d80fd00223e14021801b012642f406b90b507ba12cc44285770e0a004c0a340d7812642f485d80111f0a010c85b83d108c20114212842b2172550485d81ad2179024e85b90bb00223e140218461012642d421783c90089024e06b80f707ee024a06bd0bb00223e14021801b1d2a339c85a87451cda015437a8425085642e400490b701ae550485f40d7803605748148fcb1aea04c406b408181ee110469e80a506de2e8c8c6400986de1364052801b01ee025c08683c707ee0fcc85b8e95156642ec86081011cda118400486f50f4a49241de83c300262c7c0a4847b1f9613ac85f90290102102a086c10d217611cc095c4390fea40a2086c10d02563a52086c0fd021a00447c28043003601fc37b92a5034a400c0d580b3084a50ea0d2c4d906de42dc08680fd003600447c2804300fe1bfc3cd84610dea49241de801302923f2c0f484eb217e01a404b80a501ee069423d80f501030aec04041a5a16e006c0088f85008603f403f86f500d2025c86182cf0101052600d86fb237e11847d390bf19d251a2095c0f70125043624090b707a204343a240d180223e1480181ab1d2a006c85a8ce7217642dc93683691cda430437a924901a2430c323864f0c962cda06bc42f216a03f40088f85200606ac08f8043003603dc24282470e363a52069c0f72a1a5222036ce6128fa2052020ce95281a1bdc91b8148802b075c00d872101ae1e4c3a783571bed004600d80f7034a0f1c03681fb216a010400a81a90022109421f8f3b008e015474a8e5d0fc242f485b8fcb09be034c05987050e0249cc0ae8e2d115642fa069c1a500da006c1e38015035200442128041087e3cec0fd90b5008e015474a90b71cba42f407b87e11f96137c06992b720521e2c0dc91bf0415015673680f919c900460368041002a07ec85a81a50022006c6d89029038a0154998840080ab194472e85a310da04aa00ac04100da03dc00a843f1325005607b828f00aa0052095c68d138901560d2803300da01042398491083900560388011002a259c4394015a1823cec0d283c7003639b437b874701f207ec85a80470022056402d9085133a16bc1128223015e0054987404183f642d40d283c7002203dc85c812b02521f8474a90c10082056402a805b096e3cea020c1fb216a03dc09587e11d2a010485c81a5078e006c0d483891e7639b407c842d19c904ae7e590b903f642d40d283c721820b9485e812b00aa013c02d8f3b1d2a12de84288730b5e451a172c1fb216a01b40d283c70036397474a90b708ce12dc05895111b423cec3c5886d10e646fc172929e896f01b485b84d909c242fc23ac475235640a222fc0f70b0240a2095cfcb0256136426e90bf09fa00448e2819282573f2c85c81a5078e006c85b95110f1646fc7169003025606e4814412b803606941e390b72a221e2c8df8e2d200600440954389838640a20fdc06d034a0f1c00d83f307ea42f474a90b703f63f2c26f841b217202c4a888f3b0f1639548df82e5837e082a0fdc0f705ca40a20f9c4751b3107568dd858280db01b40d28b9b2051059e9248721077a004c0b3419da17a02162c490ba8013430474a801b25161be4736807f010a3cec004886d10e61f8c6788b1e80db40a485d81a5078e004400d80f7033a42d402e83f71d2a42dc0ea858102b207ec85f811b1f9613840368fa683ab430401190bb1d2a040400d81a903863cec01d8e6d0dee4a940598dfb084a42e41b787ad0cb906760ce93311d29067600d80f700c60404a0686f50e42035c1c4858103e642fc0ea81e503c6118c7e590031c5a04843a787fd06ae15b40ce4389803606a40e1845e834b00440d2838888bf339c79d43898712004429c4389a17a00443e9820f217a0044646429b90f602c20d6c589217d00460d690bd002242ec07b858920523a2485f421f9bde011c2178946835b004485d84af01ee132c85a829b035a109410f828f8ff23a5210fc28f0036087a14dc01121760e24212829a8713004485d84cb216a))))) (q (q (q (ReplayFast.packedGroup 6 0xfc2012c01326e63804a30862b074a0134028802510e611c40b88cbc804b01440268e010b4a51849b9801300b20d34a8383190049016602694a100d6518461e8e010cea19ec009831f00b20394073899b0c8a18e43f84059a8c2380433d8675063e01449b983a50cde19f44b6805582e20caa028c013009a38042d2946104a621cca50832e809b01aca5085dc802b00540268eed04ca4292026c26b04ce3a3a00ad1111d6a09a484a4013802a4dcc70083a507ee19f497480130b0a25b2009c0150c5600ac009404981ca039c322403da1a645942eb914c803743542e7914e802f440442440158c062be4028919d06c60444a8e40138b8e17041d2824701b225b2008cad50a2a00e2004c0e303d604ec01b4001a052002485c80111f0a006c85b84670002005414881a90026005c90790b51a0242f46c784b3256e28bc3c390c1041e48dc51c8815000e263a00bd0b71d2a21ec0088f85007a0a440d48015001242e485b836d2052006c0588b8b1e7648dc0dd80928027005c14890290352004c79d81c703760f1c3a287852385005e14890290352004c79d90bb0002012408080168093002485c8015216e54443c786ff052240a40d480131e7600040088f850036540400bc46b1d29005626c808a800342dc81480f71f96005400084e109be42fc85e85810352184479d8d010025000600a800100223e147e5811d001242e485b836d08ce01a4814809d002e54440248723082e4a9472f8415009a42fc2a0900300aa06a40dd8f3b008602cc07d80b70dca42bc14481fd04e2513c8544055a052078c1e38605034101367e5800100921c8c9529251009a117c81481e701ee2cf485480111f0a04740d48055176a400a02ac1a9205200447c280a10376253c79d90af008603ec059404da16e002485c836d08ce3f2c0008017078a01243918417082a18e486140499f9600447c2801b2b01005e0088f8500361e2c8df9580802b3f2c85b8009217200447c2801b1d2a00f400a8891009a544200ace9500023f2c85b902909b2138485f81e7002a4d243a2401580223e1401e8009217242dc233801b08ea42ec0808df500fd00060088f851f96047400490b9216e119c814801b084a000485d8015216a10b479d80171d2a49b404090bf03ce07cc024897d009b1e2c3c791bf0dfe2474593401780223e1408e80092172119c814801b009a347441891b30352400c85e81d70796137c40a81670e3100567e580012176109485b80f7002a3cec00b8e9507ea543485f81df2052005c74a8725217a137c0088f85001242e400d8b270e561e3ca8883d72181005e00490b90036005c0bf90bc802f002485c801b07e6034c14d40159f96000485d8425001242e485b8467205200447c2801b1b62395427c81bb038e400c0eb8015215e483c74a803d01fe005c85e83f30fea11dcac985e7218201f4109401787b2137c03f81670de9005672a8059055a1132000c42500223e1408e8009217242dc1b680692052027400d80f70856109c79d90b500b238fc8c688310352400c0eb80150202040c74a90af0e4a0a9c15590bd2152421426f80010402005a00ac1d700223e1408e90b72052002485c80150e4649cc928859103320aec2a090bf03ce228423e90c305860b2485782a7215100560eb848100223e1400490b9216e119c0349029013a006c59384df217a1c9474a8745007a01fc00a86f480831b5436f852e801340a40088f85001242d40248041003603dc6d880551e76018c239843f0fea42dc1e383f900d23a54860806d0576021486185e7163e229423788ff1a46033c0414085887e11cc325864729c653c2041ce9500364a2c3c7928f0dfe03fc04190af11c221ba036c06308e6015479d843f0fea0f1c85b8009216a02940088f85003603dc145895b081642fc51490031f96138408f806d1f4d018e85d90b70036002485a80c71d2a503437f879b0df2040403180d100aa3cec06a8fcb1aea02140f2801d2006026406b81db0189035e2308009216a029407b928f057603d423d90c30d620b0c854816f215e10947ac40d588c2034406a801b001242d40638e95281a1bd439086f90202018c07b8fa7217e14fc1459003057602640eb928e81ab00447c2811b023a21da068c009216a006c06886f5281a031c74a40d189b2002416c90b4818f104c02ac04100223e1402a8d010bc2004a02ac055014e3a5407c8e9509b2002485a804100223e1400d90b724da151437a92490e4225f406a8a29164e21a202ac009008200447c280c7200606ac0098d0124da004402080091f0a031c80181ab0026340474a90b50092006c02a842501a1031e00490b500223e1400d80851f96047437390bf216e28a47d384e10e561e3c4be83cd218102067d384e100db1cac3c7897c801301040088f850036020479d8009216e01b485d801301fa06ac81490030e4a3a543a285450dea02147e5815d018b1b9c85f4085826235d2036c04108e60fcc095404181ae3cec042804d008242fc85e80111f0a03dc85b84db00da031c212843f088242ec85a8def2b0a53fa036c041217e42f485b80111f0a0434801811f01ae3cec00d81a900da020485a4085808242fc06b8f3b217a101c6d88e95010a052407f90bb215e40a421f88e1216e0f6406281c70ca1031626d80111f0a006c72a826f216a) (q (ReplayFast.packedGroup 6 0x1a94409832d1a8220b40ed42a58a521a941dc429b8b563264087c01f0a8d023694b810f01190a661c886008523009449581eb004a490c495427182e2009449586a509563c0c27d402582e21a94a9882910a4e1a94255817109f60a6429580250e920fcc27e856b027a0be4019803106f60cac14d80f11dae2ccc15282710cb10a6e1488527095605c435282f909f60a641958025053614ac27e856b027a0dec96d82a50e9200ac584827185ba4cb436187490b1a18f43e68c6525f609c2152c4290e92489c3328a5d1bae001c9de429b806603cc1268ed7150d0a660b882f90602365a148c0330522053c56e4181a0f606047e34291803a023c255817105f200cc352829111920c9c1898d6f05490a460b886a52a620cb49dd428f8c060c4a024c0230a720122145c023013e028c050873524ce22c2024c7d3009109de01180a50146028439a88dd224909c600386ae84a7165c2f9863e835b1e8c33381ac848f1b3453b8710848b175c86742038d423b5a0f9c20309fa021c35384ef03e6148ca5e8a8b0c1a1a4444b862315cd07ce291861f09de13f40438a1d048a4bdc40087d703e5091630f8203010e370c34883411495080e353854f0fa906ae0fa85e9023901461668050834f08bc18141978a5214b42fb411fa4761f7a024d12b09b20c3405080a3013e029480b90fb1ec609147f5831921b2541410181d9048e3ec408f81ab034e065c3078737259601242e490c8848f44ac26c82451fd6028c87d8319058e0284a82809f1ec60c3418090d9214209643a88de8848b027c7b180a321f6028480b912b061a4a9c391929d048a3ec4a8282c71bd20c048504245861a028480b809f1ec6028c0d5950512ed08c605080a3013e43f445f422593e608941a889e0844b484c11140d381a61ab2036c06d0bdd088e50280e9140505b600386aa81d3087c0b6823101d2187c11140e9843e08943eb8087048a091c96e821b11b216642d8837b01d21f7c3a440e9843e1fb411287d70d16021c12282470aaa4b7410d85990b620dec341875d01d2094c41a89f9067a282a129c9f7067a2822123c087043e1a2c3418bd30eba337c2a789aa848b087c0b68231939a0d3c4e74225843e05b43538683044620bc4ed822501ee1d243ae8c03139d089610f816d04461a0c4cf88830eb9088e30689ff0c1a0d3c508421f8d16021c9bd416d8d06087c624816d069e269210fc6831892268c0b6c623010e087c341816d13fa153c3ae834313e505b631186a70d060cfc1ac875d0e92252c2a78dd9109627ac31c8a4501ee1a8c0b68a42843f15bc4fe834f0abd083e503834f13e9082e34593a283fb14e48b341fb93720d3c4db41f3954e2e9459f815505f60b520f4c1f501070eec04141dfa4260c3a0edc4a3041a145a002d3810009071e1e4821e8377050432941b992a64d6a0d7c3710d7906b62ae84ba834b00ac27a419d8aca32420a6c553029906662d48d32832300b40c8417f8b4e1d9a0b7c4a909ed059e1788ac482bb1a8c44f41519e063c120a6c621086905261198a3c828f0f1c4ea413b80be25c2098c5150f460e0c9c6412ba94a1b4470c411d8dde2bf208cc61f0aa904363158dea8207086c30c40ff800e4bda07dcc0b069e311a07cc17d1fd1018e3d587c100c503de315814c81eb0e9c2b188990489035e7e98eb302fa3e3a069d29701222ddc49040b1868e02c2067c32d0d3e0bc45bb83131572240a049c52927c9020e8359061079e39fa03fc08316a101b6296852700da290442b84fd00fe024c4b58155149a27043428a4913be189c3b8833f1409024e036852d0126033c4ef862314a1033e049852d00da16dc526861f14a1024e036852d1362149c520857309fa024c2db80ce812701b429689b10a4e29042b9885709fa024c06380cf949a1a1406740c7829e055c51e85de812714b403689b10a4e29042b98a490afa034c3428a4d2986177c6fc881727ae024c0638f5c81a715e450240cf9712285a066c599101901fe036852d07422934342839b145a18942938a4109fa1e9c3b88a4880db021c069848b01a6177ca61867b074213f400786af0a4e2f4c119822f00da28dc1188301019a01fc23f854d2932033c87f927b1eca0a644e940d381a628441a789fe81a7003c06984fd0d5e20243e7852701ae28fca1e89ae81af187c5e98cad134a0d3c4d140d381a612441cd862d0b5a20e46be80d58736158c2938aa702aa08144698bb300f1034e27e86af10021f5c0698395154e1a2c10d92dd1456263452740d38d5e20043eb826f04364b7451589af0c4a495450a40cf819e03464fd834f1419033e40087c122da27f41a78a0e818f272c52840c58cea368a05bccb90ca902ce3118dc28163158431486e8812728b4aaa89b0811700a41da408582122e42041c46d17d9020604386ac80ff19ec2dd84d480db530c08c91f680c7127c3d840519a22175ca72878c809b2c4ca004017800e004e3a48dc280030094009831307e20f1c009804d15f20144000801701ce03940268af90c8901460528023224a027c7ab80a3114626544368fe30c9e09dc2159128809b004c1e3804d0b922acc02880a10146027c05280231eae3b0c8769125223e405407c955908ce4a2c02cc1d91871014602685a1004a08245298013062619aa026c0250026444c87480e50626) (ReplayFast.packedGroup 6 0x1b7c67b8749018602e43d487c9017e255448f88f312ca0cf434387590c42261a05fc6df017e237c48a8359093e207c46540bf8ade0d3c4748de1106d02e605c891f069e23ca05cc7bf013202746b840b5a44a1a7472184fb09ae03c4760408f8382564c04e8097013635a40478d2100b634a2047cd69024e030c97392ad050e02240798d48811b237c1a888c680b74e7c3f24055a42630f4a9c81f5000e4152029c1f3225500ae015803316fa2202023c0530c4e0a24353804700aa001c07f88010fae016c2b285ad02aa53ac10d88810dda16e405f837b167e03543b0405b80a6011c2b282890b5a1a9c0aa805729d50156023805305121a9c19782f2808f1a2c023805514b2460c5504055808e01541a78a5680ab1a2c023834f23062a42029c00f00a60d0c3ca800f00a60cfc1a18aeb001e014c144917d1771014e00387490c4e370a023c00f0c4e0d1c003851a807700ec00780070c4a1a2c2ac84c31e3500ee01d8b6d069e2d7201dc629084a2abc17486830eba200407f8928803b007402581f4803b0024197801d00b60064004803b008e003c5e8404780325064794804b0512011c239849902222eea023c4d9008e413a01dc05b1e520074025801900121364144904d0076413c2158055008f412c1e88d3920a22fc4824403ba096413402d8f29003a0064004828900a6011c01d90491ce655a4265808c80a7213c029408d822213ca029ce7300a613348248bbb085a01560078c8a80a7361c328903f20aa0b041ed826b2609007626c80090032012c19781f51ede016c794904b00a6413400e836d00860a24257808d2092015482780fd085602d4382928b03c229e46714055865e07d47ca920f00a90236794842d038e413c7ca81a10442003c55a401d865e00c4015801d00662502029c009009607d4197805b20963ca400c84d9095e014c0199551276a41240e3904e80a7002400c804b03ea0cbc02d904b1e52128c26c84af00a6135482481c7209e0864088808c80a7206c4a4841b00a6338c5d6405b8096347400c800900b628044c98a1b01ba023c30480b9134e2eb205cc4cb11d629fc107408f80120cba02dc009065e012c00c80091a3a07d402d808d97762eb202dc1f51a3a554469e80dd00ab05d45648038809705540048565294a1c3200cc0550746149c00484a3073e006401580d901c646740ba805b01b2038c0f8802b02ea0cbc475800f10ad006600c8009044e01541c8888f1066012c197405b8d3a13da02ac00922f6180436880190e1a0c0478a40198032012e34e8d5480330024197852702ce0c0a004c2f1054a0064004898500960e446ed801905e20a94004804b0d4a128c1068527197e48e40b8805f072246ec3e181730b05012e29386a5094645ec30086cd00b608340258c9909e205bc8e3954b0eb60ff2025c527094648e43e18de502e205cc0ea40098012006415281db05e21a94251804b004a32fa025c11f00120a940ed804b03ea084c82a404b89461a9417882a5003200240ed8025197e07d49488c99041a4ee42ca821b10d60c043dc8d8d09fa084c041907101f6219c9df8242804b084c43586ac8013006411682f10d4a00940048054804b009402586350ac60bc4654806588ae194415a404b8012128c17880251bca1a9400c82a50766012c03284d480970bc400480190d4a012c032c3010645012e01282f10aca153436886d30946379415283b300124a442ca80190436023c0fa804b00ca32a40508023011a1e64432834f10c1023607d88670ebe278a032c6a500a9012e470810b0cbd002625186a5003200941788de5252200242b1804b0da21b4c71b830506323a748e3950d0ca9012e106805b060209dc4a0400985e2009400c84a3001213544a28301013e029468b827680130094352801909460834152940700960bc49488de5076618d400484cb128a13dc278954b08ad002600c84a3280e0bc418283191d3a00242c1404b8d4a0064251820d054a501c1788de501ce038407891bb128a07e49b484d5191e377414840258032128c366886b0626012c012830109a9012e00c84a30d9a21ac18983012ae21352012c6750d4a03841038313094a0c64393401980320e7c00c804b0a4e261417884a300ca133c59283910f224a4404680250b5221f2046c985054a0bc435284a3252218bc14d40658032012c4c286a509461b4c366810e8097149c4c282a505e21a9425194b70532180405c94c10da61b341d182710ea632a414d401985e20c2431782f1047e1d4c35284a30096019400c9201111d00660d5801880cb0bc40d586a50656012c17892910b4e00d420f404b8356023410b830d09b21b8c38486d900960194153803506ce2dfc9718d690dae4a9c09087230dca07fc10086eb26821c0a153c2a70d4a0bfa153d1b70111085e35284a3099613da012c4a3252224ec569802483571d4c15282f10d4a128c0b881730356132c02e808d054e4a4440283b3006e085c10a8845056e150c72a83e90fd60472153c08906de54b20d5c2a503b6047c0d586cd054e007c5a783aa854f19d404683130d5a0c6405e82128357047c35284a3021e158c90282a7011a33b40fa83190356194442d81e9023906ae3f581aa821f043c1d542a78ac62d3a152c2f11b3e0bc43e892910c6608bc3a9843083b70a9417894a50a52))) (q (ReplayFast.packedGroup 6 0x132c184402d803e041c014401f804a00a419682f1061a00bc024832b007e19b4337801f000a2ddc1f48e51005a4b4410880650ba20dbc700821321b2324c8a98ee71fd642848ae82cb03f601dc0ee8f5b08ce48b2032cbd70c624ff2016cd59099a00b432885c4805b2ddc6448bbf042609bc04c81f50301007e0168035003e35647008b77042607d40394049805e2ddc1f4802905e20c6c0248251005a00d410a801f098a1a0420d808880934654014802f063601745bb83e9004a0cb417880e501de03cc16982492ae2115440285d1111e395456e92d11df601ac79b8587173e4542017c875004b00a41968301004a1a94351802f0a6e084c5bb807307d2464428f8a9529324542017c029065a0094352830116ee01f429b81f5112a01cc0038098804b2ddc014802f065a0094024822b0b76017c18082f1065643a4a8380e501de03ccab8868105ae19ac5cb81390a6a4b442c383e92a261114224800703a202646598894809308ac2dd805f05e20e6419590e901ca03cc44c897e804b00a4196802f00be2ddc1788025100a38141d9804908720fa425f881900a7002429b404985e200bc014832d004a381402f88050766084c1808b77009208147af8819035e128c1f48449088e2fbc32585630ca2147c8878a9521f6183c77390d904f63d8a024c2f1004a381402f88050766158c0248009044e14dc653402f80be0bc401780530782043c4814053805e00a402f8301065a0bc402480650012089c05f805306de14dc4a6406580be066411a4053805200bc024830105e2089c0299551011225d2029c2f1017e0cb400485371051012602f802d014a3bf411a80890ac618d4032402f80520c0419682f10b7608ac2de822f0bc600bc3b18f0701120a5c0cd813f02ba3a0c2858230805f16ec117805f00520c041968053005e008c1d8809b009214dc11840538b76178c11582f100a625d4087c13b0111014e0198053011211ec76b4053a39e16ec01485bd065a2ddc33585350e260fa2014c2f100521a8c192402996ee0bc41928d9706421a7cacb805f21d208244f280e501be03cc0878205005200cc4238cb30a6e23ac04c800700a5043e5bb81a70426447c76183d9159900a6014849881171404018d0fd1969007e018801f01165172085c0090a71041e196853881d70cd42d0823481cf0fbc0a340d5a95209fa069c2290c56325486682eb0cad02fe11f8898817318b42b380d3230d02d60cb92ee815302a412f826b21b102a61cb910e813b04548d0406784c63f22021c5b70916010c05484888087031c1d0848b0b6e16b41e38d930afa2af464b80eb045608cc44c837511a61b4c36893d728a630f434994c309d2205c08d8a331752010c86d863716324f32021c0051a5a351c6dc8ded1bfe328c021806704720dac21686e0813736a43e94099844a0d3c50b40978686094a04ac34704a5018e031816b0f96357a036caa7174a0bec11f8d59044e01b2046d4e70afa459c8ad8087048501ce0c0907b20d6083c1ec8e7e80b70dec08f4005812a016c0078073011a001204ac005011a016c00780950fde4bec07f4095800a025447f8097016a016c00785a128c2179402d8087013a026c926842121ed025e02d800f012a23fc04c809d013602fc331866702da20043e080b90ec6025c3a486370a96185c311805b0c1a22f205fc09511fe027404d861b0c6e025c05cc005016b0d3c47c409780b63e640074095813a026c9a6408f8d4604b4146803680e703fc6a7892c800b001410d805b1262025440087ed125a01ac4934005811e218c02d86a7013a025c04d8931010e02d4493809510021fb4035860d00fa28dc7a690f7269a01cc00288fe812b025441e40b5a5ba36fc496408f80b602d4493806b0c1a086c45983470ab6023c02d8683012e026c15040b580b6026404b800f05e203fc400873f017202d410d8309027a156c0d840b980b6003c07f88010e7e026404b86c30d8206d205ac05b001e03fc400876d0fae22342fe8099013616cc33488df06820cea04ac05b0a42462435780071195023e311893080b7016c0478341068a237a047c55b0132027404b808f123e35c43e287430369023e6a680b90e7902361a7890480b7016c42f834f10c5016e02d8937069e242a02dc08d065a023402d8099013a025c7a980b52025023604680be80b7016c05f805b011b0d3c046405b811e016c6e9869f1ad2025404c809728f6052c19682f11a823c74951889b1d01023e02d8dd30132026c04780bf065a403205fc8df06b2232a047c05b1ba6023c1a788af0132026c44382e11fe2208480540b5837e51ea02dc0b500b606fc073947b01a9016e02d80e7017e0352073c35126b90356465834f118d02fe04b809b065a3d0a02dc05b016b023c05a8283050a03cc9c240b58132026c80780b50136026436d9010816b1b7c047847b1cb235a404c809b1fe2041ca71844329d20322047c08f016a027404b85d31a52564c0de8f2e816b035404780e7012e026c690949d0136025c72c92251e1e3d2c69080b51976138405f40e79a2a016c06a808f0132025c79086db1e4503560478099012e03540f581e71e2d0356047924b236a027404b8d290ba6482409b92a100621a042c18097013a026c7a380f308fa36f447f8d1f04a23cf205fc91b069e23b2047c08f1ad2) (q (ReplayFast.packedGroup 6 0xae0158b67005e31943a48c630c462d64534402b805e3194015821b005900ae0178c65006200ac7638c63005e3194341874918c24ec440087ed0c3e18543ae833117e900b6016860d18bd00c60358c5e805f484c56a402d95aa00ac630859718c6187c90992e518c900ae015921329c100ae48b8c650056317c315802d0d46000400381b90d5a1ca2016c00f18c900ae632800f05e200b40158308805b003c07f88010fae2c042fe821b25ba318a015cc6500562fd400780ff10021fb43a4863718c6187c30a833114d100ae6328795005612047048c5c8057319432c92ed001e003458085fd0d16318ca0d83fe805302dc32b402591c204248c685c68003168400094c3001900062d086a3000e1a9c035800d05e21834115877700020c0429981931f6208c4707817f0afa00dc8b38c43293226fc1b0907a800b00140ca401f800a4882000c5a126220e4c0008023074a249435185a1033233b44a983130b7a009424d400199da168405e8001223e3e6400f9381078e17243018ec3005611dc4b183a107e61e2438391a7224a55643c786ff0052027c4c089731eae140c7364029a23e0f1c2e48f99005611dc9c089630e0e4494aac878b237e0e941c985a1017a180c76181991bce1a8c478802912dd00ae2d080bd0c06447c7cc840300560ffa00fcf990b4201ac05e911f003e44ac988802b8c063b0c1f985bd225200ac892847b0de500ae0808461000201a41e385c92ab21e2c94591bf00560bdc6db80a121da016480a402b8742379c2d086a31bc61754014cde7061a046c09a8139025a3f6c80a8f9703ae05f40b24025825a0c1200fc00103e50036006801f00520094909886b041e07d4015802f20aa39fc83d830103063df2015c10b0a6d00a600680250c16484c00f821b023a07d401493d711ae2a9439d8c4d1552322c5c18c15054500a60068025005207d400f822b0466484c08e88590056008c00380f5189a2e0c65585390fa61d243118d91290900ae0fa8855060237e429c87d320f500a6909801f0436003407d884d259e17b466a800d023a03fc2f6880b0b321de499d8b80804b484c00f886b0052484c003800d259d007e006811d05e200ac6a08309250e00c4016862f004a356403e85390fa6084c12c801f232a45a4159864d03910096015862f005a0bc418492871a82003408e803f083e08a46618213004900fe0fa87ea80630bc418492871a820034356802f800e4b3a016c02b0c5e1d4c0068bcf01f60bc418492871a8233b4107811d005e07d420887eb05a20c64125888f15ba14e43e9802c805f0bc418492871a82003408e8d590a721f4c123802f049615fc1a68649038a1faa017c02b179e1a8c17883091ab235043e98539048e2e9c317875313121da4006825d011e50bc046402d90a60602015cd41001a4b3c006806b01f6011c5b1834f16a900a6006820f0d5a047401580290a3e47b43e9402b8a6e14e435284a300122dd448894b480533b9c8958301227e2a5483d831919f24aac1c580a8803f0bc41818d410612007c012c00d041e0bc41848d410606047400481550a6e147c0fa82590632060200fc00d041e047429c87d31dce09644ae8319221e060408981f903ce1b6c0fe400d801a009400f886b07c5007e012800d003e12341f1401f803e0cb401487d3004a07d400682e720ba419c4cc83c920e500a6012800d15b229aa012c01f065a003417885370a722dd40fa802506124a1c04140258a6e14e44358b7503d1007e006801f0626222c3a691f717764ac495581f50fea12b43168155038a010200fc86b19d900360068b7700521a8c00f802506324b12012c5a10d460bc41898de323ee0bc44028a21098a17d43d690fd0515007e01486a316ee0bc40cc80250626201402680230606007c5f5802b1c090096014802f03321a8c00682f1063202f433a8025005a00fc0298e04805b00a40068319017a0dcc01280ad0cea19ec351805c804b00a400683190bce18dc05e83730cea00b401781990d462ddc17883e90c9e192c012803f00620d3439c84f901160ebc07382931e6e05cc567405d85e20122026d11f1d860f6489580ad060900be3518b7705e20cb406791a7062620b425f8a550d0100a6017805d16ee00341789213009a084c356802902aa240c352831d162100a60068b77242601345f882f100521a9418e89f0805307d45eb84c516ee2fc41f486ad0d02552c9c18028809b04a402e807d277605641f484c5074e3e540bb86a5231e13c2017cb77001a0bc4909802f00fa0134182831d045616ec02f921300fa07d45bb82f10822310c4ba8a2301c63a0c865813320f501360fa82f1060e01ac18c87eb0bb900be9098b77001a0bc410986ad23ee0c74402802f28020c22017c00d23ee0c745bb921304261ab4178802f0012128c024d4b5061100be5a0802f0aca0732017c21316ee14dc1f4809d0053147c83d402580be013200fc805111e2e9a006c02500520cb45bb82f1003e1a8c0cc802f0d5a201401f830916ee01743788d590996223c051809f01b2038c87e81f1001a0604417403f900a2f3ca758ba7282e223c31a8752805f007c351802505e200bc6ac87690de20dbc0448804805f008c017805d003e066401282f128c22fc45eb8bbf029e1314a0c8089127500b61268642803f0094178801f005a) (ReplayFast.packedGroup 6 0x25606980b7017a02bc06b80cf018a032c6398a99012a2daa065c0c5015e034c06b80cf06a22d245f38a7b0129031606980c4815f034c06280d3015e1c545f340af816e035c069806901b201cc3389283019e02f429680cb0be6038c5e38c5116d6523c11e80af1e72444c79f40e3819e034c06b8351169229c404a40d980d2355403940d780d22a741a8921314f9020e0158a0f0106319a067c0cf00d201cc06b8a9d141e528470b8c67010600aa06bd37d01a7484c03440cf80d202dc06792130179033e4d0806900e61b7c3428811019e15a429680d3090201a403980a32942484c8f294490ae60d445f040d38c5e197c17694c8819f18bc36f8dbb0cf202241be947f28762cdc176936480d301a463b8069069e30ca039c06900ee003405b80bd01ae028c0398a31019e034c2a8805f13ae291a06bc073019e017c03d80d9153a2a6406b802a81b3017c03980cf00f600341a88a7d14f62f7406bc3810a32380a069c00d00be02dc2ff80bd97ca0d44638407380be02dc05e8023019e17fc2fc8cd300e64bba067c00d018b2c141a88ae0817b1b7c70c85f710a901ce34d800d032e054c095807305fa251205bc069006202ce619834f18ed02a63158a83092202da034c069015218b4007800d092202cc03580b7a7020e7418b8495291902ce034809d008e02b65ad834f16d502a64d080a9014629a2054c069015230443148b5a810302046d140a980d20d3c13c4069801e1834034809d813a30b2034c0ff10121f3c35380a900d20024056834f04462b4461240698152001c35380a30e92370c31280ad069e088c60d814100d102b61a78a8c80d303fc405877910121f3c400873f001a0f1c345834f286e06dc4778af318360d946bb885103b203f416f8068815303fc40487cf0e5e20043d5873f061a0a2405180a90e922a740158513141e1acc5688141159606cc0db8185116a3412054c0ff10121f3c0048a9d141e2b4463340a586aa01a2051c7170e390286043833f0165027e009809d869e31c2009c61f013a027c0508013069e2a72009c0870d161aac40087d725ba086c30f87ed00c20464553948f067a004a050c0870d161aac40087d725ba086c04f8e0b00c209bc55380a107060d3c62840a1869e00aa04fc00f0d16021c35588010fae4b7410d82f10c3e1eac030809f04de2a9c184813d182206b460d409f8d16021c35588010fae4b742cc87ed013e04645ad948f0eaa2bca04fca8d013b1a2c04386ab10021f5c96e821b1c160dec0308683035209bc03a854d1b8654bc1a28bf880eb124446a94b2800b0b7404e800d078e001404f834f15422c2c4978a1518f63874312835d06b601d421188a901421fca04fcc3f15222ffc07f932910fd001604e800d078e187c310809f11ee2a3c75d89ff17f6108c4548e1d0fe601d422e835506a6001204fc6210c3e027404f40a188ba001204fc2dd001a0f1c1a7892318fa2a7c5838a11000e108c4548e1d0fe609b403a845d05960d74002409d8136187c204409b920e0d3c499403b807629ba047c043001901060068041161902361c184b0811707fc12d8cef19fd0216232804480c7145403140838282244a036c93900da19945519413010a31642b1839b130a31bc45d80a701062dcc438813d0132372c5684083810a31644c28c6f00da2a8c0218c7d0d0a189cac587cb010502160368aa3008631f43428b0d010a2dcc10e83bf04e6320a042c04318fa01b433281870f962a8c00c8c6f01072b4404c406d873e31bc5d28aa705f605542b289390106089c0ce806d017e2cc42bd818b094231da041c083154e05542b2804300ad020e1cf8c6f02aa010c63e86850d1e0c443ab8b7309fa31dc313877080ef00345de40738cee2d4c04440638ade018a037c0890d42200c9f040698aea0012032c6b70d7e1a742fb4061801a003a02fc00d175901763e3817d00de035a01ec0f91dc1006e00d803c80a745748b38541202d01363a4875c80830d4457440318dbe484c08680310c56010407788cd0051010602086df0c5618ea020d213008200c436f862b009a171c4b1925919b2014c29e89830ae215cc86d40538c5601342df804100620a7c36f8963269e19bc35c80530b8e4eac1808363264a045c2fb8567089605444e38bac809b0104018829f0dbe18acab8810d00ba017c6d6804d00c1017e02e804100620a7cab886df00be018641d811680bf1b7c020803121fa017402f93ab241e4c9429e83f302f60bba02fc22b0602322435f83f323d101760868041006233649e94059a556102a026c6df0c56171c1f9934e808318ac36f865f0cae01046d6873327ca1adc35f866f0d3e16fc1808153241e384c466817b03f20bba020c62b0dbe197c680865724262104020804d00a60fcc0a98531074e132c1d68f9502f621b456481fa80a71b7c31580c50b7d013631586df0082195c909865f08ee14ac1018da2808318ac36f86572426210432f8d01008214ac294869d23d20c3c1a682fb0466014c4b1804c80a71b3421d404d919a4aa403040418c561b7c32b92131082197c680810d03be21b40a98e13119a0182018c6331b3a1b7c31985a101a60104920822f0476327c01891d680831b7c06986750c66327c6e0844f23ad006e00d85cd0b96431a01fc15b0cb500c672a80851a7900b6635834f1851)))) (q (q (ReplayFast.packedGroup 6 0x21c2b78cc701d100de01b8005151e00141a78a9e807735440094037801e004c07f88090f9e354400284fd03e647b42fd40359a96004a010c749018e0e841ba400181d60002003c23300d50016007800701fe20043eb8005004209bc10d92dd25f6004c01a868316f2057a010c021043600da010c035001e03fc010803b10021f5c003862500b616e201bc037126a008201bc00f006a18940108005000e03fc40087d700c20bc401f826f043616cc6ea8595008a015435180370f3d011601d8021006a189400380ff10021f5c030803f000a09bc10d85b906f607d42d9859b0b3a16546ea83c705e21ffc3da917900120c341808a8109a611fc366801309fa1a04351831b005a163c819944500a230ea01fc565154e2a04a9c4037851e1a0201ac0350042001401d803700960e540438c4f18aa4bdc3ff91790ae654dc62b4037801e0014010803b006a03fc40487cf00122a5c6278ad1141100d604392f710021f5c002802100760afc93592dd06f6086c08f826e8043003c00380ff10021f5c010821b006a02fc96e8005057e315a01ac00701fe20043eb802104364b740158035067a308201ac02b00c20f1c00380ff100220243e780050e92061c99f895109da2c6c17182df0b260294105402180c2001407f88090f9e004c01a8021121e354201ac0ff10121f3c2768d5080431a9c2d6803b000a09bc00382f1061233b43178769004204f40098037006a069446c80ff100e1ef440087ab0fae4bec3418625035a500c015833d10f200fc17682eb11b218bc3f582f10612070c02c8b7f056e01e4a5f8c18807f0bc418d83b7007e25e41258095190900fe11b8c210b3e307a01bc62f05e20c2401a82b9056628049a08892806b4bb430882b880431b24366879701c24aac8ce8410800b003c01d86350d4e0184178809f013600141c78037008a124401f8caf03ea1044010845308a24a7c0264021804200d41bb80ad04ba14ca022c38f27f100de0108035013e0bc41848349156d001600782f10076001c07f88010fae001496e821b06121fb430f859924d60dec6048061013e04f43a480130e76375c6e68bd2800b00ec030809f0d4e003c00380ff10021ffc8bc809b008a001406080a705e21cfc3a48037008e02140f9830916f204f4105873b013a141a01bc6a70076018404f800f000e03fc40087ab0ffe45e404d8045015e001406080370c220bc440587790922004c5bc808904fa1b4440782dd253e0d9418480ed0055022604f91b719624da429940058076018404f86a7001e001c07f87ff22f2026c02280af0c6a16b45bf822d006e02143a480890da22de439d808b060218d40fa809f015e2dfc10d849108a62e849cf80f301e24edc65792430009022e030809f007618d4007809b0d4e001c07f87ff22f201140578b7f010a07d417882891352124422991b70b85022631a849108b5021601d822d043603fc40087ab0fae001c1bd80470b6a16e40f986670d8212d4610834f18c501165d182f10ed6030c0658845031e473402280bd01124e749924045810a2114061863516fe4d042b3818f03520f1c18684250c9212442bf808b008a11942318c8081173d8477090d32aba096c884404581165574022408b9c5e3cfc1658101011502160c780c30ace06a41e384250dc619242488f39214a4274aae80848197030c2b38227060214444d68cf9249a49da04dc03b01fe20043eb80070c6a1d4c10d92dd013500fe31a9339055252cc24a84530d9a00fc9db828d066d0136368880e808f09c40ac893c8077032c10f803b0d06011c2ed804c808f011c065821f00761a0c3a4875d0c3e0d3c5af40cb8196004c2d68b8d001e03fc97d803b0d06336a02bc5651ab2055402b40cb813e018201dc03b16b21a9c06980cb01fe200417880070d161f5c0678309027a47fc00940d38446300c57a40cf84364b745dc40cb90562bba01dc5ad00c2027c01d8aa702aa1162062c30d15aa0e0c5e040bf8c4a103a05ec6cd0d962dfc09381ce816700d40c840b182aa2cfc06d94c106f22d1c3d781ee815f089c58e40ad87d60ff402f40a3816231bc50686a7015a003c07f800710021f5c3f680af18d202cc0158c5b0d16373c6278b0301462da408c8c6c81471f5c10e916b014600b2059c0af016631a2057c00f0d4e02b405b8c5b0c1a2da40038749017a02bc93d40bd8c1a2da419f8bf6816f122c03040b3815a01845538b03013e021c10d92f7189e200431280a327d200b2058d2131305028e3eb80a30fda1f5c34285ff0bfa017c637869b1aaa00ac3a48c6d0c3e35cc7f0875d06f6313c2488e470c5a18dc309840711820a72057c62318d902b654d80ad00561a2c9af8012815b018454d809f04de313c00780ff10021f5c97d800704361a0c0588b690c1a31a4051d2dd18d902863428ce0813f12441a5409d8d8606da04ac67b117101a633f80be8027004c9098d26802f0554296819d094e5302009c0b3001e025400b80130165005e04a809f016601a400b80a1013a01f42458748802f025404f8623016601a45fc88f5185a0d0c07b8016813f02b404a80b30c1a004c059809f1859025663a834f1861020e006815280e70e0402f406980d201cc04a869b1aaa028c06780d701a601a403980b7017a1d2405783512942020a057cae116922f1c1709405287d) (q (ReplayFast.packedGroup 6 0x2b4013c229045e1bf41d58b4a804b188402a40218042000430f8054804301543118021004600340b0804506a2016a011c39d19a202a2010c07d0ace143403a4019870610340a6879d0c25005e06680548013002404980768013010c01080170042002478880190612220457840218126006429391ed013a024c29391ed0116000405f85970d0a027c00c809b0012009410d807f0d8e1ba43b287430fb21f6c3e780351a26009c011852723da006404f809300821ebc01083088083149c8f68019013e024c6c68021827a008201ac0930a4e47b404586930032027c25784d906f63634009813d0042087411e8079087a381c0e381b68043022c0108080804b024c29391ed0116000405f8597013e006404d89610126149c8f6808b000202fc2cb8685013e006404d8d8d027a1b1c4f187430be62b04010c0b7036d005e29380090946093a004c009002e1a640064017811e00263528009094600840ab804100020024006839f09461a9401081570082027425180090d4a0bc4010800d02ae053c020809f0136015406080170f86265ca418274802f02fc342839f01161d643d086e90fb2005c8bd837b004e009465280348083204c40c8d4080431a9400484a305e20034a5b86010d9a012200fc56f0025007600083830132145400f4017817e007400b80bc803b02fc00e8041003a1b3436886d300c22fbc0104061803a00fe030834f007d018600980c70129010605e85f30c4a1094053854d0ad22ff406b8033869e01b200ec013017e00dc00e8563018e012a00ec0350a9a021c04b804d0be600dc05386850b5a014431283a90eca012c3e7801d00d6022200bc5f30026159c2b280330b2e005c04a403380a200861a78084803f527c6f0401782620262007cfab1f6615047b4400b9dd62aac73540058016001434d80b523e5002e002802306f6002c000800f013e0fcc1d18391091e005c045801f0042086c02a80ad0b32029c40640218c5e39543f482b9099a3b5c328401f800a003c011800b0e62007c0cc870c803f0e8c5f992e0802f008c2f78aa702120664539400f8016000407880408017483c0029471074e3e54563800b0c56008c0108033082205741a8800e80170014a3883a7158e3e54a30920f004600cc00585e70c9e2172005c005004608248cc82572ae20a5a002c005002e0e840058005017e00042f980208017001405f848100460dec2578017013e0fcc1d080010be6002c05886250ab201843428081015e49f41aa8353086e061c8f280ab0ee615d400f8364802f02fc0798040800b0dec00b86df288e00141f980d9020a0d442b984910dbe386408481f5021a17cc0fd8aff14b21424312810b15a104360fa830d142614240b18fc303da41e2085ce4d20cd041600b86df1c320412084c1550529036600b803101b104161a880a281b30d641a88bfa800b005c06c8105000a2ac2082c03106a22c1a06cc03101e603c406c4017a4261b7ca238e190062005c082810709220fcc6aa84970ff619b4085810903ea33dc1fd410b93da17cc0fd41098a12419c2e585cf20fa0c54818410795be17cc5f140178902041c36f80311c322fa4016810509222f64312855917962b9434289ef0a1202844718b4d002e298a083d1f50a5a0032082c105000a03cc571410595ca03c45f44101878e0f0a02fc3c900bd03fe1e9805e81fb0f3c02f40fb87aa017a07cc3e100bd03de1f6805e81eb0f6c02f407b80f6017a079c5f900bd03c62ff805e81db0f7c02f40eb879a017a074c3e700bd039e28c805e81632a2c058405999f20162065c48f019503962ad80e481c713fc071407d806201f2021c699008503961a281b681c7155c20c40e189fe1b3a06dc141013103661a88c78809f04448ce8d010eb6013c33940d786fe017a069c6112452340422940cf890a017a065c6410ca900ce08a842300fa07da005c00b013e00ca035cad101310156035834f00a903260318098818f06ec04c40018002255a047c001011d01de000807680830004020406d800201b2021c0010085030e00095028133000404c407f800201fa060c0011d0502fe0008c3c817b00042ee40b78002328a057c00112bd02b6000889c814f000433240a580021d5a04ec0011631026e0008b8e812b00045bd408d80022ea2045c001157902260008c2a810f0004600408580023162040c00114c901e60008a7480d7000464140618002229a02dc00116e501560008c3e80a3000460b404d80022d82025c0011845011e0008908808b00045a8403f80022a8a01bc001152500d60008afa80670004591402580022b5a010c0011619003e0008ae88017000459540078ab2145404640058be2017a000c0050c56003c002860d0002153400380210e7618342618bb9178a02dc01a8b58800f1834030856701510006002860d00c200040548001000a01ac11580070c1a018400584c30c1a003c39d8021950a09e2005c8db0041000600782f1000a01ac11580070c1a00dc000810506c2180c3ad851103a603740198301065100060058f49006e003c178800500d608ac003860d00c2021c0a484970d5a052c00092a90cb200944d6400b9e9200dc002860d00d6001c03080c902920204120814b0016067c0fc4037800a01ac030839d09261d6c9898060800b00dc0028c37069e31ea01bc0370026) (ReplayFast.packedGroup 6 0x18b43178baf15de001a00ecbab0902162c3fb87cb06661f0472580128033011c01b8749001a007c1a780a1168618bc32b865505d600042088016800f001c5a2400f8066006400786390589006600785c9006653ea007c3510c720c3497a4005800a013c268867100890036019800d008e003c9558cf903ea00740118f110922006469b80590c5e014c00b81c50c9e02cc7a84019801a003c02381f500464aac67c8481004200742488d37002e18dc32386d50026003402a802716b2072c5e280191771005e01d8016804f003467c91dd00aa1d2427e8dfd0c6e2e346f8866112f5008e955820300a20eb2007c00d008e007467c802323ba33cc019804719f2008c8ee92ab0042003c02581e325ce0634013405b8f8e01740be826b00cd009e0068ac3004d012e023800f03ea33e401191dd0042012c3c2919e8097003400e865f0d96009e025805500763c441db83fe801f003402380552556008400e92af04061b5431683af001d008e006804700aa003402381f5255600740138d370e62008c02cc2af29c5008e006804703ea00ec9558033003a009c69b87310ed6467c01083b700b23704317865f038a4c940f2802280b300ec20e8f112545009e6be957108d1008e229803902d22eba00bc0270bcd003e00780590046005a02ccec9227203d4897405795aa01cc494404f82aa07d2000c04f000101560cb800080a7564c0004051a93a0002026d4330001012e9408000809314f400040478e660002022d1f30001010e2958000807f1a7c000403d8d3a000201dc69b000100c62968000803f1b7c000401d8d6a000200dc3010019002e00580430036007c09e87490b261f2c3e687ab0e5a0624000813d00660c3c56a807b243e12f44c1837b0a56101200dc01f027a1d2403880430d8a164a005c01f0002002c00180330e922b5400e852b1306131c31b803122c6179c00d8570806300c400ec0010066000c00e8573007d007600080330006184401c8fad028214ec55687e70ae21a4c2c587cd0f921edc8bc86dd0a7a457c01985711306007424e84e304aa0912018c0010066000c295898327e6131a005c0330016007c187803900623b8476e8eaf04ce09847458e9b23320b6c67c8ee3157e1b6c6758ede80630004019807b00623e34885817d0a563f4463f9042806301ec135826504be00040199161213a434c7d7852b242a05ec01e400b8016007e0198010801700cc00591a30062007c83940318226016200fc001001a00cc0218ceb0d6a0c3c56a80310a5601ec00f8ede806300cc0bd898301de03742638ea527b1002e019803100163eb40228edc80170004019852b061e00e401d80f1001500c60008033001a00c402386b50066260c56a8039098e2afc31b8cf902260492023d09b1dba4584134830e808b2c847f340318002003417d85f70e1e010c55f8cf902263a9401883ff03ea1b7c32a9187002618dc1db868912f5010e019803880835284000403fa942260a01dc07b1dc100d60048034806f0004004852d006b020c0064033a4260002017c02f0001009e0008255057a19ec9bb402381d203ac767400f801e03dc07680ff1d89003e0078ecd00be3b5200bd14d01fa3b82007c0f901f644ca006c001242600040188001001e000400b8003062624a418786df001a002435d8ad5007201cc03d8eb7075e18b48c3853b17e207d40a08e34801b172400680178002008c00b80011f2e2e1401c830b060a0bd40bc8fdb02fa3b0c1b09054804700045c289830046055456a813d2685008e0008855002f0094007d2ef0ae10036001800d061e04bc01c807b1d71002e0188928800729e40009297001a020c435848d250e02445db835f00121a7406f83090cfe0ac4140803915aa14ec48081410005001600086d100ca000436986d1000a197c35b867109ce4734201400580021b4435f80090d6e020c027856503ea004c2be869f08021334002841b002e2d04007800b0046014a012c9290be60c3a011c183007100860188000802f060401c4001802e002400080212482010c354883f0106069a010c0010042005c021808f00120cbc28f80228043005c0008043004d000601280170012000401082f2800300cc00b80250002047c1bd8035013e2a9c036821b067a004c02a80ad0a9e033201ac037004900ce01980250002013401a8037802e055491d80b300d253040048536806b005c08f837b2476055405980690aca002404f8aa7033a1ebc028821b01862cc42bd818b0026152402a4033802e009414482f3001200860108082804f0bcc00480828043005c55388810041009604580010d0a009c053803300a200943ae87cb002e0024044806b006d00ce03b8033002d009e00b809f00ed008e00b80090a6e35e2010c0170086027c553819d174a0bec02b401d81de47aa00bc021006a008c0008429004e012c0438047003a022c05380370eba1d643b287cb0f7e1d0400b838501b60a2400980e526de0d4c1aa81a31c0d005e01086c7009618bc06d8103002d007601a802700961d24009801d0192014200ec56f00460072013c03f0132004c01a802300021d241a7802b0a2a018c6a8808529461f2a011c1610dfa009c011800c804f18bc0134035806a1a1c04a4035814a1d2404a80210eba1f2c04c85150075001e10e80068043008404680210c3a))) (q (ReplayFast.packedGroup 5 0x64024401b800a000c02383f70076000431694b301a6007c36693ca80330014000800b0026005c00a8009007a1a542b9849d1d22038c2728823104a209c1c287ab0f6e1f3c6b5812329aa47f40a240178006002428a84ff0082034200ac033004224a2003c071000b000c0028033008e13f40208013000e005401a8030800f000c00380330082008c9bf401586a2001e00180410056008c051400580060014020802d0046001a009c0210095001e015834f004d0016001800f000a009402080d1007a0112002c003004200cc00e8041002a00142f98107004600a2002c003000e0104019800518fe07b400c907e800b000c0028015001e010401f802f04b6004c772801b2049004e00180050082005400792ab2356005c009856f1f6605f47f6401783ea001405d813d0036071400b86490fe100be00180410176437c859802f1f9a05f481a8f890e1607d2017c033005d00fe019800505ba09ac12f8017027a016c017cc7f20690076001800f008200f41a8802b008a028a00ac003008200cc00e8515007d001e00180410066003c8a191132a7a0054003803e804b00cc017802a800f00cc0fd8515003900160198005000d00460198a1306a227ba003c021000600440218025004200cc003804d006b1a5401a404d80060044021803326fd008e0108022809700cc003404986a227a2022c00301c603841bd848107fd00be1a8802e807f0084019801d000e00e62638adf006f1a5c01ac97b0025009601580a3004700cc00384c680230044022803f008e15c2008c021008a00fc0128ee6800700440068023004200d40018033061e00e4025807b1ce9008e0088033004218b4037803d004600dc004830f0072012c29d807b1c05004601980110ae20024019830f004200cc49480f3006601cc01c807b01ce00f470180490a75004600880030066008401a830f004a00e4025807b1d9900460198570800b0014008404b800a015a005c0050015007e00f80ca8093007c05c403d800a1d2201bc01f230d00d600283ae806300145ed402b800a00aa017c00513cd00a60028bde804f001460f4023800a13f4646803d008900760028a5a802f1f1c00d834c801300bc002c033000a00242be8017001200662b98982802f00e401a80090062260c2849078800b00dc0024007801e15c40038351008e00dc49487490c6e007c00386db2a164bd400c8657003a0bac3ba8016803b007c0268028803300ac02384fd003e18b431780c51782240410e8d7301aa1f7405187cf0092033c2c5400792520c3c31b800f0ae2011c01b874909fa1a1400f86db00722b5400c8bcd0c3e001c00e8654800f) (q (ReplayFast.packedGroup 2 0xcc00a8009007a00440118013005a028c00086110072003402380a100160fdc00c8383090e120c70187b320b23cac0a18f6d0201006600180050c2201040048023005a00cc788801b002e004c01b8bd48023001400180410066005400480190146004c00880e30c220e0c5048f110035006600180410066) (ReplayFast.packedGroup 1 0x3d002e000400780030ae61302001c003008200cc4c14001800a001c0018041002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39828 : (runProg 6 (evenMask 217) (s39828,get4 s39828 0) p39828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h31 h48 h63 h64 h76 h84 h90 h93 h94 h96 h99 h109 h112 h116 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39828 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,Z7320,(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R (R Z4821 u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z5519 u93 93) u96 96),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2686,Z6664,Z2686,Z2686⟩⟩,⟨⟨Z164,(R Z4131 u84 84),(R (R Z7488 u16 16) u116 116),Z164⟩,⟨(R Z1072 u117 117),Z4961,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2030,(R Z5645 u96 96),Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u122 122),Z6793,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4404 u93 93),(R (R Z7690 u28 28) u99 99),(R u7 Z341 7)⟩,⟨(R u90 Z1328 90),(R (R Z5117 u84 84) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2245,Z6000,Z2245,Z2245⟩,⟨Z3372,(R Z6894 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z555,Z4616,Z555,Z555⟩,⟨Z1726,(R Z5254 u117 117),Z1726,Z1726⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),(R Z6300 u16 16),(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3635,Z7084,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3881,(R Z7407 u16 16),(R u65 Z23 65)⟩,⟨Z887,(R Z4844 u76 76),Z887,Z887⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5547 u93 93) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 Z2780 62),Z6719,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4170 u84 84),(R Z7562 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1101,(R (R Z4987 u96 96) u117 117),Z1101,Z1101⟩,⟨(R u57 Z2095 57),(R Z5685 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),Z6817,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4440 u96 96) u109 109),(R (R Z7753 u28 28) u99 99),(R u1 Z398 1)⟩,⟨(R Z1388 u95 95),(R (R Z5144 u84 84) u117 117),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u48 Z2261 48),Z6056,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3422,Z6929,Z3422,Z3422⟩⟩,⟨⟨(R Z646 u93 93),(R Z4736 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1752,(R Z5299 u117 117),Z1752,Z1752⟩,⟨(R u121 Z2535 121),(R Z6376 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,(R Z7153 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4004 u76 76),(R (R Z7437 u16 16) u99 99),(R u1 Z39 1)⟩,⟨Z940,(R Z4874 u76 76),Z940,Z940⟩,⟨Z1957,(R Z5587 u96 96),Z1957,Z1957⟩,⟨(R u120 Z2857 120),Z6743,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z292,(R Z4240 u117 117),(R (R Z7595 u28 28) u116 116),Z292⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5049,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2166,(R Z5753 u109 109),Z2166,Z2166⟩,⟨(R u62 Z3191 62),(R Z6845 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z453,(R Z4482 u109 109),(R Z7817 u116 116),Z453⟩,⟨(R u62 Z1510 62),(R (R Z5188 u84 84) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2310,(R Z6144 u99 99),Z2310,Z2310⟩,⟨Z3456,Z6971,Z3456,Z3456⟩⟩,⟨⟨Z687,(R (R Z4759 u76 76) u84 84),Z687,Z687⟩,⟨Z1789,(R Z5432 u96 96),Z1789,Z1789⟩,⟨(R (R Z2608 u116 116) u122 122),Z6452,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3735,(R Z7197 u16 16),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R Z4068 u93 93),(R (R Z7466 u16 16) u116 116),Z88⟩,⟨Z977,(R Z4916 u84 84),Z977,Z977⟩,⟨(R u7 Z1984 7),(R Z5612 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2933 57),Z6767,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4372 u93 93) u96 96),(R Z7636 u99 99),(R u71 Z322 71)⟩,⟨Z1193,(R (R Z5094 u84 84) u109 109),Z1193,Z1193⟩,⟨Z2207,Z5898,Z2207,Z2207⟩,⟨Z3317,(R Z6876 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z500,Z4548,(R Z7844 u116 116),Z500⟩,⟨(R u31 Z1574 31),(R Z5233 u93 93),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u62 Z2368 62),(R Z6228 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3528,(R Z7029 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z4799 u76 76) u93 93),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1831,(R Z5473 u109 109),Z1831,Z1831⟩,⟨Z2657,(R Z6528 u116 116),Z2657,Z2657⟩,⟨Z3787,(R Z7273 u99 99),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3863,Z7329,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z4827 u76 76) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1874,(R (R Z5524 u93 93) u109 109),Z1874,Z1874⟩,⟨Z2722,(R Z6684 u116 116),Z2722,Z2722⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4136 u84 84) u93 93),Z7500,(R (R Z188 u76 76) u84 84)⟩,⟨Z1076,(R Z4969 u93 93),Z1076,Z1076⟩,⟨(R u48 Z2048 48),(R Z5659 u117 117),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3018,Z6800,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R Z4413 u93 93),(R Z7714 u99 99),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5122 u84 84) u96 96),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u48 Z2249 48),Z6016,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3378,Z6898,Z3378,Z3378⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4636 u109 109) u117 117),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1735,Z5262,Z1735,Z1735⟩,⟨(R u48 Z2459 48),(R Z6320 u16 16),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3645,(R Z7105 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3918 u93 93),(R (R Z7413 u16 16) u28 28),(R u65 Z27 65)⟩,⟨Z897,(R (R Z4851 u76 76) u109 109),Z897,Z897⟩,⟨Z1927,(R Z5554 u93 93),Z1927,Z1927⟩,⟨(R u62 Z2792 62),Z6725,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z261,(R Z4182 u84 84),(R Z7568 u28 28),Z261⟩,⟨Z1108,Z5000,Z1108,Z1108⟩,⟨(R u121 Z2123 121),Z5700,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3092 u64 64),Z6826,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4448 u96 96),(R (R Z7761 u28 28) u116 116),(R u65 Z415 65)⟩,⟨(R Z1392 u95 95),(R (R Z5153 u84 84) u117 117),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2271,Z6080,Z2271,Z2271⟩,⟨Z3428,(R (R Z6936 u16 16) u28 28),Z3428,Z3428⟩⟩,⟨⟨Z652,(R Z4742 u76 76),Z652,Z652⟩,⟨Z1756,(R Z5308 u117 117),Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6400,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,Z7158,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4016 u76 76),(R (R Z7445 u16 16) u28 28),(R u1 Z44 1)⟩,⟨Z954,(R (R Z4881 u76 76) u109 109),Z954,Z954⟩,⟨Z1963,(R Z5593 u96 96),Z1963,Z1963⟩,⟨(R u120 Z2908 120),(R Z6749 u16 16),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z296,(R Z4316 u93 93),(R Z7614 u99 99),Z296⟩,⟨(R u7 Z1145 7),(R Z5061 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2175,Z5777,Z2175,Z2175⟩,⟨(R u126 Z3195 126),Z6858,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z464 u26 26),Z4494,(R Z7823 u99 99),(R Z464 u26 26)⟩,⟨(R u31 Z1554 31),(R Z5214 u109 109),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2319 u61 61),Z6160,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3491,Z6978,Z3491,Z3491⟩⟩,⟨⟨Z696,(R (R (R Z4764 u76 76) u84 84) u117 117),Z696,Z696⟩,⟨Z1819,(R Z5437 u96 96),Z1819,Z1819⟩,⟨Z2613,Z6472,Z2613,Z2613⟩,⟨Z3758,Z7216,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4076,(R (R Z7471 u16 16) u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R Z4923 u93 93),Z986,Z986⟩,⟨(R u7 Z1992 7),(R Z5619 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6774,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4383 u93 93),(R Z7646 u28 28),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),(R Z5100 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2219,Z5942,Z2219,Z2219⟩,⟨Z3323,Z6880,Z3323,Z3323⟩⟩,⟨⟨Z517,Z4566,(R Z7851 u116 116),Z517⟩,⟨(R u1 Z1663 1),(R Z5238 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2396 u109 109) u112 112),Z6244,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3550,(R Z7066 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z742 71),(R Z4804 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1835,Z5494,Z1835,Z1835⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6604 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3800,(R Z7285 u116 116),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,Z7342,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4832 u76 76) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R (R Z5534 u93 93) u109 109),Z1888,Z1888⟩,⟨Z2738,(R Z6704 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4142 u84 84),Z7518,(R (R Z192 u76 76) u84 84)⟩,⟨Z1080,(R (R Z4975 u93 93) u117 117),Z1080,Z1080⟩,⟨(R u120 Z2068 120),Z5666,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3022 57),Z6806,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4426 u96 96),(R Z7732 u116 116),(R u71 Z367 71)⟩,⟨(R u31 Z1358 31),(R Z5128 u84 84),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u48 Z2253 48),Z6029,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3385,Z6909,Z3385,Z3385⟩⟩,⟨⟨Z609,Z4686,Z609,Z609⟩,⟨Z1740,(R Z5269 u109 109),Z1740,Z1740⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),(R Z6333 u16 16),(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,⟨Z3656,(R (R Z7130 u28 28) u99 99),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3990 u76 76),(R Z7419 u16 16),(R u65 Z31 65)⟩,⟨Z909,(R (R Z4860 u76 76) u109 109),Z909,Z909⟩,⟨Z1940,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1940,Z1940⟩,⟨(R u126 Z2815 126),Z6731,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z268,(R Z4200 u93 93),Z7584,Z268⟩,⟨(R Z1123 u94 94),Z5007,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2145,(R Z5713 u117 117),Z2145,Z2145⟩,⟨Z3104,Z6835,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4455 u96 96) u117 117),(R Z7799 u99 99),(R u65 Z424 65)⟩,⟨(R u31 Z1449 31),(R Z5160 u84 84),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6096 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3439,(R Z6941 u16 16),Z3439,Z3439⟩⟩,⟨⟨(R Z674 u16 16),(R Z4749 u76 76),(R Z674 u16 16),(R Z674 u16 16)⟩,⟨Z1760,(R Z5421 u93 93),Z1760,Z1760⟩,⟨Z2581,(R Z6412 u28 28),Z2581,Z2581⟩,⟨Z3713,(R Z7168 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4030 u76 76),(R (R Z7449 u16 16) u28 28),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R (R Z4899 u76 76) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1971,(R (R Z5600 u96 96) u109 109),Z1971,Z1971⟩,⟨(R u120 Z2920 120),(R Z6757 u99 99),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4324,Z7624,(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z5067 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2185 u122 122),(R Z5794 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3202 126),(R Z6865 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u90 Z483 90),Z4513,(R Z7827 u99 99),(R u90 Z483 90)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5220,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u62 Z2354 62),Z6180,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3503,(R Z6990 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z703 u94 94),(R Z4772 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1823,Z5452,Z1823,Z1823⟩,⟨Z2626,Z6492,Z2626,Z2626⟩,⟨Z3763,Z7243,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,Z4098,(R (R Z7477 u16 16) u116 116),Z141⟩,⟨Z1030,Z4931,Z1030,Z1030⟩,⟨(R u7 Z1997 7),(R (R Z5626 u96 96) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z6782 u16 16),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4390 u93 93) u109 109),(R Z7665 u116 116),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5106 u84 84) u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2236 u99 99),Z5964,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3337,Z6885,Z3337,Z3337⟩⟩,⟨⟨Z535,Z4582,Z535,Z535⟩,⟨(R u65 Z1694 65),(R (R Z5243 u96 96) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2405 48),Z6264,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3613,(R Z7074 u16 16),Z3613,Z3613⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z4809 u76 76) u117 117),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1842,(R (R Z5509 u93 93) u96 96),Z1842,Z1842⟩,⟨Z2669,Z6628,Z2669,Z2669⟩,⟨Z3806,(R Z7295 u16 16),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R Z7398 u16 16),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z4838 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R Z5542 u93 93),Z1897,Z1897⟩,⟨(R Z2744 u61 61),Z6714,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4150 u84 84),(R Z7548 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1086,(R Z4981 u96 96),Z1086,Z1086⟩,⟨(R Z2078 u112 112),Z5674,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3034 57),Z6812,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z386,(R Z4434 u96 96),(R (R Z7746 u28 28) u116 116),Z386⟩,⟨Z1375,(R Z5136 u84 84),Z1375,Z1375⟩,⟨Z2257,(R Z6041 u16 16),Z2257,Z2257⟩,⟨Z3412,Z6919,Z3412,Z3412⟩⟩,⟨⟨Z621,Z4704,Z621,Z621⟩,⟨Z1746,Z5279,Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z6352,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3668,(R Z7145 u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3996 u76 76) u93 93),(R Z7428 u16 16),Z35⟩,⟨Z921,(R Z4866 u76 76),Z921,Z921⟩,⟨Z1951,(R Z5575 u93 93),Z1951,Z1951⟩,⟨(R u63 Z2836 63),Z6737,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z285,Z4212,(R Z7591 u28 28),Z285⟩,⟨(R Z1128 u94 94),(R Z5017 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2160,(R Z5739 u117 117),Z2160,Z2160⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z6841 u28 28) u99 99),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4464 u96 96),(R Z7810 u116 116),(R u65 Z431 65)⟩,⟨(R u31 Z1461 31),(R Z5178 u84 84),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6112 u16 16),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3446,(R Z6957 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z679,(R (R (R Z4755 u76 76) u84 84) u96 96),Z679,Z679⟩,⟨Z1764,(R Z5426 u93 93),Z1764,Z1764⟩,⟨Z2586,Z6437,Z2586,Z2586⟩,⟨Z3722,Z7185,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4050 u84 84),(R (R Z7461 u16 16) u99 99),(R u65 Z68 65)⟩,⟨Z971,(R (R Z4908 u84 84) u96 96),Z971,Z971⟩,⟨Z1975,(R Z5606 u96 96),Z1975,Z1975⟩,⟨(R u120 (R Z2927 u116 116) 120),Z6761,(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4352,(R Z7628 u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z5088 u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,Z5874,Z2189,Z2189⟩,⟨(R u63 (R u31 Z3230 31) 63),Z6870,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R Z488 u76 76),Z4532,(R (R Z7832 u99 99) u116 116),(R Z488 u76 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5225 u93 93),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6208 u99 99),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3519,(R Z7016 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z4776 u76 76) u109 109),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1827,Z5459,Z1827,Z1827⟩,⟨Z2634,Z6516,Z2634,Z2634⟩,⟨Z3778,(R Z7254 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z160,Z4114,(R Z7483 u16 16),Z160⟩,⟨Z1044,(R Z4953 u96 96),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z5638 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),(R Z6788 u16 16),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4399 u93 93),Z7682,(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2240 u99 99),Z5980,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3353,Z6889,Z3353,Z3353⟩⟩,⟨⟨(R Z543 u76 76),Z4598,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1706 u99 99),Z5249,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u63 Z2413 63),Z6284,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3619,(R Z7078 u16 16),Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z4816 u76 76) u93 93),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1862,(R (R (R Z5513 u93 93) u96 96) u109 109),Z1862,Z1862⟩,⟨Z2676,(R (R Z6648 u99 99) u116 116),Z2676,Z2676⟩,⟨Z3830,(R Z7301 u16 16),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R Z7322 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5521 u93 93),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R Z2687 u56 56),(R Z6668 u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z165,(R Z4132 u84 84),Z7490,Z165⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4966 u93 93) u96 96),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u48 Z2032 48),(R (R Z5648 u96 96) u117 117),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6794,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4405 u93 93) u117 117),(R Z7693 u28 28),(R u7 Z344 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5118 u84 84) u96 96),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2246,(R Z6004 u99 99),Z2246,Z2246⟩,⟨Z3373,Z6895,Z3373,Z3373⟩⟩,⟨⟨Z561,(R Z4628 u109 109),Z561,Z561⟩,⟨Z1729,Z5256,Z1729,Z1729⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z6304 u16 16),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3641,Z7096,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3882,(R Z7408 u16 16),(R u65 Z24 65)⟩,⟨(R Z888 u26 26),(R Z4847 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5549 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 Z2781 62),Z6720,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4172 u84 84),Z7563,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1102,(R Z4989 u96 96),Z1102,Z1102⟩,⟨(R u121 Z2112 121),Z5693,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),Z6818,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4445 u96 96),(R Z7755 u28 28),(R u1 Z402 1)⟩,⟨(R Z1389 u95 95),(R Z5146 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2262,Z6060,Z2262,Z2262⟩,⟨Z3424,Z6931,Z3424,Z3424⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4737 u76 76) u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1753,Z5301,Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z6380,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,(R Z7154 u99 99),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4008 u76 76),(R Z7439 u16 16),(R u1 Z40 1)⟩,⟨Z941,(R (R Z4877 u76 76) u109 109),Z941,Z941⟩,⟨Z1960,(R Z5588 u96 96),Z1960,Z1960⟩,⟨(R u120 Z2858 120),Z6744,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z293,Z4248,(R Z7596 u28 28),Z293⟩,⟨(R u7 Z1139 7),(R Z5058 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2169,Z5759,Z2169,Z2169⟩,⟨(R u62 Z3192 62),(R (R Z6846 u28 28) u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z455,(R Z4484 u109 109),(R Z7819 u99 99),Z455⟩,⟨(R u62 Z1515 62),(R Z5208 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2313,Z6148,Z2313,Z2313⟩,⟨Z3458,(R Z6972 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z689,(R (R (R Z4760 u76 76) u84 84) u109 109),Z689,Z689⟩,⟨Z1790,(R Z5433 u96 96),Z1790,Z1790⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6456 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3737,(R Z7198 u16 16),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4071 u96 96),(R (R Z7468 u16 16) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R (R Z4917 u84 84) u117 117),Z980,Z980⟩,⟨(R u7 Z1986 7),(R (R Z5613 u96 96) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z6768,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4374 u93 93),Z7637,(R u71 Z324 71)⟩,⟨Z1199,(R Z5096 u84 84),Z1199,Z1199⟩,⟨Z2210,Z5906,Z2210,Z2210⟩,⟨Z3318,Z6877,Z3318,Z3318⟩⟩,⟨⟨Z503,Z4554,(R Z7846 u116 116),Z503⟩,⟨(R u31 Z1608 31),(R Z5235 u96 96),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R u126 Z2391 126),Z6232,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3531,(R Z7032 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4800 u76 76) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1832,Z5475,Z1832,Z1832⟩,⟨(R (R Z2660 u99 99) u116 116),Z6532,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3789,(R Z7274 u99 99),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,Z7332,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R Z4828 u76 76) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,(R Z5526 u93 93),Z1876,Z1876⟩,⟨Z2729,Z6688,Z2729,Z2729⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4138 u84 84) u96 96),Z7508,(R Z189 u76 76)⟩,⟨Z1077,(R Z4970 u93 93),Z1077,Z1077⟩,⟨(R Z2053 u56 56),Z5661,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6801,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4415 u93 93),Z7723,(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R Z5123 u84 84) u96 96) u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2250,Z6020,Z2250,Z2250⟩,⟨Z3380,(R Z6899 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z599,(R Z4644 u109 109),Z599,Z599⟩,⟨Z1736,Z5263,Z1736,Z1736⟩,⟨(R (R u48 Z2475 48) u64 64),(R (R Z6324 u16 16) u99 99),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3647,Z7107,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3976 u76 76),(R Z7415 u16 16),(R u65 Z28 65)⟩,⟨(R u90 Z899 90),(R (R Z4855 u76 76) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1928,(R Z5557 u93 93),Z1928,Z1928⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6726,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z262,(R Z4184 u84 84),Z7572,Z262⟩,⟨Z1114,Z5002,Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z5703 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6827 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4450 u96 96),(R (R Z7764 u28 28) u116 116),(R u65 Z418 65)⟩,⟨(R Z1393 u95 95),(R Z5155 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2276,Z6084,Z2276,Z2276⟩,⟨Z3430,(R Z6938 u16 16),Z3430,Z3430⟩⟩,⟨⟨Z657,(R (R Z4743 u76 76) u109 109),Z657,Z657⟩,⟨Z1757,(R (R Z5418 u93 93) u96 96),Z1757,Z1757⟩,⟨(R Z2556 u117 117),Z6404,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3708,(R Z7161 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4020 u76 76) u109 109),(R (R (R Z7446 u16 16) u28 28) u99 99),(R u1 Z45 1)⟩,⟨Z958,(R Z4889 u76 76),Z958,Z958⟩,⟨Z1965,(R (R Z5594 u96 96) u117 117),Z1965,Z1965⟩,⟨(R u120 Z2912 120),Z6752,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z297,(R Z4319 u96 96),(R Z7615 u99 99),Z297⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5062 u84 84),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2177,(R Z5790 u109 109),Z2177,Z2177⟩,⟨(R u126 Z3197 126),Z6859,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u90 Z472 90),Z4496,(R Z7824 u99 99),(R u90 Z472 90)⟩,⟨(R u31 Z1555 31),Z5216,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R Z2320 u61 61),Z6168,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3498,Z6979,Z3498,Z3498⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4766 u76 76) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1820,(R Z5438 u96 96),Z1820,Z1820⟩,⟨Z2619,Z6476,Z2619,Z2619⟩,⟨Z3759,(R Z7217 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4080,(R (R (R Z7472 u16 16) u99 99) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R Z4924 u96 96),Z989,Z989⟩,⟨(R u7 Z1993 7),(R Z5620 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6777 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4384 u93 93),(R Z7648 u28 28),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2222,Z5950,Z2222,Z2222⟩,⟨Z3325,(R Z6881 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z518,Z4568,(R Z7852 u116 116),Z518⟩,⟨(R u1 Z1666 1),(R (R Z5239 u96 96) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z6248,Z2401,Z2401⟩,⟨Z3551,(R Z7069 u16 16),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4805 u76 76) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,(R Z5495 u117 117),Z1836,Z1836⟩,⟨(R (R Z2664 u99 99) u116 116),Z6608,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3801,(R Z7288 u116 116),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R Z7356 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z4833 u76 76) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z5536 u93 93),Z1893,Z1893⟩,⟨(R Z2740 u61 61),Z6708,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4144 u84 84),(R Z7520 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1081,(R Z4977 u93 93),Z1081,Z1081⟩,⟨Z2069,Z5667,Z2069,Z2069⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6807,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4430 u96 96),(R (R Z7741 u28 28) u99 99),(R u71 Z368 71)⟩,⟨(R u31 Z1359 31),(R Z5129 u84 84),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R u48 Z2254 48),Z6032,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3386,Z6911,Z3386,Z3386⟩⟩,⟨⟨Z615,Z4688,Z615,Z615⟩,⟨Z1741,(R Z5273 u117 117),Z1741,Z1741⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),(R Z6340 u16 16),(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,⟨Z3661,(R Z7133 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3992 u76 76),(R Z7420 u16 16),(R u65 Z32 65)⟩,⟨(R u90 Z910 90),(R Z4862 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1943,(R (R Z5564 u93 93) u109 109),Z1943,Z1943⟩,⟨(R u126 Z2816 126),Z6732,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z269,(R Z4203 u96 96),(R Z7586 u116 116),Z269⟩,⟨(R Z1124 u94 94),(R Z5008 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,Z5715,Z2151,Z2151⟩,⟨Z3107,(R Z6837 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4456 u96 96) u117 117),(R (R Z7801 u99 99) u116 116),(R u65 Z427 65)⟩,⟨(R u31 Z1450 31),(R Z5163 u84 84),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6100,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3441,(R Z6942 u16 16),Z3441,Z3441⟩⟩,⟨⟨(R Z675 u16 16),(R (R Z4751 u76 76) u84 84),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1761,(R Z5422 u93 93),Z1761,Z1761⟩,⟨Z2582,(R Z6424 u99 99),Z2582,Z2582⟩,⟨Z3715,(R Z7170 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4036 u76 76) u117 117),(R (R Z7450 u16 16) u28 28),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R Z4904 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1972,(R Z5602 u96 96),Z1972,Z1972⟩,⟨(R u120 Z2924 120),Z6758,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4330,(R Z7625 u116 116),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R Z5068 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2186 u122 122),(R Z5823 u109 109),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 Z3207 126),(R Z6866 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z484,Z4516,(R (R Z7828 u99 99) u116 116),Z484⟩,⟨(R u63 (R u31 Z1562 31) 63),(R (R Z5222 u93 93) u96 96),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u62 Z2356 62),Z6184,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3505,(R Z6995 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z704 u94 94),(R Z4773 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1824,Z5454,Z1824,Z1824⟩,⟨Z2629,Z6504,Z2629,Z2629⟩,⟨Z3764,(R Z7246 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z156,Z4100,(R Z7479 u16 16),Z156⟩,⟨Z1032,Z4932,Z1032,Z1032⟩,⟨(R u71 Z2007 71),(R (R Z5627 u96 96) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),(R (R Z6783 u16 16) u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4391 u93 93) u109 109),(R Z7669 u99 99),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2237 u99 99),Z5968,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3341,(R Z6886 u16 16),Z3341,Z3341⟩⟩,⟨⟨Z538,Z4584,Z538,Z538⟩,⟨(R u65 Z1695 65),(R Z5245 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6268 u99 99),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3615,(R (R Z7075 u16 16) u99 99),Z3615,Z3615⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R (R Z4813 u76 76) u93 93) u96 96),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1855,(R (R Z5510 u93 93) u96 96),Z1855,Z1855⟩,⟨Z2670,(R Z6632 u99 99),Z2670,Z2670⟩,⟨Z3820,(R (R Z7297 u16 16) u28 28),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R Z7400 u16 16),(R u65 Z20 65)⟩,⟨Z864,(R Z4839 u76 76),Z864,Z864⟩,⟨(R Z1919 u109 109),(R (R Z5543 u93 93) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2745 u61 61),Z6715,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4154 u84 84),Z7557,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z4982 u96 96),Z1088,Z1088⟩,⟨Z2083,Z5678,Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z6813,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R Z4435 u96 96),(R (R Z7749 u28 28) u99 99),Z387⟩,⟨Z1376,(R Z5138 u84 84),Z1376,Z1376⟩,⟨Z2258,(R Z6044 u16 16),Z2258,Z2258⟩,⟨Z3413,Z6920,Z3413,Z3413⟩⟩,⟨⟨Z623,(R Z4716 u117 117),Z623,Z623⟩,⟨Z1749,Z5283,Z1749,Z1749⟩,⟨(R u57 Z2515 57),Z6356,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3670,Z7146,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3998 u76 76) u96 96),(R Z7429 u16 16),(R u1 Z36 1)⟩,⟨Z922,(R (R Z4868 u76 76) u109 109),Z922,Z922⟩,⟨Z1952,(R (R Z5577 u93 93) u117 117),Z1952,Z1952⟩,⟨(R u63 Z2839 63),(R Z6738 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z287,Z4216,(R Z7592 u28 28),Z287⟩,⟨Z1129,(R Z5021 u109 109),Z1129,Z1129⟩,⟨Z2161,Z5741,Z2161,Z2161⟩,⟨(R Z3120 u122 122),(R Z6842 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z436,Z4474,Z7812,Z436⟩,⟨(R Z1472 u61 61),(R (R Z5179 u84 84) u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2297,Z6120,Z2297,Z2297⟩,⟨Z3447,(R Z6961 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z680,(R (R Z4756 u76 76) u84 84),Z680,Z680⟩,⟨Z1773,(R (R Z5427 u93 93) u117 117),Z1773,Z1773⟩,⟨Z2596,Z6440,Z2596,Z2596⟩,⟨Z3725,(R Z7189 u16 16),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4052 u84 84),(R Z7463 u16 16),(R u65 Z69 65)⟩,⟨Z973,(R Z4909 u84 84),Z973,Z973⟩,⟨Z1976,(R Z5608 u96 96),Z1976,Z1976⟩,⟨(R u120 Z2928 120),(R Z6762 u116 116),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4356 u117 117),(R Z7630 u116 116),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R Z5089 u84 84) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,Z5878,Z2194,Z2194⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z6872 u116 116),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z493,Z4534,Z7837,Z493⟩,⟨(R u63 (R u31 Z1568 31) 63),(R (R Z5227 u93 93) u109 109),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6212,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3521,(R Z7018 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R Z4778 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1828,Z5464,Z1828,Z1828⟩,⟨Z2635,Z6517,Z2635,Z2635⟩,⟨Z3780,(R (R Z7255 u28 28) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z161,Z4116,(R (R Z7484 u16 16) u116 116),Z161⟩,⟨Z1046,Z4956,Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R (R Z5639 u96 96) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R Z6789 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4400 u93 93),(R Z7683 u116 116),(R u7 Z337 7)⟩,⟨(R u90 Z1316 90),(R (R Z5113 u84 84) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2241 u99 99),Z5984,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3355,Z6890,Z3355,Z3355⟩⟩,⟨⟨(R Z544 u76 76),Z4602,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1712,(R Z5250 u109 109),Z1712,Z1712⟩,⟨(R u63 Z2415 63),(R Z6288 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3620,(R Z7079 u16 16),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4817 u76 76) u93 93),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z5515 u93 93) u96 96),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2680,(R Z6652 u99 99),Z2680,Z2680⟩,⟨Z3833,(R Z7302 u16 16),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R Z7325 u99 99),(R u1 Z5 1)⟩,⟨(R u1 Z828 1),(R (R Z4824 u76 76) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1870 u116 116),(R Z5522 u93 93),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2689 u56 56),Z6672,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z166,(R (R Z4134 u84 84) u93 93),(R Z7491 u28 28),Z166⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4967 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u48 Z2041 48),Z5653,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6795,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4407 u93 93) u117 117),(R (R Z7695 u28 28) u116 116),(R u71 Z361 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5119 u84 84) u96 96) u109 109),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u48 Z2247 48),Z6008,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3375,Z6896,Z3375,Z3375⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4630 u109 109),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1732,Z5258,Z1732,Z1732⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6308 u16 16),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3642,(R Z7097 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,(R (R Z7409 u16 16) u116 116),(R u65 Z25 65)⟩,⟨(R Z890 u26 26),(R Z4849 u76 76),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1924,(R (R Z5551 u93 93) u109 109),Z1924,Z1924⟩,⟨(R u62 Z2789 62),(R Z6721 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4176 u84 84) u117 117),(R Z7566 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z4991,Z1103,Z1103⟩,⟨(R u121 Z2117 121),(R Z5694 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),(R Z6819 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4446 u96 96),(R (R Z7757 u28 28) u116 116),(R u1 Z404 1)⟩,⟨(R Z1390 u95 95),(R Z5151 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2266,Z6072,Z2266,Z2266⟩,⟨Z3425,(R Z6933 u16 16),Z3425,Z3425⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4738 u76 76) u96 96),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1754,(R Z5303 u117 117),Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z6384,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,(R (R Z7156 u99 99) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4010 u76 76),(R Z7440 u16 16),(R u1 Z41 1)⟩,⟨Z942,(R (R Z4878 u76 76) u109 109),Z942,Z942⟩,⟨Z1961,(R Z5589 u96 96),Z1961,Z1961⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6746 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z294,(R Z4314 u93 93),(R Z7612 u99 99),Z294⟩,⟨(R u7 Z1141 7),(R (R Z5059 u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R Z5766 u109 109),Z2171,Z2171⟩,⟨(R u62 Z3193 62),(R Z6856 u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z461 u26 26),Z4490,(R (R Z7821 u99 99) u116 116),(R Z461 u26 26)⟩,⟨(R u62 Z1516 62),(R Z5209 u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2316 u61 61),Z6152,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3488,(R Z6975 u99 99),Z3488,Z3488⟩⟩,⟨⟨Z691,(R (R Z4762 u76 76) u84 84),Z691,Z691⟩,⟨Z1791,(R Z5434 u96 96),Z1791,Z1791⟩,⟨(R Z2611 u122 122),Z6464,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3741,(R Z7199 u16 16),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4072 u96 96),(R (R Z7469 u16 16) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z4919 u84 84),Z982,Z982⟩,⟨(R u7 Z1987 7),(R Z5615 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),(R Z6769 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4376 u93 93),Z7639,(R u71 Z325 71)⟩,⟨Z1203,(R Z5097 u84 84),Z1203,Z1203⟩,⟨Z2212,(R Z5926 u99 99),Z2212,Z2212⟩,⟨Z3319,Z6878,Z3319,Z3319⟩⟩,⟨⟨Z514,(R Z4559 u109 109),(R Z7848 u116 116),Z514⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5236 u96 96),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2393 126),(R Z6236 u16 16),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,(R Z7034 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z736 71),(R Z4802 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1833,(R Z5482 u109 109),Z1833,Z1833⟩,⟨(R Z2661 u116 116),(R Z6560 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3795,Z7278,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R Z7333 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z4829 u76 76) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R (R Z5528 u93 93) u117 117),Z1879,Z1879⟩,⟨Z2731,Z6692,Z2731,Z2731⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4139 u84 84) u96 96),(R Z7510 u116 116),(R Z190 u84 84)⟩,⟨Z1078,(R (R Z4971 u93 93) u109 109),Z1078,Z1078⟩,⟨(R u120 Z2059 120),Z5663,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3020 57),(R Z6804 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4416 u93 93),Z7727,(R u71 Z365 71)⟩,⟨Z1341,(R (R Z5125 u84 84) u96 96),Z1341,Z1341⟩,⟨Z2251,(R Z6024 u116 116),Z2251,Z2251⟩,⟨Z3382,Z6900,Z3382,Z3382⟩⟩,⟨⟨Z603,Z4674,Z603,Z603⟩,⟨Z1738,(R Z5264 u117 117),Z1738,Z1738⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),(R Z6328 u16 16),(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,⟨Z3649,Z7123,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3978 u76 76) u84 84),(R (R Z7416 u16 16) u99 99),(R u65 Z29 65)⟩,⟨(R u90 Z907 90),(R Z4857 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1931,(R (R Z5560 u93 93) u109 109),Z1931,Z1931⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6727,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z265,(R Z4197 u93 93),Z7575,Z265⟩,⟨Z1118,(R Z5004 u109 109),Z1118,Z1118⟩,⟨(R Z2131 u109 109),(R Z5709 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6829 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4451 u96 96),(R (R Z7768 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R u90 Z1424 90),(R (R Z5157 u84 84) u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2282,Z6089,Z2282,Z2282⟩,⟨Z3434,(R (R Z6939 u16 16) u99 99),Z3434,Z3434⟩⟩,⟨⟨Z661,(R Z4745 u76 76),Z661,Z661⟩,⟨Z1758,(R Z5419 u93 93),Z1758,Z1758⟩,⟨Z2560,Z6408,Z2560,Z2560⟩,⟨Z3710,Z7163,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4026 u76 76),(R (R Z7447 u16 16) u28 28),(R u65 Z62 65)⟩,⟨Z961,(R Z4892 u76 76),Z961,Z961⟩,⟨Z1966,(R Z5596 u96 96),Z1966,Z1966⟩,⟨(R u120 Z2913 120),(R Z6754 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z298,(R Z4320 u96 96),Z7622,Z298⟩,⟨(R u7 Z1148 7),(R Z5063 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,(R Z5791 u109 109),Z2180,Z2180⟩,⟨(R u126 Z3198 126),(R Z6861 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z473,(R Z4498 u117 117),(R (R Z7825 u99 99) u116 116),Z473⟩,⟨(R u31 Z1556 31),Z5217,(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2348,Z6172,Z2348,Z2348⟩,⟨Z3500,(R Z6980 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4770 u76 76) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1821,(R (R Z5439 u96 96) u117 117),Z1821,Z1821⟩,⟨Z2620,Z6484,Z2620,Z2620⟩,⟨Z3760,(R Z7225 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4084,(R Z7474 u16 16),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z992 u28 28),Z4925,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1995 7),(R (R Z5621 u96 96) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),(R Z6779 u16 16),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4387 u93 93),(R (R Z7650 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R u120 Z1224 120),(R (R Z5103 u84 84) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2225,Z5956,Z2225,Z2225⟩,⟨Z3326,(R Z6883 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z519,Z4570,Z519,Z519⟩,⟨(R u1 Z1672 1),(R Z5241 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u48 Z2402 48),Z6252,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3591,(R Z7070 u16 16),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z749 71),(R Z4807 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1837,Z5497,Z1837,Z1837⟩,⟨(R Z2665 u99 99),Z6617,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3803,(R Z7290 u116 116),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R (R Z7360 u28 28) u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4834 u76 76) u96 96) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R (R Z5538 u93 93) u117 117),Z1894,Z1894⟩,⟨(R Z2741 u61 61),(R Z6712 u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z194,(R Z4146 u84 84),Z7521,Z194⟩,⟨Z1082,(R Z4979 u96 96),Z1082,Z1082⟩,⟨(R u120 Z2072 120),(R Z5668 u117 117),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6808 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4431 u96 96),(R Z7743 u28 28),(R u71 Z369 71)⟩,⟨Z1369,(R Z5132 u84 84),Z1369,Z1369⟩,⟨(R u48 Z2255 48),Z6036,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3388,Z6912,Z3388,Z3388⟩⟩,⟨⟨Z618,(R Z4696 u117 117),Z618,Z618⟩,⟨Z1743,Z5275,Z1743,Z1743⟩,⟨Z2507,(R (R Z6344 u16 16) u116 116),Z2507,Z2507⟩,⟨Z3663,(R Z7134 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3994 u76 76) u93 93),(R (R Z7421 u16 16) u116 116),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R Z4863 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1945,(R Z5572 u93 93),Z1945,Z1945⟩,⟨(R u126 Z2818 126),(R Z6733 u16 16),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z270,Z4206,(R Z7589 u28 28),Z270⟩,⟨(R Z1126 u94 94),Z5010,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2157,(R (R Z5728 u109 109) u117 117),Z2157,Z2157⟩,⟨Z3116,Z6838,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z428 65),(R Z4462 u96 96),(R Z7806 u116 116),(R u65 Z428 65)⟩,⟨(R u31 Z1458 31),(R (R Z5166 u84 84) u109 109),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R Z2292 u76 76),Z6104,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3443,(R (R Z6944 u16 16) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4753 u76 76) u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1762,(R (R Z5423 u93 93) u109 109),Z1762,Z1762⟩,⟨Z2584,Z6428,Z2584,Z2584⟩,⟨Z3716,(R Z7173 u16 16),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4042 u76 76),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R Z968 u84 84),(R Z4906 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1973,(R Z5603 u96 96),Z1973,Z1973⟩,⟨(R u120 (R Z2925 u116 116) 120),Z6759,(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4340 u109 109),Z7626,(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z5069 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2187 u122 122),Z5855,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6867 u99 99) u116 116),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4523 u109 109),(R (R Z7830 u99 99) u116 116),(R u90 Z485 90)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5223 u93 93),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R u62 Z2358 62),Z6188,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3506,(R Z6997 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z705,(R Z4774 u76 76),Z705,Z705⟩,⟨Z1825,Z5455,Z1825,Z1825⟩,⟨Z2631,(R Z6508 u99 99),Z2631,Z2631⟩,⟨Z3775,(R (R Z7250 u28 28) u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z158,Z4102,(R (R Z7481 u16 16) u116 116),Z158⟩,⟨Z1038,Z4935,Z1038,Z1038⟩,⟨(R u71 Z2012 71),(R (R (R Z5628 u96 96) u109 109) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2958 121),(R Z6785 u16 16),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4392 u93 93) u109 109),(R (R Z7671 u99 99) u116 116),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5109 u84 84) u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2238,(R Z5972 u16 16),Z2238,Z2238⟩,⟨Z3351,Z6887,Z3351,Z3351⟩⟩,⟨⟨(R Z540 u76 76),(R Z4590 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1703 65),Z5247,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6272,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3616,(R Z7076 u16 16),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R Z4814 u76 76) u93 93),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1857,(R (R Z5511 u93 93) u96 96),Z1857,Z1857⟩,⟨Z2674,(R Z6636 u99 99),Z2674,Z2674⟩,⟨Z3823,(R Z7299 u16 16),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R (R Z7404 u16 16) u99 99),(R u65 Z21 65)⟩,⟨Z877,(R Z4840 u76 76),Z877,Z877⟩,⟨(R Z1920 u117 117),(R Z5545 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2772,(R Z6716 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4160 u84 84) u109 109),(R Z7559 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1089,(R (R Z4983 u96 96) u109 109),Z1089,Z1089⟩,⟨(R u57 Z2086 57),(R Z5682 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),Z6814,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4438 u96 96) u109 109),(R (R Z7750 u28 28) u99 99),(R u1 Z389 1)⟩,⟨Z1377,(R Z5142 u84 84),Z1377,Z1377⟩,⟨(R u48 Z2259 48),Z6048,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3415,(R Z6922 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z625,(R (R Z4733 u76 76) u84 84),Z625,Z625⟩,⟨Z1750,(R (R Z5288 u109 109) u117 117),Z1750,Z1750⟩,⟨(R u57 Z2516 57),Z6360,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3671,Z7147,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3999 u76 76) u96 96),(R Z7430 u16 16),(R u1 Z37 1)⟩,⟨Z926,(R Z4870 u76 76),Z926,Z926⟩,⟨Z1953,(R Z5579 u93 93),Z1953,Z1953⟩,⟨(R u63 Z2842 63),(R Z6741 u99 99),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z288,(R Z4223 u109 109),(R Z7593 u28 28),Z288⟩,⟨(R u7 Z1132 7),(R Z5034 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2162,(R Z5743 u117 117),Z2162,Z2162⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6843 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z440,Z4478,(R Z7813 u116 116),Z440⟩,⟨(R u62 Z1504 62),(R Z5181 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2304,Z6124,Z2304,Z2304⟩,⟨Z3451,Z6965,Z3451,Z3451⟩⟩,⟨⟨Z682,(R (R Z4757 u76 76) u84 84),Z682,Z682⟩,⟨Z1787,(R Z5429 u93 93),Z1787,Z1787⟩,⟨Z2605,(R Z6444 u116 116),Z2605,Z2605⟩,⟨Z3729,(R (R Z7192 u16 16) u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,(R Z7464 u16 16),(R u65 Z70 65)⟩,⟨Z974,(R Z4910 u84 84),Z974,Z974⟩,⟨Z1977,(R (R Z5609 u96 96) u109 109),Z1977,Z1977⟩,⟨(R u120 (R Z2929 u116 116) 120),Z6763,(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4364,Z7631,(R u71 Z320 71)⟩,⟨Z1182,(R Z5092 u84 84),Z1182,Z1182⟩,⟨Z2196,Z5890,Z2196,Z2196⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6874,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z496,Z4536,(R Z7838 u116 116),Z496⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5229 u93 93),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u62 Z2365 62),Z6216,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3522,Z7024,Z3522,Z3522⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z4780 u76 76) u117 117),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1829,(R Z5465 u109 109),Z1829,Z1829⟩,⟨Z2637,Z6520,Z2637,Z2637⟩,⟨Z3782,Z7266,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z162,(R Z4124 u84 84),(R Z7485 u16 16),Z162⟩,⟨Z1047,(R Z4958 u109 109),Z1047,Z1047⟩,⟨(R u71 Z2023 71),(R Z5641 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z6790 u16 16),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4402 u93 93),Z7684,(R u7 Z338 7)⟩,⟨(R u90 Z1317 90),(R (R Z5115 u84 84) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2242,Z5988,Z2242,Z2242⟩,⟨Z3357,(R Z6891 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z548,Z4603,Z548,Z548⟩,⟨Z1723,Z5252,Z1723,Z1723⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6292,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3632,(R (R Z7080 u16 16) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z811,(R (R (R Z4818 u76 76) u93 93) u109 109),Z811,Z811⟩,⟨(R Z1866 u99 99),(R (R Z5516 u93 93) u96 96),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2681,Z6656,Z2681,Z2681⟩,⟨Z3854,(R Z7303 u16 16),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,Z7326,(R u1 Z6 1)⟩,⟨(R u1 Z830 1),(R (R Z4826 u76 76) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1871,(R Z5523 u93 93),Z1871,Z1871⟩,⟨Z2690,Z6680,Z2690,Z2690⟩⟩,⟨⟨Z180,(R (R Z4135 u84 84) u93 93),(R Z7499 u116 116),Z180⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4968 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u48 Z2045 48),Z5657,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4408 u93 93) u117 117),(R Z7713 u99 99),(R u71 Z362 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5121 u84 84) u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u48 Z2248 48),Z6012,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3376,Z6897,Z3376,Z3376⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4635 u109 109) u117 117),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1734,(R Z5260 u109 109),Z1734,Z1734⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z6312 u16 16) u28 28),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3644,(R Z7100 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3885,(R Z7412 u16 16),(R u65 Z26 65)⟩,⟨(R u90 Z895 90),(R Z4850 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1925,(R Z5553 u93 93),Z1925,Z1925⟩,⟨(R u62 Z2790 62),Z6723,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z247,(R Z4181 u84 84),Z7567,Z247⟩,⟨Z1105,Z4997,Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z5696,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z6823,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z405 1),(R Z4447 u96 96),(R Z7759 u28 28),(R u1 Z405 1)⟩,⟨Z1391,(R Z5152 u84 84),Z1391,Z1391⟩,⟨Z2270,(R Z6076 u99 99),Z2270,Z2270⟩,⟨Z3427,(R Z6934 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4741 u76 76),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1755,Z5305,Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z6392,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,(R Z7157 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4014 u76 76),(R (R Z7442 u16 16) u116 116),(R u1 Z42 1)⟩,⟨Z943,(R (R (R Z4879 u76 76) u109 109) u117 117),Z943,Z943⟩,⟨Z1962,(R Z5592 u96 96),Z1962,Z1962⟩,⟨(R u120 Z2907 120),Z6748,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z295,(R Z4315 u93 93),(R Z7613 u99 99),Z295⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5060 u84 84) u96 96),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2173,(R Z5775 u117 117),Z2173,Z2173⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6857,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z462,Z4492,(R Z7822 u99 99),Z462⟩,⟨(R u62 Z1520 62),Z5211,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2318 u61 61),Z6157,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3489,Z6976,Z3489,Z3489⟩⟩,⟨⟨Z693,(R (R Z4763 u76 76) u84 84),Z693,Z693⟩,⟨Z1818,(R (R Z5435 u96 96) u109 109),Z1818,Z1818⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6468 u99 99),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3756,(R (R Z7200 u16 16) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4074,(R (R Z7470 u16 16) u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,Z4922,Z983,Z983⟩,⟨(R u7 Z1990 7),(R (R Z5617 u96 96) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z6773,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4380 u93 93),(R Z7641 u116 116),(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),(R (R Z5098 u84 84) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2216,Z5934,Z2216,Z2216⟩,⟨Z3322,(R Z6879 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z515,(R Z4560 u109 109),(R Z7849 u116 116),Z515⟩,⟨Z1659,(R Z5237 u96 96),Z1659,Z1659⟩,⟨(R u126 Z2394 126),Z6240,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3547,(R Z7038 u16 16),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z740 71),(R Z4803 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1834,(R Z5483 u109 109),Z1834,Z1834⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6564 u28 28) u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3799,Z7283,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,Z7340,(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4830 u76 76) u96 96) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R Z5530 u93 93),Z1885,Z1885⟩,⟨Z2735,(R Z6696 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4140 u84 84) u96 96),(R Z7512 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1079,(R Z4973 u93 93),Z1079,Z1079⟩,⟨(R u120 Z2062 120),(R Z5664 u109 109),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3021 57),Z6805,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4422 u96 96),(R Z7728 u116 116),(R u71 Z366 71)⟩,⟨(R u31 Z1352 31),(R Z5127 u84 84),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2252,Z6028,Z2252,Z2252⟩,⟨Z3384,Z6905,Z3384,Z3384⟩⟩,⟨⟨Z606,(R Z4680 u117 117),Z606,Z606⟩,⟨Z1739,Z5266,Z1739,Z1739⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),(R Z6332 u16 16),(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,⟨Z3651,(R Z7126 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3984 u76 76),(R Z7418 u16 16),(R u65 Z30 65)⟩,⟨(R u90 Z908 90),(R Z4859 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1937,(R (R Z5561 u93 93) u109 109),Z1937,Z1937⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6729 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z267,(R Z4199 u93 93),(R Z7578 u28 28),Z267⟩,⟨Z1121,Z5006,Z1121,Z1121⟩,⟨Z2136,Z5712,Z2136,Z2136⟩,⟨(R (R Z3097 u28 28) u64 64),Z6834,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4453 u96 96) u117 117),(R Z7798 u99 99),(R u65 Z422 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5159 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2289 u112 112),Z6092,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3437,(R Z6940 u16 16),Z3437,Z3437⟩⟩,⟨⟨Z669,(R (R Z4747 u76 76) u117 117),Z669,Z669⟩,⟨Z1759,(R Z5420 u93 93),Z1759,Z1759⟩,⟨Z2576,(R Z6409 u28 28),Z2576,Z2576⟩,⟨Z3712,(R Z7165 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4028 u76 76),(R (R Z7448 u16 16) u28 28),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R (R Z4894 u76 76) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,(R Z5599 u96 96),Z1968,Z1968⟩,⟨(R u120 Z2914 120),Z6756,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4322,Z7623,(R u7 Z304 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5064 u84 84),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2183 u122 122),(R (R Z5792 u109 109) u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3201 126),(R Z6864 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u90 Z476 90),Z4506,(R Z7826 u99 99),(R u90 Z476 90)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5218 u117 117),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6176 u16 16),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3501,Z6988,Z3501,Z3501⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4771 u76 76) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1822,(R Z5441 u96 96),Z1822,Z1822⟩,⟨Z2623,(R Z6488 u116 116),Z2623,Z2623⟩,⟨Z3762,Z7232,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4092 u109 109),(R Z7475 u16 16),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z4926,Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5623 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z6780 u16 16),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4389 u93 93) u109 109),Z7661,(R u71 Z330 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5105 u84 84) u93 93),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2228,Z5960,Z2228,Z2228⟩,⟨Z3328,Z6884,Z3328,Z3328⟩⟩,⟨⟨Z531,(R Z4576 u117 117),Z531,Z531⟩,⟨(R u65 Z1692 65),(R Z5242 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6256 u28 28),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3610,(R (R Z7072 u16 16) u28 28),Z3610,Z3610⟩⟩,⟨⟨(R Z754 u95 95),(R Z4808 u76 76),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1838,(R Z5499 u117 117),Z1838,Z1838⟩,⟨Z2668,Z6620,Z2668,Z2668⟩,⟨Z3805,(R Z7294 u16 16),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R Z7393 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z4836 u76 76) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R Z5540 u93 93),Z1895,Z1895⟩,⟨(R Z2743 u61 61),Z6713,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4148 u84 84),(R (R Z7529 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1083,(R Z4980 u96 96),Z1083,Z1083⟩,⟨(R u120 Z2075 120),Z5670,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6811 u99 99),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4432 u96 96),(R Z7744 u28 28),(R u71 Z370 71)⟩,⟨Z1370,(R Z5133 u84 84),Z1370,Z1370⟩,⟨Z2256,Z6040,Z2256,Z2256⟩,⟨Z3390,(R Z6917 u16 16),Z3390,Z3390⟩⟩,⟨⟨Z620,Z4702,Z620,Z620⟩,⟨Z1744,(R Z5277 u109 109),Z1744,Z1744⟩,⟨(R u57 Z2509 57),(R Z6348 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3666,(R (R Z7135 u28 28) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3995 u76 76) u93 93),(R Z7423 u16 16),(R u65 Z34 65)⟩,⟨Z917,(R (R Z4864 u76 76) u117 117),Z917,Z917⟩,⟨Z1950,(R (R Z5573 u93 93) u117 117),Z1950,Z1950⟩,⟨Z2825,Z6735,Z2825,Z2825⟩⟩,⟨⟨Z272,Z4208,(R (R Z7590 u28 28) u99 99),Z272⟩,⟨(R Z1127 u94 94),(R Z5013 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2159,(R Z5730 u109 109),Z2159,Z2159⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6840 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4463 u96 96),Z7808,(R u65 Z430 65)⟩,⟨(R u31 Z1459 31),(R (R Z5170 u84 84) u109 109),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6108,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3445,Z6955,Z3445,Z3445⟩⟩,⟨⟨(R Z678 u16 16),(R (R (R Z4754 u76 76) u84 84) u93 93),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1763,(R Z5425 u93 93),Z1763,Z1763⟩,⟨Z2585,Z6432,Z2585,Z2585⟩,⟨Z3719,Z7175,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4044 u76 76),(R (R Z7452 u16 16) u28 28),(R u65 Z67 65)⟩,⟨Z969,(R (R Z4907 u84 84) u93 93),Z969,Z969⟩,⟨Z1974,(R (R Z5604 u96 96) u117 117),Z1974,Z1974⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6760,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4350,Z7627,(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R Z5071 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2188 u122 122),(R Z5858 u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u63 (R u31 Z3229 31) 63),Z6869,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4524 u109 109),(R Z7831 u99 99),(R u90 Z486 90)⟩,⟨(R u31 Z1564 31),(R Z5224 u93 93),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6192,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3512,(R (R Z6999 u28 28) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z716 7),(R Z4775 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1826,(R Z5456 u109 109),Z1826,Z1826⟩,⟨Z2632,Z6512,Z2632,Z2632⟩,⟨Z3776,(R Z7253 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z159,(R Z4108 u117 117),(R Z7482 u16 16),Z159⟩,⟨Z1041,(R Z4952 u93 93),Z1041,Z1041⟩,⟨(R u71 Z2013 71),(R (R Z5630 u96 96) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2959 121),(R (R Z6786 u16 16) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z334,(R Z4397 u93 93),(R Z7676 u116 116),Z334⟩,⟨(R u121 Z1276 121),(R (R Z5110 u84 84) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2239 u99 99),Z5976,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3352,Z6888,Z3352,Z3352⟩⟩,⟨⟨(R Z541 u76 76),(R Z4592 u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1704 65),Z5248,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6276,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3618,(R Z7077 u16 16),Z3618,Z3618⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z4815 u76 76) u93 93),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1859,(R (R Z5512 u93 93) u96 96),Z1859,Z1859⟩,⟨Z2675,(R Z6644 u99 99),Z2675,Z2675⟩,⟨Z3824,(R (R Z7300 u16 16) u99 99),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R Z7406 u16 16),(R u65 Z22 65)⟩,⟨(R Z885 u26 26),(R (R Z4841 u76 76) u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5546 u93 93),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 Z2777 62),Z6717,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4166 u84 84),Z7561,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1098,(R Z4985 u96 96),Z1098,Z1098⟩,⟨(R u57 Z2089 57),(R (R Z5683 u109 109) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R Z6816 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4439 u96 96) u109 109),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u1 Z392 1)⟩,⟨Z1381,(R Z5143 u84 84),Z1381,Z1381⟩,⟨(R u48 Z2260 48),Z6052,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3420,Z6926,Z3420,Z3420⟩⟩,⟨⟨Z626,(R Z4734 u76 76),Z626,Z626⟩,⟨Z1751,(R Z5290 u109 109),Z1751,Z1751⟩,⟨(R u57 Z2518 57),Z6372,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,Z7148,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4002 u76 76),(R (R Z7434 u16 16) u28 28),(R u1 Z38 1)⟩,⟨Z938,(R (R Z4872 u76 76) u117 117),Z938,Z938⟩,⟨Z1954,(R (R Z5582 u93 93) u117 117),Z1954,Z1954⟩,⟨(R Z2848 u56 56),Z6742,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z291,(R Z4224 u109 109),(R Z7594 u28 28),Z291⟩,⟨(R u7 Z1135 7),(R Z5043 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,(R Z5748 u117 117),Z2164,Z2164⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6844 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z441,Z4480,Z7814,Z441⟩,⟨(R u62 Z1509 62),(R Z5185 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2306,Z6128,Z2306,Z2306⟩,⟨Z3452,(R Z6969 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z683,(R (R Z4758 u76 76) u84 84),Z683,Z683⟩,⟨Z1788,(R Z5431 u96 96),Z1788,Z1788⟩,⟨(R (R Z2607 u116 116) u122 122),Z6448,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3733,(R (R Z7195 u16 16) u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4067 u93 93),(R Z7465 u16 16),(R u65 Z71 65)⟩,⟨Z976,(R Z4915 u84 84),Z976,Z976⟩,⟨(R u7 Z1981 7),(R Z5611 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R Z2930 u116 116) 120),(R Z6764 u16 16),(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4371 u93 93) u96 96),(R Z7632 u116 116),(R u71 Z321 71)⟩,⟨Z1187,(R Z5093 u84 84),Z1187,Z1187⟩,⟨Z2198,(R Z5894 u16 16),Z2198,Z2198⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6875,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z499,(R Z4540 u117 117),Z7843,Z499⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R Z5231 u93 93) u117 117),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u62 Z2367 62),Z6224,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3524,Z7026,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R Z4782 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1830,Z5467,Z1830,Z1830⟩,⟨Z2652,Z6524,Z2652,Z2652⟩,⟨Z3783,Z7267,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z163,(R Z4130 u84 84),(R (R Z7486 u16 16) u116 116),Z163⟩,⟨Z1049,Z4960,Z1049,Z1049⟩,⟨(R Z2024 u99 99),(R (R Z5643 u96 96) u117 117),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2963 121),(R (R Z6791 u16 16) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4403 u93 93),(R Z7685 u116 116),(R u7 Z340 7)⟩,⟨(R u90 Z1322 90),(R (R Z5116 u84 84) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u48 Z2243 48),(R Z5992 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3359,Z6893,Z3359,Z3359⟩⟩,⟨⟨Z550,Z4614,Z550,Z550⟩,⟨Z1724,Z5253,Z1724,Z1724⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6296 u16 16),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3633,Z7083,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4820 u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R (R Z5517 u93 93) u96 96) u117 117),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2682,Z6661,Z2682,Z2682⟩,⟨Z3858,(R (R Z7305 u16 16) u116 116),Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39828 ok39828)
