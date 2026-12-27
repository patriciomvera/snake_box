import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s36938 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 8781541988576371720240) (lf 90117)) (node (lf 1008911880453079196) (lf 139652204838996) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11953868503918561476612) (lf 8855473088855513284672) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15235375275) (lf 7969687071156861091852) (lf 15235375275) (lf 15235375275))) (node (node (lf 1138699) (lf 12483387450) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 9150620974244193681436) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 9150621013826612281444) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 6272640663966070390804) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 119856096297014) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446957) (lf 8265060178308352278580) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973270551) (lf 1103472079396962336) (lf 5973270551) (lf 5973270551)) (node (lf 3252619) (lf 6051252716781923729434) (lf 3252619) (lf 3252619))) (node (node (lf 120409073901723) (lf 11543167020) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816351084699) (lf 1080983764853276726) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709958062240) (lf 1103500669115629636) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244337) (lf 972878685588357156) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204359) (lf 3342703) (lf 999917876880851032) (lf 1204359)) (node (lf 15235080355) (lf 131956831289446) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 8855464088253328293964) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 828755799320117260) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 15436177510) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055131685) (lf 1144008871808253996) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 134702523547656) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 101165002719252) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 864793392365174842) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 9150566944242804670516) (lf 16174817457) (lf 16174817457)) (node (lf 1794139) (lf 1103478676735262756) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 828759098794573850) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 123157382692916) (lf 88521223397517) (lf 88521223397517)) (node (lf 96114251527134608588390430) (lf 1144050653250650166) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 57731139018789) (lf 134705073422430) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 891813892429758502) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 8781623061066245931070) (lf 2483134469)) (node (lf 11611185285) (lf 8855247889082935050268) (lf 11611185285) (lf 11611185285)) (node (lf 1613961) (lf 9150611997831264501844) (lf 1613961) (lf 1613961)) (node (lf 140203907735759) (lf 972878683977744396) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 385035) (lf 837764092583575563) (lf 385035) (lf 385035)) (node (lf 130303739076749) (lf 8412697176895033917484) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079569) (lf 134702523580428) (lf 16175079569) (lf 16175079569)) (node (lf 66528440295513) (lf 7305658333195195957270) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117108525670547) (lf 1008922874092453972) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387172460461703204) (lf 954865381221548086) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690034767) (lf 134701315325990) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293463) (lf 7969786161343779700768) (lf 3293463) (lf 3293463))) (node (node (lf 4228112407) (lf 17046683702) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 8412724206189379584058) (lf 175926223028272) (lf 175926223028272)) (node (lf 56631493189671) (lf 7969849198544423469064) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227973) (lf 828759099868315690) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73735) (lf 3506559) (lf 8781650096957661364312) (lf 73735)) (node (lf 11879637157) (lf 9371810766343270563868) (lf 11879637157) (lf 11879637157)) (node (lf 14698537163) (lf 8855473103149164445786) (lf 14698537163) (lf 14698537163)) (node (lf 16175194349) (lf 828744804740546580) (lf 16175194349) (lf 16175194349))) (node (node (lf 1695879) (lf 1026919680147488820) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 1008905279020384308) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 134700107366420) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563640414) (lf 1071957876451164182) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10134634630) (lf 1144046256076603504) (lf 10134634630) (lf 10134634630)) (node (lf 11437512784544503578662) (lf 954875276826345526) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926708908190) (lf 1103503966308384816) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211559) (lf 6494019616045590200356) (lf 3211559) (lf 3211559))) (node (node (lf 35736342732817) (lf 126456722931776) (lf 35736342732817) (lf 35736342732817)) (node (lf 5033730115) (lf 8855392024062220468288) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 7305577262904345001996) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473749) (lf 7969885246033140170794) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 8781623053369664536624) (lf 286731)) (node (lf 1335331) (lf 131956025983066) (lf 1335331) (lf 1335331)) (node (lf 14295802051) (lf 9372062987713613070400) (lf 14295802051) (lf 14295802051)) (node (lf 129757540335786) (lf 7010483400919983849484) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 614411) (lf 13691347020) (lf 614411) (lf 614411)) (node (lf 10994466657705893576714) (lf 8043591158634331406380) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 9372063007504822370404) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7010528441314304147476) (lf 1859763) (lf 1859763))) (node (node (lf 1319057) (lf 125351036895243) (lf 1319057) (lf 1319057)) (node (lf 11216124835161333678096) (lf 9150503893848021368884) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104422856315781142) (lf 855771897982861344) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3449251) (lf 828750302701420570) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539944263818) (lf 119858310889516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 102816283967642) (lf 1035951066443415606) (lf 102816283967642) (lf 102816283967642)) (node (lf 1876195) (lf 1103492972668338246) (lf 1876195) (lf 1876195)) (node (lf 3391797) (lf 855774096133701668) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3457393) (lf 130854232637544) (lf 1335435)) (node (lf 1351717) (lf 139654083887216) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 9371981929517390020684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438291535) (lf 7969759128750899150860) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293049477) (lf 16643981323) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458404) (lf 9371783753541599313964) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15101190349) (lf 1103492968507588616) (lf 15101190349) (lf 15101190349)) (node (lf 8121147447) (lf 8781541973183208931348) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1080966172666970123) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 8855446060660679245876) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 1103490771363348516) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 891813891624452122) (lf 3211535) (lf 3211535))) (node (node (lf 87971467575444) (lf 136351522422836) (lf 87971467575444) (lf 87971467575444)) (node (lf 140200686117051) (lf 8486367067296275890234) (lf 140200686117051) (lf 140200686117051)) (node (lf 13134604255219358924836) (lf 6272523563778688778248) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3277119) (lf 101166210678822) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 8781650085962545086532) (lf 9463472261)) (node (lf 15369281669) (lf 918820090991263772) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 9371981933915436531796) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 7969849200743446724620) (lf 16040911023) (lf 16040911023))) (node (node (lf 647215) (lf 1026915282369413164) (lf 647215) (lf 647215)) (node (lf 1062944631225090188) (lf 9150611975841031946284) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 1103492968776024076) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988130267224) (lf 6494019608349008805910) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 117110136348821) (lf 1080983764853276679) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 1035930175722176566) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510338079) (lf 1103489672254357546) (lf 6510338079) (lf 6510338079)) (node (lf 3277083) (lf 972878685319921696) (lf 3277083) (lf 3277083))) (node (node (lf 10805829783) (lf 119859250413626) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 9371972912422530613306) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526599) (lf 8191327221019652587528) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 7969786166841337839658) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 9328574471) (lf 1122439) (lf 1122439)) (node (lf 11879637129) (lf 9371864809538799108124) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 9372026973210245202010) (lf 42336231399437) (lf 42336231399437)) (node (lf 958547) (lf 6125012668180596998164) (lf 958547) (lf 958547))) (node (node (lf 7600842271574581133446) (lf 1080962874132037643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 1144013269854765108) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486509076) (lf 1103475377260806166) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 140204310388959) (lf 855766399552307222) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 50031738740763) (lf 10469425180) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184565) (lf 1035940071326974006) (lf 136902151184565) (lf 136902151184565)) (node (lf 1144036915530023070) (lf 134703731900490) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326247) (lf 7453250307880231714852) (lf 3326247) (lf 3326247))) (node (node (lf 87046201075363972919820304) (lf 119860458373196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 8486484164185122619456) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 666609717644263436) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424599) (lf 8781623050071129653290) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548899) (lf 3424615) (lf 999903583229689918) (lf 548899)) (node (lf 2886000675) (lf 126458870415456) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 9371900864724097204300) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941709) (lf 828752500785184780) (lf 1941709) (lf 1941709))) (node (node (lf 1663115) (lf 14630871130) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 864785690750533676) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 9372063014101892137072) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 7010555462912068419604) (lf 991349) (lf 991349))) (node (node (lf 1812111379) (lf 131948911968263) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 8486457135990288580660) (lf 16174686383) (lf 16174686383)) (node (lf 8120967257) (lf 1103492970118201376) (lf 8120967257) (lf 8120967257)) (node (lf 3383707) (lf 828752501724708890) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236565) (lf 136350985551916) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244527) (lf 1080989262411497526) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 1103512763877933126) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 972867686445547556) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3424627) (lf 7969885257028256448574) (lf 1597603)) (node (lf 55528894275589) (lf 9150359765465805717532) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035941177349128326) (lf 9150566961834990714964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503584177088541343790) (lf 828759097855049740) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 6346382602072256233604) (lf 810733704162213916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 9371810775139363586092) (lf 97318390292645) (lf 97318390292645)) (node (lf 1974477) (lf 1103512759717183496) (lf 1974477) (lf 1974477)) (node (lf 974951) (lf 6272586621870053474326) (lf 974951) (lf 974951))) (node (node (lf 46732801122323) (lf 1026926274868150283) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 9150611980239078457396) (lf 3959873587) (lf 3959873587)) (node (lf 120410684874907) (lf 134701181108260) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 855768598575562778) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 13690830902) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 9150503897146556252218) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099008066820260004) (lf 8191029983444245594120) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408193) (lf 855775195645329446) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 972886378143219782) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 1026906483658768412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175202411205714526218) (lf 8412724223781565628506) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140203773452463) (lf 7969885229540465754124) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302673) (lf 98959670804491) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 9371981911925203976236) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1103472078591655956) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 7305703369191469744150) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954862087519248530) (lf 1144037459110920203) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1098979476296319140) (lf 954868679756480566) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025195727) (lf 1103512761998884906) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522845) (lf 7969876233336327274528) (lf 3522845) (lf 3522845))) (node (node (lf 12819095707) (lf 131953878499386) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 9150666026733141884986) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941351) (lf 5903624713299868942348) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244363) (lf 891813892698193962) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 10470121500) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 8855419025868775440412) (lf 12416491657) (lf 12416491657)) (node (lf 182524098150412) (lf 9150612004428334268512) (lf 182524098150412) (lf 182524098150412)) (node (lf 811091) (lf 7010456383720266088468) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 102263641554998) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 7527136372163099492404) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 1103489670912180246) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204243271902) (lf 891795196571336726) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 85232590957989897410068490) (lf 119857237147676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 1008922871206674486) (lf 1531963) (lf 1531963)) (node (lf 1585320401457315872) (lf 16443179112) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260715) (lf 8781415881189735350308) (lf 3260715) (lf 3260715))) (node (node (lf 123705863954589) (lf 136353133035596) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 8412724209487914467392) (lf 14161600707) (lf 14161600707)) (node (lf 1621361844068098148) (lf 7305586270103599759372) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391835) (lf 972878686393663536) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 999907981276201030) (lf 1204357)) (node (lf 12013838499) (lf 126459138850916) (lf 12013838499) (lf 12013838499)) (node (lf 14295801989) (lf 8486511192379956658252) (lf 14295801989) (lf 14295801989)) (node (lf 16175177901) (lf 738667311682322444) (lf 16175177901) (lf 16175177901))) (node (node (lf 42334217805837) (lf 15301640203) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550791339) (lf 1008900880973873196) (lf 12550791339) (lf 12550791339)) (node (lf 1958095) (lf 1103469878763061256) (lf 1958095) (lf 1958095)) (node (lf 2040053) (lf 882806691967041556) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 139647037456438) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 8265123228703135580212) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930389) (lf 87968782811168) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260681) (lf 8781397861293667696666) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305635340) (lf 105565196386356) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576148527) (lf 1117019159478976566) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 1103512764146368586) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 828759099599880230) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 7969903271426765963326) (lf 1409359877)) (node (lf 12148056227) (lf 8043591149838238384156) (lf 12148056227) (lf 12148056227)) (node (lf 1777863) (lf 9150593983432754987092) (lf 1777863) (lf 1777863)) (node (lf 16175194319) (lf 792710507210866700) (lf 16175194319) (lf 16175194319))) (node (node (lf 7527046286980775231620) (lf 1116978478823964700) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 8486457131592242069548) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174915729) (lf 720652914045222924) (lf 16174915729) (lf 16174915729)) (node (lf 16712130791) (lf 6272631657866327261206) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931262867980292) (lf 1008918476045942860) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824099) (lf 9371981916323250487348) (lf 12550824099) (lf 12550824099)) (node (lf 120410617757850) (lf 1103486373450989606) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326229) (lf 972862188887408666) (lf 3326229) (lf 3326229))) (node (node (lf 6375612447) (lf 15301640246) (lf 6375612447) (lf 6375612447)) (node (lf 1144019871287591070) (lf 9150539925943575281722) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1892455) (lf 7010555456314998652936) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 8191327237512327004198) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 1071965570348154950) (lf 13221666949)) (node (lf 11745419427) (lf 7084387479601361141788) (lf 11745419427) (lf 11745419427)) (node (lf 13758980291) (lf 8486529214475047567450) (lf 13758980291) (lf 13758980291)) (node (lf 202317723713640) (lf 8781623033578455236620) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1433739) (lf 918833289358835764) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 837768490630168628) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1103486372243030036) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 855785094336987158) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 1144039658134208523) (lf 1237015) (lf 1237015)) (node (lf 1098979476296204436) (lf 1035933474257109046) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 140202833862815) (lf 1103489672657010736) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277089) (lf 972865487422292000) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 116561118134336) (lf 14966841503) (lf 14966841503)) (node (lf 869299194036617376) (lf 9150503900445091135552) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108016365720846502) (lf 6493920523659648335884) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490125) (lf 7305766430581369323562) (lf 3490125) (lf 3490125)))) (node (node (node (lf 145136138895364) (lf 12080734260) (lf 145136138895364) (lf 145136138895364)) (node (lf 96768164659336) (lf 8855464061865049227292) (lf 96768164659336) (lf 96768164659336)) (node (lf 112713566560397) (lf 9150666047623862812768) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 7305631310497920057364) (lf 2023669) (lf 2023669))) (node (node (lf 9731940489) (lf 112159246352438) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 8486367063997741006900) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 134700241584150) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1148553160883421374) (lf 8191327228716233981974) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 102814874558611) (lf 131951865233436) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814563866) (lf 1117009263874179126) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321433) (lf 1103490773108179006) (lf 15101321433) (lf 15101321433)) (node (lf 3457325) (lf 8191147092427720228900) (lf 3457325) (lf 3457325))) (node (node (lf 123708011454621) (lf 125358553464916) (lf 123708011454621) (lf 123708011454621)) (node (lf 8338874188302428700867) (lf 8486529200181396406336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906463915) (lf 6272586616372495335436) (lf 15906463915) (lf 15906463915)) (node (lf 3375457) (lf 7969849220534656024624) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 7969903263730184568880) (lf 155653)) (node (lf 8265006124671624773776) (lf 123159932829786) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953940561512599404548) (lf 9150620994035402981440) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 130857723248842) (lf 693631315408535564) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 106507) (lf 12886007872) (lf 106507) (lf 106507)) (node (lf 32438747504683) (lf 9371981903129110954012) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062962225558880396) (lf 9371981942711529554020) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 828753600833699860) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 123151745204235) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446929) (lf 8412634130898297126964) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376022039) (lf 1103473178908606496) (lf 6376022039) (lf 6376022039)) (node (lf 3260675) (lf 6125039693076896153626) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 105564659515436) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155454634) (lf 1117012562409111606) (lf 104466155454634) (lf 104466155454634)) (node (lf 1859683) (lf 1103503967650562116) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 101166076461092) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335431) (lf 3375473) (lf 118759604682840) (lf 1335431)) (node (lf 12013887651) (lf 136354877866086) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 9150611993433217990732) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574823) (lf 7010528436916257636364) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95118293082253) (lf 16107233392) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 7084387488397454164012) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 1103486371437723656) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 1071957876316946452) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 918836587893719098) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 9371927873127721943092) (lf 16174686353) (lf 16174686353)) (node (lf 52232909840411) (lf 134702523777060) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 7969786158045244817434) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 125356405981236) (lf 86322065875085) (lf 86322065875085)) (node (lf 96114251522628260181950494) (lf 7527136375461634375738) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13134604255219359170628) (lf 1071978764957499486) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3522875) (lf 909828290939273254) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 999903577860980798) (lf 4630618117)) (node (lf 15369347237) (lf 9150395794262824747036) (lf 15369347237) (lf 15369347237)) (node (lf 14564237449) (lf 9371972926716181774420) (lf 14564237449) (lf 14564237449)) (node (lf 140203907735727) (lf 101164465848332) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 647179) (lf 864785690750451723) (lf 647179) (lf 647179)) (node (lf 792728653582860428) (lf 8855419034664868462636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069697327248) (lf 855760902866583564) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 13872496543863466164312) (lf 7969741119849947774998) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117110136283283) (lf 1117009265149542484) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387172460461703188) (lf 981886979388424246) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825498701915) (lf 1103512761730449446) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 792721502327144480) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 105565599039546) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028256) (lf 8486529196882861523002) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 8191210127429340741640) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342661) (lf 7010555475006696325162) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 3539327) (lf 1071975465952804952) (lf 188423)) (node (lf 12416508069) (lf 8486421093999130017820) (lf 12416508069) (lf 12416508069)) (node (lf 14698504387) (lf 9150621008329054142554) (lf 14698504387) (lf 14698504387)) (node (lf 16175194289) (lf 7010438369321756573716) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433759) (lf 1026919677798285323) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 1026919677798301748) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486623812) (lf 1103469879702585366) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1720444884563640382) (lf 7305766419586253045782) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10604437638) (lf 1144050654123114616) (lf 10604437638) (lf 10604437638)) (node (lf 11437512784544503578646) (lf 981896874993221686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1144037465621479582) (lf 134701986414640) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227943) (lf 828755800930730020) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293661) (lf 131954281152576) (lf 53330676293661) (lf 53330676293661)) (node (lf 6644342851) (lf 9150539929242110165056) (lf 6644342851) (lf 6644342851)) (node (lf 62129454243941) (lf 7453151215494289850380) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490133) (lf 8781541985277836836906) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3506533) (lf 891817192172601406) (lf 548875)) (node (lf 2617548835) (lf 136354072559706) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 8265096220299510841420) (lf 15369543875) (lf 15369543875)) (node (lf 130857051963562) (lf 7969714092754625363980) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1155211) (lf 14228185172) (lf 1155211) (lf 1155211)) (node (lf 10994520702000933650442) (lf 8412526040109193527340) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731147) (lf 9150666050922397696102) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 7969759133148945661972) (lf 1728691) (lf 1728691))) (node (node (lf 1450129) (lf 125353654517814) (lf 1450129) (lf 1450129)) (node (lf 11879702701) (lf 9371864822732938641460) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 1103486373048336416) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 7010483408616565243930) (lf 3482023) (lf 3482023))) (node (node (lf 8043618171440365453450) (lf 123156845821996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855786745484361882) (lf 1080987063388209206) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789635) (lf 1103500669249847366) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 7969885242734605287460) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3482023) (lf 7969876249829001691198) (lf 1597579)) (node (lf 29140078338083) (lf 139654620758136) (lf 29140078338083) (lf 29140078338083)) (node (lf 13893165251) (lf 9150666036628746534988) (lf 13893165251) (lf 13893165251)) (node (lf 69826438291503) (lf 8191120057635816423436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112710479093893) (lf 16644137080) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510458380) (lf 8486367059599694495788) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1843407) (lf 1103500665089097736) (lf 1843407) (lf 1843407)) (node (lf 8523800679) (lf 7969903248337021779988) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 1080966174479351866) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 9371954894725486215220) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 1103492970386636836) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 972878684917268506) (lf 3244303) (lf 3244303))) (node (node (lf 87971467575436) (lf 139650057355316) (lf 87971467575436) (lf 87971467575436)) (node (lf 140200686117039) (lf 9150449853951027707962) (lf 140200686117039) (lf 140200686117039)) (node (lf 125909316706469) (lf 828743704423596040) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309887) (lf 1071957877524906022) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 7969903275824812474438) (lf 10000343173)) (node (lf 99517413499013) (lf 954848888547098652) (lf 99517413499013) (lf 99517413499013)) (node (lf 50033081294923) (lf 9150666041026793046100) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114718415) (lf 8191210129628363997196) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370723245044590002182) (lf 1080958476085461003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 9371972904725949218860) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 745555) (lf 1103500665357533196) (lf 745555) (lf 745555)) (node (lf 136905775325369) (lf 7305676347593705472022) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117110136283269) (lf 1117012563684425818) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 1080966172666970166) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701903) (lf 1103490771766001706) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326235) (lf 999900283084193824) (lf 3326235) (lf 3326235))) (node (node (lf 12819112095) (lf 123157785346106) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 8855473085556978401338) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 972852293282758664) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 8191147095726255112234) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 136348770959367) (lf 1237127) (lf 1237127)) (node (lf 12416508041) (lf 8412670146501176623132) (lf 12416508041) (lf 12416508041)) (node (lf 182524098199620) (lf 9372063002007264231514) (lf 182524098199620) (lf 182524098199620)) (node (lf 974947) (lf 6272586620770541846548) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1116991672695062580) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 7084387492795500675124) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 1103478675795738646) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310388927) (lf 7453376400973216923670) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50031738707987) (lf 105563585773596) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622837) (lf 1080976068271767606) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 118759604789336) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7969759141945038684196) (lf 3162411) (lf 3162411))) (node (node (lf 10625756967207516225552) (lf 123158993305676) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 8855419045659984740416) (lf 14161584323) (lf 14161584323)) (node (lf 1621357445551800420) (lf 8781316788803793485836) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490135) (lf 855785096081817648) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 104465953521726) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 131956428636256) (lf 6644097059) (lf 6644097059)) (node (lf 14295867589) (lf 8855419052257054507084) (lf 14295867589) (lf 14295867589)) (node (lf 1941677) (lf 7010501415318493364236) (lf 1941677) (lf 1941677))) (node (node (lf 1155085) (lf 15033491552) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 918828887084285996) (lf 11611234467) (lf 11611234467)) (node (lf 1695947) (lf 1103458883646619656) (lf 1695947) (lf 1695947)) (node (lf 958565) (lf 7969786154746709934100) (lf 958565) (lf 958565))) (node (node (lf 3422724115) (lf 131950455947318) (lf 3422724115) (lf 3422724115)) (node (lf 132504104607919) (lf 8855392017465150701620) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769429) (lf 1103500666699710496) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 6272640667264605274138) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 139649520484396) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956091) (lf 1117018059967332406) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007331) (lf 1103500669518282826) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 8781650068370359042084) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 8191246185913173721150) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 810733698457960476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630405) (lf 8412724220483030745172) (lf 1630405) (lf 1630405)) (node (lf 110621361578709332299202606) (lf 7010555458514021908492) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7526974222789667537028) (lf 85771235541020) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 9150503889449974857772) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679505) (lf 666609718516678668) (lf 1679505) (lf 1679505)) (node (lf 7986798647) (lf 828747003898052630) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190509573) (lf 1080969471201902603) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550840499) (lf 9371972909123995729972) (lf 12550840499) (lf 12550840499)) (node (lf 122060489244874) (lf 1103512761596231716) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178773) (lf 7453376403172240179226) (lf 3178773) (lf 3178773))) (node (node (lf 2214846491) (lf 14227767350) (lf 2214846491) (lf 2214846491)) (node (lf 864796144299262110) (lf 9371864826031473524794) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1099004218327990436) (lf 6272631650169745866760) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440961) (lf 8781505954281794551846) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 8781623065464292442182) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1035913683047727132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175256455500754599946) (lf 8486511200076538052698) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9372026984762097385646) (lf 8781541968785162420236) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1433745) (lf 98965375074356) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 9150666019036560490540) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 1103475377126588436) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521802424) (lf 7453277321781414592534) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954862087049461892) (lf 1144037459983581280) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296319124) (lf 981890277923356726) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202833862875) (lf 101166881873968) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 7453376406470775062560) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 136351925076026) (lf 14966579355) (lf 14966579355)) (node (lf 106115624272048) (lf 9372062984415078187066) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 972878685991010346) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1188959098322862084) (lf 11543830572) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589961) (lf 8412724189696705167388) (lf 12416589961) (lf 12416589961)) (node (lf 13758980293) (lf 9371972933313251541088) (lf 13758980293) (lf 13758980293)) (node (lf 811059) (lf 6272613642368306118676) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 102258474139659) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 8043645206227906461748) (lf 16040452263) (lf 16040452263)) (node (lf 1098997070630109380) (lf 1103490770423824406) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204243271870) (lf 8781541974282720559126) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 87421711769747) (lf 123155772080156) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576050203) (lf 1026937269984591926) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818464) (lf 130854232694894) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309867) (lf 828759099465662500) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454623) (lf 139651667968076) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 8486511185782886891584) (lf 15235342531) (lf 15235342531)) (node (lf 16040960203) (lf 7969669056758351577100) (lf 16040960203) (lf 16040960203)) (node (lf 3440987) (lf 101166881767472) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 108864000032838) (lf 1335429)) (node (lf 15235063971) (lf 131956697071716) (lf 15235063971) (lf 15235063971)) (node (lf 15369543813) (lf 9150593979034708475980) (lf 15369543813) (lf 15369543813)) (node (lf 15906676941) (lf 6272640659568023879692) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 15301959780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 1026915279751790636) (lf 12550758563) (lf 12550758563)) (node (lf 13893198023) (lf 1103472077786349576) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 891813891221798932) (lf 2007269) (lf 2007269))) (node (node (lf 10403094675) (lf 139646432886795) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 8412697181293080428596) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885013) (lf 134700912672800) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 6494019610548032061466) (lf 3293449) (lf 3293449))) (node (node (lf 1279038238836817932) (lf 112162266251316) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216705591) (lf 1144040757645852726) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139264581) (lf 1103503968992739416) (lf 57731139264581) (lf 57731139264581)) (node (lf 3359035) (lf 8781442903887011250214) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 909831585313407038) (lf 2483101701)) (node (lf 15369281699) (lf 8264952078723155656732) (lf 15369281699) (lf 15369281699)) (node (lf 1630345) (lf 9371954912317672259668) (lf 1630345) (lf 1630345)) (node (lf 16175194287) (lf 855785093665898508) (lf 16175194287) (lf 16175194287))) (node (node (lf 253969) (lf 1144000075715018763) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 8855392013067104190508) (lf 97318390243469) (lf 97318390243469)) (node (lf 1974497) (lf 1103472078054785036) (lf 1974497) (lf 1974497)) (node (lf 17114783975) (lf 7305649325995941199894) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981046450943836164) (lf 1026932871938015243) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824083) (lf 9150666023434607001652) (lf 12550824083) (lf 12550824083)) (node (lf 999919527894007962) (lf 1103489671985922086) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162391) (lf 8781623041275036631066) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 15435874358) (lf 2080595991) (lf 2080595991)) (node (lf 1144019321196232862) (lf 9371900854828492554298) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 61029942616135) (lf 855785093397463048) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 972868785957175334) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 8191327257303536304202) (lf 13221798021)) (node (lf 15503515811) (lf 9371783744745506291740) (lf 15503515811) (lf 15503515811)) (node (lf 14698520779) (lf 8855464095949909688410) (lf 14698520779) (lf 14698520779)) (node (lf 1657386792662138928) (lf 5682272796012252938260) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1695883) (lf 1008905279020367879) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 864790088797044788) (lf 7449468971) (lf 7449468971)) (node (lf 48933972369477) (lf 1103490770289606676) (lf 48933972369477) (lf 48933972369477)) (node (lf 1999084) (lf 972878684648833046) (lf 1999084) (lf 1999084))) (node (node (lf 10256632915856606773254) (lf 1080990363735162982) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 1080969471201902646) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202699612367) (lf 1103490772168654896) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195173) (lf 8781623044573571514400) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140627843104918) (lf 119859653066816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115221553312) (lf 9371864829330008408128) (lf 106115221553312) (lf 106115221553312)) (node (lf 1071983720075411622) (lf 828743704692031500) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375445) (lf 7969849217236121141290) (lf 3375445) (lf 3375445)))) (node (node (node (lf 145136608681990) (lf 1105974) (lf 145136608681990) (lf 145136608681990)) (node (lf 101166211170440) (lf 9150611967044938924060) (lf 101166211170440) (lf 101166211170440)) (node (lf 15906480325) (lf 9372026976508780085344) (lf 15906480325) (lf 15906480325)) (node (lf 2007267) (lf 7969714097152671875092) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 112159514787894) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 8855301945472603127860) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098997070629994644) (lf 765696606900404250) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3162371) (lf 972859989864153110) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 136349911810076) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 1144030862041055286) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025179297) (lf 1103500668712976446) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522861) (lf 792723701350400036) (lf 3522861) (lf 3522861))) (node (node (lf 123708011454609) (lf 126458065109076) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 8855464081656258527296) (lf 1613893) (lf 1613893)) (node (lf 16040878283) (lf 6493947545257412608012) (lf 16040878283) (lf 16040878283)) (node (lf 3408225) (lf 855780693203468336) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 8191327243009885143088) (lf 286725)) (node (lf 1008911880453079184) (lf 125358956118106) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11953940565910645915652) (lf 9371981922920320254016) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130857723248810) (lf 6272613637970259607564) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 221195) (lf 12886040640) (lf 221195) (lf 221195)) (node (lf 32438613270563) (lf 9150666010240467468316) (lf 32438613270563) (lf 32438613270563)) (node (lf 1695823) (lf 9150666049822886068324) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 6494019607249497178132) (lf 2023603) (lf 2023603))) (node (node (lf 1187977) (lf 123154631229494) (lf 1187977) (lf 1187977)) (node (lf 11215908654132681342992) (lf 8486421107193269551156) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375923735) (lf 1103478676466827296) (lf 6375923735) (lf 6375923735)) (node (lf 3318163) (lf 6272613645666841002010) (lf 3318163) (lf 3318163))) (node (node (lf 6862900449933387776138) (lf 112161729380396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155454618) (lf 1144034160575987766) (lf 104466155454618) (lf 104466155454618)) (node (lf 6913040483) (lf 134703328591940) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 7305766427282834440228) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3408241) (lf 1071975470918910040) (lf 1597575)) (node (lf 15235113123) (lf 139653412798566) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 8855473095452583051340) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826572574799) (lf 7305676342096147333132) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112710479126669) (lf 16107266160) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 8412553061706957799468) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 1103489669972656136) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 7969849205141493235732) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 1026922976333217803) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 8412724202890844700724) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224275530) (lf 1103486373316771876) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 792718203792261146) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 126455917625396) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405487) (lf 7822284280641524072506) (lf 106115691405487) (lf 106115691405487)) (node (lf 13134604255219359170596) (lf 134706147213416) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3162431) (lf 972878685722574886) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 1071961172301643838) (lf 4630683653)) (node (lf 12148056197) (lf 837755296490635292) (lf 12148056197) (lf 12148056197)) (node (lf 1777801) (lf 8855473099850629562452) (lf 1777801) (lf 1777801)) (node (lf 17114718439) (lf 7231979437793722482700) (lf 17114718439) (lf 17114718439))) (node (node (lf 647175) (lf 918828887084204043) (lf 647175) (lf 647175)) (node (lf 1062946280693907620) (lf 9150566939844758159404) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 1103489670241091596) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 8191102048734865047574) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 99516339626117) (lf 1144030862913814612) (lf 99516339626117) (lf 99516339626117)) (node (lf 11363716796102272647188) (lf 1008908577555300406) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510338127) (lf 1103478677137915946) (lf 6510338127) (lf 6510338127)) (node (lf 3195163) (lf 855785095008075808) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 112162668904506) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047604256) (lf 8855464078357723643962) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798918) (lf 8781505937789120135176) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 7305703380186586021930) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 1105931) (lf 1071978764487688286) (lf 319495)) (node (lf 11208532105) (lf 8855355975473992138780) (lf 11208532105) (lf 11208532105)) (node (lf 8043708269824413548682) (lf 9371981937213971415130) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177905) (lf 7969669061156398088212) (lf 16175177905) (lf 16175177905))) (node (node (lf 1695903) (lf 1035926879402246196) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 1035926877187260468) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486623764) (lf 1103472078725873686) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1720444884563509310) (lf 7969849206241004863510) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1269787) (lf 94568469331996) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503480342) (lf 1008918473160097846) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9371954918371161129118) (lf 134703329247300) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260711) (lf 7010528450110397169700) (lf 3260711) (lf 3260711))) (node (node (lf 10625612834976808796176) (lf 136352327729216) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033746499) (lf 9371900858127027437632) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 7969660049559096819724) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539285) (lf 7969903260431649685546) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 909831590682116158) (lf 286739)) (node (lf 2885984291) (lf 139652607492186) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 8855392030659290234956) (lf 117111747289283) (lf 117111747289283)) (node (lf 1974509) (lf 720652913172807692) (lf 1974509) (lf 1974509))) (node (node (lf 1269899) (lf 14228217940) (lf 1269899) (lf 1269899)) (node (lf 102816082665643) (lf 9150395803058917769260) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 9372026979807314968678) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 8191120062033862934548) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1204243) (lf 126452897726518) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 8265096207105371308084) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510288981) (lf 1103489671583268896) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 6272631660065350516762) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 125355869110316) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 1144037459110920246) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 1103503967784779846) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 8781541981979301953572) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3359091) (lf 8191237178713918963774) (lf 1335443)) (node (lf 55528894275619) (lf 8043555121041219354652) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 9372062994310682837068) (lf 15503777987) (lf 15503777987)) (node (lf 13503584177088541540398) (lf 765688909446594572) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 112711552835717) (lf 17046757502) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351104630041640972) (lf 8855301941074556616748) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1974479) (lf 1103503963624030216) (lf 1974479) (lf 1974479)) (node (lf 1040503) (lf 8781623037976501747732) (lf 1040503) (lf 1040503))) (node (node (lf 1220629) (lf 1144016568389681163) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 8486529193584326639668) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 1103500666968145956) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 1071957876719599642) (lf 3260687) (lf 3260687))) (node (node (lf 86321998758028) (lf 12482723894) (lf 86321998758028) (lf 86321998758028)) (node (lf 140200686117023) (lf 8412634134196832010298) (lf 140200686117023) (lf 140200686117023)) (node (lf 130307497435301) (lf 7305586267904576503816) (lf 130307497435301) (lf 130307497435301)) (node (lf 3350935) (lf 7305766428382346068006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 8191264204709729747014) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 981870486713974812) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50032947060803) (lf 9372026969911710318676) (lf 50032947060803) (lf 50032947060803)) (node (lf 17114718383) (lf 855760901994168332) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187979) (lf 1116987274916986924) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 8855473077860397006892) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 134699570495500) (lf 14698586323) (lf 14698586323)) (node (lf 136905708437720) (lf 7969759134248457289750) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 810733704834072708) (lf 1144034161448697946) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 1116994970222805046) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087631) (lf 1103500667370799146) (lf 6376087631) (lf 6376087631)) (node (lf 3440925) (lf 7969849211738563002400) (lf 3440925) (lf 3440925))) (node (node (lf 14966595743) (lf 125356808634426) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 9150620990736868098106) (lf 106115691389089) (lf 106115691389089)) (node (lf 127008828350631) (lf 5534689831825006821388) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162443) (lf 792726999885283370) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 136348502523915) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 8855392004271011168284) (lf 12416589989) (lf 12416589989)) (node (lf 182524098199564) (lf 8486529217773582450784) (lf 182524098199564) (lf 182524098199564)) (node (lf 974931) (lf 6493947549655459119124) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 1116991672963498036) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 8412553066105004310580) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 134702523662358) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310257855) (lf 7969885235038023893014) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85231410240267290920763402) (lf 112160655638556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 1117004865827602486) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018337) (lf 134704671424600) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 8191120070829955956772) (lf 3195179) (lf 3195179))) (node (node (lf 10625756967207516209168) (lf 125358016593996) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15235326147) (lf 9150566950839874437184) (lf 15235326147) (lf 15235326147)) (node (lf 1621361843598311524) (lf 5682272791614206427148) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3277145) (lf 891813893100847152) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 909835988728627270) (lf 1106053)) (node (lf 11208532131) (lf 136354475212896) (lf 11208532131) (lf 11208532131)) (node (lf 15369609413) (lf 9150566957436944203852) (lf 15369609413) (lf 15369609413)) (node (lf 16175177957) (lf 7969732107153134878732) (lf 16175177957) (lf 16175177957))) (node (node (lf 42334217707533) (lf 15033524320) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550774955) (lf 954857684640120876) (lf 12550774955) (lf 12550774955)) (node (lf 1695943) (lf 1103463281693196296) (lf 1695943) (lf 1695943)) (node (lf 958549) (lf 8191147083631627206676) (lf 958549) (lf 958549))) (node (node (lf 5570207763) (lf 131948911968267) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 9150539922645040398388) (lf 12953460909) (lf 12953460909)) (node (lf 1549304248956297300) (lf 999887086058979360) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3211529) (lf 828753601236353050) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 12080037940) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211759) (lf 1144039658134208566) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859779) (lf 1103503968053215306) (lf 1859779) (lf 1859779)) (node (lf 3408183) (lf 6494019617145101828134) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3539315) (lf 891817186803892286) (lf 1089541)) (node (lf 10773348927598900822020) (lf 7527082315773431414812) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14564253893) (lf 8486511196778003169364) (lf 14564253893) (lf 14564253893)) (node (lf 16175194343) (lf 7969786150348663422988) (lf 16175194343) (lf 16175194343))) (node (node (lf 7527046280383705464964) (lf 954848892238331932) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 8043735273822407524396) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079629) (lf 1103463281961631756) (lf 16175079629) (lf 16175079629)) (node (lf 974903) (lf 828750302432985110) (lf 974903) (lf 974903))) (node (node (lf 46732801187861) (lf 1144019867797536832) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 8855473082258443518004) (lf 12148170915) (lf 12148170915)) (node (lf 122060489244826) (lf 1103478676869480486) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195157) (lf 8781541976481743814682) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 14630469686) (lf 2214846487) (lf 2214846487)) (node (lf 1144019871287689390) (lf 8265096210403906191418) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 9003074083391570215076) (lf 828753600028393480) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473729) (lf 7969885243834116915238) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 999907975907491910) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 1080949679992520732) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893214411) (lf 8855446081551400173658) (lf 13893214411) (lf 13893214411)) (node (lf 1974385) (lf 7969903243938975268876) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 864790088797028363) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 9372026947921477763116) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 1103478675661520916) (lf 14698569875) (lf 14698569875)) (node (lf 136905573990584) (lf 7969786155846221561878) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7822230220957683957892) (lf 1080989262411497483) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 1008911876090232886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025195679) (lf 134702523875376) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 8781541979780278698016) (lf 3211553) (lf 3211553))) (node (node (lf 12819095703) (lf 139650460008506) (lf 12819095703) (lf 12819095703)) (node (lf 106115624272032) (lf 8265060184905422045248) (lf 106115624272032) (lf 106115624272032)) (node (lf 135805189808295) (lf 6124985642184786214924) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391821) (lf 101166479114282) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1188959098322862084) (lf 11543863340) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 828759099600830600) (lf 8855446047466539712540) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906480331) (lf 9150621011627589025888) (lf 15906480331) (lf 15906480331)) (node (lf 679987) (lf 828750302298767380) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 105557411676171) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 8265006135112823734324) (lf 16040583343) (lf 16040583343)) (node (lf 1098997070630109332) (lf 1103492969447112726) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140204243140798) (lf 7969903249436533407766) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 102815008792731) (lf 125354795368476) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629418) (lf 1035944469373550646) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401457315872) (lf 134706147819630) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391789) (lf 7010555471708161441828) (lf 3391789) (lf 3391789))) (node (node (lf 106113677893777) (lf 119860995244116) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 8855446067257749012544) (lf 14161633475) (lf 14161633475)) (node (lf 16040960171) (lf 6051225687487578062860) (lf 16040960171) (lf 16040960171)) (node (lf 3490139) (lf 1071957878195994672) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1071965575314260038) (lf 1597573)) (node (lf 11476983971) (lf 136354743648356) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 9371954907919625748556) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676909) (lf 828753600296828940) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 15436144742) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 1080958476085542956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 1103473177297993736) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 972878684514615316) (lf 2007253) (lf 2007253))) (node (node (lf 12013707411) (lf 139647305891894) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 8486484157588052852788) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950553) (lf 1103473179177041956) (lf 16711950553) (lf 16711950553)) (node (lf 3326217) (lf 7010528444612839030810) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305586188) (lf 116560312827956) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 96111964126363120197550110) (lf 1117024657037197366) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731139264549) (lf 134704670769240) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391803) (lf 855785095410728998) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 8191327250706466537534) (lf 4630585349)) (node (lf 99517413499043) (lf 8412526031313100505116) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564253833) (lf 8486529211176512684116) (lf 14564253833) (lf 14564253833)) (node (lf 140203907735783) (lf 882806691430170636) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 385041) (lf 810742494416699403) (lf 385041) (lf 385041)) (node (lf 130304007577765) (lf 9150539918246993887276) (lf 130304007577765) (lf 130304007577765)) (node (lf 1843345) (lf 1103475376589717516) (lf 1843345) (lf 1843345)) (node (lf 139654621749478) (lf 7969732112650693017622) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10182981059645553156100) (lf 1117004867103031372) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 837768498751226002) (lf 9372026952319524274228) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1826911) (lf 1103490771497566246) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 7969732118148251156512) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 16107044918) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 8855419042361449857082) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 999900281473581064) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178821) (lf 999890383721447462) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 8781623067663315697738) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 8486367050803601473564) (lf 15503581351) (lf 15503581351)) (node (lf 120410416439491) (lf 9150612001129799385178) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317723713584) (lf 5903633724897170210836) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302663) (lf 1008905279020367883) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 918833285130797108) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369429) (lf 1103492969312894996) (lf 48933972369429) (lf 48933972369429)) (node (lf 2089087) (lf 999900282413105174) (lf 2089087) (lf 2089087))) (node (node (lf 86871553228934) (lf 1117019160754192486) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638307581975) (lf 1116998268757737526) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612319) (lf 1103492971191943216) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227941) (lf 6272640672762163413028) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 123158187999296) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 8412670166292385923136) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 7010429357724455305228) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391829) (lf 855777394668585002) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122437) (lf 1138742) (lf 1122437) (lf 1122437)) (node (lf 101166882275464) (lf 9371972895929856196636) (lf 101166882275464) (lf 101166882275464)) (node (lf 13758931085) (lf 9372063005305799114848) (lf 13758931085) (lf 13758931085)) (node (lf 2007251) (lf 6272631656766815633428) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 116557561364534) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446959) (lf 9371810779537410097204) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376071239) (lf 1103500666297057306) (lf 6376071239) (lf 6376071239)) (node (lf 3187075) (lf 8781623039076013375510) (lf 3187075) (lf 3187075))) (node (node (lf 120409073885339) (lf 139648446742556) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 1026940568519524406) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321377) (lf 1103503967247908926) (lf 15101321377) (lf 15101321377)) (node (lf 3178801) (lf 891813892295540772) (lf 3178801) (lf 3178801))) (node (node (lf 864779649745649808) (lf 131955623329876) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 46734412128323) (lf 9150611986836148224064) (lf 46734412128323) (lf 46734412128323)) (node (lf 16040878251) (lf 828747003226963980) (lf 16040878251) (lf 16040878251)) (node (lf 3440993) (lf 7453376415266868084784) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 972874283515314224) (lf 548869)) (node (lf 1008911880453062800) (lf 126458467762266) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13758931139) (lf 9150666030031676768320) (lf 13758931139) (lf 13758931139)) (node (lf 130857723052202) (lf 828750301761896460) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 352267) (lf 13691314252) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 7822230229749414133804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 9372026978707803340900) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 828755799856988180) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 125353386082358) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 8855355988668131672116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856315781190) (lf 134702523744288) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3416479) (lf 6493974574551758274586) (lf 3416479) (lf 3416479))) (node (node (lf 8043492070650799079562) (lf 116559775957036) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155389082) (lf 1026943867054456886) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504023779) (lf 1103512763743715396) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 7969849213937586257956) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3441009) (lf 122058139566174) (lf 1204363)) (node (lf 8338730055520019054755) (lf 136355548954736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 9150621000632472748108) (lf 1630279) (lf 1630279)) (node (lf 69826572574767) (lf 7453250294686092181516) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552868493) (lf 16644104312) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 9150422824656682041388) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695949) (lf 1103490769484300296) (lf 1695949) (lf 1695949)) (node (lf 991351) (lf 7453376399873705295892) (lf 991351) (lf 991351))) (node (node (lf 12013756563) (lf 1026922978950807610) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 8486511179185817124916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1558297154224275482) (lf 1103489671851704356) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 8781442897289941483546) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 131953475846196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691405471) (lf 8412580091001303466042) (lf 106115691405471) (lf 106115691405471)) (node (lf 13134604253569890156580) (lf 5460866824533992112136) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244351) (lf 999900283486847014) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 8781541999571487998020) (lf 4630814725)) (node (lf 15369412773) (lf 864776894657511452) (lf 15369412773) (lf 15369412773)) (node (lf 118760544960648) (lf 9150621005030519259220) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040911055) (lf 7305766414088694906892) (lf 16040911055) (lf 16040911055))) (node (node (lf 647199) (lf 1026915279751708683) (lf 647199) (lf 647199)) (node (lf 1062946280693907596) (lf 8486529189186280128556) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 696403) (lf 1103490769752735756) (lf 696403) (lf 696403)) (node (lf 1693419988264583256) (lf 8781397859094644441110) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117108525670533) (lf 1008926172627337306) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387172460461588500) (lf 1026922976333217846) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8523620447) (lf 134702523826218) (lf 8523620447) (lf 8523620447)) (node (lf 3244315) (lf 891813892027105312) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 116560715481146) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047604256) (lf 9150611983537613340730) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798886) (lf 8191246156226359771144) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 7453277332776530870314) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 85771235328007) (lf 581639) (lf 581639)) (node (lf 12416589991) (lf 9150503880653881835548) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 9150666044325327929434) (lf 1679437) (lf 1679437)) (node (lf 132507124990128) (lf 6051225691885624573972) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695919) (lf 1080962874132037639) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 1080962874132054068) (lf 12819243183) (lf 12819243183)) (node (lf 12544308434414017740820) (lf 1103473178237517846) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884026638398) (lf 8191210135125922136086) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 50031738724379) (lf 98966515908636) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 1026932871938015286) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621381278) (lf 134703463465030) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309863) (lf 7305676355290286866468) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884652048) (lf 139650862661696) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277955) (lf 8412697187890150195264) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 8191020978444014092300) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359063) (lf 972870984980430890) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3408231) (lf 972881985465417790) (lf 548883)) (node (lf 6644080675) (lf 125359358771296) (lf 6644080675) (lf 6644080675)) (node (lf 125907840311491) (lf 9150539935839179931724) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941733) (lf 6272631652368769122316) (lf 1941733) (lf 1941733))) (node (node (lf 1400971) (lf 14630838362) (lf 1400971) (lf 1400971)) (node (lf 11745468587) (lf 837764092583657516) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 9372063008604333998182) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 828759098391920660) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 126453166161974) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 8412670159695316156468) (lf 12953460911) (lf 12953460911)) (node (lf 8120901717) (lf 1103490771094913056) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 6493992588950267789338) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 131952938975276) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 1035953265466703926) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892579) (lf 134703462809670) (lf 1892579) (lf 1892579)) (node (lf 3506485) (lf 7969903257133114802212) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3391859) (lf 7453376422963449479230) (lf 1597587)) (node (lf 55528894341157) (lf 8412490002516081475612) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843527) (lf 8855419056655101018196) (lf 15503843527) (lf 15503843527)) (node (lf 13503521126143398363182) (lf 8781415867995595816972) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112711552966797) (lf 17046790270) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 9150449846254446313516) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1843405) (lf 134699302060040) (lf 1843405) (lf 1843405)) (node (lf 8523800631) (lf 5903651740395191353366) (lf 8523800631) (lf 8523800631))) (node (node (lf 46731190509587) (lf 981890277923356683) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557187619) (lf 8855464075059188760628) (lf 3557187619) (lf 3557187619)) (node (lf 122610245001371) (lf 1103503965503078436) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 8191210137324945391642) (lf 3293455) (lf 3293455))) (node (node (lf 87971467526284) (lf 12885426230) (lf 87971467526284) (lf 87971467526284)) (node (lf 140200551866543) (lf 8855355991966666555450) (lf 140200551866543) (lf 140200551866543)) (node (lf 1099008066820260036) (lf 7969669054559328321544) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375425) (lf 7969849215037097885734) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 8781560015069509140550) (lf 13221568645)) (node (lf 1368103) (lf 1008892084880850972) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 9372062998708729348180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773452495) (lf 7969876222341210996748) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187975) (lf 1144008871808172043) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1103464382010146836) (lf 14295916739) (lf 14295916739)) (node (lf 136905708437688) (lf 7231916392896497319958) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 954848892909928580) (lf 1026943869671735392) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101716973625493) (lf 918839882200645686) (lf 101716973625493) (lf 101716973625493)) (node (lf 8523604059) (lf 134701583761450) (lf 8523604059) (lf 8523604059)) (node (lf 3473693) (lf 8191210140623480274976) (lf 3473693) (lf 3473693))) (node (node (lf 10671579287) (lf 126456320278586) (lf 10671579287) (lf 10671579287)) (node (lf 106115691323553) (lf 9371981919621785370682) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941383) (lf 5682263784414951669772) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195211) (lf 8781442906086034505770) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 10470088732) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 9150539909450900865052) (lf 11879620745) (lf 11879620745)) (node (lf 1495237412451287052) (lf 8855464099248444571744) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 828747003763834900) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 1144013269854748683) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 9371783757939645825076) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 1103486372377247766) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773386943) (lf 8191246163922941165590) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85232590831888008332066826) (lf 116558702215196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136352328261812) (lf 1144026463994478646) (lf 136352328261812) (lf 136352328261812)) (node (lf 193520556818520) (lf 134705074077790) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244331) (lf 765702103586127908) (lf 3244331) (lf 3244331))) (node (node (lf 106113677910173) (lf 131955086458956) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 9371927879724791709760) (lf 13624729795) (lf 13624729795)) (node (lf 1621361844068098150) (lf 6272568601973985820684) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3359067) (lf 909828291610361904) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 972886383511928902) (lf 1138821)) (node (lf 11476967587) (lf 139653010145376) (lf 11476967587) (lf 11476967587)) (node (lf 15369674949) (lf 8412724216084984234060) (lf 15369674949) (lf 15369674949)) (node (lf 16175177933) (lf 8191093036038052151308) (lf 16175177933) (lf 16175177933))) (node (node (lf 42334217674757) (lf 15301927012) (lf 42334217674757) (lf 42334217674757)) (node (lf 11745452195) (lf 981879282806997036) (lf 11745452195) (lf 11745452195)) (node (lf 1827023) (lf 1103464381204840456) (lf 1827023) (lf 1827023)) (node (lf 958517) (lf 855785094202769428) (lf 958517) (lf 958517))) (node (node (lf 1812127763) (lf 136348502523958) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 9371900851529957670964) (lf 11879686289) (lf 11879686289)) (node (lf 15101272277) (lf 1103503965234642976) (lf 15101272277) (lf 15101272277)) (node (lf 3227913) (lf 7969741122048971030554) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 102266661453876) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956087) (lf 1080990361923141686) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859747) (lf 134703731245130) (lf 1859747) (lf 1859747)) (node (lf 3424567) (lf 828755801064947750) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3252619) (lf 8781541996272953114686) (lf 872488965)) (node (lf 11611185315) (lf 7822230220953321111580) (lf 11611185315) (lf 11611185315)) (node (lf 13356277897) (lf 8855446078252865290324) (lf 13356277897) (lf 13356277897)) (node (lf 17114734831) (lf 8191147079233580695564) (lf 17114734831) (lf 17114734831))) (node (node (lf 7527046286980976582794) (lf 1026906486276390940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125925) (lf 8412670155297269645356) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101173905) (lf 1103464381473275916) (lf 15101173905) (lf 15101173905)) (node (lf 17114800375) (lf 8191075027137100775446) (lf 17114800375) (lf 17114800375))) (node (node (lf 46732801122309) (lf 954875280517398604) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170899) (lf 9150620987438333214772) (lf 12148170899) (lf 12148170899)) (node (lf 122060489179290) (lf 134702523793446) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227925) (lf 7969903251635556663322) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 15033172022) (lf 4228128799) (lf 4228128799)) (node (lf 1144019871287689374) (lf 8855392020763685584954) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1099008066820014244) (lf 6494019600652427411464) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3506497) (lf 8191246172719034187814) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 8781650087062056714310) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1144000075715231772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 9150593986731289870426) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913457) (lf 972854492306014220) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302667) (lf 918833285130780683) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 9372062976718496792620) (lf 3154468903) (lf 3154468903)) (node (lf 981901281160872082) (lf 134702523645972) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3113076) (lf 8781442895090918227990) (lf 3113076) (lf 3113076))) (node (node (lf 954862087519248516) (lf 1117018061242564708) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1098977826827436180) (lf 1026926274868150326) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140202833862863) (lf 1103486374122078256) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244321) (lf 7969903254934091546656) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 112163071557696) (lf 14966579351) (lf 14966579351)) (node (lf 106115624206496) (lf 8486421113790339317824) (lf 106115624206496) (lf 106115624206496)) (node (lf 1108016365720846534) (lf 6272559594774731063308) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457357) (lf 7231979454286396899370) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1188959098322862084) (lf 12080701492) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101166882275492) (lf 8486529180390187106332) (lf 101166882275492) (lf 101166882275492)) (node (lf 13758980237) (lf 9371981940512506298464) (lf 13758980237) (lf 13758980237)) (node (lf 13651122103079349665842) (lf 7010483405318030360596) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288604689) (lf 105562444922934) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 8412580087702768582708) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9002984002601856041108) (lf 1103500666028621846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203706269886) (lf 8191264178321450680342) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120407194837147) (lf 126454307012636) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629402) (lf 1080980466318344246) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556769312) (lf 1103489673596534846) (lf 193520556769312) (lf 193520556769312)) (node (lf 3440941) (lf 7969786163542802956324) (lf 3440941) (lf 3440941))) (node (node (lf 123705863938193) (lf 123159530176596) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235375299) (lf 9371954901322555981888) (lf 15235375299) (lf 15235375299)) (node (lf 15906660555) (lf 6125012663782550487052) (lf 15906660555) (lf 15906660555)) (node (lf 3318163) (lf 7231979457584931782704) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 972888582535184458) (lf 1138823)) (node (lf 12013854883) (lf 139653278580836) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 8486529206778466173004) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906480301) (lf 6494019602851450667020) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 15435874315) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1116987273641377836) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 1103478674856214536) (lf 16040714443) (lf 16040714443)) (node (lf 2007221) (lf 999900282278887444) (lf 2007221) (lf 2007221))) (node (node (lf 14161191059) (lf 864793387331960843) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 8855419039062914973748) (lf 12953460881) (lf 12953460881)) (node (lf 136354476007636) (lf 1103475378200330276) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178765) (lf 7969759136447480545306) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397525) (lf 119858847760436) (lf 88521223397525) (lf 88521223397525)) (node (lf 96114251527134608856825886) (lf 1144046255204073526) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 55531981545509) (lf 1103512765085892696) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440955) (lf 882806693175001126) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 972881980096708670) (lf 1409392645)) (node (lf 12148121765) (lf 8486313007608072929308) (lf 12148121765) (lf 12148121765)) (node (lf 1777861) (lf 8855464092651374805076) (lf 1777861) (lf 1777861)) (node (lf 132507192058031) (lf 891813890684928012) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647185) (lf 94561624227851) (lf 647185) (lf 647185)) (node (lf 130304007577741) (lf 8265123224305089069100) (lf 130304007577741) (lf 130304007577741)) (node (lf 1974417) (lf 1103478675124649996) (lf 1974417) (lf 1974417)) (node (lf 2039929) (lf 828753600967917590) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 981901276328181844) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 918836583665713206) (lf 1482805) (lf 1482805)) (node (lf 6510338139) (lf 1103500667102363686) (lf 6510338139) (lf 6510338139)) (node (lf 3277079) (lf 828753601639006240) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 16643981366) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 9150566947541339553850) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 7305766411889671651336) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 8781650069469870669862) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3441023) (lf 999917871512141912) (lf 1105927)) (node (lf 1035923583015338118) (lf 9150449837458353291292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 9371972930014716657754) (lf 13893198019) (lf 13893198019)) (node (lf 202317723664432) (lf 6272568606372032331796) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 1433735) (lf 1008905281906409524) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 981883680853508148) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 1103500665894404116) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438225983) (lf 101165136936982) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86871553228934) (lf 1144046255204073483) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437260579116744491030) (lf 1144019866924613686) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1144037465621479630) (lf 1103500667773452336) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162407) (lf 828753601907441700) (lf 3162407) (lf 3162407))) (node (node (lf 35736342749213) (lf 125357211287616) (lf 35736342749213) (lf 35736342749213)) (node (lf 4765294659) (lf 8486457142587358347328) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720617126) (lf 7231790286609372577804) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424597) (lf 7969876238833885413418) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1187977) (lf 12483354682) (lf 1187977) (lf 1187977)) (node (lf 101166882259080) (lf 8855473069064303984668) (lf 101166882259080) (lf 101166882259080)) (node (lf 15906480269) (lf 8855473108646722584676) (lf 15906480269) (lf 15906480269)) (node (lf 2007219) (lf 828752501322055700) (lf 2007219) (lf 2007219))) (node (node (lf 1187981) (lf 119855827861558) (lf 1187981) (lf 1187981)) (node (lf 35737416605713) (lf 8043699249423435006004) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376071191) (lf 134700510019610) (lf 6376071191) (lf 6376071191)) (node (lf 3195139) (lf 999881587628425238) (lf 3195139) (lf 3195139))) (node (node (lf 102815008776339) (lf 98967589650476) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911211163) (lf 1035947767908483126) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272225) (lf 134702925938750) (lf 15101272225) (lf 15101272225)) (node (lf 3211569) (lf 909828290805055524) (lf 3211569) (lf 3211569))) (node (node (lf 1008894837821505680) (lf 136353669906516) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042086981) (lf 9371972915721065496640) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040681643) (lf 7010456379322219577356) (lf 16040681643) (lf 16040681643)) (node (lf 3490145) (lf 7969885249331675054128) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p36938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1488d51c180da0b9407451bf892e15a23b3c35d0ecd46f6145800d02d946ee01b809ea37303d42438700a19b0c248669118a36f03d424685bf0e011cc639880caa36b1b7c1d1470180c21c02558c72701952a8e5518ab107362a4288dd11b04a520be427882f0ced42d602b90b4a35f01848d751b38e2e1e028d8c0f300f7018403d51af807601ca8d6c0f305a21d9a8a2c061226501d6030803d00e9449e1df83088ecf01848a287f70ece09440068005224d4516030871b0e82451289ed13d04a946ae0c781e68f5320743d4512b8026032c89586fea35304648d3c06b03ae057a3e0c8370f81469608c91728f971eb43e547298e52032a8d1c03900c203cc0c880750e6a04e28d0d18f0791467e8b381e4a33b0184076809b00ea466e38b8722a333045c0ad5197899614fc29351958a7e31ca143c087050d46263489188a3270e4c1e05191a1320ddc3cec85d0ee7213c3ce47258ee61fdc3925155811603f415d9154a31f20f43d9518d8d8a213636b883b109e21328c5c7fd0ae1458e34b9162a3131a8c362518790ba1fc642787f0907b20fc41e472f8e5e032a87dc7eb100221823eec84f0fb9432e19683428ed71dac86583048f370f0487d879aa30b0cb41a0c6970681460e35685470dc946060e883baa0e341c436b517f8bca423a8bed11107b545ee198839b06ed444607d911090b3216c42c90988e6b1cd44248714a2f31a4419683770f36216c41c86c4a2ef153c5625175893203a28a3d14707b51d7e07c875ea2e701ac0ea815ca2e30f3408081fca2c70cb48b1516f908e1daa8b6c3bd061145ae10885c304ad45a641b8762a2cf1d5c38bc8370e2d45963be8308a2c70d048778376a2c3216c3cd515f821215fc102477f81ca0eea3b6c76d0efe0c1a390c8490e41445688a8306a12719dc36b90931059457638886e4a2b71a448815159a0f6200a8abd0bd0b49455602980b0a29b021c0328211229a0a243b0915390921db289ed13d0ec545460fc83daa27301948a647c78366064c065809d0e4e211c38f475f8116012405847058092012c0d646fd8ebe1d9c37e87050e261f2489c472b8e56032a380c0cb0e4e1cac37e87010e261f1c89cd13900ed453e41b87c6a29b0844129514b83aa45260358162a28f072c1dd514580e6000c0ad514381360c14390877f90921dfa8a0c091227f124c074513ba276032a89ec8370e5544ee39690c502b51e163828784a273001c214511181160694888473b908e1cea89bc063007644d6079913380e6444e06591130e251d2640e8748a247448c3af51318376056a897c8470ebd44b642487448f8b211c3e2512b90921ca20c4c08d031144a608c815c8e7f1cfc40e8764a24f056c03991258e76448e4238712a2431d5488fc8490e6944763828766a2371d9c06587050e5d0636046818ca2330844128418d8242063288bc305222b032c3be9113908e1c9a888c051016120a606983ba8e171c2c414510fa0fa1b0a886c7110dc5442e1238bb0a10302340c643b78d4642021dac3b701c60ed2884c63d0de51e6634e841309e51c3e3878798a1df43bc3cd4221843e08843465107a1fe15ba778cef31d8216f477851058d6e1b3e34c836d0d9d1b3634c851b0d99440e38890998d461b92383c707109a4262880c83b0f13213c3c44709907a1c243d983c0a1e70be41e045738dae15cc879884c8e232164388884b90961b5a87fd0e70ff543f634c86cea1f71c443d750f98ae21c363ff870d0f6e0f0a87bc6af0dc943d63d7879390b61e4a3efc7df0e12214642886d6a1e7213c3fd50f190b243be42d8786a1770d0c3c5c6d721761e2a876c1e321d70f0c874c7b121cf1c1c42686d68d8f1a443634831906219da872c83f0fbd438e35b86f2a1c304241ed47ef90b61fba86fc6990d991f9e42d87e6a1bb20fc3c550db864a0c4c07450d98cf61b6a86bc2ed05394356340867b0a321b32869c85910b6208a868c6c3213b15bc3fec83d107e1ff2612c69b09e5308e357839706c1086610c8217071130861d48384983f0fbc84e4bb18d3e0d9c1a84baf975e2ec42f185e9184d2ec661585e518492ebe6118c210bce307a5d6cbad176217a45d750cf860e43363af90cb908e1df2864c4a103ae15823d2c8470f49431e06a80e503fd431640e873ea1870ccc1a850c181b6038401950bf8d2616a485ec6d7100e42ee41f8850a173086410d868ca16f1adc2af50b5869e0532859c06f0d9a1ae421850b1839207f2857c4a501d142b608f84d6a157125c854c1cd0ac11b4e35c86d2a14f07240ff4207819e03741014201840e034410046d58a3a1b52852c6990da9428e34c86b70da142861748652a13b024424d84648ac702441f4909c8abf158c072855ea13f07342be84970ac94276239849308c9426e36b83c1109a213c3d8507190a21c243c5884d0e0e20ec83850998d221b5a84bc67d0db5425636b87ef2127216c4255091843a0a72847c6910d8a1694846c83b100b213c402508b8552422636b87791056214a843c61f0db542162e9906aa10712ac25e80e8a1031b1483fc6e320fb20e483dc85b10b141e60948186a0ef14442878c36a0eb1a4435486c6a0e7133c2688032a0e31b1c3378340a0df0c0432f506d86620e3c1ba506b843a0bac12f50698a7e132c292506786020aa2361c6910d85) (ReplayFast.packedGroup 6 0x1a0487e52a183960eca94fc06b03aa03a294ec57d04094a6e8cd809ca53318443045297a1ea0f0294ac64b0de14a4e30692918c6e181a8f2c06b23c94a3e07181fca51b16142d3528b85b61caa332c6650db54a262be8202a50f07641d9528586e60b643a1916f2502003414552838e2601e2940c373037a05b293fc1cb03f949f638b8078a4f70e9c074527985ce07648eb527783b242ba93ac2bf0db549ce0a78157023a0d42938c65324df163c304526d8c7203a2935c7ad0ed1467e0ea806b233d4976252925ca4d31284218526785a216f432b862ea15f0bd485752658b121822391c7370e45498e2c785dca4c31834304525fa2ce079a82dd05d0922416a92ec6ef2491496e3a1816e8e4b0a943925259865a0dd292bc3410f121ec41e05255a18a004a929c5390ad14946400923aa49f0cc41bb924da2c2212a925c6990db5433e16885bd0cae433c12942338b4208ca924c2f50ca5491e016824ca48b04fc11c8032a487138409d524183b21582919d233076548fe3c58340a47b18242c48597049948ee389807aa47316e421850b9a172093291bd2032246446291ac69f0d320dba919c2f50de148c624a8430a45f11fc05a522d8b0a423a915c2f52453128c07452278c260b123b6c2cf0eda0a22912c6110db5488e37782f507714886016812306a6093290fc4150c36487686c85aea4370dc41de83b2a43306cc0c8803900e5485e07f847d016947c638b807aa3bb0d848edd0e70f2944de15182cf010e44dc002876aa38f184c16347258082083404d8725051146ee04382a1041a1daa8dcc3ed07d61a328dbd203224a44c28d6c7930f0d468e07a82cf00760a8410682890ede467638b9202a2f30b0436d516b8ffe15ba8a6c0f100820a9c89b51438fb220d289ec11921691dae167876aa26f020c8a151278106477288dc06522354336032913ca1671aa48bc47c781de1f1a558c0892371216e16891b690af0b4486646fd80ce1bf242ac1b5226d214e1699126909f02248e3484980ce45aa423c111234520fe041919c906f1a648594831836a47c2415c06f23b520860da91ac903f020c8dd481d85ae453236ac6990da901e603080788b4f1a4c2d3416d810a05b2128c06504a1027e041809e8513021c144416f810a05ba0b8c08502e110a603384288137020c04d44518112114212bc06504ad0956032825482b7018c0ad444f8112113a04ec08301390d1634b834486871a5c1a143478d2e0d1a274c69509d1139e34a84e689cb1a54272428b810e0a2a229c08908a51b1634886c48d931a4436444e38d2a138a2d4c6930b51168e34985a28b4b1a4c2d24819907e20c2408c83f10211fa641f87e88f2f20fc3cb4807907e201a3eac84f0fa91dd64278774902720dc409475d906e1d7239bc8370e6d20064238ab08df7211c37d47cd908e20623ddc8470f991ee63dd87b88f471eec3d147918f761e423bdc7bb0ef51d463dd87508fff20043ff47f590021fd23f5c8010fd51f8e40087e28fb320043ec47d790561f5a404c82b10111c0e42d87028f5b1eb441048178f5a205a3e1c7ad0f851fde3fb881e902b1fdc40a47ed903a1fb23acc81d0eb11bfe42486fe8f7f21243df475b90921d6a36bc8570dad20d642a86d69067214c36b4677906a19da416c8330ced1c0e416867680271c0c00946ff8dfe004a37dc6fb002501ce079806100e548561b981bd05b20e7288cc065223144c608b8063226148360d9920ca1971a5c8655171839645c2909c6b90d99435e04790d68da71a6436944658122119205cc08b017102d604580b48b631a6c2d843558d3e0d521abc69f06ad4216036908484bf01b412f429d811e0a72848c08f212113d634e84f48167022c05940b1811602c205bc08b016d057e035815e8b5f1a6c2d745b78d3616da2d9c69b0b6516d634d85b489f71a7427d44f78d3a13da279c69d09e513e634e84f886a71a7c1a943598d3e0d621a8c69f06a11b4634c86d0a0f3023483c4187811a061a0c2c08d0309062e046818aa4231ae486f50c38d3e430a835c06d20d5467e17a91748ed71dac1444073a33e01ca907c1c9225301ac894520d810a04440c8816ca4171654019520982320586035816085ef193417b5207855a1e343bcc82b0ef1481623f86daa37b1b6c33d860882bb01ac0ae477185a603dc1df830482c701ac0e481628e8b021c3ac8755103a21243b8874523791cf6042837305ba0844145876f106e1cf48ccc1bd00ca0d748cc50ab8afa42aa901c06100e548060e6857b03fd47fe2bd8200886301bc21851fd8af647ee0e68566a3f3431c2b351f78c6e1bda3d5c7f70f551d8e3b188370f4d47d634186f48fa71eb43e94743908e1d0a8f9c08301e20a9c020809aa3e3043c0ad51ef805e10928f6c08d03a6475a8f5c11b006547a61969092a3cf01b40aec1c902b947960e480e8a3c700c421251e18d5a44328efc4a10bc1477615380f1222d1cb65bf8b810bc62df2129c06504a5032e39680caa3b7042c8ecc49501d1475e0858a59892e03a2522ca45072e29628eac30f01d1474e18880e8a3a3039c1dd51cf85ce0eea8e6c3bf03c9472e07f81aea3931f1438950cd80c243328e3c3e508a544f689e80caa2330b5c88c51c58216470a3e7c8490f9d470e04782e301d11c9e030807781961c9c423871300ee)) (q (ReplayFast.packedGroup 6 0x399c736887924ca093444d822f1be938261b38027002e053449a80d901ae022c1b98e0907760f2c7838e051ce53c1e0b388909e03112c226912a9cdb0a8c15281971e0e09b47804e67811602346e782a3054a39b41368e669f1339341528f88a6db4db436b4df7811602346fb8f0a9d0b022c0478e1f032a3a12719c2a5054238ca7bac78b230939ce06d80d70122023c04685390a6e1a1c2b3860b0dde0f5a6fdc08b011a0a941508dfa9c27384c1518f749c0b024404685530a6d24d604789351c0a064c0ca8e729c0b24d4045808f1bae0644702541383f206aa98fc6910a2620d442887e3263d3d767b28eb906ba3d72a08c4c909c9398e045808d025a06b272fc091011a39a272dce5f1cb60f34731540f90e221e409a888c9cb7396c6e681931cb9397e72f83731cb55036272834328171e443f24f0f811602340d54f038116023c0468df51e1a0a8c7874eafa4ca0932734c4cd0a7137de6fb835d1cb63abc0cb8dec9bef022c0468f031cd2065c6fb4cfb90661c2c32c437b811e02341bd8cfb249946f6048808f0c2646f2782c619058d39ae41988090b4524d6045808f011a37e478281971cd523de49a891d072623da49ac38f073624d2a04c03725bb121c96e540790661c2c32e52918122023c94853f7847e0b22785c08b011a37fe7048dfe9cef1aa4a034e09a7ee39dc0ca8e089bff37fc7855095a12a149a738c7911ce1501e1b186c70e1e2112a02c32d2175207e01b92032336207aa01c6a906620d0c8d68362a80314f41cd915aa7ff0e3c87553fd804e035c0af53fb8d2a144c9e353f98fbe138a97fc69125fd39c642286c49bff39c40cb8dfea7ef06440c98ddca7eb015405a53f38d2e439a111c223044a1a329f8c087059e1cba9f7c56701a2130a9f6c10b09854fae044848910014fa616e81c50e554f9e1f88430a7cb01449f1c0fd056602d29f0c6ab0dc54f7e08393dd839603a29edc5350ac54f6608393d7839a03a29eac2e305624f4e10b829ca7a3072c17383cf0765216642c8838a79f1324293508d8bd216a484686c4a79b41ac13c53cba76603a40468388a7931a449e3c84d20e94f16180909aa787196c9e0c70b10814efe98b9074a30f461c29343658c161844232435f86be19bc1b253bd85420a1a9ddc05702a54ee62e9825e822f06ec08b816ca76f0b9c1d94ec784ce3b1a9dad19b0135490e0229242a767023c17680e8a763307c9d7c6110c091cd6270873524054eb608781171b9d1cd639a813aa75711fc05a861909854ea60939080a74f016c01953a5859e08341508288a747123c2dd8428a743073c9cfc12102bd4e760e8837f05da0eca9cdc37f21ad1d3e04c84710e9e066a9ccc38d05020e0a15fc2bf272f03f405a5395a1ba1eca9c9c0af035d4e4693c83daa71f41ec370538d8b0a16929c5c4c70a1a13929c1c4c727054e262a39183270f15c49c2c7ff10c14e0e286918327031394872885ea6ff0c541ed537d86da42929bdc23f06a1055e08d818482a3055c00c8150a6f31a5c4255377899a1e629bac2ed07714dce26684f2a6e31a6498a536f81fe130a9b6c75103354dae34a8832a6d31a549b3c7df09c94d963ef84e8a6c71a5c419536181fe02d29afc32b26bb1e441a0535b899a13d29acd09525d111be8a1846ea6af1c1c41d9324a6ab0ccc1c453538fba20142d1867109c54d4626387dd09c54d3e26684f8a69b020c04382aaa69705f40d653498642199a9a3c41709f54d161238358a6870cac1cb8362a68310742da479f8f3e4374865533f852a0e2299ec53d0a694cee2879329a652139299cc5890c054cde33f86daa66b07e41ea5333871a0e12998c7dd265f151c996c7fb0add4cae0be85348ffb15dc3fe86c6a6531f8c42186c6a64f1fcc87284e4a64b1a8c363532386420f6a990c83b0d8d4c7e41e84e50cda1b1a2c5c58d0b1600ca98ed14308d94c6e2668532a6331a0c29946438c8603a298bd18f078507de0fb81f101d14c5630686daa62705241ab42ab86020aaa988c50f25e14c3e22d8532a61b105c2794529899614a2985c38d07854c2633d8604a60f0a5430253058ea21b5a981c69710960cb48b0837aa6031a9c2f492ff909a1b0a97ec29507054bee196837aa5f30224041846ca5ef1f643498834a5eb144434892f38d424bc642686c6a5df0c541e946ed8dda0e12976c0850106078c0cc52eb892e130407452e9899214a2973c2ed06fe46023a7c7d70e9d4b9603287c9229e4474395800904a54b8e044848b10014b8604580fb01d14b7e02a80b2a513042494452dd87ca4b2296dc1cd0212296296cc19701354b5e16983bf07394b5601e92d381ea480a968c58f0c054b3e16983bf0e5e1eac1ce52cd81e211a4021809ea59700f4964c4292392480a963c04901654b16090815ca58702342ab855301d200840c352c18c3e120a83cc52d20f14afe1df92bd836e01ca95dc1c106ba056a95cc11b038e067c0c252658c1e499295bc185031204a4299476d854208343b65111a222069402882bf057649cc95ac69d0db54ace33c86daa563498c329520b8b2e482a957c5210ac14ab624b8566a55700bc08e811f086217262e485cf0d194aa61738326a54f0fcc1f8868c88f711ec36d51998b7e01e4891d12304a51cfe1ae91990e7e0942917c2bf245d4a9632086f0a547) (q (ReplayFast.packedGroup 6 0x25d409a89f89e1b21bc445813510ed3c0e4c0809912d13c064dd85e513713ae641d88050b453ace3fa85269cfb1adc86f4e6d8c7a391635d86f09c7b17a48c44e23a462111a710c51b0f3137e6336866f281937b60e593b292c71a8c361495b8ce2137c2d34953835606a402880b4929b116c241494b8b0e16ba4a3c099128b20cc3eb847092830cdc0a18356927f450c235493d8c3e02bc16349398816106c0194937803247ba48ec3970785243e048808f24dd23ee1e982f90cb522e634b8f74904f201c413480da6ba2032459d0dd0681222604a808b011e0c5411f82c290d708fc1ac444d87f613da141c091011e49920ccc6bb0c8a1bca0b5c417088d04be8919202812b0254440409782d243f204ac87d012a025c43a88b110e20e640978167011a022c6fe8099095e2222097c399089a22c40b486d10a3204ba0b4c0db01b2024404786810d721adc744412f804e005c0a7889127fa036406b8091011a381429b83bb0af624d204bc095116221f40978399119a22e425780910116023c046893d0132499404b890f1295025e4ab893d01b2035c045802b002e397c7028943084a0eec4b183ff0736391204ac12f03320e6445988fb127a397c4a588cd10d602440458081002e023c014808d24ca255c48e88b9035a0524476824d045e3c447088f7f1ec605a40b58097012a0a0c1428f00923b24f4045808d0132243e0b38dfc91f7024404586110826120a459c12f033221f419889430d2a22cc47d8091011e184430485830b1e424c359895c920b1aec8844901871a1bca47ec8ed026a22e247dc091011a13142648539129522ce0978199119a21f406d80cd1166130a45ac2f9211522ce49e894301b2035c048808b0056005c04792651e0e18344ab84250776258c30383ff0736198c7eb8e4505463fda434c2a71c41066e2c28693212506661cc819b0a7a1fac3a881988fd70244046853683370e6443e819b0ea31adc87e419b8732036c06c80d70776159c0cd444d81b200a412f837b8d7243f20cdd011073622ba0ccc199128e151c4a641998a7e153c4a94133a1fe15c2097c39927fa0244046869110ea39f475c837b1166241445a88fd025e240470285370a72247429e84c50d061a1c353850f1c46212c87387eb20f620ec28386e10d86109c2dd86210bae243a097c8fd10d21a440458081011e02340b386d710961d443f792e9095e23ec04c844d1bf237b40cd8199050a04cc0979255106122d634e8e5f1202059c045808d1bfa026491288fa86f721d473e93fd07323ae449b83310d22022c04688b502ce1b5c1bd8dfd1d661e8c15182a506ee3c84788835d04c23c5245ace6d116924de35486910122023c873883b0d8a24dc93288b6926f1a44425907b0d5217a42f2895a91bf17a48c648b590ea39f41cc8eb9116a1a44048808f126e49944a786d70f223c0c46f869f127e489449c493f928202440479265129e022c015801708ce026471e493790ea39f41cc8eb9116a0244045808d1c3612bc49b80991bfa059c49f8e050a6e50044a24f0ba0f61b8a45ace1b11693c1e30692909e0b0ffc2d14e3d884a0ffc71e482d905a1f8c2714eb991622252758c6150db539f673e8eb91d613c0e11791849d7321c4348808b011a06b409681490dae1e4486588789d6321f49fd888c9d0b1a449784e7d8d2239f474288fd1096397c3f7890102ce465a757d0e71076144483a4e918d22212c3f791969d131824305860d0ca53a163548e818d22439c41d85110d8d39f62898e6f8d22399e873883b12c31a9c363495b9cc60244047895b0b1e182c310864512c20e6c3714e638732036406b83210c1a0f4c94883ba9c5f18d43334e278d8e38969f9883a9c471a4441a4e1f9cea39bc0c98dda87330e648de88749c371aa4707c691262137de1a18df58f2221143634935926a3c2c1b98df69bdf145c2794db790121e326d9c08b011e0c747824da986560d0a469c08b011a06b21ccc399110122c6045808d28250e661b688ab27fa022c047808d06ce22c478783d1079a37d446983991ccd234e34888d31cc650121ccc3671e1e0f441e68df501b202440458081011e00a46d98da9073236dc1538def06ba386a6dbcec906ba3e521ccc25f04d60e626d4c08b011e3f0c1538e22873316e40de8399073636dc7138def1c3e38b46d48063156203d471285d31c5e195c7074db78b720a9c0208ec91b6e3f1c03180ed25ba3f142e98fcf25c639ce38992029c1f122c3198dfb8fee1cba6d9c3671e1e0f441e68df5077a0364048808b011e00a46fd8f651eba3ae47078f691ec206f41cc825f04d6018c0788f6f0b7236cc5588f670ba63dc432b92e322c9396e34886d69bf70244047829f002e00a47574df5853e02440458017011e00a46fd83731c663abc70948b186ce0a7c9fe8091002e023c01488b107a20f344388e5b1bea009c00b814d0116059c1b98e731bba0a8c7484e5b879a0f4443e8027002e0534045808f011a399c0b38e851ce6375c1538e5a9ce7503c736ce5f1121396e72d8e891cfa0d741318e809ccf37e47588f1b1e3a0d741538f1304c63c326fdc29f0122005c04780291beb37ec7578f0291630d9c1b688ab0d2202440478df51162499445b822f1ee9382628b85609beb009c00b8367029a0a7c048808b011e00a404689351c12) (ReplayFast.packedGroup 6 0x1a324b5c13512d5532e6d49395079153260f18132a98f0f248c786c4a677131c99d54c586360b2aa61c0e304094bee97d90ef230953062888e6690b3216436354bf862a0b2a99dc13526754c7e09a931ea97b143c733533b8d4e4ceaa5dc1350bbd506ea0d9074a9731f943c88da8a96f2a1409a8c4aa96b1a4434a8b14a7c3188c9f054b3838e03a2a58d0e710764622a57c6210ccd52b609a8972a9571a5409a94a98f160d1aa53c2430b6d529612185b0a94720ec36154a18bfe1bdaa4fc7e3271539ee09a81e31cf5527621c85daa9371adc37a549983c6301a101c1c704051e763ce86e2a92f19d41a1496392c641d457454958a2626a2922c1e321fd371e2f18dc6a44309149224eb9823248823b5c0870ed538ce2f28eb88b8b1aac2e24e139c66384a9f4c06527d1514607981e6a7df125c9f752c383a64b0a39fc2dd0e7d4aae25192aaa26f03c489b485781ea215a857c08b215d027e30994508083010404f46ff80ca1bfa7b2c1bf1ec94eae07f93aaa7bf0b9c9ef52d9807e4b62429c0f710a5524e243884e90930b6c42443b78d220edaa2bc1d328ad51260e99448a86f00fca1b54918bc64e329dcc2f32771523e1cb90f6a44707649115289839a4a229a2c367268948be07f922e9063018c418548d86660e0a99cc60f267114b60e9852ca0f3074c83c509185d64242a45d08905595226029824ca90f170c37e548582fa14daa41c085010e4beaa40c4a528ff0bbc074536384520fec2c185b2a69b4d8c3bc934ca5f317e41c448d78062097a462c8d7118a4be43eb9362a8fb1a141c1547b845e0ab2a3cc6a725fd51de0be945e927743f486f85d90bae10d413185b2918b183c462861112752316a3b8613118951de0438083045e0ab4a3ac77b25ef1a5c36b48c58c22231246bc8d70c1e238c044808325ee11b2a39c52f0c1551c635686e091af184446b546f8d721b3aa36c6890bb951ae2c4860f0b610d961b286048d93197c9e086c8a24b4494901546986660e12a33c0ff016d495e15087708dfb495c37e42578422095aa32c5e90bce2f0aa31ca1b13de0ffc4fe54618b0e175a41fc037107d14b6094852ca15f01a407c90aea58f03e4963545f899a14d20abc1d302ad517634691b928b7164c019510f8d46443c370545987120eeaa2bc49d0a5e1592a2ac6110b2a11643015453842a097aa28c29505893ae635285851d71513e19590929d733ae43624fc58b863f1238fc71f0f761142271c4c909c55136370907d0d8d43fe87f8576a55f15e4957544b8c6a176aa24c52f030d511e2ba88a6a88b1a4487447b7879215dc3ff87b6a887121c1f28450a883070c0ad543f86020f22a1ec1c1282950ee01c9439836a01ca92fc1b501e6497aa1bc197286d1bfe04382110dfd50de077809ca86b1a0c27a4723807e03bc39154338d0e13e2a18c35d1041497e92f9202813f0a9c04f542f8c2a252aa16c8410d91171631185c4a857188c1cb93e0a2031b148808342a853141477d54278422446a89cc2d72271509642c9188a847186436d54218d5239c46d4541f8042005434f869d02a537d66fa90caa83b19bc1a1541b90761e246d454198b0e16c23e3c0850f8d505e3e78760a82b0b743b345df8f1636a22edc5df0d02176aa09c03722655036332827ca8033f441518fec8e47065c39153fb8d461b829c7c45b0c054d761059108a36b1aec8da52cb8d464bc2227c3e5089d4b2641d926f8f120d022d4c22f0b511c8e04e87230275495e0088005259146f630a85aea0cb100c7dcc7bf0e293ede18e83da9dff1ab48ae4ec5898e138a75bc32b24ad37261ef92ca9b8f20349c64db1a3660c1a2bacdb11b8e15d486f4dc781c203748324db1a37a0db42ba806d1b623ee40358ef901be037443d835d1b8e40f26d8c5751b923edc6d8806b01ba033c1028eb701e6224c286888b00d601bc777806d1d8a1afc07080cf00d201ec2238eff0e36104c2df8815098619542f74fb786da46f26e4d1bd06da14042ba806f01ba01b47db80df10f60d748198dc79cfa0ee26d8c06f00d601a46e48db10a02371a8dec575237a01ac03790212032140476e51bd81c2037436890658d6e159a7dfd0551f7a3edc2dd8fbea0ab419482a85bd20ad41962df85c320c91fe69c787f8a32f21843724575a4de142c07080dd112622b48de887b27f643f434285670aea0e349ae4575912603740679011073621fc1c283d502ca07740ff857502fa1fec44787f1232d4fee43d889324de22b42858883072e4d7687b8861a2d621828ded26f115a1b2c8de5311872e43dc96bc3c125231ee443151bd80da01a41b586cf10ee220c43d832b072e1abc372885d10c61e243dc8341237a0f02937c50b0ea20dac449887724ab1a5c88351ef82fa06a28dec22905f209e28dac06f00da18f42ef516587520f5a8a1c5870bb944ae2ff86010bad448e0db92d6a2130b4488d46fd8dfa094a7fbc6870d16089a7ebc127023a06a27e7c51114e53f1e1058fc585be094a7cac4f302a53dfe2c7860a9eeb039406a82049ee3191c2c785d69ed30fa42324f67822206540b7452d8a5a42027b2c52302e13d860e282e123693d761e683829e430fdc3464f1d8a5e307a12bc2d704ad3c4e092815e9bf737ec31745b58846015c2da4eb3835606bc08d90808f433acc3d04f119346)))) (q (q (ReplayFast.packedGroup 6 0x4bc63538f0b8d264bc230bc6170db51fa626587e90a4d208e7858822a30f0e3435684cb0a9e461c372565b8d264f12b2cc51b1cf958fea4d963f0ac153ce1ff94f2acaf14f48ae5387a70e1b92b2ac057248d594e2869512aca30e349e253f3a7e61ec2b27c36b0da11fe687387b1287d169e1fd85a68ae31fe42b8564da91e43c4aa0564b86023adab24d64310b9591e349915cabfb08bcafe5645825a42eab21c69321cd22ce41a88510fea149c33a88b2a617439c09987b126151ed6180906f0f6a0f02b20c695220d58fe87184a5293558f619382788fd31fa428455f3893a1582a79c50d2be54f3e25394f2a45301bc91444e389c64f3a734c17d1cd14c2e29e930b293558ee0be95e2ac730dac3a85637a54e10c2b1ac1a9035658ce0288152aaab1ee4aaa5631abd614e2b17c68321f941fe83f86c68f6b1c2c3da493b8b0e24eab16c691297958ae0928160ac531aec379562781ca130ab12d0e7265d588e12385b2ac431a44a58561f8602501ab0ec01b005a054a271c7f321ca138ab0dd6012c3301540d65617845255bab0ac2630bb9584e34290fca6eb0e249ba83848cb70c0432d458d80621632b08c2ff05f6032ab07c229247d58361718382ac1724e42d946e7a1ce21743735609825a06a2b03c53d0add58162ee8265088d580e28795b48e931f5c3f040138e92004a84ed09d0d8d58060d481ad01f602d2affc2490b6d57f69038340abf71aa43528b74abf31abc37147638ec60e72afbc32b0d520d82afac5c3221157ce263955a803f023400f95dc8b1b00b426b858cabe357541c155ef8a1a14444ff55ed828213e2af5c49d0acd2c8e2a3853f164557a606780e10985579e28889a0abcb0f5413683d6abc7573c1c295e1839606a2aefc0b5035d57761c28387011e5752aedc08d011e0e1aaecc0cd01ae081478755d7865642eaaeac339067600caae9c3bf1ead5486a9095c8aba30ea41ea55cf835206b407d8204ab9b0c041e055cb85de1bca890c13b2242079aae4c3a90de9163634d83390b1a1a32996c53f265a41a2ae3c5470d5a571638886e09d631a6c75855c38a8e144443093faab830ca41a044eb8d0613ac86f52d7a5ae1b8aa38c84b20f6153ca3855bf8a9e4feaa72c61b29c956f62f394b0ab7753c41cb92d6ab7309942ed55b78c3610744a555b58d52389a98ec099263955ae2c385b2a8bb151ca6a50e98d7651721e4d0e90791528642586ab0c4641ecab447e98fd21fca937d4a12ad5423e180822f1d6d2036847883b0ce649ba2d4c22f0bd242342d4866f8cde2032ad9c19f030d56c602880b0ab5f1074ad6c61b0b5d56ae2a1915cab53078c2b853058d2e4c12ad3c617083a16baad2c31104e942ee34b90baab472e0c5f6839718d55686117956e9d5f1a445958eaf15d1567e2858e84a98f078ca63559d8d120e0a8c5d18b0d8d566e2c6823b0b6156662858da92b2f04b49ad5595899a016c02b84f8ab2742640b29332ab2318541fb558f872e426aac6d0dd2a811c2638486c4ab17144461a558987720e0aac3c3971d6d553e352954eab0b1a5487347c98fee1f22ac1c59b212555e63c89578ab030ffcaad557f8992556a990c32b105e4c82abec3ff26a555ee3538e26aaf319bc1a047df87fe1f7aabbc513170d55d633c867b0bad55ce34286890bad55c62828de6aadf0cacab6c697247d55ae1d49510901720543e444e989d2202aa96c6952a5955a62a386e0aacf06041d891f50a6945fe2c286a522fd559619586b30e0543ce1c690f2aac71444619556186420f4a6dbcdb7068d557e35783970a8e4572aaec2290b6152e6a5c938aa6cf1a549b3555b8d2a4fe2aacc22f25934b2483a5557845e52aaaaac1dd0791474e19191d2aaa7078c4d055518d6e1bc2aa7c5e52319553635b954b8a3a437aa8fc6a52a3d552602980b8aa8f144c71355458c4253c2aa1c22f2a830cac1a0553f87ea3c82a9ec50f09c954ee87e82670ccd54e631085daaa6f4d7c36b54d9825a20d426294d8a9170264a45446f813211baa9ac0530165549e1959526aa670e5c87555319b6e0d12a97c2f9058954b641a878b06861f8ca95c67509cd54a607f80b289d31f8c274552784520d02a92c27f258e0b2aa91c4d5030614d2a90c6851841547e2f286c4aa3b0ffc7195497a92e139aa8dc69726cf131c9b355198a1a31c2a8bcc89072e2e4a6fcc6971bf1545634b81351bf337e4978551387fe3b12a88d47d0de92fbe8348beeaa1f151c8ad550d870607440c352c986564b22a85c5db0d795426865834306562d1aa83c1e3141d5416048907309e613d41f481410065540e356854f22b9540607283b8a3d7024427984f507d247aaa7fc6a31c4d53f608d814ca9f74ae42c054f9872e4efa475c6910d2e23aa996c7f1265953de09690caa9eb00b484054f3896603a28d0d1a10d8d53c635783970dc553be35486c4a9db00bc00e8152a9d705d40d550efa1de4962a02c697280953a627394e78fc6202aa6fc6bb0bc10fde1fb94dea9cb10544a554e387f616baa70c1cf0242061aa6fc3e90b5d52861d494a0a83b439c428883b21ba507436254dd8b0a513a0cec1e30339536e982819ca9b31f8c27354d78b0a178c73547df8fbe139aa6ac6ab0c461b82a69c1e30ae50ac613e82b104f5534635c85d6a99f04d44be54cda15a) (q (ReplayFast.packedGroup 6 0x4a72ece5d219539e644588771e1a52e272ed40b2715223e449853f111e037c06e80cf00de01ac1028883076647bc4378f0d03c639e42828e5caec7142c43d8877114e258441d87892ec60dbcaa0822900da01a413d57638a16229c4b0883b100a21dc28f887b0d6a4bd4baf976b2ec55d7e449896110861ffcbaf856eaed7142c037806d082e5dac44b85830b0a177444e5763899a511c43b869d25ea008400a976309f221fc0a683a90db65a8c2f986f2aed71a741fd8417112e168caac85e910e6508c45154bd81da4b7230ac6610c2937d643b88a710fe1a5c28886a71bea04b49ad94bd11155d8e28586bf1bea147c096934ea24b03cc41880392249511ebb19446aed3163c98357678042005428d8152aeab5d542ba5447915a224c2a39446a033408428090188ddb1a14341817d0dda4caabb2c06f00d6405c2828edaaec759f4449553980da01bca9c57578ee65d7297ac89325ea5d5abb0c1351b515d7e29f888eaebb0cb41bb5757aeae229abadd16724055d660b2917aaeaf224c2ba86b72eab151c456575381c2033c3cc84c28c2b01a4190806d04f2005401193492e92185412657518a1639ba8c5c88b0a26462aba7c13521755d369e086c4a4c71ae4931574b86620e3c1b057498c320c7433357478d3a1a342768356ae8b4d4441d544b80de01b4a25574380de01b42ed5741a60e0a54ace53078c264c1ab83c60d2e0d4b0605792c0a94f1874a5353418c364d02857c1d9215d01060788040929b18444a652d981de4b62a27c697289d44ee031913aa59f06dc967493b8d7224eab9fc7650e32480c0028252a6cb1a549b2430d86360c34074573d84865062b9dc5170b015ce635d86510de55cde30a97359cda2412b99c5af2b3624e2b98c6210cb15cbe0849174a62f07ecb964643a62e1b121e2c301078919063208642a7b30ba49ec572d875a0eac074572b8a8643daa62c0a32989120e045809109055ca604680910a715c9e22d8538ad83023404580cd01ae5b02b92c6830d0a04aa00fc0d701b20ee400f40f981f202d2b91d12d0e295c862b48580ae3f1744346571d83f206bab8dc39321355c661c989acadaf5754b6b5717820a09f2b6bd6d70065530e06994c2ae2b071c8405713835e06ac08d93baae2301640a956edadda3022b87c1cb034d5c3601981792bb9390e7c18e43054a3f52b85c2a107815c2620884cf09f15c1e31a8604ae0b023404783889ec718542d848699f8221a47b154f5a9ea0a72b79cfd31fe20a8c7204fc9a10206aa7bbc0912de53dae0ec83849c2b38547e48e35054a3dda70ace1505420a9c7144e159c2a0a8c7b54a8f872e0e4c5475703871e2ba21e4c69107915af60bd96bcae03159c29b56ff85c60ba430256fd85c60a72b7dcf811c820a9c7f856f980b616bab7bc33306a55bd60e89080ade70fa401955918b12185430286090c72564423256f1863a0b2a1fac3f508c95b462a7854718ad1b9637290f72da15a260689688a96b1a5ca5a48219eb2372c8038efb10423eeab77c1730352072409553438d5e4d0ab76cbd3071e2e82b75c39307855ba626584c7186146b6aa091ad26855b9e0bb8534adaf0504af1c1792bc52d365a696d6adcb00e490156e39fe23e041508fd2adc3182431d829cadbf04fc01956dd866a0cdc019521780aa485ab6dd063207e1b7c82f507f8d4641faa26c6a328995b66179825eadaf2eac1cd8b5cadab05ec29c56d382920d62b58d6b113c91e768398033028213d21bcc3930f3a0de2b68c6ab17315b3e8078ff1077e3d22b66c38f13a95b2e2a3854f14055b2629f8a0cad8f1af43464ba5974a0e6c5a84b4d872e0e4c5a656c58f2e217ab61c11d023e1a32b60c205034d529630994a4ad7f0e4c9f04eb383ee03a40518eb2ad7b135429a4aeb95b60e6c57556bba2de1d4ab5cc69b2d6949ee1d2927aad6f05d41c356b58c261b6ab59c0a306360b1ab58c50f13b15abe00a802500d201bc2128446a9631a4ca5856ad8bd20e5c1db5691804e5a42b55c50f130d5aa623a86daad4f41eca7856a58d1613ca59ac5e50bd22cd2b51c17d0a715a8634184f2ad3f07c40cf9374ad3b04b4a54569b9db640842829016ad33034c06883b8ad2f0d9c991565d85ce0ee297fc85125fe201cb2e5695acd20d42b49c39707815a4600b815311a55a3e56b8c09278a3242284c6ad0a121b82b46c36907a95a2e35c954aad1303542b45687872e1c4638893e0ad0b0e5c9e25683876205d41c255cb875e572c1c144b7896e12a407456818d224b2e9658a1eacff1a449658b328cdf0cac33795b4acfb1a44a6053c78a224f1ab3dc12d2bad59e62a186af291e0e5c42e915d0fe219a42935677a7320f02b22c693026519be285964509e9169633785a4a8b71644a2d567582fa0e12b39c50f13ed59c626495938a9e564a87dc40d09f1142687d8508acdf19d42935593907620e43f8907b2b26149a42cc6a310b150b6a1685a4acdb1a4c11788512cd7201c86e8347068204b433985a709f157f619595fcacd308e41228032accf10bc2ee5665973e568456a566387720bd417885daacc31f8c421896090330cac3578818aaf71a4ca9b53c78d224f1cabd8ae2acbf1aa446fc69311bd39b631e8e6d24f2199ab2ec66b0b4950b6404942ca6431aa4990560982ca5822154c2810551) (ReplayFast.packedGroup 6 0x58e44db89a129b255029a9c7d5141e27ac87489f707fe24ec50985e926021a9c9a994a2a603142c2878e7d142943a649d8a130faa283c35d90e90d0e133498089a1280e191430986f30de2262c1c681d9045e158424e860b21ae0ea44ee964b136d501e87484cd0d0e501a980d0e9099a1a1c44a88932602052ca039072a85b0a441c454078d76191437986f103b21584250849d0bc208743055301899a1a2c343835706a6191435d86f30de2076413191df0ac143a636c893b14261f5450786bb112a224c9809213142a17a42048419280e2684b6e868d21d2160c0a1894109ea08a4285942ca80f0fec2d49406aad719142eb54d9845e501e309898aa60313cc28d87d5127613cc2858a13141e1a4c9808a14a21703d48d74c2580a202e249dc60d11262254b9a47d5a9ca161c44a889312761f544d096232fc6582a3eac587112622543ea8a15184a26da49dc587112622543ea8a150d7626dc49d836713423096612960313ed309620b85b3045208ec12492c920e6142c612493b942a1a441b7869b112a224cb11824707f6106c20584172dba27dc34694d906ad1f563ea8893112a5cdc509893b242618844fb8695280d1f564f58893112a5cdc50985872fc2277435d86cf294a28544c597bb2216280c4d089b70d520cac3ea883b0d8e142c28789f7082e133461247d58f121f541a08229054e55ac1fd8470a9df2134a7757e38836102cb6e57bb8b0e5f8c1fd97baafc7224c44a97371426161cbf089dd0d761b3c50a97e32f76105c4fb57e38a1e55faa77d4ef136d5f8618094a513154f6625293d8afbf1914aa857dd88b65212bedc36f04ed5f66252849d25a13dae0e98f6aafaf1aec32285d89fef1a1c34185d90bea3fda6d6c0611b593e6e16d82d7059e3e6a6d6c06300ce36b2beac38906960cec0a957d3877e0b4c8a651b3a36646ba53bc5e914ed5f46aa8927921c55f3e2a193faa1a31a9c29f90d0a243043c0da912081f3012407c57cd80a64d82be5c05909e50dd61cd833106e95cf630e973caf7f184c14a838707061a2409394490c115c1e34a869713393c262c797069bfb5efc7848dfc8c37186c2db57c988ee01449b057c78236047c29a57c58c6a4b42be1c08f05de5cbabe0c51325915efe0cb8dfcaf7b456451557bb8c1e16ba5d4cc0517520e6c5ac5487891e521a832c03d07c211a483297b981da480a3cdd06d071e1e6abdbd72d0de94a46948891caf6b04242c04e078a32437a6fece07032237f2ba6c65715a53c260ca8f0892af5d3432f48ed92ae233411788ecaf670d3c1ed478383d21d643c157b1805a0532bd7c03701355eb630786daaf570bd4a2c422384460a72bd4c1d106fe4adabd3c03724bd5e962908186af47088c86b51b3a3660c12bd0c5bf0df95e7e1f2848708515e7604c8990af370cc41bb579983a60612bcbc1d722915e563c28852af27016c01984112ee546ee6ec8dd32376375abc8cddd1b9a373c6ea873d1bad5e3e7d0835d20155e36309924aaf1726842a389aaaf1307241025787ab9e07240d457858096054abc1c10104095e066368c3d0a263202bbfc49b07de10c2972c5bd1f8e1da440b85ea80174b94214800b0022446a97bc79125ed5df64f38a1703c625f23e4c7c90c5d1c0e3078702aef71864162480d8aa614d22d2c80d0cd61692406c80d0d8948b6352922caef303d46d89202aeef0bcca295661acc23b12990c69726415dd6263869726421674964577380b60932bb8c5db087609f2b05c24706a14bfe2f4869325fd442e8858247066e0cd4b05576f893a1192bb6c14926b55dae4c58513130d5aaeb558990aecf184492548fb8c464e348ac8805071a209447d48278cb2209c2d1576597820e6c5c35763ac8620eabafc58f0bb15d5e83984f2aea70a0492c5745862a027aba1c4630a655c8e1c383d7038e5cba8acd3e122b25242b03c5d3088d4ec618e83d6a6df016c7bb530b88ee4dba95ece7d0a164c2a3a4c50d08d61d2476251ad8a1e5d14992518b8d5e46b289fc5231e2940662e185bd20353be61c2867f24493bb60e3808d021244fa73cc03902220644079816f2e46480a73bc10500d2076452c4e5d87de4ec42c784309beb023c17580e89b5f04440d9816e844b0a741128602911f15b40dc945090db0484a24473580721cd2432c0ff092611dc059801d08c9216e32297428e07162430246158c6e199a109d7570f6104de31b86048027511c0098e7d1126084c009944725ea04dc453896110861ffc30a975f1bea581cae44615912621ec453821310ee0cac00986b501c20374067806f040a0dbc4418f492eca40640f185611bee21bc6fa812d23dd15267d2835d201d084e28888a6826f511c43d806b00263b6c1b7806d1d8601a46d7806f1dda21dc19592f511263bec09b86f51df20e341e585491daa39dc436885a826f01a4009887b00d63b6c1b783bd1b5e33dc43b832b0d6a224c07080dd0042005429e85610426054c4538e651cee222c8c58137026a4af2109c4cd2ea6185436d401390f6511cbb192f50aea14f437a838d112614fc2a4850b0d6a017c43b88650d2e0cacbb3851b1116131c44795c910fe39e40c78e5d026204dc00983412ab6424c1fd82290b06167c2d988968027131c19586970d6a1e1c3c7879322c21c0c3f183612eba3b14109816f07c6))) (q (ReplayFast.packedGroup 6 0x8546e98029004661a42e9985b30863782c34c03130c6619e6f085050a02379c6f2984983b26122c32c5d330c7128c2185861859a01b404b98610b7241ac12f8dd7005a0b3c6ec91731b9a141408592771bcd618605e92dd30bf00ecc28585d820e4792405cddf07be202ab8cd8132e316036179980cb02709ac6ed5719ae3211146f257199bd210ec6f09813012e0404034985d01c61404b8c585d89324b6c8f28dcd09fe379ac09c4411bd237546f5985d3072604ac2ecde90cae60fac09cdd330264b92915c0970b7e16f46f0922b1bd5442604382112211616ec2d81051b4d616e075803b24061c4c8b7810b274a3762c2cc56b03d5486e1e59222850f0b3c15091b324360a1ac2bc0eb30ab0414c29c07b1b4d494e0ec86ef0bfe494ac28cddb04c6374ac27d8391ba5040e034810301d161360db82d31001612e04382d90e55471616882d71bb247146eb584989321bbc2bc8566a74f46e49d3539f836206d40d98dcd273e373ac23c429308b16fc6f44bc9838606fc5e48dccb08749dcab8584187a2376ac1fcdd9307b09cc6ed430785420c1a405c5bb30264e8c40585eaa84f021ca13583b9bae4e746e7516d85be521a881d2771cef025c6f44817871a195c2de809705a2499c31684910dba379c0ec8817000a08446eb82ed1cee369c901871b0f0a45b41dc48178cae16f41688cb304a61da440b91030bdd5b2e2de812f2d9560e61388ddaae3345246e6412f8002002409747678ece3732935d26b04a5387e1318dda9bfb06c48a44bc9a742373a5d4c0970cae3764173882a8f3f1e7cbae47838ee20efc0db8782974f25bc4b9851312f52d5e5f8851317b92d266fe8e1e968f2ea45e7838f17352aa65ca8bff071e2f22551caa316ae0e6c5d34aa3872e0e4c5a34aa197520e5c1c98b48951f2a8c5478aa1071e2aa2b66cce52d9a279ab76d45304fd3396b8c89c0969b2d34b764cb799ca0a9465b583781e60792c1ad76b132160ce78089bea99f533c5005831930e259409a897e91af174c25182f311ae10c2c17cd2d19ca1404694582d87be4e8ac15c557254960a66d28d8f0b863502c13c05b0849207e076881e88f3015434d869d08f1055602c815488f30fa423c51e38d361a7400d91e2ad970b7c3934d4399e65b2c6c54d3d9a7a16f42df8d909a7b350c2dd8d3cb04b0604a3458238d725d7e31a975eb0430e240e88382ae335c644d754cfa99e26aa993c4c9264e14922b2c5651efe03a25f2c12703092eee5bd8bbb071e2f92bddc60d2dfe18ec33345759cfa3c1c31b97bb2aa214f42bc8574aa5704d4a9590bab03f0c8413f581d8292234ac0dc7b9232554f63488132a7ef02440479260914b131ca9e48a18122023c046838b0d1614e244dc08b011e4fda04bc8a5012e023c141889b1e12179445053478a2e4d1ac0cc6a32219605e04797052bb60ea43448f091d11605628b84f4914b025c141889b0bd22292b80c0d901ae0eec49a5291a522523aa36d35501293dfe06d80d701220234b80490f87fe4d92444c613121d1f969aa8888812f1f9404b88aa9bff0dac1bd488d8122023c7bf4885806e17c4bdc88170e3911c604c84708fcb22ac3f28f0f110a22340b490de911b035c066851d04091f9644280d7019a07f43f2488581b2035c047808d0d9e24d434286b728b11f9600b8027029a1f94a07851b11091f9600b8027029a1f94442ce7d01b2035c045808d10e222bc9be887d077222141cb8dfe8fcb21e428d851d111a22549c587e50f2236a443e54018d2e426a977d4011c7d24d61cc92ee924f036406b80950765242e342946c916f022c04681a7121622dc49a8926812f0dac04b58139ba616846ef4e8981b60364048808f1d1155ae0c981e6a5df576c97780948733023c046838707314d56047808d26a950ce35d93418b1e55aa20ec41d28664d02bccc5392f3214caaeec03303065772c08c295013e0b2407e80b2a17b42f4a484969932a26cc09a8968b01f1154301580d89464792c05c69b0d3e602659a8b2d0bce2cbac03c52f215160168e085d89ce31aa4738954083db480c8b381ecb0071f54508580183f21602bffc20b05a2094a8e4d1c900f111e623c8424affb111c96fc0ff08fa4b7abfdc4331b092cc634d86990d3e2cc409a8a7aaff3161473546438d52190abf9c69b0d321a74bf455638d36558cbf984bb2fdb5fb4bfbca192feb179c50d57f38a265fbc2f28a0eaac71a6c34e97e10976562c2f29562afe326a41178a1cafdf144c50857ed8bd25fae2f28a20afd33104bf3cc4b0bc6311abf2c5e314392ee61c78bb8afc31a6c34e97e12fc7179c2f48c3cafc31a6c34e8943987e179462248fd825a1a6434e869f11a623f44a157dfae521582b65c50109fe3632b64d6cb2d92285a3b1c2dd06ba1d8c12a57d78d5e0e6c88657d18c26163c30257bb8c1a18dcbe88666ae6f0d9cab0552f839a071ca9054ef8b1e43a6322860492770e3c83683c1050254ba3eac7d5141e24ec50990e929de2852925c693231943a6874924aae6b51bc35d858f0c8a5f7cbeb86f304ba4a1ab25d6c300655366322858f29b153be2f4869329dd580e17c8276a9b31aec2ec540787520f4a9a9c53902ae14ca874c61121d124061e0862112014c0611785a4a1d31f5450789eb21d227dc1ff9353142a4c0476287e50f22) (q (ReplayFast.packedGroup 6 0x16e4128971f1b9a0084005835d227237749d98dd685175c7c6e68021004e002c145439d805e48c2145d279021637748e0835d1ba9094624a87a7218a1c6421d8da704a237541458dd9245601ea145c00b073a0b943e5828a84a310ec6d387a7218a1c643a0911d000e1ea41288dd9017e0e72128c00704a2480a3d4d2d304a3001412847a7ae3e3734017800b196a1e9c6ee87a9018e06d40dd8dd11b9e049c09484310b92042472ed85f1bd51ea6b8f8dcd021a056a3d3d71f1b9a04340e0815a873b5c7c6e6810d073a0ba417282e705c637ac6ea8ddd1bae37a42de8257223a1d0495d439dae3e3734003810d0042009c00580e9020603ac0838da71ba206d40ad913b218a000438c920281970e746ec80cb0edf61bc6ea428ba29e37aa065d71f1b9a07040438063000e0d7414584850942128c0658de71bd61ea47b0439dae3e37340e0808700c6001c0178e5d1b9e1dbc6f197911baa0d749f892390f4e1cac1ce83a3224612241de86dd1ba2379c944817b213d4fc624284a109464fc46f398711bd55e4672e8dcf0252049c0168cb50b965e44073825eb0e31eac7b05791996a39746e781270252172cc39476f9cba373c0948127005e32d424d876f1baa172c218476f89360a2eb8f8dcd000e00bc108835d24721dbc1455239a2d248e412b4e5dae3e37340e0838d050204340b2987d02e21484bc8808705023974b8f8dcd0382018c003872b0e2e376c135826330e2369a72ec02f090a39742e984309cbb12146f5848b1cba378ac3ec7470e2e10ecc29587b8e8e45a4108987786ba0942c39c02f086161ae91585c326ba613ab65d6cb1bd1617e3d68de8909f121425184a5093e37846f38de30a46213ac23c021004e002c0759174b07b16f46f4571f80164522929cda70e0216ec6f445cb8b9a17543464007805a32d416680070b9637ac12f92531b9a048c09282d6a4a70b342e58deb005a001c12f86470c8a494c6f093e9801614146f385010ace15e46f25253800e453c2e58deaa29f00bcc3245cb8b96001a7b2c021004e04148ec45cb85aa61e216bc5cb2e3d001e6ea82d71bae0b746ee93e906fe453c16f8deb0016001c6f3874b8dde494c26a8568800f375416b8dd705be37ac2ff8de305ba37749f4837f1b9e0dc41688dd90016009c166914f0206369c01093df1ba2032408685231eca1d1c3a587170fa6114c003873ea7d337541688dd90016009c166914f05ba377401080e905ae375c01690d706360eca8a7cdd505ba3774166800b27d20eec16f8deb093e378c2518de107ca12946f382d71bae0b746ee80c9021a0dc41bf8dcf1eca1d1c8a79846a7d30b7c3258deaa38b0b7c6f5800b093247129d6c6f10d02180a3e5c48f091637846f1809110551da617491748e7f03cc901454d8ed244bc3e587130852001c03c406585b60a22005c00b1bb20194c1e8da6801737a40328da72e3237442a68dd503620b4407b8445087637946f085bf001612346f381d70a023732032cde90a9a375403280f31ba207240e381cb1b9a373c6ee835d30ee1cfc86280050e3201e2032d3ad0a9a37540d880651bc216fc00582dd30fa3772032c0651bc602242a68dd530d6379c9d684391bca01ec38b93e91bba075427f8dcc80cb15346ea93ad036210cc6ef803d2d9637ac03282d70bfe375a032c54d1baa01940d89133010a373c0e781d130bd5b2e16f96cab0d3163c2ff85d8a75b61a46f580bf30d6379c2468de1275a48eac35c54d1baa06c40eb81d91b9a50546ee5869817e03242a68dd5036212446f381d703b2617e3b38ddca75b44bc064854d1baa4eb42dc913904aa375cc2f8dcd06ba37740ec8de709fe61a2c2fc1d71bce1224c21c5ff1bc54eb605f854d1baa06c4c218ddd275a379c0eb94151b99610e0ec8de7275b1224bbf8de28a9b61e42a6922b81ee03d46e897191b4d1536c3581b11bb609ac1318da71bd2374c030987b30be1c6c6f38785275a377416993eb1bc615346e681c91ba20efc92b986d1bae17fc6f5454d9bb609ac9d68ddd05a6369cc3d871b0f0a37a4c2f8de70e2e01841318dd330d61d0c39d922b30e637ac6e8854d060a14141508de1210a375a9d6c1d530fa37346f0922b1bd6610c9dc454d836207240e381cb30ee37346e793ad1bba0e541c7808502e21534395587d83aa0764ab88dccb0d71c4cc3d986ab0db0b54c36587bb0f203d403d58778392071cc3b8dccb0bf07640e698731ba148aec2f81cb24563742c35d8131b4d617ec09985f010a373c0e3986b1ba1617e6d38ddd05c261ac6e881c7039a373c6f3849130f600ec6e9826130be03d46ec587b839a379c24882e100c606c489980f530f361bc6ec586bb0e637a2915d81303b2379c24881d11b9e06c46d380f330d648aac39d86f30e561de8988dceb0e761cc6f598759bb246ce6d38ddd077e0b4c0798e1f1ba600ec8d982a11bae42148358de10b7217fc96e8de2b0e7369c0798ddd30de376432b88530f02387c38b9871a35e374ac37c2671bb561b632b8308b0bf02140d8985f228948ae282922b1bc161ae1708ddd03aa07646e68de70a0a13fc6f0986988723792915c085228a13fc01e8de5086a377a739c801000a39ca3d6c06f012e03a49d982cd05e20b9c6eb8dd51bb2084491582530ed21eb4933585b8a560d92c21c21d1bae) (ReplayFast.packedGroup 6 0x50c46ee807b24461c641de875903d615ac06540279ba2369c6ec81271baa46cc6e88da7024e3754242800b004e1bbc2b3800b0af24bac6f2925d0ba614046f04127804e02fc06380c9001650c46ee9223077a032c2b592eb03d649743ac85b92e7d032e37784850acd009e17982f51baa50c46ee4007996a00bc0658de104a2373c0938129000e1214247848d090e37ac6f38de30a5e11942fd868d0dd212bca2b40078e6237541d08de701963784b8f8dcd001614046f2800724561d2c6ec80e70af20a2c17482e30ac237ac6eb85c304ae505c3d5400781963784b8f8dcd0a0237941d08de704a2373c0108027000e06d40e08dd11bba4b6c2bd80d301ce47f485483ab02f6080a003c7311baa032c6f087611bba001c17382ed05ea37646eb8deb010e0844afa4007800e0e743d48dea800f1cc46ea87611bba032c6f098450e6237541288dcf2e3e37340318007005a509c88d8dd704160dfc9cd939d1ba64f5414f83bd222e37623b0c0cb1bc25c7c6e687311baa0d743b08deb073a61140038731219a37523b0c7610e6237540658de1000e170c86687a9819637843988dd50b8618841d08de704a2373c01080270016021c044889f1bae378c24e852f01d25a2430094de8ec31cc46ea83a11bce09446e780cb1bc2002c0738761010e02246eb8de305de14bc6f585690c02170ca6f889e8ec31cc46ea971f1b9a018c003872b22d21d846f582ef2232375a3b0c0cb1bc2001c2e182548e630e846f3876105d6375c043800705ca3764915971f1b9a018c1788ddd03821cc43e987ab10021d4c073800b0f5237441df81c130b215823d5c2511b9e032c6f085210a5e524c6f147a98ec20bac6eb8087000e0b946ec922b2e3e373403182f11bba070439887d301ce0e846f382511b9e032c6f085011bca15ec3d390a91bc61484a4947a7893a601a3b0c3a11bce1d2c1288dcf01963784b8f8dcd00c6001c010802700164b6c24b8dd101d206d42808de50af215842978de30112200438998548e970084013800b01d62962319c5b904bd0e7604380893086375a128c251073a37ac010802700160ba4319810b01d11c9e90d8ddc8c670e746f5971f1b9a032c3198de084a30e746f5971f1b9a032c6f082510c671294ab843a181963784b8f85051b9909460658de12e3e37340058165073a37ac6ec8727074209446ea835d1bba55c40138021005e006437783bb2baa1d2c1c443a19bb20e846ee839d1bd65c7c6e680cb30cd0e86393922b073a37ac1288dd52e3e37340dd80850196378403180070042009c00587610e521cbc31987cf0f5614142808dd71bce379442780e90bfe378c1f284530a425a242b086dd0af60e841df8dd08ec35c7c6e68021004e002c24280e9020a04246d394311ba11c9e915839d1bd609446ea971f1b9a06ec0658de1000e043400580e705ea0bbc6ee8dd706ba0dccc3d863302e212342908de70c9a15a21cec2511baa5c7c6e681bb0196378400385c3091e0e743b08dd924561c9c1ae87a91bb91d861ce80e7019637841288dd52e3e37340dd810d00160b8c1738dd71bba0dcc1ae85050a0221246f38de50ec244b49578170873b0e740658de1091e09446ea971f1b9a06ec0428063000e1cbc88e87a71bb261ac7e28e731b4d1e9eb8f8dcd04a237546ed80cb1bc2123c0dd8007010a018c397911d0b8609b47e38dd28e4f032c6f0848f2e3e37340dd8007010a09446ea85c321990e760658de12e3e37340108027001603ac07484972ae109460168251073a48ac6ec870185ca097a1cec251073a5c7c6e681bb010a032c6f080070e0237ac6ed826b24a51c06128802d2db10e760658de1005a123cb6c8dea84a30594b8f80cb04a205941ce82f10e025c7c6e681bb010a032c6f08063000e0084013800b093203a4c2a8713100212349f486ef1bcd1c06065971f308e0942319c0cb1bc25c7c6e680850376043400385011bca14146f380630e5e1eac394912d25020dcc90a818f259e0ef48ff8dd0873b0594065971f0042009c005825105e60e7424280e90212042c08298751ba10e76b8f80cb02ca094417998470b725c7c6e681bb010a032c6f080071bb609ac3808da684a35c94ab985d70d0e04aa065d71f1b9a018c0038cb504a20e742dc80cb0e4e37542e98deb1bd21e9c6e78085037637d439787850fee2ea46ee986f1bb2195cc3683970c652ea6b8f8dcd00c6032c65a839d0e4e37543d38dcf0376001c0428df50e5e1fdc6f485d31bd616e40058ba90c5d37d61ce87271baa09740108027001603ac8ec47a7824e04a42e547278f4e369c1ce85b904a25c7c6e6835d0e4e37746ed80bb036a06ec6e88dcf079a4e743e5cdd7227244bc91d4727804e5c7c6e6825106ba3774003839d0b72032c3d4800b0e4e20ac6ec47278f4e369c065839d0b72001c915812f0e4d1ea617382ed1bb2375c91594268f4f0944b8f8dcd0f4e002c1ce80cb2e3e3734b8c8dd1036a3d942dc82e704ba0bb46ec8dd51bae48ac88447a79bba0d743a0d8131ba9032e065843b1b4d032e06580bf00f5032e242971f1b9a0e74128800b087237946f484ff1bce0a2c6ec80cb097a15842b3935b1cfa57bc3ea40cb8e361e14389912f017e12141ce82510042009c00580e90e8237542e982f11bea37ac6ee8dd730da0e3c0654741873a))))) (q (q (q (ReplayFast.packedGroup 6 0xb546f582d1210a3752000c003021200041058dd1004e378410898510416369c0978dd9000603ac069800b235e1c4c38d916f0f0a06ec6eb9257000e37720ddc71b0f0a1c4c3e6812f1bb200040138de1000603ac83590850b7237ac6f4865730da214c1de8ddd2d321b74316412f8216000a013d71f1b9a000c105848f091a04246f580271bcd049e1998356800f0834143400180025c7c6e6800301d6082c6d380611966001c1de812f0e261c6409387591ba206d4c1b8801010a4db2093c3cd1bb5001e000971f1b9a000c0938007036a06ea097d8570005001e0038002824f021c042983a800f03ac1058da700c24942000d71f1b9a000c075820b1b4e37740e0812730f2000c075820b1b4e5c7c6e68ddd0382049cb8f8dcd1bba07041058da700c2000c075800110021c4c0978ddf038600d401d8dd3042a000c06980cf019a082c6d3800704be16e40198f7707ce378c5588de083875c7c6e68ddd0382082c6d38061000603ac0009132825f082c6d3803d038500066ee971f1b9a0004004812f1ba6070c389912f30ee387c6ea41c3800603ac10592031b4d04be0018ddd025e06ee0848dd0825f082c6d380851b9e02246f180012e3e37340e0800301d6001c00583bf257e46bc0c787130e320614a2487a50eb20dc46f381eb0a8e0e7a03bc57b0f4d000e03b8de1000604bc2508bc91bcd04be03b8de100065c7c6e681c11bba095c00581bb1b9e023403781c31bce49dc72e40038dd2375c047825700ee37840378003060e3754168820b1b4e48ac030800b05161cac0448de3093603a41778deb0dfa16e409746fd860e3754c1e889e8dd3095c00183071baa0b441058da724560184043872b0517082c6d3828b0005095e03b8de100de000c1838dd505a2082c6d3922b00161214b8f82571bba4ecc6eb86e91bd610cc6ef803d24061c4c6f4912f0b7a44e2374c6e91bce000c1838dd505a248ac1058da72e3e095c6ee80771bc201bc88146e980060c1c6ea82d12456082c6d3971f04ae377403b8de100de002c24884891bd6378c17a914080ef001c00586e9018e057c03b46e98416369c001922b060e375416886e880ef000c1838dd505a2082c6d3922b1b9a01dc2dc87271bd61bf4558848d1bc6379c013857d0a021e9c6f281ad24011c9e1058da700060c1c6ea82d12456521a03bc003060e3754168820b1b4e48ac03087271bd6170c247889f00ed1c9e00183071baa0b441058da7245637a42df8ab11bc617fc3e546e9b08a1bf2228c71322de4e92183c30705d6375c1798deb000648ac6f486571c3e1db46e9430780da002c8a08de308a20c1c6f0445180da002c24a8450860f01b400583071bce125c228ce7701d10e762338450860f01b46f480030416369c005809701d212646f585bb05aa2f24558415b859e0c1a001cdd91bd21dbc0018097001616f42df8deb1bc20ba491440038416369c001806b00da01bc6e6815b1baa3784374890d06ba37746ed826d1ba600ec9018713073a1c9c6f546e99bb6000c374806f00da176c6f0806b1b9a1c9e90d95708dd3082c6d3806d1baa01ac0ad8ddd05ba095a001c76f0e4e37ac04b820b00161cc48e180e91bae000c89c912f0e261ba2398c2df012e082c6d3800b01ce121439886fd10563782398c20b1b4e5c7c0ad4727812e002c06546e98416614a1d0c2d50e55082ec1f98391bd21ba46f5809700d2041400583a1092a03a46e987411bd2195c166922b2e3237442de820b04a6433c8b482a10f02375c42982ed1bb91ba66f4809700d2041400583a1092a03a491582f92e32374417782f51bba0efcc1c91ba874304146f480972e323744034800b1bc20e843748deb093203a417982ef05ea37546eb8ddd227245a43c09257309d1ba66f08de90cae60e4220880a874304146f4809700d2002c2df85bb1baa37ac1799174873b44bc3e28fc500224e8a145d22b23e1095e6e681c10ecd056e6e68097245637640058071000620ac6f080f31ba203ac0ad929d2ae1056e9158dd901e661046e840039b4e5c7c6e6922b1bb20b946ea82e71bba0d741748deb0b7a0b8c6eb9139225e1c4c3b290c50176056c001807884a3184c16542119bd2025c2198ddf1b4e01840378007001637548e282111bc609446f580cb1bb24b54389912f04ae37741458dd12f86375c88c835d02ba3732145d22b000e002c0db815f0ecd095e0058de9012e01bc0658dd92456125417a972f01d24f3c8418dd1097e09546f386ef27dd09560dc93ea84a308446f1806f1baa369c2198ddf1bd2025c24a800b0916094407480eb02125b2c9cf8dd084a337a46ea85bd0916369c01e800b01a61eb46ee82571bae0b8c6ec922b2d9607046fe8dcc842301bc6ea91c51b4e10cc6ef803d1bd208446f585bd04a209546ec82e31bae095e89c912f250509566f48dd50b7a369c91592d50cae1c4c38d912f0f9a1e1489c825530da375c1768ddd072e18b2128c4331bbe00f46f48097092a01bc00580e9105603ac0848dd92406374432b87130e361f343c2881710a63772108c3ef00de37a404b84331bbe369c00580cb1bb24b54389912f0bfe375c89c85b930c5080ec3282788197042c3b440279ba2369c01380cb1bb2376c39380bf018e01b4093d4151ba9009e73b800b004e0ba48eb40cb817e031c005806d1baa) (ReplayFast.packedGroup 6 0x45eaa09c38f2f35502e1c9838f14ad304660e8a69263e3042a01cb25147a078c57b53fb85ba0b647cb53f198f2526454253eb83225baa1a2d40b06892aa653c8b2f187e54546424aa395462aa29f4c3932eb94f7635686b5174131aeb688c6aa51f06cc94751238b1e448a8e0c109238139e60d98e789baf00f46eb53d785ba61da9e1c6ad2ad14e7e0da9836a53b073494e4e6d9cda2412227c487089d37860348de081d7042c07553918392457a9c7d7e12fe54e2601b97b8a617124c9854daf832236ba09bc60d026d007e015801ea6db1864b7840fb834a03ea672c19f19c94876307921ca1331834be2418d839e0632416c69510591b9684c86e4a36b1834b7050718d2e41c240cc697103139b68da8e6ca67b03d496e4eb980323ae200fc017003d4c962ae9566a5d7180c30484a328fd4b3eb76827ca55f1a4434b8b208f0314bc3c0528f81de55aa944c14d02a201649b9528385465eba940c05700664eec12684112ead49b60e893b2a4a75d8c36147b783c61eda928c5852ca6178ca738f04a477151c8cb4e219c421a0c36652398f2e0d8290dc547243533ee3118cfaa4670c7c918c1f507b548ae3528e84a453156c95251438d7250641319142a3f307348fc521b83c64a4290ac119024a13d2789cf13225213d28ffd391266942560b39094a3fb4f0c36251f18bd258828ecc623076d4716b8982caa1a71b8c869865ca383126414351bb87fe544ca7385a2a3670bcc13e51ad87fe46b28c3d0cd20d60e0a8bac22f1b8d453e041806101da504a89dd13b01d21574bdb513b8ab64a52896c0992113422415751238c8a4b443058613212144760be9600a23712ec28f51198b1210548de510988b64d4c26a814f00b201444a651038c12180c411c2ef0ca5196641186588dfb188c37e50f5849e580a878c29b044d436e7cb83731f394336178825ea18b16147824e1f9c3e1bd2854d0f506c1427e35490858d2246327e6c3a91c3e57227e3c38d0df116de30785b69f730e6c5534f7b866220ba7b7c69721ce456ca7f87b10ada0f0a7b2c50d27113d8618386872e4d3d4628889609e7b0e4c8c1433da1b60f5a110c221067939de18f83da9ce706d40f348858b42221233bc5850d6219da72ec6bb0aae193c3784e2d882a186a70fc3d507a64f643794e1990ba1dcc3f8966f06ed37f604982a310d137d600d802d029d37ae17892869bd3034c9474de7828a04fca2d4de5869e4eea6f1c97713f604d44d24de1820237b26efc6bb0de9377691986f49bb7168403c8fb90809376624984649baf223c8b3873e8e6b044439a4dd5835601440d44dd380ae014c0d64dd180c20b448994dcf8c324ad26e6c11b030d369e028952899cb046c0e3818681f703ec65cc051016532d6b0983528ae3150c2b84cb38c1a184c1934c7dada231f2613cc27185a50ac5b645558aaa5b9a5e4c611271d2f06018829d05de51525d4c5e9076d2ac679e85a11ea1162e2c585b294b3184c14a82c8909f18dc37948498c1a5f147848c1f2255209eb99959b0b1624e4aff4817aa8243c4a78480b8c6a5da23fbc63b24d91f9e20f84f88fa70c5c13c47cf805e00740a647cbafde562a3d6c091093a4f5a0ddc1bb1c7238641508e2c8f57151c62947a998aa151c63447a78ed2285428689fe8f03074caf9476f83a642023b4c5112ce51d2e18e83d28e8332e4a6d46fd8bc6161441345078d3e1b6a213c41309f50a4635d86850d061bf421385070e4e0a4450187410a1613d43a58149141e59b44d042918522262a3a0c76926490a4637e86830d0a109c28386bb0e4e1d04b8288930a1613cc204841914061e741488389070605948c347698996564a283c50713951d8630986028a0f109c4db86fd0d761a0c283839b2d9243dc42c885d0a161e2427a812d0292432c4d04507936e1bf41cd84270d06141c87b885910ba142c3c484f52eda53dcaf34507936e1bf41cd84270d06141c28584ff09ea5db4af3812d2805141e34186fd0a0e26da3a5c50b2619109e21389f68a0f4c9441d87730e95109e21386830dfa1a144db87610d761c9c28386810c1e538c8d6450798662f04bb2850f264a216441d853d0ee65d6429a44278ec21bf4342842718663144287854f264a21643b49764884f59cc37e932510721f9c83d89b711261a843b784cb0a9e4fec84c85070c420e341cd84270bb6096c4e586810d0a0e14a35860f0c0605e41248f770b5d1dbe41d878928d608a4123954116311db631082810e051da6619967118a11d9e195960f28d51d967dd835d1df51d86b21883b0d4259cc363436386c613fc87b474ba2f60e6c0b2933d10b11d06bb482950c420e0c1c6907e8e6313d421f84f88e4f4cacb518f6b2bd51bf635d8a168dd34524b92462d83b2159a1d0c613052a18221cfc14b2b2a049a183c45b2531092e125814b06ad0a2e0e394f52dee046cad9428785ea4f7212bc06908861e72108c0f70741082e67296cd072e0e6c4e141c3832e5f4a0ddc1bb1f9a0a947bd41bb854e0a8c7b7412f83a25c3a075c2e90cc60c9a013c653093e1822005c477016d001e22a80038c224b42000c001000637540038ddd05a661e2003c0031baa61bc0018dd50416369c0008dd905aa0b3c0038deb1bae37846f4906b30c217448958de28007000400180cf2389001e00082cf1bae)) (q (ReplayFast.packedGroup 6 0x23c445648ff848e51aa478c0df01ba0ee4036806f0bb61884441944d0ed641fc29e83930a9e23c447f948d0bfe14ca822d0451139512e30992b4a5eb4114a25889ca08b521c82284bb25e94116b388897290e39f406f80dd077216e407086531106228c456887b0bc6188c1cb9044a90f521c4535671a90e229cb3888a300d201bc2238415019e0384261954b0d0239f4441820701be01b41b594a5064e09e411488ad10f65c7c43b5671a90e12ec45392f5a5ea437a7d9d0451f6616fc81b54878d4a220ca4396711146179c36288410e1641bc44b96b910e559c6a4386a500de01a4b85883b0d8e111cb388897082e222ab85c7dd2e7e521c1fd88970976105c449888b0a263b12836c38f2e1641b2b9fc06f00d2111a72dc7911cb53bde77b8ee6ae671444a9e572f8b0a513ab8fc623102d5c662f38956ae1f0fec90e57038452049ab39c38d23ed560e28796609dc71a9c8424e33ab06556a70dc24704f5081e03780691c36222c1038517088e59cc4538e1b11160fec20b88971c66227442d8e1b1116081c28b88ad1dc621eab78c3fb082e225c719889d0976228c2f4962110b622b2103c0dd019e08144498e1b111659cc453888300263d4441d877310f6081c0a481a92dee5bae0b2941310fd081eb3988a711263d4442187ff0a22220c43781e3040e56a270dd6731c36229a961c0df019e1b6c9618eb58bea1bda70dce1b10f5081e037806b040e3ad42828f46adc315ec8f74e619cc23a6c2828e9eadb3145c0094ee39106037c06e839707723b8a2a4c5491db559d61999674ad9b052427c96cb8d160d4a771c06b1dc63b64280900ead1314740094ee380de01b40358ee2ace71d4436a975511253b8ebc78ee2a4c701bc0369262a88f1d44a2351fd8d5247f2b38c5130976224ab37c417243959b635285e72109592e2828efc9dcb3bdc77245a38b0a178c2d156198d1645c4b07c29b0711580e02c9618abff184c99b933eabeb1a4ca6b4fcd8752576c7e655f3ae5a387a111c6030c120bbc11155adaf2e452ca4d54b3882a56b2986c1292c01406e341851b26193b7e813901b0a0a3b7a746c08d29652c8e5918e8d163157be04c80009c230a847084f438de20eea295c52b093a0fd2792cf431c72064c79255e78d261a5462055938a2e13eaab3d07309f140ce1ff89449def3bdc28284ff20613bde819850120793bbe21695729dd73bdc77584891ddd3bde24684871ded5206270804508094c26346917189aa134c01951378de615a283ec6f52382160282ac3a1093e4c1a7e5c0d101a6154c1d986f69f7b41dc63c850d18953de663d8c91167a4c7c6264f6d8c26165c14986049ec341ac3024e95a4064e2401c80009d270a548e34db18a1e27f25f2c183025713540954a5b811e52021bec1d106fa2f92523c0f51b624b52522ca45148e296a746c54f16553a2e2a78c729c2f0ea41c1476ba0ea41f4a78470580d2012cb2545e18396040438285e103fd17de30686668bc305942fb853d28be1c14af391710202072c0348e170a6e14d46f0809108b61a0c343868b27be03a4143860505e21c0c309860d06a607f41de857f258e1b4421d85e10ed63a2c0008ea1175e026474391371d1d3a2e78894151bc6179471bd02920323ea2715c0011d160a8c749476bb0625aac74e45f78e0a04040e5806902ca07fc0fe876b1c2e17dc1d280e927961a2cb944e1788c2559a3b5c3ab101a3814341913a8bef059408081cb0e0a07fc0fe83cf077a579c8b883bb01ce0bb417a82f11ec21c0c96393090db2184c2fb860b08c6564c341868b099a616c1a98e17009a093410486d50bb258dc71580011d1a3a5407882a30ed538ae78894151bc6179482a8fbc9c2f3a7cc188e171c563f2c1538f6c9c2f3de471b82a11c2d3de615182a51ef1564e0b29592abd725e409a89a68bef1a1c2fb8538a6130bd41769308abcf04040e5804b03fe3dd4ac9c57d0a694c2698486daaad345745154f7f9366143c4df4f75899a13540a747058202072c03481651eea3d84ab48f7f0122118c074828705e2564ca2f85352d7a1a1c34586050c261c14b0080332f0a4884113559382ca01a40808f751efe55a404881cb01d2564cbc183ab0acd56ce6478c910bc63222ac9c1651eea01a40808f7f01221c140e5846303f2154cac5c3b52baa4dd2ab8c5011f4155ae5678ad30bc62b2240ec2a310393dfeab481cb0a6e14e4343860b05ea0a1c3778f7f03f20ee2ab4c0db08c214dc29c92770d0e182a7bac10100d2023c6f084612ace14dc29c92770d0e1a2c26684d509a62f2430186130e0a58040199785042e2ec47ba55678aa214da9ecc6f327b21bd2a94c0390e7d545614a8702aa271a2c26784d12cd24c4a274c3ff09d23c12a7fc4fd09fe3b8aa7bc6930dad53d634286890bb1539e2c1882ca9c7035407281fca9b7127c7b454998526089a109c1650425524e11488b8a1530e3c85483c2a83b1a44a0e54878d22553aa3fc64525a1515e1c9918e8427084c1e15449893e11928bdc16722f550c60e58ddc8587022c161518f8786463c8c4542b82ce13243d0c7a12f35502e195974e94c3295c09a8b7a948b2914523d40b14c20e6c523542793ea04d44cf5417af6a07f42c0541593fe25ec09a89a895b30e5c1c98ad895df5c0c577524d9f6220747ee517ba49a) (q (ReplayFast.packedGroup 6 0xca839c01320e54a5631b829501c21bc2949d3550aa61c32937c61b260d48c629f953ca457154c987520b8c6e47dc37886830d0214d49ce8136a2674c642d450e98d3e4c527e3c6370aa616a436491f70d0604dc9ce880c9e1b4adc29b4e1b90a24394b294df787820a0417c893c9b7f18847e34d1d80261aec72e97b699cf55f4a514ce38d0a1a2419a884f21ae04da48bc61121d1244e1408604921b1844a3f4907871e43b247dc6110a0d23e62f48ee285db187c05782c8844b0bb411283f52f45038694980e1026d23c6009860d0c6e037c78393ad0c0649e4340884e91d70c6406f48e58026387c1d695f3061a48c2470c093034d229ea1994d91147307c89143f58d060fd42959294913b163c322860a89730ffcbfc437f80265c9c987845b0c1a0dfc30384b924ed16d614a959d0741108e21185b509f1225e2fc83869127224c1bf97269127184422d83070c0e163c92e4887a61e5f74343887690f75b849ad470d802605f4386932b028a586243bc45b060e5ea429b4873802645c4ba180328e1b049c199817d2fba374c99f96008d93154c34386810a6617ec2d4465f8d1a186e009920a8c2b1914bb445a98aa61bc2240c0132d29103600982392cd2165498442c18f02180a0b5c3af0c9a1bca070c5952edd037e306861481bb5724341926f0a65033e2a9858080df1c342bb406d8c8a3912035d715035d01a60e3819f03f9017e20684f2804b03ec0d2814d02a2047c3cc402380260514b6f4015ac260d42009c0df00260db400a40218bc623ea00ac015288e004a00ac0130a3a4294009c05f002a03740128021084a004ca0f92248043037c00a80dd0042004c0a9836700da01a470d401381be05ac0118315019e005400995df002601ac02f816b035e120436d401380d6037406f816b03f2004c9a2851f0581004e06f816b03f2004a035c02301be0c5402f869b0d3e0fec19088a7114621cc44b85a910ed017e06e80df02d6063c0118321077a0384037806d00d2008400a865f06ce0f441e5826d02a6111c285887b2bd2186c0d786c9275611dc36d805f00d60d746818c9d1a3a00eca1c406b81be008c32f83d10796005406e802106ce054c034832110f657a40b581af08ee03849d586db00be063c1de8d0b19b250ec651405f80de01b4035806900be33d46718ccf19e6325c6778089090e03cc01c81b722660b74673487b8046197c00a80dd0042037c1b3815302d60c5406784af016a5c72364c02301be0c8417c8917120e244c2f486c88cbf037c443802306420be40378069114e228c470887b0d52111c285865f27821b0a443d73f0a1601b4034827b0452229c43b92c910f5037606f816b00460c5407080dd019e221c44996cd2db2004c279937303f260042b484af12a657442964893910e037c037806906ce5b642234887882e229c01182f90d4e221c4ab85e9112d221e01180df0642228a437c5e9260105ae4538015004205ac0a6801311d6008c06f831500de01a4353887310de21ec44e850b1126111c21383fb128e221a44ec87706560054010814d2ab223c46fb416b914e037c1b3816b06b201b40378353121608a49a286910046037c19088a3112e42f444e48e18046037c19088a306ce01b403485e904f6091c44b416b82d6229a445c3df080105ae0108015029e037c011832105f21a9c737850b114605ac44b97190bd22274a9c8dbe858301bc034844708f65aba011c8a700d201b413c922b00465b64009888b0d4e12bc00a922b00425b640a9850b01be033c472971d016a0b0436d867911c12396363883b0fba3c3445248e18a161a9c363883b100a12bc25d922b045201bc03686db0cf61a6c2ee88f925922384472980b271923e647c89072a3a2432011c01300de01a4223806d04f2009400a84af0046109434d92638b5a1b6a011c06f00d2111c036827900461a7420b96b52ee548ae06f806d00d20d9c13e487f90fe0d4a868c51121a147f682283569ef705249314dbf914e21ec8fe88a2923321fc1ab48f1912e4d1c786416b80de01a40b548ad81320aba449c50f1115220e1998e1690ff1a2c27a4847829213e2103ce070a3250d206fc20712321afc06f836e8ed71a6cbd645c1845251aa06fd22b1116131c449812d123223c428588830ed6227435286c7108a1ee441c879310761dcc34880df01ba01bc034833f258621ec43f83b32e960e3c7bd9413078617044238dbe91272464478850b11061dac44e86a50d8e20ec3b9889301ba521c43d88ad1116145c0a495cf25865baaa43c91911e2142cb6c88771bf2222a961c76b113a4b0c48c544da25e1c4c96952f58a42119248cc8a711e2246410348ad91e2131c2859368912721bc01080152456053c3b588f10a16220c97a88930a3a229c44e888b12c220ec42287730fba1ee44528f0d10f622b40c8941310fe4b0e0938229048e45fc44b48ad8d3e220c1e194f9071a0e3c456887f28d24b0ca4652f591e2081c2b5801306d6147a915c76b113a23c428d88a711e2142c9155263a626411634584f88ed7081c3b588f1114e24661b5968890b708fc989476b90b601b403785db0c4223c4285888312321dac43d49198a164f2448c48f1a5ea411442d9263114e081c93180df00de01b42ed80e125620dbc478806f00d2143c288888b11265bc422348f18d06) (ReplayFast.packedGroup 6 0x2e442f28b96ab3f1a9c20b959f306d229609a88a4b15b55045bb4d1d895612f4a098d1d0ab25ce484158ab8a222e2a83ec49709323d0a328c517012e1aec83e855921061944b9c82f12d42176c34384331bdd383e7078c3ca97b143c61f5031a06237048208f871c9240e401d85bb297962a650f89b9072e277ac53c36f04f962962888a0eb1474e542f48db0b1432ddc2f48b72b13f111413e589da4f21bc2c4dc2d12ef162661da820103b55a862ed949d0bb210ccb5058978832015c27d553d829a00cc204953cb12b179455058938a8e3a2ac48cb250a262c3ac47c6a90d4a2e3a99bd337070556e621d95b8b11b082c80757cb83025f2ac45c181311614dc3458f6ab117060429c4b479ed64dd2550caa1168d62261b792ceb10f07bcbd4466d9d0a19b435486a52bf62da4ac08b8e8f57153c3d5588586ce61e2c41cb950bca2e6ac40cb890bca2e1ac3fc7cb0bca5f72c3ecb890a262dd25f2c33b17c961ee3d38e6ea8a70c8413f827d28a60bc41e94b458a222d12c3cc1492d9a0d4cc3bc41908124f02bb8d875048a08e4bb8482d87fe20b2c3ac35106b205149e0577180464f041a9463f864255841ed81cb077618fc12e9770b0e7034c06880d503ea0eec19e4f039e0626c2c38d67d18e561be19586a930cf1a4436b879106821674c339092b0db10bc2b0586bacfa2e32c33c4c50cdd6186425907b291e0e5c2b690ea86fb154c1be86f4b0bf14fc62f585b83a6159ab2bc3972cad6166b0c81770aa63772c2bc151000161563c38793184559861fd96609cef387ca9c93171ced614e0848e8cb0a34eb4093584fa8b61762bc1d78301f206bac23c0d5064d61169b081aab08743acb5858418e0649943258464b07b5b0c0a75837812e60dcc1e84f2b07f145c6f79837307b133c26893bb849208ec01945b3a7765c442d9583b87aa49e42c05839823e5c42c1bc5b30d0e13cac0dc0d301ce130ac09c301211543869f690e1098518e631c8f68b0175b248104bb58a222ed2c03c53f18ed1d2eba491c10e955fe64ba89ed01322632bf9c50f13f55fbe8e9827882e304440b857e18632027abeeca0f0a2627e2be9c4090f395f2e8b8853aaf8b14448d057c3803202d2745ce8b18a15ee60f7817712a54d4e2669352af6f41cc34657af8d3a133434657ad81e63722bd4c4ad097e03a29a8d35110b947aebc991eaaeab052cbaa57a383a614e2bc9d7cb09e95e46287899caf1f143c50057758a22285a85cc4cd21715dce21780e8aedb07640745765881200ca0c5c11b031538ce2638e32aeb314445095757acfa2ca25fad67d17e95d560a18032a72b143c4fc50958996153c84a5185a30a4e548c957438b02156484145518aa21184299412b82f604aaacac141006542e634e959521715cfe2a3909c8fa701fc3e9572daa1e287a1a2c4c7026a0d14272572b8a8e5ccab8dc3012e355c8e0f18224ae3f07ec73b57198236053a43dc87b28ed38661cd972b0a86059c70c5697ae6e5a5c414c1cb105207fab8ac63526911e860b384cb0f41595e87581dd2cad544ec0e9512ae1b462c27f964cade30524c0e96f0acaf595c2c0570b83ba06a2b78d51309e95bae18a96e183f20f5ab6fc50f2ee95b76180981aa3ff07e445891ff30015b66323864901d14b463238f7109364b42aced3a128d11d060f180990e81038631b860d01c2213a160c6370c1a213c8fb86850d020b041c252318d3a4c52112c5112461038611280e09107220cace54178c224ad2992d3250aa6505ab6bd07309e941f683e86f0a9f713349ad880d0aa653eab57d7c725115a56185831701d1494e3539252a5434a8437b45078c26141ab44c175061959c61e793d8acd3249ca095619adea42042ac86f480d701ac0d655ff8aae15641d58eb2abe71adc70351cb91a603a40fb91caabe314fc88355e982fa57faaf0c1492ded243622d890cabbf4e84bc351b385d246caaeec5e90f6957560e895e0ab3b0ea41b3828b280e5744c12831f03fd475618f91d4ab1707ec074557db00215648eb4883851603762a980dc85170ea4a34888306660d9ca0395d126f60c3c145556781fa02da009c0132c3154f6009956694b7004c52d4e8d80263a32a9cc0132be54c260099308a2e3004c8b84fcd80263f3283ec01320f9544e0099512a7b3004c9ec551d8026562a975c01325d5470600991c0a4db004c93651ff802647fa89dc0132275387e0098e1ea503004c94051d38026474a2c5c0130b151eb600987aca8b7004ca2d4de78026379a19ec01306791fde00987f6a283004c8a053a780264e9a9b7c01326dd032e00980ca850f004c1435505802657722b2c0130ac9475600991d4a947004cbdb548780265e4aa23c0132ead50ee00997c2a83f004caf8430d80260c32a09c0132e594c5e00993169ddb004c776464180261902413c013104d4f7e0099722a79f004cb8653cb80265b5a7bbc0131eed49ee009927a8f3b004c3ce53c180265b7225bc013096d3ace0098eb2a767004c9e753ad802659a29a3c0132ba947ae00991eaa657004ca824939802624e26f6c0131bd9470e00991c2a633004c9d952e180264f2a96dc01327bd4b0e00992e083ef004c0fb52b780264b6a910c013244149de0099276a4f3004c93c51ed802647b28ebc01323ad03a600980e8a107004c84140338026)))) (q (q (ReplayFast.packedGroup 6 0x5b2c28f90fd0d020decc8890a127aa647a4b0d5e7109a31ac4b095b326ca5f9c8bd4c6ba8f24d9485f8c408d87101c13787e5069a091434f802f029e120420486c326fa2afe41c84468d87101c122802f029e146c3f284810d3e0d343618839885a0fccb6346c3805e053c2048261063e18f435e8f210b2a0fe231fca27322e197231ec02f28b6176cc6984990a4b1164261440786ce1a7c861835906a21f943428689066a101c382852506425cdc13b90cd0c7e18f4777452586ce0d641a88685066a1f94203807f218614943618e1f2a720f6cc7781a504a2435cc8c46e598fa14fc63546c386ce149413b86c306a2101c19a98f506ce430c13b869f06b20d443428689066a1f94382807f320e07bc1ed46c386ce149486188288cd306ec4c886a70d8620ec41c907b0cd2443c2a395bf157d19a6b218aca8a4b0d9c1a88685066a1f94203807f21860c3c18a829d0cd21494b34836706a2101c34f83590d0a1a2419a87e50e0a607c861830f062a0a74134807f21fa4e5c34599050c22635c28f87a70dca182c31090a101ca1dfc1ea854903ba31d495c853898eb1e9c28f93a90e7a1cb44df86a7310615c4c40473d9f763f9c77d8f390e7a40fa372c45f098514961b390c306a20cd41878315053a1a143f2840700fe1494334d9192a7114961b387e5080e01f41a8835924e661dc34584f306ce0d4434290fd0fca101c03e835924e661dc18a875f0d3e1a2419a8705303e430c187829d272e1a2c285843d07f21124c8284630be6157c7218e6f2b66289c35696d10a4a0e341ea81dd18ea368c8248f930b4245ea292c6e522ba217434986690fe2149462e4e43a8f2390c4c8581f885a642a203c367303e0d9c13f836706a21f94187991d2cd261d42039912b017157cc0544078d0a43f421695730a3e111c203849927d931d6b6886231902591463a591d86ce0d4434290fd06ce09ec187991321860d4419a8315053a1a24c8e851f31b2111c21785d3323f4ebc9f6591d86ce0c3cc898351066a0cdc344868b0fca630cc3b842d2ae60fe424c845927d9646e51489bd2fae2742c8cc6890d0a192c378849d0c15645e412964314396456c8a8368a2f729ec62e8bc722f62e4ac8ad1cf2d19644e1a8827b066a097ac88c77f218e5a32332c66504fd208667294688ecb40fc3b28820b21f1a2c267975506ad6436c6985f30bb55eaebd5860aa28f451c1e94fb783e60f6a3a5c74b1f6d45de8bb8ad6a2fb282c2a78a2aa2ab45548be41ff83fe0f62c77d0c707b55b2e9e098ee89ef5b2c27b5027ad92409ac85c26912156426c8485bd0b7e4072c84cfa10b763eaac83c25d01d20f4c22f91230efd64160138604ab3b452cace590385de0a726d9c6050c0e024430d436986d20f6a3a5cdb30e9564068088edd06ba3e9ac7fc02f003a053ac7ed27306b107fe06980e303fd63ee34f935506664c22c7cc039006e0002c7bc27d31eb43341e958f381e607aa414c3db10520f4ac76c4970b01639e62e854f1911319e633854f1921164e34f935506665bdc2c998e68f5363b43d458f18d120fe22c9c6890b22164cc77d75506a51ea663d854f0f5163b629f87a88eff039c3bf51d183b2474431658eb8212130ac74d01d1f5616fc81458e789da1a32c6cd8d906b113a62f1858509d160fe20b983eb007104c9a753ebb006285a9f4d3e927d6432ac72c2f30de555de11485a48ce355dc5b944e78ce2139ac71c08f01160b22bdcc5872f7154769e7951d0065302e2888c0ab1c3033406c8326b1bf564cb8e823d1231637628989cab18358844ea445788ae14e2154d0c3291a08a4154496b92d62762a8ec1792baa5472b85c1652e1557aeaf589fcb10b091c7164847aa26211aaa9d55312cd5bbe0b0914902465bbaa83c9752a0e277ac3cc68b318159a6c0e98848fd70ea4b34470d8fd61c329eec6a727b94a0e076928286fb1a141be584db03a61e2c1cc4ef30714a76084929cabcf1a44af350fb899e43ea1b1c6ad06c5553e34b954e916f4ff445b53dfabb64f7a6edc03b1bb5374607a8dd084af013c12b519d8072467233bc6930ced37f617c8dfcaa0b03dcc26478381ee1e0a450c8a12a0960463099810afe75fcc51155658d2e55923b1c1c10ec5507eaed941eb1b74824aef58d980b249cac6bd20902c20cdc1a958d58a1e271ac69c3f90d061772ac4d8212b110df6345837d101963468dc98cf80b21092c66c1f703515ede35d97b6b1971a2c26884cf275a0d52c64d71d1bdd631e84f8f7e815702ac02e57b7a8b65edac62c239048a0d3cb6b49018d8a21143dc88410e160c04480865ab1875d549d68358b1830cd4baa87e7278162fe1d883af25c162f61d88f6b1bbd50c6a1886f489030d9c34584d1099e1202bb2c6831bdd5c7620c84092eaa41ccc0a530d83f25c7408d81aa97971a34b61930c978b2f2c2f28bc49ef710b4485485b90b63dec4a0833508325d92bdcc6bb2611323606897b8990f321c2f28c8cb177145cb7858b983b2473a9cbc689066a0cdc49c962285770aec9cb4e7786ce39dac5bd45b2f5d30065fd85e51801485690a8160b16b5d6474257ebafd6286ac59d3c9137939de35d8e5d1ced29feb16899c94ef29fc2f38a76b16314444db53c7a58e4f3253fca7f0bca29e2592d3c7164962be180912c961b14442878b0cb06f) (q (ReplayFast.packedGroup 6 0xf640ff836704c20be4123850b0daa0da4a4e4461ae3a12046f743d983fe0d9c34f8bb121861a2c3428689066a5c04c648223307a01f41ec836704fd0f660ff836721865c041ec8461079e60ea230c30f2e020f5422ec1f321050f661b381ff21865c0434f8bb10d121a2c19a98c90d0a088cc1e807d061e0be4c89836721862ec4b8093970d0a43f421c83d888574d9c4ff43d98a1655cc1b4c62106d10eee4bd917d141626fc4ff942b13a50da6737863e84475c7c8a88315266a45440fc86db239e07440d5847f12a507fe1b3836906a65bdc34481ff26465584b4b81ef2f760eea0ffc367080e09141b496f706a61a2411f946d278208e40ff90d70efe115c87041ff86ce0da4c6b83530d0a43f4203823f28da09149e086890d165bdc123869f03fe61341ec845d07de10ac111861127da0f4a22ec51f07a6098423041ff86ce0da41a98407047e51b412293c10d125bdc11c81ff053a1172230c26f088e10243d385493066408a22ec45707a6579418f90c709850f663448685085a0f620ffc30f03fd0f662ee8f7104c242441ec845731d511662af872c88af116494c43698d3e4c54203823f28da0d34122823908c2115c1b491710e4d0da6203823f28da08e4230802308ae16542c9834d230e0d9c0a4845d0d3e20849be90fd06d263dc31e8683033e1b6c21e92f907f120863d3851f3015115e203823f28da08e423080230b2611741a6824506ce1a7c410845722e2180495c83d906d2474435e953f0a65208634f8367080e08e41a6846108ba164c11f946d004620849be86bd2a7e0f4c86b877f249220a62ca860a90430d9c2308149080e08fca3682390046164c22e812d048e08a4285851f21fa0da4c7b83d30d061a0435081dd088610f41c6877f07f249242249455104220a44158a1f31264e1a415cc7318663144c49932690531a4c41481330d2642f46324829905230ec60e84e918ed20a68ac8c53186a1eac993482190421a4c34a8c3e90431ea40998c7b2a0631523fed491143918f6221827c8b271f942038461244204fcb34845d069a09141b3869f06f6516c28f87a70b2615c429d83d30d061a841c687270abe1754bd981dd0c7a20ac372900520be195c830463d8d421ff414845d585ae5c5cb6c4593880e091411c87e508c204fc22e83670baa164a300d6310a6917561e991d110e5164e230966906ce0dec34f8407048a08e41a687e5027e488428f945b08ba08fc29d83d30efe435c292936f228e038cb7a97aa8a4b1a0c21685d507f201fc292453b885a46e4b02446188ba1f94203834d047209141b3869f08c2053c08f811b0b2618f435e8821261220a41c486010a7647e4bd948218abe11842c98407069a1174122814f023618f43d3851f06ce61ec396463d880e08e41b3836907a620a4c7b90c71bc20e222c9c407048a11840a7811b08ba1f9412383670d3e0dec28f8593105231d408d811f0b1e5c9cb6189370c79164e230836706f61e9c28f855f0b261cb637290208c7b18f42eac27d0baa111a31ec07f2db256e22c9c46106ce0decc3d44618fca101c11c83670902050cc61840909e6118428d86bd02861f942038481069a091434f865e88c3050c3f2840704720d9cc61840909021174122837b28b610b41fc863d0a161cb4414859308c21a8423188209057324491d8c7890430e343728a15232e28aa396c4070fca050c11c836731865d4431ec42d08120914223807f04ca18f2230c3d908c247e4439446190420f6222ec7e5080e0d3411c82450d3e09bc187831f04c2118409f922108ba186c2b880e908561cb49be8447274e032ca85472d8856117cb3483670a3e43f4341843f07f115c60ba8c7488bb1f942038461244259a41308247047e0d9cc6b845d26fa1e9c811980b08ae473c2a489bf137a17a44dc445789a605dc22b8c8c87db07bc074842b088e45041f680cb0c1511763f2840708c24884b34831f061e0d9c28f90fd0d0615c4396991501d24ae422e85388e5b07bcb7381d92d1915c61b3840708c259a428f90fd0d421a04123830f27aa0dec28598d70fca4884130831f025a42dc4b0882b239e645407481dd08be182c3108b7718fa64043968da30ae227025bbc7a932024d9c5bb482b880e59a428f823f063e5d9c415496188c259a428f836721fa42dc813482b83de5a340e889528d87318ca088c4688c3101c18787e50d864eb408d846112c231d4415496188c21b0c1b3896106f664442184961880e4f5423087e50d864eb408d811f06ce091c11c82452d960c7c137812d04521a7c95589611c865dfc934853a9c8710bc88484c292c31e9c28f8c6b1c460fec4b04c6b885e163c1b24a81975e390c5408c6b159244b453d4c6b909a31aa540c5e30bd22a048968ace9c8739bc542912d15a531d61d3946898d7179c83a8b8e88c3101c3f286c306ce091c11c82452d9609bc34f8461088e11ee23d842488c3101c3f2846123f249e4af24461880e08e41b382450fca1b0cb65851f275a046c08f823f048e3ae418f8c6b28d20e3493d8c7508c214ea63ad0fd0d420dec0968edf18ea31f46d18e43143e4e0c4fc4e438d26178c8ae8a249b47283c2f18a1098fb31f463285e30a8e617a632c7ab0a7e319263ecc7d0bc63a2a63ec7ab18ed31d651489fd2706284a635c367080e08e412287e50d86) (ReplayFast.packedGroup 6 0x199643f82450516008433283332dee1f940a78f6b0a3e1e9c81095232d9122564c393831315199644a80210516082c1da86649243178c51348b78bd25faa43fc28b06a2636443f48af8d26541c68448958516147a448d0e710a2217487293e10d8521fe34496230042430c1da8685040221fcb27820b0f4e3e1c8158f4d207e220e2d0950690ff1a14375d0fd0a3d19963d3900e8517199411c8245051621d49aa86650472091414588751cbe036c06b851710fe08fc01086eb00fe22060fe972090eb41ccc6446eb8daa0ed41a685170dd6023c04580cd01b2025c25d820b10ea0c9c415cfdd1ff60a8c72647a9954662545a646eb8d3e5d548398409157d13de30d86352d8d0a2e874802104021994122824704720a2c375807f04ca13dc1a981430f524d54baa907300be10249b9962708b91ea601086650516091411c83b50f521a0c839964f10551ea601083b50cca08fc123820105161bac13284f706a609bc3af82390f52023404b9013148a2a3c47b8f2512560c0449047a9aeaa102427944f784520ccc1a683b509ee0fecc3b8097217e22da375c28b0cca0914123823f047200843d4835302861bac9aa975520e6017c204937308ba21f606896268dd7050c10083b50dd65d54839805f081255249b9818b02c2157c10596c90e5a590c8168f2f1e9e370c773885d2efa03cc01e90f7236d1ea6199834d0dd661dc27b428b8cca091411c80210d3e142c28d887d06a6050c27684f1051601fc21e82650f524d5436d97550c361a34c8686bc8f530d4c0a187a91cbe5e6423197548f530ed41a992090316157cc4c8881012e1ea2440c69f2eaa20e62ca82232d8d0a2e43e835309e213b40a180210a36199411c869f05164d54baa92251072165432fc3f90926118c26180d108b90a2e43e835309da050c0108665048a091c11f82390d3e1bacbaa92250dd60ed490482012a92197c35093ef0902062c105872d2d921a4c7978f4f1b863b9c725828b2ef921f6199887d0dd661da43ec665069a4112438ca1503c62792332c3510cca430c01086852c9e0ed4b5298771057025c8098ee316991bae72f86ea8ccb141c3324821942a28ac9ee923a8ccb1a7c222866504fe042c010827b04fe0b9419347e586665bdcb8c93748f53404ca3c8b4c8ec326f44dd89b922b227023a7c99113e21d3c4bd472daff225d44e68a1f140a330c84a4727848e16da382d65b13211bae43e8895115e22044388e19112118fe80983692021178619993c11782178231ec69322ad164e75c81608ae318348da8602890300bc2b8428b806e064c145925e88c3038c068832688bb061c9ba43eda74246941c243678abe5b2481e428bab5625c2010c02106ce1f9414583ed08c24cd21f6c02106ce1f9414583ed08ba11861d583ad2105117622e85570c961bda1f6c3ed00420d9c3f2828b1cee1a7c1ac8bb10d0a1a2419a8e1f0e0a0eacc8943ed80420d9c3f2828b2e3e00c4017801d08c2053c1a9868507d9101e50a89ff143a288c4f89251144d0fb62ca80312a721204325845f0ec10a2e3f280212c720d9c2038239047e0fb4c2697712466147c14584819f9a387ca9c90d70c7d0fb62038245048e1f94010963906ce1a7c1f686850d760d4c240851f029e00bc2c9847b1c45164e03f826f31de504c1e94481880e08fc0108367048a0fb444182390d3e1f9498a96cb282e120437590d71052117c870448187aa431c87043ed8042220c2038245048e08fc11c869f06ce1f9498a96391c3e164c86b83ed0a3e1204c1e83533232178487044819c3e0eb41d585950b1e388c9d9842487db08fc11c836700421f9470f90d70756091434f96cb090210242ca84570d1a0d34c8c934f2826229c18f92ce85170fb4376828a87db48cc1f686eb21ae18f4a0943eda4660f541e9830f04de4f541f6463f8c9618f622f88288bc31a2422b93c08b2701fc13798ef2a71152664385e70bd2320a0ffc7a903fe17a41ecd19518bd0da663e87a884475b642ed41ff8f5217a4c494021804212ec0ff402186ce0da40ff8359048a1a7cb7b835304461a1487e934504721f9423093c1066e1a2c1ec857100421524255845c804308a4010457188c65e622a4c38d07751176b8f83d32bca0c3c0f980e887b31a24342971f085a175c48596d904c23eda1b4c1ff06d20d9c8a8830f0fca1a7c111857121050da60ff83d90fca0d9c1b4826f07a60f6c0e5845d074a420a22ec1ff06ce0f641b4826f07a61f941ed823908c21b541c68245029e047c08d845d0afa14d41dd445d87b208a412381ff04721f94230836708ba1b54010c0212fda51e222ec1ff06ce0f641b4826f07a60f6cb8f87e50efe0a1c11f823921ae118412386d504ca09140a791550bb610f42dc95e7071a047c08d802f0d3e31ac2c785e12d8614d4350853d08ba3dfcab498d52f1e0cc48c8445d9e46380478f881d1e2d0da61ec81ff04721f94230834d06d209140a7811b07120a6463a908286d30f6412281ff04721f94230814f023608fc1b3834d06d20f4c1ed90d703965164178827c80435fcc6d8978f00424e521b4c1ff0fca0d9c187836908ba60ea1b4c3d9048a07fc11c87e508c2053c08f811b048e08fc1b383690b2614d42a445938af662e41ea454985f215fc36a850b04520f541c684af0776579c540947886d3))) (q (ReplayFast.packedGroup 6 0x2d04848845704165f34485cdbb1e8a3b64bd38e3a86d32d34b16889484c30cdc19a868b051600840b082612ee2035c06d88d32e520d342b4836901b20334446888927720c9c13b4369812e036c06c80cd0122022c047957324e222246598ba484c310b41b4835910d600541458021121609841ac890b04ca55cc179801d00560cdc1da85b90c8e17840fb98cd035e02d410580d12102118c6dd8e9720163fac806803926790da621695730c420d341458149004237fca3595e706d2117c631cbc118bf2ea4629d1e114552ea66d8939517525e3a5e0c7611699117e1da988c86d355cc1b4869f0886117c4c3c5f30db513de7378b4c86d30d3413f80212ae6141c0754015a1d20a2c00a93552ee21b4c86182472bc2261c27b86d30abe0da455fd0a50f4d1b4e0be84d308c614e227bc28b002a4d54bb884f728aa008455f828b002a0cccaf0898700424d54bb884f721865bdc1c2819f085a1b4c3d385db04c25b3cb6489d92c8227724c3c01505164d54bb884f70042261ca2a8abf92b65a642614a4590524e740d54987802a430c11c833305164d54bb8859509ee5154af0851f130e461cb7b83ed048e59d42af96c9320226cc4de89bb136226e492889b6930f10b4a68495b81ce540227bc4f726e2256a4b0c96113fa261cb0f89d889ef005419990c305164d544ad96f70c6a18ec52287f702ea0e242ff9771027e04b412295e10d3e2afc1f584f6957f18ec31085950cc64b3c21d83f9098a1e9c55f8bbba6d227fa55fc6a726524f2455f4a4580fe0c8c967495b802a0ccc010869f12b60f9c01096990d3e489432384c292b70e0c1f9c5f50db50f9e92482f52a010056145802107e6005414583e7097e007401780310042515430685950c0636cc231895b26f608fc18c828f1dde097c13b495b816a0a740718bba87cf0054a2a83e68ae316f42dd8fac8947034c967445f8d1663c21f3c01d005e00ac0188015051600842ca83e70c0620a4309829d01a6038c07380b51776159c43943f1a13e19c21f3c28b08be118c017930b098603440848fc8802b0084145801512b60fc4aec977107ce120a1f8c28b00420fc41f9d5d92ee10fc6145801512b600c41f993b907e215c411f831904ed0fc600a803127720fc4251842d214209f421e90a487e300541f9828b12b6128c1f8861314890fc600a803127720fc400e802f0516256c251869f085a1af43758c5321424a9c05a8277069a01aa4adc09107de5dc231fc83326ca556c404895a8907184424192c12ee21654292cbc108ad005647d85250c7e005487e86850d024dec1a882390ae11bae2998539094a616a00ac63f004214941458c5f002a08fc6ff86eb0886429200ac0150c7d317eb0992a32c5e1a7c1fc868d02d25dc2629c0d301aa194a623c68b0d120fe474497708c7f141c31f4c358b2a15c2330c59131a518fe31f869f0cc118fe31f8c350882307261dc2e9064d30d6010828b0d3e111c3759217093203ac2618b4104fe033408485d12ee246e41a681ae983b126460e46eba366194cc2392ce8c7f0a2cc26851e8a4b141c14580912ee20fa4b66849f0bf6008434f86eb06a2091ca9f863f214a1af407586350a4918fe018851f0d7218fc31d825f01d6627a31fc49f076a194c07184630ace082c31f46eb85160244bb883e9093e1a7c3758c1d0cc3198436d4c1d898601fc22346eb8d0a0a2c048977107d25b343754bbb840a3f225d8c6af0dc648e442f4ba5876a06ec5478ee9206a14148214b779ed6159a5a0c5db01d609f255fcb7116f6570c5bc4ab9891a5eb2540d8a116f12916216910292eb3e1c81585a1207d250e5e38c8517fa3224b5f8c80916b250c625489597762e941c9839716811c0613f870104f512063408570878b184494c99030c050b9672f848131850a2e010828b078a1b54172833321865bdc9bd8229048e0914b8c95e7070a0e241c682810976225451389913026279244ac0210daa430c12395e704520ccc9bd88952d565ac49e28db0912b579c45a98b328f24bfc44a8a1e916b263c97f898c912b478432b908a877736c4aee939485cb0f1436a850721d2008414582e5045208e412382450416579c44a8a2713222794515897b077622ac18086ad22ba45c4896853d261e27c244ac8951b624e548f8978e912b62cc97f968090ff289c51197bd14391f96b5596b10f574f145134761ad623dfc1cb978e8a931524ad9466595462d348bf8aa085cb008414598fd00fa005c1e2827f04f611841729082878b0a2c010887f045208e411f8247048a19941e2935506665bdc3f2812d2e323dac1c28389071a0a0444a89610f56429487e860d0a161a843b097cb0bfe22d43334761ad921d823d5c2472dee0e34072824501a208a43d5888709852586349869513f11eae010869f12c20804b6490fd0d4229143d5950712e92916bbe8a01143e285c2869644912b22544c943c58cca0f1465a4761a2ba5df40998a16878b21fc122828b029e1994123823f0452008434f8961262a0ed410588af0ec2082c1da90e70f62217452297c70a7a43dc4f3977d13260f145144a458402157cb648f4f21ee5df24b0c6b90b1e60f2457c201115d1eae349915d12c216143d54369a0460da4810498b988a2ae48338bde92eb1ab4c498d1522b92586349863d06d23bfa495c43d1215) (q (ReplayFast.packedGroup 6 0x11ee818903e84a303349aa8015069e0d2c3a78023085a051434f858f029200841b585db0bba1a0c438807f088220e433081750bfe5f52066c01506960d3c2c7836b0d3e0334139826b08f6050c47d92c704a21eac2858517088610f42ed86db0c4264342f985f5044e1af4baa9353012e19a23d5c015019a11ec47d826b0b1e10ec22085db0bba5d9460e465facb63022277c6a70d2244348428a1f0bd2646a23dc015019a09ac139807d06960d3c096858f06d6008434f8df5307a5c6435088fb258e0944277843b0bb61884324847b076a0a742418bc12d565ac47098ba91f860c0451344839c2a2a3c241447babce0e1423d838d18bd13be096850b087a176c310847b0416120eaf38e85221a28aa23dc385071a3a1451589ff0dc6131c9c0406f84025df47ac8ab100dd033600a834b069e163c010869f0cbe11ec0a1814b244a120c066840909de10cc346887f11122e4cbaa4483804200541b5847b0b1e0d2c32f834f0a16145cba386a109063a1441040cd8042111c9b9842d085e033425e87ab2eaa2e4c33a47ab81ae220233ac58f04b6089c14b963c819b4fb42618279019a096cbaa447b8d3e63fc33a805908f519d600a836b025a19d42858e6f085519d634f8021002a0dac32f92251b4e0d3c09687ab0c260b24128828105f219d47bf96b10f3663544e94675876a1ed45a68675207d1eaeaf3888517820eeeb5596b107761eaa442d5e7076a39bc5a68a2b205639246e0903f1f0e478444286570ce9220ebac88f9314917862f0924c8ceb579c84d867518111ed6af38e668cbf00541a5834f0d3e4d5432f80590e9e1ed4c7f847a8f6b1024baa474f8b1e242a32fc8f726aa00541a5834f025a163c010836b0d3e197c3a7844710e2142c28b86db04ba63fc84187b5215a1a343508e8508551ed60c092f931151d3e32f856b002a0d2c1f688f726aa0d3c1b580210d3e10b42578b410872519c13c825b04ba172c2939083215a3dd4af39825030200d41c681cb0f6a1d3cb5596b131461eaa3a7ce6f0e9d1ed644196ab2d621ed46d88a2691073ce46e58efb1eb2395c0c9925e8ceb1ab4af38bbb213619d45f18e3317f91d3e09684c51775197e47b9355002a0d2c1a7858f06d6008434f8b4104f2096c3a784470a3e050c2769755244a197a037cc7300de2ffa3a7d355025a163c34f842d085e10e49dc85cb2eaa1e9c8568bc927de130c068969926ea059461688831cde2db449189ff07fe1d3a441c20120563d344418f86985b51e4b6d8a2a974b186cb634b6d96da2f641cb8c2c97470cdc19a868911a60f1422d86d49727163c12d94989683042c954960d064d225656488951247545c5fe490b84b643c247bc33326aa163c11f809f260e0a5418b98212db1225664293c517f921fe2e8887190e209e22e8c58f04b642442e88f770c1521c607585da9057395c7ac900720a23e4483181b7077e0b4c24791268fe7289c9e289e48fcb21c44bd46d58baa015403546c38d2631c462e8bfd172659e464446bda6aa5d54c28466580361c022f0cf891fb9164622290a48a4f052c43a44a3adfe0c9a241ce851699009e0138259044d0f9ec6584f8851720ac926426184c20e6c1cb8ba284c32cfc1c98b4e802b1a7c98a80148057149c035401580560ccc34f828b26aa5dc400a86d504c21af4a9f802121865bdcb4f824526f612bc1f38385070605d4206c29921050f9eb4c83e7016a291206cc87f137e28ac1cb89e48057005436a828b09460d4c0a4813f06a20914123823904524dec01083b504c2005401597712182023c04580cd01ae036404b84af1d120c9c34386652e5215a444a8590805704fc35e814906a2091caf38021025a0914114869f005646e4a9f840d0906225441a884b10661f8c83d880912861784bf99491144d17862c994910d85128e14582610d123a24bb8801d0fca1fcc19a833710e609843448e8905165dc400e823f0bc20d3400a84a30afa06ba251c2bb016a03e425147e58d0a43f43f248918afe61123f2c2610d123a249cb828b04c21a247449771066a1c043f28463088210ec62347e58516005413084af2da600841ac869f2d6a579c44a8b4d0fca2d34af3812d076a164c80988910a9122563368bc110535fcc6d8978f0c462ea23f9c34d047e175619b806b0bc25804293c0b501a24202130c0210516005413083332dee5a7c861824526f64d54bb885d528aa10b42ed845f04ba1d82272c4cb0a4e1fcc87284e513fd1756010801505160984861833326f65bdcb4f93552ee2091441484af0baa10b422f45d5a4121752414c649071a1d861c28175210517561c285d502ea01fcb6c45d58ad6063c1c281a31215117eb4c9663016a53aa130c021002a37fc14583b504c24dec1a9960b0292117cbb8808f0116033406c8097095e0c9c2ea8b4d105623322eac097076a404c353809711ee2254551876119ce248a2c9d3671895164641591772085117e216859100560a2c130835302924dec1a8960b0b2608e401083b5002a37fc34f882904ca09bc2ee85db0d061884323864903ee0a7422b80f9035617542aa81d3088a117c7bf8bc132022ea48be482984c20d449bd80210d3e2e945a090910b2214ec22385d110512e9600a857f174920a61f48828974b005414582610b22582c9bd83510b2600841da856b031e) (ReplayFast.packedGroup 6 0x9149aa823910ea05fe35388831d0901be19993550d3e050c0a5845d0c36608414d806e80fb008400a800306d601f4093822902fe03620c4c549210905fe3539085116e5fac2f38e0e8157301c5ce93f12a6502869d0937503aa0e1203ec333000600541b58021069e23ec050812d2bce01f44ff8895098e01743ef8bae814337d48c38b4104f101f6353807d2e320e141c688291d0901be83996c680bb214402e880719164314615405d9096214483d880721ca017461383ff09ce3c1202ecc0317b2008e1ff94d68007141c011800311a6163c00a836b00421a7c037805d045208e4122826306920284c5d88472a265bc4c6d83fb0812104cb0d868d0a160a2c9d681650d42188409580ab169a2a8c148908d2b863a4463440ab9d0a1b0c62940a180ba0054011800311a60dac050851f11f602ac324864703ee04a6be681ae8157005402e817f0143005402e8263048a000c01188fb2f9a02842ed86490c8e5804c2981ae814323ec02e8245002a5f34001869f0692008c469826d00de163c010836b085a4eb45e581af0b9e07741b495e730860ed481f90411ff239bc32b8a2680bb008c00188d306ae0174c3b884680bb000c011835711a60054094805d04d624aa02ec0230006234c09483570d0a163c03780ab002a0dac02e93c1085a3bbc7b886490a3e07dc9b081ae80bb008c00188d30252142c1ab806f004200541b582d7003a1a14469858f0bb255cc28f825d212210bc21a98cd18d601740bb80a101d104a60118357002a04a403e826b1ef64f02094c00300460d5c2c7806f01560cdc342868b02524f042168eef26c23dc4223864907d21b540d781f70dd504a61ab8335004204a43248647031201540ff9603035e05dc08481f7040907fe19b86d48313111c9dc818882530074342868b0b1e1764ab9825d212210bc3058c6b0866017407f930b019b155407440ab86ae0cdc19a852511a62e8c019807d015501be001802300424d540938239048a01bcc5d807f908e10249e5406f8d3e008400a836b0046000c9aa812704720914912826300de147ca8e9601085a05d425e822280df008c093824500061a7c010801506d64d5411c9225223a0cccace826304da09c42c797cd00de188432495890bfe01fc1c293cf02ca05d4094853b0cc2420ca1d83fb0f4e0d9c3b296c912c207fc27195a280ff04bc1dc406f8d3e008400a802300064d540938239048a4894ace82630bb60334216842f09865a649e740038a0e008c00a836b0042000c037807f0a16145c1b28239048a098c128828b911a176c839828a86cb000c03f85170a160054010806f00460dac1b282518c420ed427b88af04a10d96446835730ee47f2145c43509f101fe00a8003004201bc1da88fb0b72519c105807f04da098c1b2864927a60a2c04b98c486cb2234c62407f804200541b58023000623ec037820b28ce01fc310935b09de0ed462986930e5901fe2c7888d00fe096cc8784f480ff50d42ec406f8046000c093823926aa091483987308007008400a836b00fe01bc285800305af188410595e704a101be00186490c42008403f83b5004616e400a836b00de519c16b836504da098c9e9820b1f5e3fe4724881d1fb50d96310946705ae0ed41b2826704d6424470a8a8f1ff237047c38fdb01ea114474a43658c42519c16b8649076a163c0c48273087611042ee86830d42120c2ff829d005a082cbcc89750e590b5eaf38c62831303ac13c406f80061924310802100fe0ed401185b9002a0dac0c4806f04e209b49e9820b05ae3ebc7528ff91b823f6c01c944d22710b5eaf38c5e8313163c12d826b0ba60f14239844680df00542c7807f00061884010836b2bce12bc16b87a70bba21c43508441041644340374003802a000c0bf800300460d5c21c95728007223403f8023002a000ca338365031255cc77794f5278209ac219805c86cb00841da801506d609b4131820b0bb610cc1b2903f1ff24104815865728c50d96af383ba8313008c1ab4003911a01fc011858f0a4a2f2400193af212261a42ed836527a64eb407181890dd10d9601082d78c2210ec25984a304f104a634f842d0b9204a49d642519cde314a0bfc263293901fe010801506d6008c093833326aa567403f8263097a0334b6c9821004200541b58023024e1a7cace807f04c60fcc066c4ab024e4d542c785db0bb210b49d68be52e4a05fc206836480ff579c3d38e6f12f6285492289e48047141c03f844500fe23ec066801506d60084011850b0292579c0968e6f169a27942c993c515662af44878ac880470334128825b0046097400a807f11f60dac0a48145069600849aa851f2d3e117c3b04251819a00541a5834f05ad01fe47d80cd029200541a5834f0b720dac0108251076a0fac03f826b01f210ec22085db183a48241f685db0c8e192431095e7044607dc0d581d318c60ed41b48ee487db023404780970e7a2f042f043eb827e05140a4869f05ae096c0118447084a17448dc4023885a4ee4446802285af008413c887101d6042c216888d0cea008a128c8fb019a05140a4801506960d3c096836b00421a7c9aa83ed0e9e008c21686d304a2099c135825d088e36b49b0856307d646e416b8669070a05940cf817521061e9c23d882b03fe568c37284e483ff1a8414881ff213919a6b3181cb1489)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e400e857b1c451b0e12f90cd31c9062e28390e903151af634081368af715eca1845938b26301a334c34f28d5062e1b581ff0316173e47f8023abce289c4f88a2313fe008c50e418b8b9e04b405c802106d607fc0c5840d840227944c889f112f61d0450a418b8042000c0c58517081919860dd89908317173c1a7946b02960d2c05c836b03fe00840c59355004e0a6c43a418b8316289c3368661143a13dc38245cf8cd223fc2e746758ba219d2352c66d144d19d64c889f1128e25ea2e7c02106d607fc05c85cf144e0dac0ff866dafca288a2e7c2010cda173c6158ad3150a4fc404c8e0c8cdb080434995071a3119a633480970a2e631448c466983fe0dac47f80b90042289c4c889e513e228744bd83010d26026484d8e3909ee09b409340b9aa92559c3af80b7017209e4069801b04bd19865578a5f17b22fb45d581670132380a32fc683101918ae28597428c5315641d945e183ba339499990ea844f1a0cb9486810db6154c29988730bf2089a2ecd859101913a65598acf157a13a456445d5a78a26422e7c5cf13c917463498a1c8b9f439c412906f1321104620887268b8f0a7486b80e301ce19342e345c991a617522e3d1370df1156eaf3855b0b272ff4b588c0317b213a45f1455b8dae43ac3dc943f154e0e3c54f453b88324d3a292c6050c0e165423244f793a60e3c4df44ef8aba5b9a273d81100a229620ffc8ff03fd120631b8f0708bf213c378927901bd07fe87481fe81c3036411c80030d3e038422e8681186a117c09b445d81c23764240405d9cbe01721b2c66b0c7909462c285c683ff07fc35f869f000611749aa8333218608a412895e12ee202ac27780030d3e1174199935503fe0944bb880ab2bc223ec336425183fe117486182392dee4d540bf852709ce1174199800303fe430c11c817f26aa09141b296f704521afc34f98ff04a213be9ca97f3314648b2273c45d03fe430c11c817f26aa5bdc293800308ba07fc861823902fe4d5412283652dee23ec199869f31fe094433644e58aa63814b5e977100620074439445d8042000c22e84e38d7619142c785d90c8a1aec0368deb0de512ae5c885e7171d128ec6e8bb489071a94354987c877751945e241ff877612ec0ff447b8c1a18dc0708681026e180c22fc0df2dfa00c46ec40d980063c1c010920b0aba156c06c43bb8776008400188fb1cde142cb78817f081a117c9aa8333318a2464013829b0a4d117e285840d114e1176353845188a25fdc84244518d4e22dc842440da64a53ea1f9c6a724950fb602a802a87d760744238149081261dc9d68356878b145ca7d43bb80060a2e35f828b0c1a3c1c73683bb078a1e9c33640e18c6e038437843c589620a2a1ddc4bb05150ede9ca8e6e86d34bc46d886bf0bd2631a1b3c5530d9248ac43b91f486cb154ca91887285af3ad41c1428b9cde1a9cc51908484a31aec111c58f299907fe34f931502fd062613680de81b3474c06f40ab8b2a1aec32292a70bad01fe122823926aa008403f40138dda05f4009868c8143098ca6c407d84a226fa037c69130c1017630d97ae804f0e24c108dcc800743a447f8003004200541b5805d076a01f40508b4d00de08fc309889b10b6009c45789d306ca036405540278c26226c11f8941004d036606c89d3143a1a4c873825110ba4f845cc40d998062ff45ae8bab0c461a4cbeb406f81b23214648869300dd03665a680d91912197c56b40d980de1a4c4a18bc715922ff4b6e886281430174001801506d60084050823f0c260362013c51731be0d2c0a585270c363db4149802681b30624514829f14420a2c06c8a1b0bca547c1db9425231e20ec42286290c5627440dc87730f720f0449d80f71222245488a41898d4e1a4411186a70d2256f40c491f10d222e3c1288bc28313237c5fc40a180061a9c010801506d607fc0c480a114361794b10428b980252c45fd41ff804200541b580032cda02860ff80a1144107fe353818881431a448f881fe80fb01740018021002a0dacaf3807d047e184c050828b05ae2f4c1b2cc0904a22e8216bcb4d0c26579c16b8c07173a09445e842d7abce1c42145c6132bce300c5cc8bcd04a3439c36b87b10f4624ea06cc393072e2d2a03ec01506d6579c02e8003004202845a6968f2bce01be5a6889505ae439c42886d70d561e543d8885d100e1e8c88693e115a6301c5ce8bd12e9641b42de938c80bb00849aa833300fa01bc02e98bb108e4c4c204841904724f2a02ec003002a0dac05080d90a92323c6278c890b0a18f402e970281b301f4037802104a2028400a836b2bce000c14580d905ae178c3558c07173a0e5c633915c85af300c6458b992d0a2b3a06cc021002a0dac03e80a12bce000c16b80d900bb008400a836b00fa028414595e700061a7c096922500b90c2e1ff94e91e090b5e55e8c4b16f25a145f1428babce2252128c33302fa2d1c38640a180061a9c00a836b2bce0284111c54923190286010801506d6000cb1088b72c5a02820ffcac718fe2fe4b428b8e8143579c54088b5187a5a1c5ee407d8666008411f8295013e0c2cac4406f80420054001836b00fa028403781ff01b3049c11480d88143008419980a126aa088c093934f17ca10249d64223899a0e7c1999355002a0dac34f8143174907fe03e801506d60084001806f024e) (ReplayFast.packedGroup 6 0xaa60f9958a851b106c20593ce84eb0a6c9e542719cba191435d947f0b523da2125d09f2c422984a0e4247b022015452c424583a603a211fc499220508f62c789170b1e1a3411cc06d0a562272113c6450e05088e24c84970ded07fe1d7829905ed062e14a86bd25290626326864b01d1061602982ba82531aec322806d0de604a4920414b8d76391437985d703b261b20a2c14528f105261d59738828b120c842414398361434607413f9c0a3472095c511139504a6322858f085e127489194de824f10b463540d9aa323102055c24b06a208f4b65402b98e229ec0f18bfc804f56a40f1853d2ce60f0a010c3ad0309004e2578dd88007000cb1c8012802b30e41ff8c1a80270054001802b06664d5434f80d90042379c0a280130d3e00ac00a80030d760ccc06c93550042379c346813f0292135c0158333002a1a7c05540218006036401380150d76050c0a5851f0042049c015818b06664dec11f9355031204ac3e981ff291a0a3409480e883ff1f4c1d792e10253193c0944189802a07fc015800301b2009c0a586bb02860ccc096869f03121a32093c0152e7a1aec0a18df531fe00ac02c8127075e22820c5c3b13049062626287a71775008601081ff002a000c35d80d9004e050c0a58df5025a00ac2c7864531f62f24028840c8297005435d802b06664d54ae598bd2105050e015833326aa00541cf8143316d04ae13585cd088d04a63e997730bb5049e0158333002a1aec9aa869f00b26344b8c838507624eca013c02b0666036401380150d3e000c35d98ff0445009e34f801500564d54199800301b2052c0a197b70536009a06cc015000600acb7b80a1024d035e03583ed2c35017632297d100da58a414786288057000c00a802109c5005600a836b0ea2000a00ac02b09620052015c0150d3e421c01081ff00562874513866d1322590c412906f13c900aec42801480474aa437b40158056005402e802301ae0ccc015937b21865bdc0ff8247025a578401090e90b2610acaf396ab144e0c0441987792ca20aa206bc02b002a1a7c98a88ff01b2035c0ff812881b300ac00a80230056139434f86db0c26036409f81450c1e4c5406b802102560d4434283352c321b0c0c481ab253a50c20c4c0f9057e09d2095c1ff045258e40c440d986a60d6412285c881af008c015984c8047035c01587510d3e008c01590c306664decb7b931501b2091412381ff0042579c09697190b260e14513838d0ba903660ff802b00460ccc9bd90c300425bdc11c812d048a4d5443a95490819035e0158014804700ac011801480bb00ac3a8402380ba00ac011834d066a0cdc06c80d68047036402e83370d1600ac0ff886b19c6008c1be97990122118c9d6946b025358e42034023805621ac02e83350d0a171c0948ce301b207fcb1c802282531c9c070d84107d2499206cc05d066e0cd4345802b05ca00ac3a8869f2d6a036401081ff00ba04b44558335031503660ff805d066a1a14015886b19c6171c06c83590452174409440d98822610206bc14f00961c0202ed63901ae03640ff85cf01ae00ac9bd81ff004203840968c250286052c02e86b7078a1032070c8ff01ae00ac9bd8751269e0fec0ff867481af038406b98ff11fe1a7c6fa802b26f611740ff87510045035e070814b028600ac9bd869f0256428c35b84ed0a321a3430d80d7124e58fa095c0e100564dec0958239004207fc09688ab03173094293840c825700ac1a840e180560d54123822926f607fc34f875108f60384513866d02550386123822903fe03840c4d5e7025321444038128825700ac0ff8a1d05ae18f41fd858512ba0f9a094ca270ffa288a03fcabd181e0264537402b8006062c015834b00fe5a0c9aa813f028a186c09480df11e25eec19191408253062c094802b03fe0dac1a7946b0292101a094c69f0db6184c001818b00fe4a4c87481ff06d6062c01581490252579c001807f26aa0d2c09680210b2610ac51396ab278a17841c6862b0532523203fc507031600ac0a4834f06d607fc03f87a728d6287409589be80ff062c015813f028a0d2c1a7800300421a7c03f8189019e22440bb98591c0a154c439908304b2089a0c4c553033e197ca18407f80061a7c23d807e8257274c198827080ff07fc1b5818b00560524001813f028a04b401081290b26289caf3855b03ba01fc2749367278a2ee45bc41298cd200aa03fc50b0b024d842ac8fc88057141c0c5802b004201fcaef836b03fe04a4123834902560fac87484068253062c015802100fe234c001836b03fe0d5c3458685066a0cdc27783eb28d65e0c20392290d865fba03fc02b0316000c0108129024e01fc1ab4129831600ac00185532d7a234c11c824510e501fe2a996bd0d161a142ec402b8316000c1b581ff005604a4123857b031201fc203457b825207fc1b58247045200ac001869f0af611ec203457b83fe0dac0c580030d3e211c1fd847b05af287435290be8253000c093835719c604a2138c9bf13e2288c4ff86b30b0a131c416412983fe0dac0c5802b06ae0cdc1f5946b080d00ae015818b00060cccb4188d302520ebc841412986665a0c34f86db291a0b5c14c8557239500ae0c588d30af608e4123824504e25804015802f10ea1094094857f1c4515ee0c5800300420d5c34283372c3201acb0081a92c36)) (q (ReplayFast.packedGroup 6 0x28cc199c1e30a220faa130cadb16aa2d44a0e812d269e43445a94027817210ac22b860d004e025c2f2826108f61aa427289f31cda037c60c8a6305f2078c19991a08a572c147368b0a89cb2f6c7368bd688f72da47368b6e84c302e400186bf0d2211ec130839709ba0cacad0898506320d9412791db18451376a878b0084c3000c5788bd52b422614bf082612a1d11ee5b28b4f1492078cb9540278856115c84f80b90006009c9808b65169e292454981e306325f8459f945701be2dba013caf115ba2c0451a86a903c61b143218843108a0e5c3ff87b916161444013445788f6179404b80b9085651ac037845709ba139426e85e50d22214441a95a121ba1f64aa085a10a4e14ac2a845278a4e23c22a8c6bf0d2231dc5418ad121da5f843d444e581721aa4306869110963a14ad095d70fde142c09684e5213239b4224978f17ee4d6c5f744e5980a23ac55544dd86561a449ab90e710a25684aeb87950f62217486e812d2a821674116881909ba13941cb9693184653c487580f7219d1396348885121ba55042d088350fb2142cad086a90bca1394295d0990a4f112423544e58dba1afc3488bdf17e62aac9ad97e117d21ea4ad54457817210ac23d806f0bca025c30684e508ae39b4c35445781722e6c5ac8b8908ae294a272c69126ae439c428884b0dae1ec486e91610ef613bc2938f09050214ac9f48b452fc21394b3e8a988a5759f452745278bca59f45c444efacfa2d52272c09928f501be2f280970c1a000c27286a900de13bc2938e6d01be28fc59382f903c65f12293c0031d5d13be0018afd1cda2be2037c65526ae13bc0378a3b11b623740ef44efacfa2bd2272c60d15b62b845198ae503c639b4b958ae888f710ac23d962101721174980941d07f6139484f812d269e13bc28380df06322a648688a968a0f04b49a78b8d14ae5c8c5c244ef96be23ac54844e588ba0ffc9809621213e2a544758b7a88f7588405c909f00062b6c5708a3315d2115e06f82f90a221eda215c4bb0006139421585e9160e17a45b58a65267661bc606442b89ca115c00184ef0a0e4c0484f80b91526091c23d96210855141e27284ef283a427c524813516c113be272800309d3427c56e447b817211ea272c45700063b8ca3586a70172131427284e9085a17a43288b9e89d317a435380b90d22439c428884b085a1ec486e880722c22d6c52a93e91696091c54e822f09cf0d1c1a0812d0ce6169cac944e58bd202e42dc8a4115ce2bec47488e703be07863288b3c83bf1a44a9983972136077c0f082bb22b60b542488dfa898b17a43538691098a135c24198a1189a0cac0cc94d9071a093c8ee44d78bd21a449ab90e710a21e5442e90dd21ca135c5f098a1072e0cac1b144d787fe525ca9584dd14aa513c2ce9540898b2c4c241c3ff2b0511ee123805c88bb1a44925866b1cd5115e001946b0d7e0fcc2f49837301229dc353940b116a10b6195986688572c2c5b78bdb14d22ecc354832b071e190c8598191220110363068e2e87db623c742417f845e422a05cc0b907da51ac189817e878b17942f49809306e556456640b987da51ac05c987126ae0fb4a3598a5017310b42f285e9017210341e2946b08560fc4b32442b8bca620cad08ad0817302e41e2c3ed085610b42f483c52eb102e61f6842b085a17a405c845707e25d6222bc69110a243742f285e9000651ac22b9809172e550c56644578d22212c83d86c10a16000c1f6860d26921884ae2853d06a62844be78a06885b588421583ed2ee90f1630c83f1078910aea3c85e90bca4d5c514860d2e2a2892206c003167a2ce41f8c60d2e290fae34890fe849717a49ab8ad52ab22e7a05cc3ed000651ac05c83f1049610342f497dd1e220faa206d0772bd60faa125c24b07e30fb405c800328d610341f885e9312259fa1f8d07707e102e600183ed28d610ac216860d269218d41e280b930fe115c788941b1bf22dca22bc1510bca378c9ab80011822264c04c8a82885b092c215c00307da51ac206860d269218d4c3f89a30bca4d5c59c440d800651ac2064411a9aa13f42e2440daf22258cbb189a2880f623c84243ed800612eca358ee307da101c20685e70a2e28644d189b90d3a025c348885121ba36a4337812d09a213ec20c953d04b63fdc36d440da8d6286a203d44b07ce17a44de95a1131d0fc69ab8b3c87db12eca358ee331460fb478883eb13450fb625d8ee328d6628c2f495eb07d60f9a09fc1992866536409f83a911450faea0d8df931410f9e2f489a6878b0c54a5f93c705890aa649a82a907ad08f635d823c873f163c48b437f8b2a115a02fc4cf00bd0df680d86cc86d71ab4b9f436580065f6a1acc69520650d5e458957c804b0144012435586fe224c44342578812095a1a9d6af26b50c961f89478862723c406f8637063a0c4c1929141075a1bcc8fb86850cf247b42ae8c2108f50d4614a97bf2a21033645885510199091e14a9811048e139c00c801d269e0d34344950d267d0d361d0905508c90d2e14a85b5070e5d0424f968886930d948424337956e2a2c517976115350bde16b927b05ed0cd617a83d681a303440f8817527ea06aa199c51118310cc62c4860f0c1218e4381432387ea180a035c019028e01aa17bd6f505cb5f0c15f42d783f2254a15fc1f9261a3f2215dc6913031) (q (ReplayFast.packedGroup 6 0x15a6349863e8ab754c4a484549828e580c27c453b828e106427c452d828e14ea25cc6930971107e02f879d083e051c27d45279676178c59b4507a6a24f0a274d78b0ade2682262c50f181511ee02b824c88ab5b649d7406b815201aa208c80f10ba1042161c08f05850fcebe99446878b007c9a382752b110bde05793930a0e06aa125c24d042e48f211cd19b2711088630890970a4d0296001822109760fcc052944b0b32628c1aa8221014a0fcc2f483152dc20e34309944b09d2028c11c86a7256607e404b824b25a249ec4d386c710761e243b984e513a1029611084bb0b320d541f982210af607e404b80a50a16600424b84bd05ae074c841855b26320bd41d282f70a5a05ec29798a30c165e4c30d40a58af608e411083f306aa07e404b83c50b1e0294b9d8497097a0b5c0e985690ab65b6498c9472814b17a40528b07162646b459e40a58bd202944de423987e61664110857b0bd204fcbf542218af60fcc2f2809706aa088422a83131b9e5d2426286210c6a1fdc0f793b1071a1f2c11c424b8d7e16649ab8548844315ec1f985e506aa0884189860d26920fc495a86210c761f2c1f8847b071a08e683f8a2484430fcc2f4975907e617a41aa80970af60f14125858f0d760524322943302965364379913b04b60ea40fa90d70c0a08e436c85cb1fae0882125c24b2ead0f162cc83c48af712bc2bd4551815e1844a5f85512e2515ee258845587e617a4bac92f0814b17a4aac898e812b184495992b5012a3f34b3881ef03ea029430890d908aa0f4a052c61121b24acc22e9538812b574404a861107aa4364052455ba3aa0f5a110c2210d19141e08d9710814b0ea41d68507014a11743f545078a0e06ba2a8c1f503de0c5449e828f094e03a21a5c34b1d2514aea2a93af053600ca293c45b2d45141e0d5811b2e22253484044ef823258d2274c1f92e2652fa273c31503f222c4c0096e1019e4594aff44e5a1965824bae44dd86c64f3a26bc87b02fa1b4c7348147268e4be2172c2d705ca4202262c61930e60a54b59447b864224d4c4383d688bb18440c4980e88ab1dfc1438ded275d0dfe81a85c31f6105fe11295f6815b1a4c0bf40a78c220a5452c80ad014e0dfc0459347283e6084c5f818908aa181a22bc32904520982226c5852ac90f9e14a958886c70a6ca0f43558d4e01bc77184af096217a4c5a414b8c8a163c0a543499c4a1b12112c38d0331078691286790cfe3084ae595c903a612da0efc45b074216d4343835480df166403740b9852a5da4324958880df000c01380b903c2077c2f480b900de009c1148691097654dc5b541df844a02e60378add11b20d2457881df017217a42f28b070c1a14ac1cb84dc83bf01bc05c85e909762c1a037c06f03be009c0f0c22920e255bcc5841df804e0d8c03784bb0452077c2d283bd0d22131441986d710121e4427341df8b4a17a48bf8691089901be1b183bd0172077c037845683bf0d8c1de80b90bd2009c114917f09762cd45208ae711d2239c0ef81e109890d8e05c802706c60f9c22e82290d22214486e954109dd117611485e508ba17a425d8b5b30de131222ec6912a6e2d62226d537172d0f9e1b180b90bd2009c11483e7089a41c4348885121ba5504c55444d9cb60fc435f954130650f9e05c85e906c612ec01382290d22214486e954113790d8e05c85e906922bec25d806e869302e41a485e50bd25d5c1f889a4869302e425d83e6866f491c0a64225aaee009a05cc02704520d22013d46b004e089405c967d182d02e600180b8844b000c05c845d044a0cdca3580270d4e1a4442888332c5a4214b3e8e8521ba1f5c6198b8718a2142c6d4832b099604b41b1944f18e6160c2268c6f0bce31b4322814a889b183431b85270646113219bc22528d6009c35380b9066d10ae38a8078866f1a44428962d2cfa3a1486e8c332b322e1a112d46b004e2c9405cc45d004e02e4a3586a708f6089426b933b097613942748a1f012e1a9c3488e2710a2575c28590dd025a0cdcc0a84fb083241ccbfb825b29b10cde348842b0bce30f402e81992ca20cda274c45d044a1a9c25d909f09cb02e4013946b0d222e445ca9085095601740cc96511535135e112946b0172009c22e869115c62ccc25d8b2f213e602402e81992ca22a2a112d46b004e117411289b888f751ac013845d147a009ca358a51065602e4348836314fa427c25d8a7914ee01740cc9651145d0d8e3489357072e0d8c42543238d0e0c8a22ec0b928d6009c4ef442d88920a043044363a0f61e4c1b1442b8d7e52f45544261a5fa43cc04f405d8c2a0172112c6a91d0a142c3489656804f009c13082250bd227ba112c2610856000c274842d213e2d9452481e3263e1174a0e8b6107f604b49a7822516c510b605c909f169d098605c842b004e000c130845708f61394c3780b928d617a422b842d06561aa435f84d72b42141ca0581e31ef222d455d94d90c2a093c8548bb68a0f551c536442d8d5217a453a940b085a30da272c5e9137911ee05c85e917e9115e2f285e9166a2b9c4738b2914822bec47481df03c62cf4199c5112e664efc29e838d1bbd098684f80b9085611741ff83fb2c42000c130845726025074096847b2a9e13941998a9916e22e24123934f114d139652790d114964d3c526447b8a0e2dea22bc00315c2) (ReplayFast.packedGroup 6 0x11a494d484380c6046420980032c65018e75f8fa300c6226c7d2439d9ebe1684832406388723e8424384451b6a3ea4031808911263e7c20985051f4e125c1ce818f022e3cfc42191fa822f125c01e8fa1012e018c08280f3036a50e403a8dc90e2664243a1880130920b347ce80e90722074c08b8f14873b125c21c8fa1090e224c7cf84451b6a00f47d483e10112041444a87130f8a1eecbcf990930923e749008f3f2a0a3e64331839d0985226e2858413157d225603c8db49127104c21f8891957e3e92445d20f1d7d211e08c804b108d2226209884890c321847d348878e2e01d2442c32b30aa36a2368c6d11f491c765078a150bd201bc097975889e313c4bfa8a1c89e3179449044ed9f4e11d67d084fd1f49104e27888851f4611d49b98fa51f3e104c38e90a309da387423489eb0a2227c2276c41309e211d47d2810500a24d842798dcf098658ac24a84d9aae23afa23ac4f11f3e22147d183e10826136422284ed0a3636d47d48ddb1ebe11d490e8fa91f4623c4a6c8baf04fa11a40c28e1c88eb1c7423a931a910b104c0828d3709264c54261471d8abe5b247d344f189e210cc7d28fa10da3140427e8ebf23523e9a23ad7a32559104e38e84131f4210cc24a805f020a3e7c27993730d061a1c368843b086236d4a728fa92d42025c23a90c9233e221223ac03d0d061b44345868708ce136475f88891e7e1cfc443871508ea1efc7d183e10801222608290ab050e22167d386f50dca15ec1ec44138e3a3e94209937309fa3e9c253856103ae140475f471d88ce136422284f11b6a3e7c01e888508723e8444587c30e3a4e249018e1d01ea44447cc48859f3e11146da88851e7d221e2538fa508ce136469b803d0e7e1c543df888b08023e841f096371f465a8427f85ff1f4e53bc2af488581e600f421c92031f421c543df888a910714147d048818afa3e9c43fcfa510f710ec43bc4fd1f4121d627e8fa690e705440a6811f09e521c60c2827a90d74b6c13e48618a0a3afa42dc4ff1f4921260018150908f000c0a948459cf23c52421c7510a3d20e638b9388905b4e8478a482ba7423afa082c105021609f2414c1b9036e3e9cc248f9c90431adcaa892870de5186667086da8bb745c4b6a80328abb39f4aa890e30c32176c2ae93b7087a09e240ec3012b0d206698c8a5b226d203ea5b8b3a8b8b54b42e294aa90134464ac847fd8d2e212c87586d722c207743fe47ff871a1bd4379853d0c4215cc1df865c8f131a5c36b87a3117208a4a00925905f20a04bbd4213842604b486587870f1245843d88df724b1084e0579393035a077410947fd8f2213923f7c31d2e92126493d80ff1d251f7e30992fd052a1a24c8247d98d2a1b5a3e9c1dd21fd0dd6310891306e907b607981ec8f973c442bd94148f6f0bcc83599048c5318a477247b58a8e21849e147ab80921ea691786da8f3314bcbb74741892e5db237ec9a313561bf44d3454d8a9a1d0400185c28f272b8c2f18ae68ecb43341c5454da6e215323b0c50d1341165634985948a9b000c2a6474fac9253c23a0c26328d5170e4d189a50bc6269a2a6c36f04c6170c052946b0a99149e293854c8e7b006cbd845c380060db44d4454d8006268a008c6bf014a0dba002c48f0b8615347e28011000a4724214472d810e4a2a2c1c5210abd0cf62c18a8c83eb0cf40fa80e88e4f01347b14711a672307ca30470d845243d2382c1f92bc9108621085b68df31a4436b957921091bae87790ca86c31abc1b096c521ed1ba627e94288dc31ee43c887a327d11b5608794408aef0e6c25185768d935e3c51546c39f722a7a360d3d50ccd1af6bdd97a88cef3ed427f8ec08c7b123431e457794560e6c4e9453b80ce0224243872a883f06bc0d5811b2f090a465fd8a7903c631ba097c12f012e163c78490990c6a0a44baf85d7043a0fbc20f857b1091107e266853b07e600cc21a95ec85231a8420f8f0a81af4d6c27a84fb09a2035a097d2530a16163c9fb863521323c240978290883f142c78490990af60a4625d841f26560874baf85110521107e0a3979326b61a0c424412f883e006c016821d309e1a0c3cc404d896212ec9188eb105c6015c029867326960a6400e86770c1a013402d8229011e376484c8e230a165ea40ba812f034e51a41c281dd06521a2430186210d7a1a4c36085770ff61e241a08b23220d1b0691f8b1928e22caa35ec59521ce1fec42e857718e61ab4c4986e08cef3764478467580060dba339c217053a4f5431d85f685c7085c001824c858318dc78388f101be042c24982c105c604dc340989d109d0b8e8e1855d24150b06478860d0926037c08586371bb2149401882e323860a741d882c086970ea41a583508cdf4cfc34483a08cdb0ffca95466b845e4a32334d55d2115197e34b94a88c9f1a4c18090888c9362c44df4643a2f25f3231fc05327561b6a31ec0f505a25e8231cc03925b90f66c4983d88c57072c0e6949a8c5353fc77b4619a1c637acaa846078932194a2f0c7910ced1766167914c8bab5fc44c845d1894a477a2e7c02d0b9b006412645cb8a1647fc3d343eb8a260faa2e4c699210d171ebfc80008b6b16d44c845c587f608a42db45b593e20544a0a80b72bde25ea2d3c5892b5d15be2a3856f270a53522cac6950d2e2c3a2c9c4490c11160e55e81351461)))) (q (q (ReplayFast.packedGroup 6 0x36d47cf80450122210c41f8467053e05b203bc0bb258a3afc03b8fa7110610e405d414f887e02ee14482b9017610dc7cf40bb891e063c15c83ef0936082478a80bb1f4e06fc0218e830222053c70e8fa524861ccc3a1816f0a4211dc232448f829e38741448049020a11dc05942b9817613b2144c0bb1f4e053c70e8fa5089218c436f8876817702ec0a784771c3902ee24e80431d06082478a8111029e38747d2810505123e7c15c80b7016a03e40c7801d1b6a490c39a84650e6602ec290925a857334dcb5a4289829e38740828d372d6a4fd2142c121234d08260a78e1d0892041469b8477050a3e9c104818f258e519c6da863101ea49d47cc4209857214c469b8105029e38741428fa708ee3e9410496e7038e4b1c96f8f3f1b6a375c7cf42098572010c9ad8105029e387423b8fa51d064504104946725be54d47cf802709c25e345374209857234dc082814f1c3a0a147d384771f4a024422481a12d7a3cfc0dc848f041236d4079863084130b3402480f900660a7c14782091eda3e5c14496bb0825123e1f78876857334dc082814f1c3a0a147d384771f4a307c43b428588ee1e6400e96b50169053e7d280431d06024c01f82851e7e03bc0cb87551f4e053c78a852f0ac63e7c27082b91d7e44842b58780857306bc436414f850a3cfc3aa8fa700863a0c0cb8fa5029e075c24787370571123e3ab848e850b3e9404880431d061f346da80ed27121d1c78a81950e6a0a140ab8f9e8e8f1f3422487471f4e14bc85547cd88763e847d280431d0611047cf84e110ea4a7485284fb13fe029490e89f88eab112443f87479b6a03b431846df88ee10ec6da80f510e23e62318c6311f4518ee0218e830392073c4228f3e8c633e940218e831b6a00e43a3875524061c4c3e684ff1d7e18c421988768c63124c08284c31f4a010c7418f9f09c213f47d08c1f26b618c479f856d13ed18c632a8091020a4794166863b1f56124431886df10d63e723aacd372d511d1e257853d1f4a13fc75f84fd1f42307c9d086d1ac5614d2321c4331f410a160218e83032a044438987150e861c84321816e82db010c7418f15032a36d4076803900c2044404281051f3e1cd47d28493087215fc2618fa107be20fc9c48fa90e261c543e287430df61c849d182090c863eac0b685fb06e20a14bdd829d1f2d190e0218e83032a04140df81bd1f4e3e7424e8ded25b620e202fc05f088a36d202fc6431f42010c74180f30da21c4c38c87c50eb21d1c0c781971c3a2194297805f1f4d1d1e2498105087e3e7c3a384c31f5260b47d586631052104c7cc914100c61d523a3c56b0af2079c0dc8fa68da3010ca948e828c87010c74184451b6a00e4079975b088a36d407980431d063c540d981910a1611240f3932d1cf10ae60218e83032204447d282b924860e746da448f820a450424980431d061d1c906848f1f32470c17390da891f010c741811103661d1c0b78521020a45042098fab01ee079c3218fa5091e10e47d0448f83660214033848f0421190e2b584930ada15847d3441385d20bd47cc80631f390ae60218e8301e61cd47cf85630a4239e20a7c1b300863a0c088814f1b6a03cc8ce87350e8e3e7c0b781578a42158a0a7cebf0a0202ae21d8fa080c703dc8e6405f8a0a20aa021c6431f421b447cf8043087636d401e8894808704140218063095e32e470e87190eb2017c75f856b241e3cfc947882c80bf017c20986d1023e13cc15c405f8086055c78a884700be21246da405f9e7e1b447cf84130086018c2b581050eba1c643ac928f1c3a022c02895b11972053c0a6805f30f202aa423c063108e15f47d348498096000c0a6415782ae3e9c423c41310b5055e3688413008641e40ab84f30f5305440a7805721851d7601e873e8eab07447ce46d188663e84321c6d10827018c28b82b980862122119c5171091010e0218e1d1a6e48142098f9f008638740d28f3f03463c540d98051031e018c0828d37016a1ea414f856b1a6e3e6407b81e70eae1d7432186db1ebe0ae40238f971f5208341194413808638740d28f3f03463c540d98051031e018c20984d9888236d2209c56b1a6e03cc0f387570e2e104c7af910b0f523e62209c47d1a6e190a021c7551e2a136479f84131b6a010c7cf8063108e10fc7d24847811a03b40c7856b020a4e2438a87190e421d640f3888f036e3e9c7ce849724da49e441ccf9725063e623aac4d91e7e104c6da80630ad64a3c41c875689b3018c445857d0afe216c7d3441380860e762208f9e8087018c02180ed01de36d479f84451101010e03180431f4a0e7475f8445031e15ac6da857f1e7e104c739439d80863e94031818f0ad604648d38fa7073a36d42bf8f3f0372079c209c8870ead0e7628b88468087142c0218ebf073a104c6da9215108d104e78a80630ad64e2438c8759251e483c79f439d9056010e021818f00c615ac28084ff1f423e9c1ce819f1e7e39cc3aa8721013a119c2348f1d1f450e7603180930afa06aa031c41311263e7c0318889031e0e7423384771c3a010c4218db5088a10ec42384d91f49210e9c480ed25350e760318493020a130c2098d3711221114a06406391263e7c2098fa300c604644238db51f52210c0a7805100ae0e7470e484391263e7c2098063108e36d401e8fa3031e210c70e938901da) (q (ReplayFast.packedGroup 6 0x8264cd826f041226943558659050b0e5c4ca426f93525ab44ca4209a4261ae4b45899d21be26841ff850b0a0d045e3228116837f161c2d784352285045e871838d2aa214f434c968b0ea226844ce8761022e43e20dac99910f2183473689ab132a0e5c25d950f134106ce4d081b32cfa26a20d9d70702da2684b1289aa82db1a644d097070ea2045c95e414f87f605b208bc117132e5c1c4ce887903ba554c0d9899f0db647bc0be94ed2c6a375401697d50bf2176a08bc9a12e0e267442590e720f620ec08b8f3d135639f40a792bc836726843b095f0822f525408b416fae0e26740ee82f7015e187c96084b3238a5c4c0d5844909260b240b291c302ee4d644cf414fae0e2674aa9850b03ba20d43f193671d8a04b41fd814f13360ffc0b6d21d1345053e28590e71076045c425907b1e7a26ac35b8825272625fc25889a70ffe4f1208bc9a920ea2652088c029011e005c048824d0c261822082c031003a093205ed8090a4d02eea49946a8157585ca354075872e4b5a032d3a12f2e1b42031c5530b520bd437a405f8a3e1e9c6ce404980c64064c74404581a60ba4c024043809201940218e8300c636d401c842b00863a0c03a8fa509c2018c6da805f1f460f8401c8fa91bb63d7c0228f3f020a1efc88f840108ce11a470e9535031e06840a7924280eb10e40244063887601260228f3f02c63e8475f804900863a0c6da803900c63afc02f8fa31f42011479f85051f4e42ac290844f24fa1f42031cebf00be3e8c7d080451e7e041469b846700c63e7c2348e1d011601242828fa7092e15f495b84c30c7e5692024c4450091018e75f8fa1087e01262808fa4808b01240dc805f1f46010c74180631f3e011403a80ab088a10e46da8fa101e6480c38b853a81573e9402f8fa30112018c7cf8049091206e403a811710f636d203ac0751b6a012421d844508e901d605e82cd00c63e7c02f8fa30092122405d8fa11b92141475f807501563ea47cc80970196642205dc105087212547d28fa909fe025c75f80e90157017c7d181cf227e18ea03ac10505a60b3c16a8f9d1f2e3eac047919e80c7018c03a8f15011a02ac0e784d900be3e8c02484890372010c741810500c200e407992030e261c643dd82550eb20b340f380e9092a3e84058c3e50a7e114a055c0491d7e141432140758092017c7d180431d06148c73c84d880c7010c741818f032e4b7c70e404980be3e8c02484871f42018c032c4331f3d018e7d3807500be3e8c024848b1f563e940218e8300c636d401c873f0e321d6438a87bf0e2645bc0638485020a13841f0840108ce11a42258e1d1cf2022c78a81d314b603a40658f9708263e640c793a52a6a3d7a031c05f1f46012424380aa809301947d580bb1f3a06dc03a8fa51f4e017c7d1808900863a0c08280491b6a00e4079873f03661c5438c82d327f61c843ac8f9914b606d40e98e1d1e2a0acc0c88735242e3e7a024c0651f5602ec7ce80751f4a3e9c02f8fa300863a0c082806302de012416993fb1f32296c13781d31ebe3c54088819108823ea47cf85a107c2490ca4087c30e71018e69b80ef01ee38743d58f9880933e9c0328fab094a02ec7ce81b700ea3e9402f8fa30112010c74181050e521cbc40087210f0a1d4c0da8e1d01160124031818f032202c478a829f03a603a417487711f31018e0db805f1f460224394872110021d4c0da8e1d0e561f040318f9908823ea40b68f9e836b06dc0218e83032e4b6403181e5053e3e641de80ea836701840d9406581763e7417081b700be3e8c04480431d0601946da8061007244d20d9d1130e7d01961ce80bb1f3a0b840db805f1f46022408b8db500ca05be03380aa80cb017c7d1808900ea3e9405d8f9d036e0b8408b8db500ca03bc07b8e1d1f323ea40b687bd0f8a60b4055416d80be3e8c1f080431d06138402294810802168423381851ebd019602f8fa3011206dc17081171b6a0f840218e8309c20114395872925c61cdc3e091530ea6100423384691c3a012496380f9031e0a7c03192431f3200349f180651f2d045e03080f322261d7205dc0751f4a3e9c02f8fa300863a0c08281d9092e4c647cb80bb1f3e011427083e1022e36d403080f30eba1c5438b87bf080211a470e808b24ee3eac39681b3036a3c541428ebe822f010c74180751f4a02ec7cf84e11f4e017c7d18105022e3eac85792771c3a02342348723029f044478a411780863a0c05d8f9f008a3e9c0ec8105092e4c647cb81dd00be3e8c16d811724f202340458f15034e2d2470e886708d21f1a08bcf991f2e0b6c7cf8fa90cae02acc1685bb0f9102ee7d381d9020a125c98c8f9700be3e8c2198fa107ca3ea404b927724f23eac7cd99091f324e8c32b87c880ef214ca82877c80eb3e9c21f805f1f4610e47d0848700ce02240218e83020a3e7c24b84451b6a3ea40798dc900ea025cc8487131052200416680e903a6075c78a8ebf0322045a02fc0bb087205b470e80771e7e010c7418197029e3e7c02280bb00be119c22288431b6905b623b80771e7e02ec21c805e80ef010c741814f1f3e011405d810500ee387424984770afe10e42618fa1088a3ea40b680e3037e3eac0b7982c837f02443fb416fa39236d20b6c0bb092610e47d08091020a1eb48f2886080ef010c05d814f1d0601dc78a8195088a) (ReplayFast.packedGroup 6 0x1b9a181c39b2bf10a1e873885d0f6221443cb83972b1e0f0c1818286877736dc33541fb8c6a07ea1b3c0e506cd002e07f800a8767048c0b040078c8e001a13ac08f04e90dae288836a875f1a6cbdc436781ce41f21a3c69725790c6e3ba87030502419a186c5c12b0d0ace34b95c6855f1fbc97e4287865653c4a47956f184612440dc935c846710aca3542238c8a53bc30a828f104107f61f383b483f71ae4c11860d2a7506fe30781be81bb179c067c6c5107621043ba870b016f419c3b6865a80cb522c216846e80c751d41178301055e1a5c3c58347032e1fe2011c7870b7a5a9a010c55300da0084011851d019d0086010800301ba018c01180cf1c0a154c1b7806505e65ddc12f801b005a5cec25d9083087e111421c858b03fa01240bb81a880cb000c010836f0046018c067855303f65cec25d843f088a10e4032921d016e07440fe81a9009107f67508e9f1b563a6474d8e7509e22ae205bc1db02ee02da0fdc00300420dbc06e81fb1c0a032c0fe971701d107f632680dd8046033c01085532aa216a437b86830cf21a04299880d03a24e7430281fd075e111406e41fd8aa61bdc2d48683101a38140e8908283f7154c24984992265018e01180cf0466008c06784450aa6018c34186790d6e1bb429985552566037600180210aa6482c2f996b50dee3f2c1d992a905e2629a031ce0500c603742aa908281bb154c37a802101ba07440be8ddc81bb19f42a98537130e16a2066c0ed276a3a52011c0211f8e38142a980230dea1bdc341880d038e04240c440b79cc20126a0a83551e21008e05b85530046034c066402383960084702855300460a1c17a849f01ba0eca011c1cb071a008c05b81fb05e20ebc2a980212aa2000c1b7827d0aa65544001802106de16a4341880d27420594299977f04ee012476f8229144602f48b183ba83f7154c2d48683101a008470281fb01d102de0108e05020e02dc9e881cb25b6088c2d486ed03f9088e0e580210aa6127c06ed48503f902de08385530dea1bdc34182e90a66127c05b40238042154c25d80dd020e5ae461d802281bb00842a980dd0a6e14cc34186f5273a499206ec55301ba008437b85a90d0620349ce870283f7039ca71817d254103762a9849f0c9a02dc066d7b5020214740018021311102de70285531d1a0a1c8fa880c804338142a980dd004207cc98b81fb01d2193437b4021897a02dc06e80210fd60f5a05bc0cd019e0374010855302161fac001949b06ce02dcb9d843f243a05442da80a51e22171a066c55304465b8437a86f705d2042c066422381ba008425e87ea81bb00842a980dd01ce035407284930952088c24c82b31e1900862a980dd09160c3401085331c0a5ad433c80630b5244ec2ff831b01fe471a186ce05091605dc18683ab2105008634184d500421bd2245c80d0cfa5ad2186d6e104460c32208c18924dd06d600197510a36145c50a850b029e06d492a437d8a365d440da8517142a142c8b541b5aea2146c2858517142a06d40c7853d0a7e282c001814f28ee274c34b931b0892517c0b284cd261e27c487f893f109620cc98186d707f645843eb879109f25d74236812d05b203bc3928346836b5d4428d869d036a10441be853d00065ad40a78a1d0d261754245969d3005122e4c8897b26361124349931d13e10df6ba8851b036a2874349851706fa2852208d7510a36282cba8851b0a2e285429f81b5143a1a4c1bec50b220d06d6ba8851b0a2e285428581b5141614fc0019255029d0a1634b8834836b105cba8851b269e04b44df80030367575c0a7412fab3e51e2037c5e50af601bc0978a1082df000c0a7416d9ce2053e08b814f0366268a0a7c14f13520df40a789a902de045c3a8836d02da26620b7d54d022d053eb378a7e822f0a140b789ab029e266c3b589a3036a26a408b848e829f26ac257814e822f045c1adc51d26f905be142816f13550a164d5835b050a26a40da966f13450a161be851b13460a14208848a86b738844d481b50b4e268a142d37d022d09462c495a682df12ec0a7c99d2e0e26843b084c7029e05bc4d193f907fe12c44cd416fa65e1f74b878ec4829f053c12881b502de26a2128d21f1345053e4ce87610dba26844cd84e90ff61f74b29814f1d8905be2cc899d2e0e268436e89a7091e266cbc586ad0ec2131c0b7946f134a170c4ca85850c465174284885d10be20bc408835b04a105be4ce87610dba5e2cb8389a1133253244b3828513322674b8393c51eca05bc4bf448f8b321b744ce83ff0dfa2694245946f050a2662245c6ad0dba5e2cb234411836a26a44ca839726fa266208bc9992d16045a104c3ff0b0a178c2d191bb100a104208bc9a3134a045c4d584bb134e170c3118208822f441408b41b3836a26a48828117036a26a435b90df0a1606d44d489990a3606ca0dac0a5091606d4771448b91f2269a0dac5e50369045e24589a5133257cc08b448baa9a1a4c426951f135106d60da89a488eb3ba481a8501207d119623284890922413a232d04d0916415a229d6f90b61112e1e88674886f27c4bce897a886b0e9c1eb442b8c1a1b04381441fb21238da209c7a71d390e76904962b09f10bde904962b2ddd0b6e28686952c490ae6a0a985685673d0c17280cd8d060332144c0f9083d09c63078271243909be47885632439))) (q (ReplayFast.packedGroup 6 0x8cc44f951f12490cfe12c808905260214479841310761aa4362892d077a179c271889e84af022412c82f901be24a418085e911825ae44924085882620ec3ca82590112021c04286a92e961e6c362824f05f2095c167800301be536447485e7113d021600188d12906021c04292fb04521e8ca3594f712110a4e209883b04b20cfc8c48293010a021c04482590d460de431084130f62464c17c86570bee2452149c085010e022412c86a306f2104c41d87950012030c060974b0f360a4c8c4433f84b21afc09542ad8d160ca41a1812d21f61f9c9a3419f8006238a044c259011202940cf889884b7020c04383888113096c47a8083010e022446183a51262123c3bb85c10559022619f88f504b2022424d89308113096447a86a908b224cc042808906aa17a4362883b0ee61fc41a695e90a5224ba22cc4bb04b23ac4037893088271c1c12c43f1800622f21d2c083010e57f21c4d2072a810d3646a9483123d0b3e00188ee84b30964454411f8282047a161c47726c10a4e93385bd24d509d699f829506760e1c1d8841084d707642b2425b8006235212cc6990db6000c4624257810a021c981419f80061a6c46286da80d71a1c26884cd099e067c1a6806b006501be037967d136d01beb3e80fd0af61aa42cc86bf1d0a427c037871d09b1001eaec800681fb15ec07e84c51cdd03f63488483298227da04fc3552aee0a54309809f14b20984c7182f901fa02a419d870908220e34b5b40078a5a1b4c0be8275268e0e22000c0012ac20e9c1d298172f51000625d825904ae0fc4190874b28a611043af921d088a001c2a1867302a201247478e8700023a74151983484b348cc99181ef0642398c3fb85f684af0dec2c89452843f299c5ec81e31835067e018819e834b1b5c842879109565504c04419f8c26165c1498100823f00cc9a3942c82031814a24860881f3505473a400784ee001c13f404f83de0f5a025c151012e503c750400784d6047c003826907b604041e982f10396450484c4007809e03e4080811f04ba012c0038e8c8097013c1328e2d0096109c135800326fa067c8ff804919ae48920cfc00326fa013c02580f9084e0994716811f04ba069402481ad03de067a0d2c04f0096109c135937d0825067e00392c281f309a413583da809f047c025826904d609949be825b033e03e40d2818f23fe013c1e981ad2736087c1de80a528d65f747f88f811c8217647e9404f91a6013a10fc0f90f4e5bec4c841bb99ae1b6a0d2c26504d209ac001804b023e096c0cf937d07a60f6c08081cb28d6009c07c81a5012e23b47c141a5809e5b6402482b91d463a847478e7f054e5d320cfc19f0586013c8ff937d0c261e9c6b686da833f184ca92411f84d209948359227033e012c135800304ca4df40d280a50376009c8ff811f314a136481141bb8962109c052937d03761f2c26c91ff2fba408a0ddc4d91d4106960cf906b04d209ac132937d034a12c426c89911f063fcc1508fd4834b067c835826904d609949be80f90cc2136408fd561023e0964014826b2646072cbd4419f84ca51aa08fc26904d663d2027c4fb009e5b5a025c26904d60f6c0d2804b04d2000c1328101033e1a1c08f983902a605349b984cf03de06ec0198259043a03a424c84a71bb2182a0cfc26904d6000c08081a5009609940dd821f24e6067cbc281ef005a63d48ff937d04ba172c074842f28664df4300855f08b251ac05283d92041087e22084f2837724d4b8282c3124d06960258269000609949be868b043e04740a9814d1f2a095c0d283f3082e023c04b82c303760b3a12bc04b023a054c0a68f0f04ad150e27d804b08dd14de83c979329fa13d2298d62b07661a32293c49910451426c138e228a0f4b6c9ec44edacaa42d2255d8370bd212aa274c8b52fc65fa226cc4f1144228642f48a22833f046c95c819f0f51135654d80a5153d132e35c871089671a549b5909b0e161ffa24fc00316210b3e46480a511990836167820d277908460dc8491042102ae24f80ab1396008c4ea82db036a271a24fc12b093e4df44e1449f935a02ac4e5802313aa000c0a786972abd02ae095851d26fa02ac25d89d0815704acb4589cf004627544e180ab2d0e26b2011c0231396553409540ab8d2e05ba011c12b0aea274409580232ece2712011c0ab139e04ac0119659138d008e01192510a1a27342c4860f0b5e0fec76287490fc211243859731267102aeb9a812a804704ac0558003029e1a5c0da92131cfa42944d689cf13aa0db44e1820b2a0627249ad812d110a008c6d440ab815627344e3812b0006053c24f89d10aea27544d6832b0d5e12ec4e58695098e143499787dd105e166c762449f815627344e3812b0bc6273ca37968b093e27543a88645029602842ae449f8256273cb4582db139502ae001814f015626b2095c9d30256274424f85e9135a2734a3580032cde08a40a798d5259104ae24589d513a604ac4e680a5041612eca8789ca825712ec4e9946b045204ac4d684a9a59205ba24fc9d33182122e4e98003029e122c4e686910ece26b224dc6910ecd123ea3590dd2a4d122e4e986a70006053c245812b1c4d122e35380211392132c0a78691135a0cac849909f10a21674ac6446f90e613ea216c5a5029d10ae34b940111721b5c17c82290f465d4c16243e78a86) (q (ReplayFast.packedGroup 6 0x1e001814f077a1a5c031807d0256013451388510dae43743bd800700d651ac114834106525ae44c887f32732419a035ca2313e2000c0a78697144e214440388351156287426c90bd2bea431411485d507f627fc1be824700d613ca003c00700c601f4095804d144e000c0a786970dae1dec0448a1d010e163c60f946b24ca0e84114828120ce2642044c58f0006053c34b800700c6013451386d70ef6214486e807d02560ef42cc8087183e0e844c885d50fe6419c1a0838d05020ca41c14087801216e4001814f0d2e50cc5158287137d013603e812b000e000c0a78697009a4264405899110a2437404380891439021e2b1942e809b288c03e812b0006053c34b885121ba0134bf0822901f101360038063009a2644001814f0d2e27c44288807143a1754335865f07f60ffc09689ff036a13ea026c9910c1a27c4001814f0d2e1624a3591bd04520fec1988065009a25ea03ec003029e047445c85d50c2608a434b807c80c7000c0a78063015622e403180ab010e08a427b8007141625ec0b38003029e0cb43cf8377025a50543d1841d0185021e03184b109ee02ac001814f077a1a5c10987f31321018e00183bd00c6021c5138eb1015e0a5402685d5262a19d469140af810e289c05c93af026e02bc12c8a2a817319ec30b40af800e282c001814f0d2e188431b8a2b07ce12bc50a408780c618440038a0b0006053ca0b89ff010e02e44c896b9015e24f41768a1d05f25c4caaa94f681731a5c9e28285071a1fd41c3838302ca1a242c992e8810f018c001814f0d2e22ac140829513220c0484593c5045217541c685b70842103c26e40638006053c34b88ab12f6021c4ff819d144e02e45118221143a018ca7b90bd13221ee43c88229055a0982110c0870b4e27fa05cc08713fe02e4adb8a1c817306745138003010e27fc4bd814f077a22ac03194f713221e4430a82ad0171067604389ff0d3a000c0a78697284626441288a1d0dae1e44044d543137d021e4bd8003029e021c50e95572b0a26443d8974f08ae52aa043c003029e04d42e24007810e28ac0108a15033a122c001814f077a1a5c0038233067619d4044817d04421f4cb1a423393fe021c5158021142a0ef4001814f0f4e147c11980871456067424580210006053c1de963b2cf626fa003c087145606742458007143a5ae44c8860f0b12000c45584cd08463ac4513830104b64d1cbd781b52b2e094a12dd7090da61f3a129c087145606742458021077a000c0a786ed137e1f94a65422180421e9a0cec007143a047600180bb029d001e0438a2b00422854001814f0d2e08844f880071c3627fa003c087145600841de8003029e133408e81b509ea04b4a028007091504760da897b0442021c5158021142a000c0a7935b06a614dc0969289260a067408e8437267e50140554221844206d49bb4221810e28ac0108a150006053c1de89ff121a1e9c28f8a23098e161435881df09160884119c97b0402054473d41df8d2e47a2043c003029e094c50e8233144e096c4bd80631322021c09586971156077c4f8885121ca19b44ff84cd2cd608a4123425b84a608cc51380870256000c0a795e91322175440e89be84a75ae41198a2713220c0412983c104b30e5c4df425380064fcc0a742339d62021c09584b113e2000c0a78697143a08cc4c895e912f62144872866d1b9e27fa119ca1d0006053c0bfc22f0183030407cd541137d030600192f7029d021e001814f010e03045138eb10baa22e2060c9910006053c1809185045251ac2ea40878726021c001814f144e03044bd86e110c65afc511973d018753dc50e40c18726000c3fe814e8113054410087e501f1021e0018789029d02160da842681072c24521809915190026209883b04b2021400480c10d5241d436285e7113e020c04380890c2a59bca7282712ed50226044808701065ae4467408984b20224060841310761aa4362808728d608a40418009010a21741cb94f10c42195ca8a8eb707e1021e041800904b20224060841310761aa436285e7113e17a4042885d118e1854bb4954512b1020e004825901120304209883b0d521b142f3889f0bd21ec4180969307820e34041819912b1020e12c808908261ec4060800906020f041c6883b2d26020c04382ab0eee1aa436285e7113e123c0cc82ce81830024044800311a2030448496b9269a22fa060c00311a20024209883b04b202241de806f2a3e17a471e889f2602246c02e88be810312ec037400980122454209883b04b212ec7a889028013104c42e883b04b202241de86bf0d521b14040839729e2523c31080090b7216f40bf870320d619d40214009882620ec12c90750f2a002406180c10c5e206c8b48253033f13fc1af417f84b2104c41d86a90d8a1e54a8f85bd2bee067a040c2590112104c41d83bd0102227ca8f823302fe2564258825781be12ec18c82c082ff5ae425d8089077a096c0bf8257119d096e04483bd059e095e25882c082ff05fca35423384b2104c41d8081113e547c0018955134e5ae4a3588cb02ff08a412d408184b2104c3ca808112be000ca6c89a7049e05fa040c58f01120214040860d10163c2473688cf059e0e944ac84bb0e4e123c4a888bb0e9a4bb2042c25901120a4c04288f3082620ec35486c5125a1ec412b83c1071a0cfc4948637120a) (ReplayFast.packedGroup 6 0x2fc14f853d272210e421f8f5508ca411c01e92030e261c543df911f24123aa401f8e53001611dc0618003243a063c0a78f8d045608bc00789ec8227123429e84650922006408c82c31d5200fc72940b1815a124477e848d092202be21c8ef2815b1224246829f0a7a02b405780b11daa3bd42ff8ecd05460a846f980c31d7902c605884391da102c605880ef88723baa058c439016217fc76540b1853e0a8c1508df101863aea057c0ad0912123405780ef01f202c421c8fec816317fc05840f988724052058c0b108724bba058c091077a4e4407f919f087202c47a340ef853e407c2ff96f32dc6030e02982c2815f02b42448485015e030c80180ef1fca023c17780f9021203fc7ab8e55077e00fc81c91a51d5503e68cf91e52ba640e2077cd93053e0a8c1508e551f1e4814be640cb821242c2061c48d091202e41f78073877a121403940c18a424e848b98e011c920dcc0b84093812638541518fdf26e64b543898743018238ac08c8de4818314847b393a11e3d02760498e15054600dc2338473060e3f7c96a87150e4202740c794e1227a3c7c0ca8e2a8173412c7ff80b91ca20a8c2ff8fe081730a7c16180530bfe3e2c1508fe0815f02b41de8489091a4e440578439229617ec7fe902f077e3d4a058c3bf016240ba057c3bd015e1b2c33a40b1877e0a7c0588e470586014c2ff8f8505423f62058c2a30bfe3f62057d2350a6102b61de829f01d501ce41b8674807f00240dc819701de54a438c875903ce1c543909437111e1d6c88f883f007e01cc38b80ad027204f400681150d2a560411a80b1015e0302058c1b900c24afc8458545309502b60dc819701de54a438c875903ce02c406180b90e2a1c84a1b911f0f7e1c4c3d2883f007e01cc38b80610d2e214441990dd0fae044c06080cb01f2047405682a505b2612c45c95410a960e8a056c697015a422c115800e823b11ac12a82dd023a3b1c9d082671e31047679393a11dad003e08e800f0262101208ec009023a04ea089c0090d2e20cc3eb885121ba03bc0cb803f054e0bec089834104aa04c4197846b023b0ff437d40c3801206e40cb80ef2a521c643ac81e7107e00fc03980c3015f0bec0574113827604f4089956c818700fc0cb81b900e620fca948715223e03041de829f01d6030a07cc1b9032e03bca9487190eb2079c389873b007e01cc4188545072a453a061c0cb0372065c07795290e321d640f38713007e01cc38b80c30a8a1cec030914f30960e5478d86d527423b22065c0090372065c07795290e321d640f387130e8600fc039920d1b5e0e442a09144818706e40cb80ef2a521c643ac81e70a8a06e40cb95290e321d6438a8721286e119c44787130e7620fc14f803f00e60774096914f072a1b5406180cb27423b52065c5ff27423b4c234843f1d9d030e04981a71e0502e600481b9032e54a438a911f007e01cc38b806109220844061914e816306e40cb80ef2a521c643ac81e70e2a447c41f803f00e602e417d80b101870b84060c3c10f7250043ec813c81630a7ca9481970e321d6444782fb0182032438987bb0e86030c6a98ff521360b647e085ff08723fbc0588fec81870bec16683bd053e042c07583271ae6426c81483950722025c892920d1dc23cb40e797a881830ef46b58ff1213603ac1709024817300240dc819701de54a438c875903ce00fc057c5452289028615b82e2812b1a440d2408981961bda043c06f06aa15ac8d5407d892e0912035c3a702ea10d40d481ab1df24f941c3406387521bdc0659164809b01343b58a1c809b001c4f28003029e1a5c2cc8063145601ac4df804d02560ea41a885d52a6d01364df806b12f6018c515804d0c8a01b435d86f3071a14f4001814f00fa285401087a1141501f634b8573280a53dc0c887a32f3501364df8a23009a000c0a7832b00d625ec51391751322184c001814f06564ad44ff9761098e1782035c003029e01ac055832d000e27940318a2b0b32013451388ab00fa021c2ea809513e2022451184d90ab612e409689ff036a035a044c07d00d6001c4f28063145622ac2c7864500da1aec37992332826174424e9122810f01f400389e500c628ac4558613010e01b435d97d911c9021e00389e50c264ad44ff8599009a000c4558a2309b212e42a889f080fb26fc001814f00d6018c515800713ca013451388ab00fa264430992b513fe15444f883ff010e288c2d185851006131cab240878c26052435d80a1114e531489d407d937e000c0a7806b01560cb40318a2b000e27940268a272a8645d43c6878714461f5c8b086450d761bcc1c683cd2eba49640b28281073e22744f881ab0892024c236406b80c628ac00389e50b3201345138003029e22ac1d489bf065601ac2ea8dc70332288a035c3a906960a54a88974101460e1c0e9818880c7000c0a780630c2616642ea80c080c726fc0268a270b32000c0a7869700c6163c51184d919f5018eb21885d29ee1e8c03180ab06ea0c0a031c0030b32001c4f2806304525d142ea4063800655ec0a7404d8006053c02689911d6205fc50e404d809a001c4f28003029e22ac031868911720abc0954063800e279418e804d0006053c45597bb2e9222e409582950fde4f7a026c22928d608a4306800713ca000c50e85d526da024c02692b513fd0136258835913e1))))) (q (q (q (ReplayFast.packedGroup 6 0x15d4001860d1e0e39b45118b21177e1614b7486b103bd027e2ba860d1e0e39b45118637096223c406f84ad0ac6307c292906b036a107c139844680e754bc8b2405180e60144049c4b1062501ce0288003163e01cc0528b8118b651ac1148093013e29c4aa0878f0fc62294b378c2e813f0ea43824093814a316ca3582291702000c58f8c5501265f046174093ab3e39c2039cbbd00e651ac0528c5a80e7000ca498b1e80a3000c028807304ae2c7c5de8c130176316c049822f1586512c2418c2e812745fc2718c6080e7487c049405180a201cc049c4b10af6316a039d21f00a30144504805789760b02028d6b900a201bc0c58c5a80a35ae400186a700ba062c6308b1f18b62fac2f29445013d008e02b96b9141a015c011807300a202bc50680930bd21a9c1a440bf81a60354759409380ba024a057c06f2cfa3142039d6b900e302945024023941a008c5054057941a008c02b807117da01cc0578ac50602000c9578703050251ac114908a8173162490e94b31ed102be5f680af0b12499490e94b329b502be2fe8ac505020c0400192af0c1e19a2039c023158a014462e95a1170501c6506805700a22624039807110de2f9c5be8645015e179c62c4071a8d608a42c4921d0c8a52cc070828100e101ce437807317ce2df418080af0bce3164058d4d9049e089494b95f6815f1aa4180895680e751ac2c493390e0608a4a598c1f050250cc038c07116a62dfc35380dc80e3123c73887770bce419c5f44057941a0144011876b141a01c462e8a0d00e6179c02b8c58812731642f38073a13e2df2038c0a517060cac562822f1b8e288c02bc6bb0c8a5364a1986f3024e0ea484840518006008c5908057000617a42f3805116362c74a7286bb0e21015e011800316421a9c0018023210a2c82028c0030bce191458e4023acb21adc36789db0d6e552c011816f140a27d450189b50656052c503917524a226242e489e88047000c0a786b71cfa142c001869700a2008c4da838f278a262430e842a80a3552c367858d00a204b4029921d2d82102c20d8939268e578a029d42712e101469b389f4807f00fc15282a71a8900fe68f82a31a4100664348dfd054a3dca007c489091a121414f853d001e01cc0578019007e014407c810b053e0ba4001809108724504c2e81cf1e8e3ca490c8e9b02325f2471f81ab029a015c7be85ff054a3f42028c10b05d2000c0389017203e02448a083ef30ba073c7a48f2b2432619474e827b02325f2402b81ab029900fe331829f01d60f441e5839904da099c1b6803f00a2364c69685810bfe4c2c6a682a519950146075866307960e64133836d007e0f4408a93a11eae3cdc90c92091d5500fe9d083d10216198c1748439007e1a0c0b09209005e02e47a980511e6500fea5192b0803300fc246853d0912014c21c80930bfe17ec05f8161053e00640918125058602c434640bf8d061b2c9d08161241200bc05cd3db0a6a13e4009851e8163331c6a582a31ab5024e2ff8fed053e3f4497782a101863df2029c43902c2048408c8f331d4e058c90c8f5280a34864753403f8912123405c80932006121414f8053011e014472a82a71f1e085c04e8f57000600fc7558119250102760e4943a80a317d417785fd011e03fc90b92eb23ca073c7ab8f3724323aac028800302320e740a94053853e49947f282a3054239547c780532f9a1844001824a812717ec2ff848d091202e403884850a7a02740588093017d02c62fd85ff012204240e480b12db2307c9f393a10a6902fe71a8e152de63d0401f8e2b227a4e840d5409d87de0a7c06182028127031c29e96f3012602742398e4f25aa1c4c0588e0b017e4e8470040bf9c52385490c8e2b234a44f4724818f250902c6048810903921154bbf409d9c52385414f8c1f2742517c2198e4f243a4b5405687131c561d0c06081250a69024e05f80c7013a307c2198092815f01cc0078489091a1244242829f0a7a02c405780c50192414c80480cb01de39641518fe90bf21b6a077c00b300217dc98540cb812203bc7ad81090392032c8f294c302be0fbcb5e801281df058409081191e76486475640c9891a124421c90010bee121406484910872123480e8f5527423cd414f92191d525f2472982a71f1a06ac89e40c98afe0424b5484c2818b124424680730a7a12240588091001e1214062905301920c849c88f5501de482475440efa4323cd40e791d2819301cc248848d018a4074829810b0a7a122405880af001e02fc06380c9090a0a7c07783d107963d54b54903727da10fc2b5851d0db6416490e93a1076617e479a82d707163f8c1b9800b175a394c04c874503d103be248848d20a611848af8f550226057a062c491091a14f424480b1015e121421c9025018a03ba08ac3d12d5216049f640ef88720fbc36d8611106e4fb42258580818b10e41f784850c1a20dc9a486748163416c21c8464815f367c21c8d9080e712342488073015e3bf2039c4890a7a01cc0778ef480e712340398cf3130d01cebbf80bf0b72174c039803908723b0c9018713225e44e4058407380e610e476d4073853e10e473297c91be601cc76a82a3016317fc766407384da17fc2f98072815b37941a7965480e71b6c65b8ce8801f02b4058800f09221234829848920ba0fbc0399024801f0ef42468491018a) (ReplayFast.packedGroup 6 0x1a7413480430876359c2df85dd14463c040a78a192dbe27ea022cd71008a1a6c34c84d906225ea2022c0c90d32341c0228ca101e6013403d871922921a9c049875919da063c7408e72808b011433d867904d2599c08140c98192038433c867d01ca07340e385071ade14d404981f10161038633d86d92dfe1a640648d71020e1a6c33c80e9095a4b4426c40c98d32112a02fc6990d3a017a05fccaf103e333205bc22f166102c634d86990dca01bc1ec40938d361a6434e86d90d3e054404940458cf619e40738044814f2e543118b90812701240dd4089a1ce1b5c42e80c880cb1a4c873885d0f2a1aac2c2944f2686140ca4740098d2e5a1c004406381e20a9c182405d8c26088a014c02f00ca018c014807300060d5402e894f016218dc22f405d80ca013c014802f06aa018cc4781130006022402e80b70ce2024c2898b57187e29ac58794c71ce20c0411480a7156d02e61aa8a5114ee39c451e40b780ca00bc1aa806307d90226001804f00ca00bc031802900e612041aa8089161e500c1f54089804e08a435f80890df102c61aa814f13ee2e1c6378a7318da04d42f39420811329dc98f84e880cb51ac114808900ca02fa044c063011257ec7424089acc24872032c065053600bc03985890b1a0c1c11d802680cb1624039860f05061a6c032870324ca192c22983f7268e4c2405c40658d4e00bc14a86bf0052183c2c4869128d608a42d794b307f63a14bb5808900ca2e9a031c0730516089c3078645111a013ca0c94e51296085c388841b01de24e2017c02901fa018c058858f296600ba058c02f00520174001921f016203f42559809012656d2057cdd30499028e19c960e805f044c0518003016e005c145860f015e00bc41340af80e600a40898003014602dc00b80af04320a2c34d858904920384307804f0d7e4f3c9dd93470d1a04941fa832328fe618c37786750a3e1e9cb4d40e18da64d1c98440b7a8d60a2a057c0af016e0924a3540b7822605d40be802900ba1a4403980b721ce20ec070806d0ac210bc9a040e181fa623c04986c6815f044c0bc808d005203f402e86910006186c08e8229015e14ac32292250d36623c0d240af823a0234089817902fa01cc05793bb243a1a6c8dc838101c102be01480fd00ba044c051800305c6093405b8339015e045208ec11302fa00a407e805d28d602dc0a58115b11e024c74240a3852a184c05182c91d260c5c12081150cde024413a4115852a184c05182c904823a4c18b808d0229028e04580a3015209d408ac17902ea1042089c02901fa044c031c6a700c5044ea358e6f045202fe0148003094622e458640938d7e024cbc085e718dd02de01480b181fa0c92049c6bf0a2613a40a2405d80e61202014c04f0052024c02e96b50d7e19d46b8405d809e0174b5c97ec81271dacb168029009e01cc00189d90d4e024c5b98ab7187e2c3c18089010d7e00a405884e8812700a40019085314217a44d395a1157500a6039982b004218dc30684b50de214942ac84c11031005e014801705060932039c0bf00e6143c08a80be80e7047435b807316f2000c0898b1480e7049c049811d0976008400186b7296a1aec350804f13b201cca358229016e4874070828110a220cc86e87791316179cc5689a680e701cc08e40b78d8a20ec42087750e161be454380b7134d049e08e868129490476049802100061adca5a86bb0d42047451196e9162a2de4a6e8c40823b1a8484280930d761adc25d84e8812702fc049811580061adca5a92f2822752d43b340bf8d6e013204ac1050a11024e35b87a6811313140a1401990d200647088e3080e71a04a59404f8ed601cc91280a50d4e013c34e806280e759f408980a5009e2e1c3549085062631bc2f3814b18d9018ebee8e84809f01cc027808909ce07e445881130af2018c05f80930dea0d9ca514093809e19e4b5a4089875a5baa027c0730112038c1d6804f2ea20d5a044c0730126044c04483a905ca03fc15f408983f222c4b70811d0aae0222049c07303f2024c04a86f70aae047204ac8b1075612da049c1f9024622c425b407380e612ec0498027045204fc35380030129024e2578073812601cc0898129014a623c22840738752066409383a92bb6044c00180a5311e01cca038fcd2ba20c7c18786850d0254bc0748e171842117414d81870b9a009a039c115024e0ea4aed81130006078401385cf04da098c03981ff030e0aa42ab9520822b029408a412787520d42091c2e90669044e0108113014a0486c528e6e823b0f5c1ea839923a90456c528e848227044c73780210ed1044ea35869b0226498c9b941138a1604ba063d32107c600f403c8713018e083c964410b8e4e202207cc4fd2c9503de07c8fb281d7072cb2e40df81be5f7c07540c9a9e2523c248839706561ee43c8870f07820f0caa08c2301ee06e4064400186da000207cc57106fd03be271833b075d03ae06f80e90c82199c17386f281bf125c952400980120a1a03bc00900ed03760048dd081a700248a240cb80125842064c00926b9031e00486fa818b002440040c380122152060c009222d02ee25286ef0c5902bea7786d90479027e36e802280a3276c0f18a028047008c5048a0d00460144001826f0aea2c8462e809f186212ec62b80af096230540c583ff158a14341178568815f)) (q (ReplayFast.packedGroup 6 0x1d0494f80ec805732bc0038005008a1b642dc802b08665fec6b1804701ea480c38a87bf2efe10c46cb801d07ba016c30c84e10802119c2348ccd01fe02cc9b095d526320b1202dc69d0d3e53b2015c0050b72001c2238d31008a358c36c827920d643341628d4f23c6485c1508467017d00966538cab092e13f46564007995e001c01285b9008a19ec33c802b087210fc2ee8d8f2aea36146b182f307be03d48d787130e361f143c284292f3e12346cb8da101224adc02d8d1a805700146984007800a34c4657802b1b1e00ec012802b0b72011433d867901b2358c6bf85dd2aea03d4169800705e6480c02f81090e2636843e287ad2f3e365a06cc02b088d017e0e280d8805700146578d9d08665fec02f8d31007601146b180f524061c6c3c287190fda1d6438a87211afe1b642b584af005618642708515004e063c95f91f30e6a346c66681a119fd00ae096802b0afa483c076cda1018313fc67c402b807601146b18d7f07ae00ac68d4025804a001433c86f5195e34c40228d630182149c070d1a31a9d036624680d2818f011407a84fd1ab503060228caf1ac634c46bf8da11b4a03d401d82d3038a124406940ad84720102033cc93234632f2031c04501ea03b465f4035808a09e2012c67b0db2009404780d8804b125c29e8005008a00d40238d85195e358c6988d7f01ea0b4c03181090afa130c23392030e261c5438b87c50f761c843df8041199a4c2c6cb83e10802009428584391b1e14ecbcf844f038206f435887e8804b1b6434f8d9d09c2009430c4063808a358c65780051a6203d401a80471a36480c38d878504f2016e0228d631afe0efc169867f24ae1dc40318d4f053e3334175909101fe01f41c2402b81ea1a6c34c869d05a606dc1df92bf03d62764031818f0ad6144c02d802b043e136c2cf830a80b735dc66292bf0ee2063c14f9466808f03846528047193500d62198005008a32bc6b18d311afe363c07a803b000e4adc2be981b2406119c23e8715199a1c840204007995e00ec0228d6305a61a6c34e86d91a3606dc00384871b2e11e41f48473199a633c0e18618800f32bc0228d6301ea034a002c0450d3619ec33c86990db21a7c01a800500b610cc06682630bba001c511804909320444125860922060a7c14780ad1b1e365c6578d631a82019c24380f505a2031c37a8d7f256e346c0db83bf0181031e01a800504c619e433d805b0866177400386991446012434f869b0222033436c824b0c1202b465782b5199a35040228d6305a2363c6cb848724ba47046d08d1b0372453a056c69b0d321a92024cd3d3051001e01a800504c619e433d805b08661774066869d005219ec36c823f0c05001601a8005000e03bc34d869909b1001e0788035008a1a6c34c869d087232ac6af8d8101ea4b5438d87850092337c13180ad1a7e0a7c1688006809301146af92d50e2a447c01e80610d361a6434e869f0092063c17b8cf7021e01340a7813b0022137c06389b881e300d434d86990d3a1a7c02680c980224e5204dc0450d361a6434e869f1ab2335427089f900220132003c0c90609001601a8229008a1a6c34c869d0db21a7c00297fb195e358c01e80f5013618641318d4105a24b4c389871b0e761e146f280ad0232046c14f8cf919fe0c14898816d000d026e00284391b3a5fec27082290d361a6434e869f13f210b40264005806a011436c8caf1ac636146c7803d07be026c30c800519f2098c078871525a503c60228d6301ea363c34d867b0cf21a6434e869f0bba35048b68da501e2353c37f810d02ba4e84b1a804881e3126434c869d104600a4026409b808a358c07a869b0d3a1a7c13180ad02a235046f2829f031e4b4c08687150dfe1c846a7809b056a3332002cd8f01de00141318d40800b01146b180f52dca1c4c2828da10e76043c00292bb1b4a49746bf40ef8cf619e4b0a40cd8d361a741f48473084900d601a8ca11aca03346b884331ace03bc2dc85bb2eee35d2077cd650866359c0228d5501ea1a6c34e86d90d3e03bcc1383e91ad218e4a7681ba81df01146aa80f51aca11cc07894091ad10336022827c806b00d4022869b0d3a1b6434f8d55194235d416a803d04fa35c410a865725aa5de4389829f0f8a11ecc1681bb1ace10e46b684e113f900d6022827d01fa126434d867b0db21a7c10a82f3006a022c07f948901d20ad40d8860907f64c2c223857f1942359c0778d06806b0bcc10a80fd07f6011434d86990d3a1b6434f8103020e09342ff847b006a35546508cc11a8e06ec15180cd088e063c2858e6f0679041e02286d90bfe0b1a081c25f0b7201146aa8ca11ace35a401e933c81fb011434d86d90d3e09f42e9821501fa33046aa8ca11ae24b549c7871508721c846b684e1037611ec14f91c7259a17fc6b440fd842a1a6c34f9489046e4ee2078cd6508fa3302070c03d0076349a022c045011e1b6433d80d981221822043d7dd01b10116043804481930ef433a40938d3a1a7c9d084ee810f1a7434c804d00521a7c34d868f00224e54965404581921a6434d869d1a0e01140d880e1194203cc02691b100521c640498759031e079404381e7077a62a4b9640ef81e61a6c34c869d009a46c4014871901260bdc3ac818f19da39cc9cf80870a0a14441de98a910b2287a070c6990d3e35c434d867b0cf2) (q (ReplayFast.packedGroup 6 0x111c34d869d005616e4b0380350cae34cc6c385a100774e542f640358b72025c33d869d0db219f42f785eb20ee09742bd83552106180c2aa8c1e805700940028013008e001c34d86990d3e02f49c780370056195c16a8c852ef208bc01a40378cf61a7436c80290f6e3d82015c007000a1a6434d938f0d3e02f40128013005600d669384e10cbd00ae00386990d364e3c34f80bd004a004c015906b006a468c6a4403589c25012015c0050026011c07a92030e2645bc106906b00be3542012c0050026011c07a800724061c6c40a8785001634b46c085a1004a364c01580370076195c6cf85ff006900ee0ad906b1a9900de2dc96070bd6195c6cf4025800a002c6968007002636042d0804701ea480c38a87bf088e1254022906507c2332c201840501fe119c2618d6d004a09e41758035a3463532012c09701d200942c081f32469009695b874100fa344c6bd8cfd098e0efc90c93688027002c0038005086600ac0128013195600d401b8d92806b01146af8d2d0d361a7436c83e908f211cc01a98cf0596332c013805a806f002c0098cab008a357c0028d2d00764b4c38987c50866362c015800707ca4cf49d185b900be367a009c007086600ac0128097008a004c01f804123c600dc02480f31a0a4adc0638d60806f011436c8005006e485c16280070866002cbfe818f01fe1a6c34e8041126e00fc009802b004a025c33d86790d32019c01d92d300aa1c643ac807f010636346a1888f1a1e02742eb84d88107125c03e98cd098501fe34e869f2e21019e219869d0d3e34a402a80392e22334201bc04123c600fc0098005000e10cc031804900ce34a465d803700a9019e36c804505961a6c34e89370d321a7c01d92d30e2a1c8402a8cc7054e47cc0c78155004e0cf466d40558d361a64278933c809300140158025008a356c690803b0c664b72020c03f0026001400384330056009404b80450d361a6434e8467095e11f49d98063036201046ad8d2100764b747de85e3010d010603180411a5232ec243803701a64cf416a82d30b7213f46998d2524ba34ba020c03b25a61c4c38a87bb0e420104a218cc6807f004c0028045007e119c239847d1a5635740568cc8807f004c0028007086600ac012800b012e011434d869d007e03fcbfe847900aa063c6c48d2b1aba109401d92d307ba1c4c38c87c50eb24e8c6cc8499098603a42b581f703625144688403f8d361a7449b8013000a10cc0158025008a1a6436c869f059600fc0aa80270092019c6908cbf19aa01fc04180b70679019ec7c8005004e1b6402282cb0d321a7434f82b9000e0014013802b00161a6434e869f00fe020c02d982f19a2479c19e880f026a3404286830103d9016e34d86790d321a7434f91a3054e0cf4ab5912b19a5012636c804505961a6434e869f1a5635746648cdd054e0cf201fc063008a063c01a8d2b1aba33248d7919b23e500d634d869d07d20334c67803e8027001401580250d361a740098ca907d211e423980cd319e00d401fd6031dda06ba012c2f30091004e0098007008a327c0058433004a025c01f80ff2ffa485c26180e9031e0a7c2b581f7193216043c181d9194500fe0028c9b008a327c34c869d0db20b2c64982a72d5500d664d8045193e324c15386d905961a6c34e89370d321a7c0aa8027067a3252009c433194e0f9424380051936011464f846708fa324c38f80408017142c0038097000a011433d86990db219f421c843f008e00ac01a805b09320bcc02f85b900160b2c16280ff043a03a4a1985ff052a14cc1fc8013016212bc2bf80b300ce063401f80930351019e36c80450596025c03381db015205cc01940b3808a1b6400282c500560bcc2ff8007012e126416580ff01d218848cf81d100ce063c0d4812d071a011436c8005058a0a5414080070d3619fc34c869f03fa0ef405998e720fe27343758b328167011c05f80b31a1a168468040bf9936168465240b3a87203cc67992dd19e9019e34c803f804e0132005c439005600d402d805f0b72001421f80470cf219f4005912b286614cc00980b10056002c848805b05e6001c04b8005008a15fc8418435246a09fa009c045195a36346b0933d1b29002e015805b05e61264310850b000e025c00286d900ce49c4059803f01fe002c98582c301d215fc00e8dd502ee004a059c0070d361b6405980d920fe02fc1c6933681b32b2c2f48ad4817f1a6c34c907f151e029426a839b154902ce34c824f0cfe1a7c56b8a8d153e0cac5d8838d07061b0a033c05b087200aca19805e807f011401f8cbf19760a8465e405f85e6001c00280450d3619ec34c869d0db2181c014906b04be0b14304801b2ad60b0c01f8cbf00ce32ea02dc439005619e433d85d70db23d82024c67b0db20bac30240358af21a6434e851e8057001401a4007805632bc002843f008e01146b192d30e261f1400386990d3a01242bc851e809310e46c7843f1b0a0f7c34c869d0db2368424684290b72141467c81d522521864024849924920bd401488fd2106147a024c1d50b7219e433f80490de20bc49d0906b28b100ae33d86d90056124c24c8602805736746578007000a00ac0228d631a6203d401d92030e261c5489787212ffe350407082f11a6201146b186d9043a016c08480ff1a360b2c666939b23e6064c67f405b811e) (ReplayFast.packedGroup 6 0x277a007c00315ed0036354800f001a42141aa85e70962286a006c00d0052004c6e7800f06aa1aa434897f52319004e01382290d7e000c00785b90d22004c05c80152a6e02f200ac0270452000c1aa86a90d8a39c441d8a8b1606269c3ba83011159004e02b800d86aa003450f400f801a0d540078a7d0026000c599933b188659ec042401386aa00340078691004e08a40019537166500460018b32801f427c0078097000600a435d864529b250cc00886110c2601b4379802709c612841d885cf042a42e4a43847b1c1213ea008c00d001e51fc224943300060d540098011147a29cc7e78f51259220ec11487f1004e41a422d8022802300449f54013804212bc60f401183c60cca007c355143100363548691231a003435f800f0c1a004c17c8015003a093c2fb86210022205a00ec32b05f20e5ca578bb0802b0d540068003001e004c17c840d1659004e32a839706aa1aa498880752d261ecc41e879720ea004c16f819e80271244317881b102617aa007c6912b1e0e5c0058355143500360078397001a0d5425d8a1a801f1aa41aa800f213d00461148364801f0e5c0078027045212a40089291123a1ecc3d7879720f61b8c2de819e8023000cab79402801f0e5c00698a529f212c4148400d8bce4762002c699009a0014006869d00521a6c34f8011143d00369ab80050d361a7434f80c8800f27dca56814e800b001433d86790d32111421d8d711ada359c00380430bba16fcab18a22800f00146b884411aca11146b6869b0d321a741328d230b424e540264005800a19e4003884f0019001e00380050976011436c80bb0ccd003600284bb000e125c00680450cfe1a6434e92ad16ee47ec31681d707ae003c6bc8cef0a02446c6bd400f8d361a645a6806f15450036022800d000e128400286990db2199c25d84bf0872003c00e8cab192e328c00a8c9d06ba1922006c0070942001432a80450db2003c25f84bb0866199c00e800d1aee356467897fb01ea025ca1e807b1a761c6c1798785256e214c686400d801e01140098ceb000e128400284bf09761b64333801d1aae00f403c87130e7644bc00a8d35257600349eb4013807a001c2508005097e12ec02286d90cce007407a80132405007637782f504d5004e38d84390026005600280450db2235c33340138f0a001402286d90cce12fc00386550026350469c809710a600546814013807a001432a989b000a011436c86670c6a004a00ac1cd0fed004e14f80050962011434d869d0d3e025413c400f800e075c00286790db219f425f84bb01be4ab2003c0050d321a7488d8005003a003c0038005096200ac0308655008a1a6c34e869f1b36357c6bd8d8b01ea0b4c0e2848d018a1c4c2238d9d126e18f490180771a7e00e42828d132e22479c667400f800e001425f80450db2004c3338d8f1b42003c2828cf88027001c00284bf008a1b6404b8667233e009467b8d9b0a0a362a003c02b000a10cc0038013002a33c46c184ff1b01005600a80ed1b39005602286d90cce0bd404b97a90362074400a80351ac10056258867d0a6a307c01e80450db2199c00e8d9b1b26122406e88d71a7d004e0028013003a35ea009c0050866004c00e8d80802700140038013002a03046ce4015800a001c0098045002a00d667584ff1abd0056015803d000a004c0e286790dea19f402286d90cce12c425d86550d361a7434f80f505a6291c069829f091218d404a977f1a5614cc2d083d8802700746cd4007800a011436c8667086612ec25f802b0caa003c0038d611b0635f407a82d325aa1c6c3c2830910a60ef4bc48d16801f4ff48cf4007800a195401584bf0976011436c8667000e10cc25686790dea003c6bb8d571a1635fc07a92d50392429c04b871b040a07d43c283bd059a0c22007c0050caa00ac01a84bf0976011436c8667000e05640e28013007a00546af80f505a65de400780d2802b001402286d90cce12ec25f80350056195433f86990d3a1a7c00a8d1b1ac60724853809d0d920814b488f5d1a9e15dc1de980d10ae350200ac02b007a001402286d90cce10cc25884bb097e00d433f86990d3a025c00a8d0503920274c0686c9013608147ae8d451a6a15dc07d8063246d005601e81c50caa03d416992d501a61c6c40a86350d361a6434e86c930fe152c00a85f0802710cc022867f0d321a74bfd8d591b02343404b81c9013a603410286c91eba352469d83bd0aee215a003c433008a03cc00397fb1ab2025c8cf807b1aee5e5438d4007808a001c6af8d9d012e4b548cf871b2f2a35ea003c0450d3a1b6434f856d0eba375c4fb814f0e32063c09a87590026001c66a83bf0c32336404b919e806b001400e80050d321a7488d8d6c8057001434c869d004a446c6554025800a007634c869d09761e9a009c1b931e5002e32b82ba800f1a7434f8150800b011434d86990d3a0014003800b0026007464f8cab017e09e401296071962195ca5e8c84804b001402280070026007464f80bf04f21a6c34c8037190a195c02f8cb0803b002c0038013088e00140238045004a357c6908d590b4201e438d881504f200ac0228d210b42125434d86990d3a1b64bbf8431010e357400e84af097a419465f906b058a02d2015c69b0d3a16e401d4025800a011413c8025000a004c02380f5000e480c38d88150016)))) (q (q (ReplayFast.packedGroup 6 0x301432a83c50fbe2a0c568822f0132193a008c5e30d2639f432a937d282e21f4c0d83b9012e1abc00886250cae189c0328bd7002a2a841e287df14ba251c5554015802a4572032c397002a523c42f88630f2e1ee403283c702de561c061934280cb370c8eb8db8802b14f478986288023178c73e865526fa21f4c0d83b90c0e00443a7806a8023178c349832b00220e5c40b95bb176240dc6e2822d04620bf48cc4011a6fa571c5f9400f9cfa19549be941710fa606c1dc800f0d2e00445f88bff29422fe2008c6971cfa00440448c828023505c73e86553036181c43e937d07720cac50f8623072e2ec412780f6801f1954303800f00060044596839700ca00542a682f92dd9019607b83970021018e031800d00ca019a035c00315f1019eaa68003022d01960068697040e04b42ef4063882e12ec4dd89b90bc626f2030c49325e9017e00c805280b71484840400b8a72002a02bc45b001501560c0800a809f118c005404d8306002a024c17d001500e6269800a802b1aac00a4027869e13b2012c3cf01d5000600180008047009401380231de1009e2dd86e8804b03e477884ff20a5008e33b84ff0b7a414200bd54d0019004e0bd800a801b013400b800d009e009a006c00d0976004a006c2290026016c00b802300aa0124012800d282e2e1c02b85110071004e0128055282e005c013822900b6008c024800d0d22004c5288b91153662bc5b3404fa82e015201acf312086148c81d4019899a002a00bc02f004a012409084bb002e008c0248003004a1afc00c803515da269c027801109c602f4203404f8092000c54586912e3500d602a9417004a012400b85170d22214486e9509025a035a00cc0230092277a00bc023009200940028017006a277a00bc0230006012435f808f0116232400b98e106de006201ac0250092000c4d1802500aa001402486bf0d222144873879710ba00d4027805f06022a6c565909f0ca2136202fc0250092286a027c04913725884ab794f1065600249728c22806b0124012869100aa439c3d88517079250040ee838d006a287cb4989b8806b5d0c0b5829928f9008e0118025acde0152011c05b0092008c02780550d22505c0138229006a214486e816f2a82009201cc04926ae41c400840358006008c02a9417004e173c082805f0a2e00a4c4b80a1049a507c05183a70a6e0d4c0c3402380be013c02a80350a2e008c01c405f80b6013c02a94172e02017c28b806303f2600406b8141097a051c030895280c7015402f804f0d4e505cb80805b307e000c28b80270452625c1268215066e11bc10d84f50d06000c34884bb086617740d240618c360fcc3b7807d0a5e0a5c091860a80bf0154b37803480b7512c02ac76b076e0126017804880a714cc0054049814a0122028d45f0015012603780051dc617a400189a700a20124b3289bd004256845564051800a0da2024c0290c1a1664001814f00924c0443786512fd501264c0965f131d011e1c684dd1545011687386d711721ec43d1906c808347bc005403f860212ca01ec22f077500160029314807700148434037800a5b0a01ac06f024100a600286da804b2e541b58b868047397c26b92b4802b188c869400b8046002c0128015243e4df428e800b26fa142c0058eb1140628242b787b5140e18842654025801600549be851b140a002c9be850b13ea001426392252b0227a200ac9db002a05ba010c697005100560118021005e26241178015001607ec5038065136900860178989140a00844da8eb1045220745044015941220744da400b8046002c00a803500760a7c0128003163600dc25d8c50806f0054005804d006e00ec14f8025006a2f9c5be83971edd00ee002800b284600d40058015004a2b0201ac04d0102002a015c0052449002e01b804d0006002c0158beb18b62c7c0178ac3045e2e04011970d2ab100ae026802b2c42008a017c0052d6900ae026800b0bd22df40018b1b006e00ac5f3400b800600dc0268691001600d4579400b80762e0401d804d002a00f4a358229001600bcacf86f90099002ea358229009a00ec01e96b9141a1a8c01f8301019e46140058b42807f5ae454b403d80062b7a01dc023009a0054b5c8003031e0e5c01d8949163e2b0c247830d0f66217c17f83c329e2523c0dc849101961d642e0918b259215b4739403b872e013435496b9000600ec1868a892b9a01d4a3587b10c4208a418d403b809a5ae400183011512123ca35885f045253c432b8e70806f01343b580708017183c141804d141a1a4400a921d28d6566c114921f051a00dc1c688510502002c247908b152d00e60fc980100d646fa01bc5890c1e499408083e9243900962c4810a802b005450484bb004900560018015029e276c4da802b813e00aa01ac76716a500ae0048a0c804b027c4b889b5002a014450680252d924a42014c0650111009600a89da804351ac5024015802a008200ec0731f99005600a8025003a090c013401da43e009200ac029004a000c00e92af10a220cc86e87d7243a51ac307858907f61054205822902020a0400a9541147211c457f4029800600a45448a97145a502c55a4029804a013c506959f2c4100961aa8a048043013400ed37d0a36147401186dd0abe000c029815106da280c2a38e9e802b293454b948b16c50036006801386aa) (q (ReplayFast.packedGroup 6 0x505c03084092cde01641fd8109001e032405680690d0a02dc001800101ae0052000c0b9025a0034017879d0146028401a80d3000200c401e80cc802b000c03480b9241e003406a809d0e7a12ec077865304be0e14011400d8152030c017807d000600dc0da85950a160774006801500da14f409987d4802b000c0da85950a1643fc001802d002900de00880ed00f900b604a814f0d2a00b45098009142d00b65c587f91531009628680f0802b02bc0da89f68027038404f92e705ea4ebc97a860a80230014008914901ca058404380a901b2038c329802d04be1a0400992cf01ce1c0415882bd0c09004e00880710006004c8a481610886038c073802d010e02a412f8277243a173a009c01100e24e84001805b015e031c0388013010201c400881b500061654057802502c200b48a480e501c610f412f8653083e20d40338de3293e0242009c443294d0046008921d00ea004407a808100e206d41148eb1004a000c0098047029e01fc32f81350029004e03a801101ea01c40da85ab0816012c2d68013256600da009c229004a000c043972502ca004c0a7807300c9012e00193bb0b6603a402540f5a8d6004603a80f9010203dc00880f381ea26da008c003029e01c435685950a160cac0798011011e161404a80a5098e20bc99740f38006053c04c8a0f0a8e03ca07cc1b500e103de001814f00e206d401280f71402287c4e084c70d665cba07bc0250102289207ac2db136503ce19583972c9a4c44386836081e34cc476240918006053c9f58095136e00245094075815e01c2033c0a516ea312424f80091889008e0508022806301d45778090804718a406980231f7d006e018801b06c5011e34a869700cd00060008046801b07ec00640ef800249fa076c1bf00190176006800100b903ae315800c81d30004b6040e780021182070c00112b5037e0008b4081bb00044b540d9ab5a003206bc00129c501a6000806881ab00046f440d380022a82067c001041503360008a8e8197381c00640c980024a72063c0012f0d007e000801e818b0004b4c40c3aa960032060d68b001902fe366800c817b0004ae740bb80024dd205cce7d001902de0b4800c816b000491140b3a4260032058d0d5001902be28e800c815b437c00640a98d720032053c6b70019029600089d8814300041da409f80020ee204ec0010401026e00089d6813300044ef40978002278a04ac00113b9024e00089e68123000457e408f80022782044c001135d021e87e800c810b00044c140838a32003203ed211001901eeaeb951b136501e600a896e80eb000456c8aea80cf005451b405b801a046428d978480a7039406a80e7092e01f2021d65900190076103800c802b005400e800113b227dc90d89b2803b000c0a78001001a005450089d913ee078c1a34015801a553400a8b7b00062c5c19594cf2175005600089d9002a3ac40b789b3004227e200ac003029e27f44d9800100122762000c00d06da010c00a801d02de1a5c0008973297626da000c00d008600740018079010a00940b7937d0a16131c00094cf138228944be938b06561f6c1a28229089a51ac50f4001801a010c042801d26fa142c00180790002378c9b34001800205bc34b94a08087000403c8015010a00940b7869713ee27eca508a008003000403c89fd002a00740b7800300f257ac4de94b9142500963a8800c803b003400e81ef03f200040b7869726fa142c1bd84390ea243f49568683004a00ac870981b09261264029804300b600b412f841f00e9010e006801d26fa11141bd800103f200acc0d92cf079e009487e868303de1d4495690e10926014c24c81650d421a1421c850b077a0dc41c1906b083e010c03387e90ec64042012c00d26fa43f400e81f9088a0dec000800325660094870803b243e11fc0d68083015e1c02012c00d21fa4acc340868501ce124c24c8025070a01ec0d680832f1a0a743054025801a039c9be8751088a0dec00e8025259d01ee00684a726fa1d44222837b0efe0f4c91781850cc9007600e937f005648cc4a9401d87b60c540068087009201e400e93a106b600ac0c78003077a0a242c180731b7a3d2c76e80f300f6459c9cf408787aa0f6c173800d0ea24602000c00100190216a37800c8107000c03c961c81030dec006407580ea441c508407f92ee25e44be94a112e501f68a0805e80f3003428d937c80ef260411789b880eb28442a38a2480e7153c29f8a1680e34294006404f811a013a035d0e7104a441c035865d0a7a36fc84d40458d2e0112037d24f2e1643aa035c69710a2212c87f90dd22c207741df84e480cf153cc0340658d2e22ca01cc3010f721dec01c404f8122002a01cd67720cd006602480190a92012401c80a32b2a580201cc039009e002a031c11b2f4900561ad800c801f003c006843f2421003e006800f09d6000c398812d036500460018021029d003e00792311379003e0318655001e146c00886930bc6505c20c8409303639f49be8b8916b22e6c0018ae526f241ec2a3918329a62a841e28a528023146c73e800f0caa018c20b8b8f170e2e54053800305661e4a007c65500c610cc1fd8441282e10fc20c8417081221f4c0d8e7d26fa0ee400786930bc600446028c771852000c59c801515422f3ca0293ff249e241c4a2812d03ba05944708a82802b) (ReplayFast.packedGroup 5 0x24c04c809b07fe00340128094801b000405282090182023a005c0070006053c51489bd1436008404b4007800202e42858003029e004c008800f2a3604d44b4832b0d6a131c005896d00363c440068001000602e400b850b029e003c00c951b026a001c053803f12c9006e000800f0006053c09a8017000e02e428583ff24a215a44bb822f00ba60c2005c001017200440078003029e142ca8d8135098e25a435a832b0016487c78880570c2251fc0cd8976803300040078089012a0374a5c40118172142c008812d0002000c03d814e8023000400180b92e0e053c005850b002202ac1968019014a022435a84c70036026cac088b92ab6424c9b180988037000c0a7803b010a22e4114822f1c5a026200cc001002602e400580110156000cb83814f0a16005c053801900d626da00cc38f00dd004e00080030172053c005850b002e27f45098097137a131c35a94b9065604b4af5802b13de00440559581143600340114011802e010402480eb0179002e015800a801f000403c400b8016003c0008003002e053c4fb84c90d2a02e428587d5142226dc359832b212655bc9b1957e801f000400180b90a165c1caf8400da94e52941fd94e68017000405c850b0016000c2ca80172be200044fb84c92b0227aa005c017141e000400185952be10006059800b01961a1401380832f2613cc00098ed0b02005c00784bb08120044009800d016a208c05b800309ba14dc1c540138016000425d80cb0d0a020cc768581002e003c00f8f6b2d2a037a008c083004e13cc20494172f260074007808b1b4e068c08f9360801b59bc000800b0106009c279844101961a14058801d0b02003c0019307002214dc39e800d04f24f343b24011819602dc041802709e61024a0b97930162005c000800f0356137406880130031002e0088027036a13cc20484f52f2602e4005800f0036036c07280e109ba018c0da80b9015a039434280bb001d006e00d8005036a02b434280b9282e003c43e80ba8037009c0da84f3081213d4bc980b9282e003c046811b0066006c0da80272f2613cc20484f50236023401980ad0016055c340800f05364982005c027001e013c005805100be013402a977f036a505c2238419017247ac30d80530d7a006e26180c50035002e029800f0016015402185668017003c01480270016010c3168896804f1a0c05f4023808a263a007c043001d00460da84410021003e067800e800306d40008010801f02840da9215036a02b434184f30866003c23a4011802213ca00ad5c10071000600084f500231a0c056400188660002006c027002100060008109019201a402840018812))) (q (ReplayFast.packedGroup 2 0x464c6899300422602007c14f117201dc00480451325003600580070006053c006800f0022004c00489b88027004c4d88397211e00bc4c24013800200244d98209018226ea008c9c1143e00bcad08992801f001c0078a1f142e000450094f313e5003e0008003029e001c005800d001203ca006c001014a) (q (ReplayFast.packedGroup 1 0x2404286d7045e4d7c0444007800e002601d800c800f0004005800700065c1c0a7800f015600440048a1f2b422702004c00910a21b5c86e80770029) (ReplayFast.packedGroup 0 0x143b5800100065c1c0a780070132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36938 : (runProg 6 (evenMask 217) (s36938,get4 s36938 0) p36938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h84 h91 h94 h100 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36938 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7717,(R u1 Z4 1)⟩,⟨(R Z807 u76 76),(R (R Z4867 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1734 u36 36),Z5644,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u117 Z2764 117),Z6928,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z194,(R (R Z3996 u12 12) u76 76),Z194,Z194⟩,⟨Z1023,Z5049,Z1023,Z1023⟩,⟨Z1969,Z5855,Z1969,Z1969⟩,⟨(R u121 Z2955 121),Z7095,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4340 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1197,Z5366,Z1197,Z1197⟩,⟨(R u43 Z2198 43),Z6294,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3322,Z7293,Z3322,Z3322⟩⟩,⟨⟨Z641,(R (R (R Z4769 u12 12) u76 76) u91 91),Z641,Z641⟩,⟨Z1490,(R Z5485 u91 91),Z1490,Z1490⟩,⟨(R (R Z2503 u110 110) u128 128),Z6614,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3547,(R Z7527 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,(R Z7763 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R (R Z4895 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z5740,Z1757,Z1757⟩,⟨Z2825,(R Z6972 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z284,(R (R Z4032 u12 12) u76 76),Z284,Z284⟩,⟨Z1077,(R Z5221 u91 91),Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R Z5990 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R (R Z7135 u28 28) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4372,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),Z5395,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2295,Z6358,Z2295,Z2295⟩,⟨Z3373,(R Z7343 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z680,(R (R Z4792 u12 12) u76 76),Z680,Z680⟩,⟨Z1578,(R Z5508 u91 91),Z1578,Z1578⟩,⟨Z2576,(R Z6702 u116 116),Z2576,Z2576⟩,⟨Z3595,(R Z7590 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,Z7793,(R u1 Z41 1)⟩,⟨(R u84 Z902 84),Z4949,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5777,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2859,(R Z6997 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z309 7),Z4199,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1121,Z5286,Z1121,Z1121⟩,⟨(R u104 Z2076 104),(R Z6062 u28 28),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3079,Z7220,Z3079,Z3079⟩⟩,⟨⟨Z473,Z4564,Z473,Z473⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5421 u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2403,(R Z6442 u116 116),Z2403,Z2403⟩,⟨Z3428,Z7440,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5566,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z6852,Z2629,Z2629⟩,⟨Z3635,(R Z7633 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,Z7850,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z4990,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1911 117),Z5829,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u104 Z2907 104),(R Z7043 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u71 Z329 71),Z4290,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z5320 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,(R Z6162 u116 116),Z2151,Z2151⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7256 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4728,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1363 u28 28),(R Z5454 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2449 u107 107),Z6522,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3500,Z7501,Z3500,Z3500⟩⟩,⟨⟨Z772,(R (R Z4833 u12 12) u76 76),Z772,Z772⟩,⟨(R u1 Z1666 1),Z5614,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z6894,Z2665,Z2665⟩,⟨Z3712,Z7669,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,Z7729,(R u1 Z13 1)⟩,⟨Z811,(R (R Z4880 u12 12) u76 76),Z811,Z811⟩,⟨(R u100 Z1740 100),Z5652,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6937,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4008 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1046 u53 53),Z5200,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1992 7),Z5862,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z7109,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4347 u91 91),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1207 u20 20),Z5371,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2212 43),Z6313,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3333,(R Z7297 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z649,(R (R Z4776 u12 12) u76 76),Z649,Z649⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5489 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6630,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3564,(R Z7537 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R (R Z7768 u28 28) u116 116),(R u65 Z29 65)⟩,⟨Z864,(R (R Z4902 u12 12) u76 76),Z864,Z864⟩,⟨(R Z1788 u36 36),Z5746,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2842,Z6978,Z2842,Z2842⟩⟩,⟨⟨Z290,(R (R Z4043 u12 12) u76 76),Z290,Z290⟩,⟨(R (R Z1098 u30 30) u54 54),Z5234,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z2058 104),Z6006,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z3022 57),Z7157,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4411,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z5400,Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),Z6374,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,(R Z7355 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4797 u12 12) u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1583,Z5516,Z1583,Z1583⟩,⟨(R Z2586 u54 54),Z6719,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3610,(R (R Z7595 u28 28) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7816,(R u65 Z62 65)⟩,⟨(R u84 Z906 84),(R Z4955 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,Z5782,Z1871,Z1871⟩,⟨(R u117 Z2864 117),Z7005,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z316 7),Z4232,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),Z5301,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),Z6078,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7227,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z485,Z4637,Z485,Z485⟩,⟨Z1316,(R Z5426 u91 91),Z1316,Z1316⟩,⟨(R u43 Z2408 43),Z6462,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3446,(R Z7449 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4818 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5576,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z6878,Z2651,Z2651⟩,⟨Z3649,Z7639,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3914 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),Z5011,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1931,Z5836,Z1931,Z1931⟩,⟨(R u57 Z2936 57),Z7055,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4303,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R Z5326 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2162 u46 46),Z6186,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3254,(R Z7263 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z615,(R (R (R Z4736 u12 12) u76 76) u91 91),Z615,Z615⟩,⟨Z1433,(R Z5459 u91 91),Z1433,Z1433⟩,⟨(R Z2453 u107 107),(R Z6546 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3506,Z7506,Z3506,Z3506⟩⟩,⟨⟨Z782,(R (R Z4851 u12 12) u76 76),Z782,Z782⟩,⟨(R u65 Z1692 65),Z5627,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,(R Z6899 u116 116),Z2677,Z2677⟩,⟨Z3719,Z7684,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R Z7738 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R Z4884 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z5716,Z1746,Z1746⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6949 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4020 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z5209 u91 91),Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z5872,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7119,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4357 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),Z5377,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2248 43),Z6326,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3341,(R Z7310 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z653,(R (R Z4782 u12 12) u76 76),Z653,Z653⟩,⟨Z1555,(R Z5496 u91 91),Z1555,Z1555⟩,⟨(R u121 Z2547 121),Z6650,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R Z7562 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,Z7778,(R u65 Z33 65)⟩,⟨Z884,Z4935,Z884,Z884⟩,⟨(R Z1817 u107 107),Z5766,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2849 u53 53),(R Z6982 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z294,Z4060,Z294,Z294⟩,⟨Z1103,Z5246,Z1103,Z1103⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6026,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7176,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z450,Z4447,Z450,Z450⟩,⟨(R u57 Z1248 57),Z5406,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2339,(R Z6394 u116 116),Z2339,Z2339⟩,⟨Z3390,(R Z7368 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z705,(R (R (R Z4802 u12 12) u76 76) u91 91),Z705,Z705⟩,⟨Z1595,Z5540,Z1595,Z1595⟩,⟨(R Z2608 u116 116),Z6761,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3615,(R Z7603 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R Z7828 u116 116),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R Z4960 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1894 u53 53),Z5817,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2869,Z7018,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z320 71),(R Z4255 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z5306,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z6114,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u128 128),Z7241,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z489 u76 76),Z4671,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1336 u94 94),(R Z5433 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2429,Z6490,Z2429,Z2429⟩,⟨Z3458,Z7464,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4823 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,Z5584,Z1649,Z1649⟩,⟨Z2657,Z6886,Z2657,Z2657⟩,⟨Z3665,(R Z7645 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3976 u12 12) u76 76),Z141,Z141⟩,⟨(R u84 Z1010 84),Z5033,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5841,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7059,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4314 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z5341,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,Z6202,Z2177,Z2177⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7276 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z625,(R (R Z4743 u12 12) u76 76),Z625,Z625⟩,⟨Z1447,(R Z5466 u91 91),Z1447,Z1447⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6562 u28 28) u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3522,Z7511,Z3522,Z3522⟩⟩,⟨⟨Z788,(R (R Z4857 u12 12) u76 76),Z788,Z788⟩,⟨(R u65 Z1700 65),Z5632,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6910,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z3735,(R Z7693 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R Z7751 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R (R Z4889 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1753 100),Z5733,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u126 Z2813 126),(R Z6957 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z267,(R (R Z4027 u12 12) u76 76),Z267,Z267⟩,⟨(R u117 Z1064 117),(R Z5215 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5970,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7129 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4366 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),Z5390,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2280,(R Z6341 u116 116),Z2280,Z2280⟩,⟨Z3355,Z7331,Z3355,Z3355⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4786 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1564,(R Z5501 u91 91),Z1564,Z1564⟩,⟨Z2560,Z6670,Z2560,Z2560⟩,⟨Z3579,(R Z7578 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,Z7783,(R u1 Z37 1)⟩,⟨(R u84 Z892 84),Z4944,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5772,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u117 Z2854 117),(R Z6990 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z298,Z4116,Z298,Z298⟩,⟨Z1112,Z5272,Z1112,Z1112⟩,⟨(R u104 Z2072 104),Z6041,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3046 121),Z7203,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4528,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1279 121),Z5411,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6414,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3420,(R Z7393 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1604 u91 91),Z5549,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2613,Z6830,Z2613,Z2613⟩,⟨Z3619,Z7627,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R Z7832 u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z944 84),Z4966,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u117 Z1903 117),Z5823,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7033,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4272,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z5313 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z6134,Z2136,Z2136⟩,⟨(R u126 Z3204 126),(R Z7248 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,Z4691,Z493,Z493⟩,⟨(R Z1340 u94 94),(R Z5438 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2437,Z6502,Z2437,Z2437⟩,⟨Z3472,(R Z7484 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4828 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1657 u128 128),Z5606,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2661 u116 116),Z6890,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3677,Z7653,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z3988 u12 12) u76 76),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5044,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1957,Z5850,Z1957,Z1957⟩,⟨(R u121 Z2949 121),Z7075,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4326 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,Z5347,Z1182,Z1182⟩,⟨(R Z2187 u110 110),(R Z6226 u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3263 u125 125),Z7287,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z631,(R (R Z4748 u12 12) u76 76),Z631,Z631⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5471 u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u104 Z2485 104),Z6574,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3531,Z7519,Z3531,Z3531⟩⟩,⟨⟨Z800,(R (R Z4862 u12 12) u76 76),Z800,Z800⟩,⟨Z1706,Z5638,Z1706,Z1706⟩,⟨(R u117 Z2755 117),Z6920,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3758,Z7701,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,Z7719,(R u1 Z5 1)⟩,⟨Z808,(R (R Z4876 u12 12) u76 76),Z808,Z808⟩,⟨(R Z1735 u36 36),Z5645,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6930 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3998 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,Z5050,Z1025,Z1025⟩,⟨(R Z1975 u110 110),Z5856,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2956 121),(R Z7097 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4343 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1202,Z5367,Z1202,Z1202⟩,⟨(R u43 Z2202 43),Z6298,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3323,Z7294,Z3323,Z3323⟩⟩,⟨⟨Z644,(R (R Z4771 u12 12) u76 76),Z644,Z644⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5486 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2507,Z6618,Z2507,Z2507⟩,⟨Z3548,(R (R Z7529 u28 28) u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3826,(R (R Z7764 u28 28) u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R (R Z4896 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z5741,Z1758,Z1758⟩,⟨Z2830,Z6973,Z2830,Z2830⟩⟩,⟨⟨Z287,(R (R Z4038 u12 12) u76 76),Z287,Z287⟩,⟨Z1079,Z5222,Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z5994,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),(R Z7136 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4380,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),Z5396,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2310,(R Z6362 u28 28),Z2310,Z2310⟩,⟨Z3375,Z7349,Z3375,Z3375⟩⟩,⟨⟨Z683,(R (R Z4793 u12 12) u76 76),Z683,Z683⟩,⟨Z1579,Z5510,Z1579,Z1579⟩,⟨(R Z2581 u54 54),Z6705,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3596,(R Z7591 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R Z7794 u116 116),(R u1 Z42 1)⟩,⟨(R u84 Z903 84),Z4950,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1859 100),Z5778,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2860,(R (R Z6999 u28 28) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z310 7),Z4203,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1123 u94 94),Z5289,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2080 104),Z6065,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R Z3092 u64 64),Z7223,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z476,Z4584,Z476,Z476⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5423 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2404,Z6446,Z2404,Z2404⟩,⟨Z3441,(R Z7442 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4813 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5572,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6853,Z2632,Z2632⟩,⟨Z3641,Z7634,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R Z7851 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),Z5007,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1914 117),Z5830,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u104 Z2914 104),Z7044,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z330 71),Z4291,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5321 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2157 u46 46),Z6174,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7258,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4732,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1364 u28 28),(R Z5456 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2450 u107 107),(R Z6526 u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3501,(R Z7502 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z774,(R (R Z4835 u12 12) u76 76),Z774,Z774⟩,⟨(R u1 Z1669 1),Z5615,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2667,Z6895,Z2667,Z2667⟩,⟨Z3713,Z7672,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R Z7734 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z4881 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1741 100),Z5710,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6942,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4010 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u53 53),Z5202,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1993 7),Z5866,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z7114,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4348 u91 91),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1209 84),Z5372,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2242,Z6314,Z2242,Z2242⟩,⟨Z3335,Z7298,Z3335,Z3335⟩⟩,⟨⟨Z650,(R (R Z4777 u12 12) u76 76),Z650,Z650⟩,⟨(R Z1499 u125 125),(R Z5491 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2541 121),Z6638,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z7548,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z7772,(R u65 Z30 65)⟩,⟨Z869,(R (R Z4903 u12 12) u76 76),Z869,Z869⟩,⟨(R u100 Z1792 100),Z5750,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2843,Z6979,Z2843,Z2843⟩⟩,⟨⟨Z291,(R (R Z4044 u12 12) u76 76),Z291,Z291⟩,⟨(R (R Z1100 u30 30) u54 54),Z5242,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6014,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u57 Z3029 57),Z7159,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,Z4412,Z436,Z436⟩,⟨(R u57 Z1239 57),Z5402,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,Z6378,Z2332,Z2332⟩,⟨Z3385,(R Z7358 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4798 u12 12) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1588,Z5519,Z1588,Z1588⟩,⟨Z2596,(R Z6738 u28 28),Z2596,Z2596⟩,⟨Z3611,(R Z7596 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,Z7819,(R u65 Z63 65)⟩,⟨Z907,(R Z4956 u91 91),Z907,Z907⟩,⟨Z1873,Z5786,Z1873,Z1873⟩,⟨(R u117 Z2865 117),Z7006,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4243,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),Z5302,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6086,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3107,Z7231,Z3107,Z3107⟩⟩,⟨⟨Z486,Z4644,Z486,Z486⟩,⟨Z1317,(R Z5428 u91 91),Z1317,Z1317⟩,⟨Z2409,Z6466,Z2409,Z2409⟩,⟨Z3449,(R Z7450 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4819 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,Z5578,Z1637,Z1637⟩,⟨Z2652,(R Z6879 u116 116),Z2652,Z2652⟩,⟨Z3651,Z7640,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3966,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),Z5015,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5837,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z7056,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z4306,Z334,Z334⟩,⟨(R u71 Z1167 71),Z5327,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2164,Z6190,Z2164,Z2164⟩,⟨Z3255,Z7272,Z3255,Z3255⟩⟩,⟨⟨Z618,(R (R Z4738 u12 12) u76 76),Z618,Z618⟩,⟨(R u84 Z1435 84),(R Z5461 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2454,(R Z6553 u28 28),Z2454,Z2454⟩,⟨Z3517,Z7508,Z3517,Z3517⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4852 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1694 65),Z5629,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6900,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3722,(R Z7688 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R (R Z7739 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),(R (R Z4886 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1749 100),Z5729,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6950,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z247,(R (R Z4022 u12 12) u76 76),Z247,Z247⟩,⟨(R u117 Z1056 117),(R Z5211 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5954,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7124,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4358 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1217,Z5379,Z1217,Z1217⟩,⟨Z2254,Z6334,Z2254,Z2254⟩,⟨Z3351,Z7320,Z3351,Z3351⟩⟩,⟨⟨Z654,(R (R Z4783 u12 12) u76 76),Z654,Z654⟩,⟨Z1557,(R Z5497 u91 91),Z1557,Z1557⟩,⟨(R u121 Z2548 121),Z6658,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z7565,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,Z7779,(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R Z4937 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5768,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2850,Z6983,Z2850,Z2850⟩⟩,⟨⟨Z295,(R Z4064 u91 91),Z295,Z295⟩,⟨Z1105,Z5266,Z1105,Z1105⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6029,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u57 Z3033 57),(R Z7178 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z458,Z4459,Z458,Z458⟩,⟨(R u121 Z1268 121),Z5407,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6398,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3412,Z7377,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u91 91),Z5541,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2610 u116 116),Z6794,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3616,Z7604,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,Z7829,(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R Z4961 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1897 u53 53),Z5818,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2876,Z7021,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z321 71),(R Z4256 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z5310,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z6122,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3121 u116 116),Z7242,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z490 u76 76),Z4672,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1337 u94 94),(R Z5435 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2430,(R Z6493 u28 28),Z2430,Z2430⟩,⟨Z3469,Z7468,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4824 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5586,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2658,Z6887,Z2658,Z2658⟩,⟨Z3670,(R Z7648 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z3982 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1013 84),Z5036,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1951 104),Z5842,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2946 57),Z7070,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4315 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z5344,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2183 u110 110),Z6206,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7277,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z626,(R (R Z4744 u12 12) u76 76),Z626,Z626⟩,⟨Z1461,(R Z5467 u91 91),Z1461,Z1461⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6565 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3524,(R Z7512 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z794,(R (R Z4858 u12 12) u76 76),Z794,Z794⟩,⟨(R u65 Z1701 65),Z5633,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2748 117),Z6913,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3737,(R (R Z7695 u28 28) u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R (R Z7752 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R (R Z4891 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1754 100),Z5736,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u126 Z2815 126),Z6959,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z268,(R (R Z4028 u12 12) u76 76),Z268,Z268⟩,⟨(R u117 Z1067 117),(R Z5216 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2016 71),Z5974,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7130 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4367 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,Z5391,Z1222,Z1222⟩,⟨(R u100 Z2282 100),(R Z6342 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3357,Z7332,Z3357,Z3357⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4788 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1566,(R Z5502 u91 91),Z1566,Z1566⟩,⟨Z2563,Z6690,Z2563,Z2563⟩,⟨Z3589,Z7587,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R Z7785 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),Z4945,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5773,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u117 Z2855 117),(R Z6992 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4119,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,Z5274,Z1114,Z1114⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6046,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u121 Z3055 121),Z7208,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4531,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1280 121),Z5415,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2347 u125 125),Z6418,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3422,Z7394,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u91 91),Z5550,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2619,(R Z6839 u28 28),Z2619,Z2619⟩,⟨Z3620,(R Z7628 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,Z7837,(R u65 Z71 65)⟩,⟨(R u84 Z947 84),Z4978,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u117 Z1905 117),Z5825,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7037,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4285,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5314 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2138,Z6142,Z2138,Z2138⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7253 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),Z4700,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1355,(R Z5440 u91 91),Z1355,Z1355⟩,⟨Z2441,Z6506,Z2441,Z2441⟩,⟨Z3489,Z7485,Z3489,Z3489⟩⟩,⟨⟨Z754,(R (R Z4830 u12 12) u76 76),Z754,Z754⟩,⟨(R (R Z1658 u94 94) u128 128),Z5607,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2662 u116 116),(R Z6891 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3707,Z7656,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z3990 u12 12) u76 76) u91 91),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5045,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z1962 104),Z5851,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2951 121),Z7078,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4328 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1184,Z5349,Z1184,Z1184⟩,⟨(R Z2188 u110 110),Z6245,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3317,(R Z7288 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z632,(R (R Z4749 u12 12) u76 76),Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5472 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2487,Z6586,Z2487,Z2487⟩,⟨Z3534,(R Z7520 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z804,(R (R Z4863 u12 12) u76 76),Z804,Z804⟩,⟨Z1712,Z5640,Z1712,Z1712⟩,⟨(R u117 Z2757 117),Z6921,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3759,(R Z7703 u116 116),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,Z7727,(R u1 Z6 1)⟩,⟨(R Z809 u76 76),(R (R Z4877 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1736 u36 36),Z5646,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6934,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4000 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1028,Z5054,Z1028,Z1028⟩,⟨Z1977,Z5860,Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z7107,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4344 u91 91),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1203 u20 20),Z5368,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2207 43),Z6306,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3326,Z7295,Z3326,Z3326⟩⟩,⟨⟨Z646,(R (R Z4773 u12 12) u76 76),Z646,Z646⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5487 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),(R Z6622 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,Z7532,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3827,(R Z7765 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R (R Z4897 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z5744,Z1763,Z1763⟩,⟨Z2833,Z6975,Z2833,Z2833⟩⟩,⟨⟨Z288,(R (R Z4040 u12 12) u76 76),Z288,Z288⟩,⟨Z1082,Z5229,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z5998,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z7141,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4399,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,Z5397,Z1228,Z1228⟩,⟨(R (R Z2316 u46 46) u61 61),Z6366,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,(R Z7351 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z689,(R (R Z4794 u12 12) u76 76),Z689,Z689⟩,⟨Z1581,Z5511,Z1581,Z1581⟩,⟨(R Z2582 u54 54),(R Z6710 u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3606,(R Z7593 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7796 u116 116),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),(R Z4952 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5780,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u117 Z2862 117),Z7001,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z313 7),Z4211,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1124 u94 94),Z5290,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨(R (R Z3093 u28 28) u64 64),Z7224,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z483,Z4588,Z483,Z483⟩,⟨(R Z1312 u28 28),(R Z5424 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u43 Z2406 43),Z6450,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3443,(R Z7444 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4815 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5574,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2634,Z6855,Z2634,Z2634⟩,⟨Z3642,Z7636,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3895 u12 12) u76 76),(R Z7852 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),Z5009,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1919,Z5831,Z1919,Z1919⟩,⟨(R u104 Z2920 104),Z7049,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z331 71),Z4294,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5322 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2159 u46 46),Z6178,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7261,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4734 u12 12) u76 76),Z599,Z599⟩,⟨(R Z1366 u28 28),(R Z5457 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2451,(R Z6538 u28 28),Z2451,Z2451⟩,⟨Z3503,Z7503,Z3503,Z3503⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4836 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1672 1),Z5616,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,Z6897,Z2668,Z2668⟩,⟨Z3715,Z7674,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R Z7735 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R Z4882 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,Z5714,Z1743,Z1743⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6944 u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4012 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,Z5206,Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z5867,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7115,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z387,(R Z4350 u91 91),Z387,Z387⟩,⟨Z1210,Z5375,Z1210,Z1210⟩,⟨(R u43 Z2243 43),Z6318,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3337,Z7308,Z3337,Z3337⟩⟩,⟨⟨Z651,(R (R Z4778 u12 12) u76 76),Z651,Z651⟩,⟨Z1553,(R Z5493 u91 91),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6642,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z7551,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,Z7773,(R u65 Z31 65)⟩,⟨Z873,Z4929,Z873,Z873⟩,⟨(R u100 Z1794 100),Z5752,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2847 u53 53),(R Z6980 u116 116),(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨Z292,(R (R Z4046 u12 12) u76 76),Z292,Z292⟩,⟨(R (R Z1101 u30 30) u54 54),Z5244,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6018,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7169,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z440,Z4419,Z440,Z440⟩,⟨(R u57 Z1242 57),Z5403,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,Z6386,Z2334,Z2334⟩,⟨Z3386,(R Z7361 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4799 u12 12) u76 76) u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1589,Z5536,Z1589,Z1589⟩,⟨Z2605,Z6757,Z2605,Z2605⟩,⟨Z3613,Z7598,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,Z7820,(R u65 Z64 65)⟩,⟨Z915,(R Z4958 u91 91),Z915,Z915⟩,⟨Z1876,Z5787,Z1876,Z1876⟩,⟨(R u117 Z2866 117),(R Z7007 u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4248,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,Z5304,Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z6094 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7234,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),Z4648,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1322,(R Z5429 u91 91),Z1322,Z1322⟩,⟨(R u43 Z2412 43),Z6478,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3454,Z7457,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4820 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,Z5579,Z1638,Z1638⟩,⟨Z2655,Z6884,Z2655,Z2655⟩,⟨Z3661,(R Z7641 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3967,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),Z5018,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5838,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7057,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4308,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),Z5334,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,(R Z6194 u28 28),Z2166,Z2166⟩,⟨Z3256,Z7274,Z3256,Z3256⟩⟩,⟨⟨Z620,(R (R Z4740 u12 12) u76 76),Z620,Z620⟩,⟨(R u84 Z1438 84),(R Z5462 u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2461,(R Z6554 u28 28),Z2461,Z2461⟩,⟨Z3519,Z7509,Z3519,Z3519⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4853 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1695 65),Z5630,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6901,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3729,(R Z7690 u28 28),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R Z7748 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R (R Z4887 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1750 100),Z5730,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u126 Z2809 126),Z6955,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z263,(R (R Z4024 u12 12) u76 76),Z263,Z263⟩,⟨(R u117 Z1058 117),(R Z5212 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5958,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7125,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4359 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),Z5380,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6337,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3352,(R Z7322 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z657,(R (R (R Z4784 u12 12) u76 76) u91 91),Z657,Z657⟩,⟨Z1558,(R Z5498 u91 91),Z1558,Z1558⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6662,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3574,Z7567,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3841,(R Z7780 u116 116),Z35⟩,⟨(R Z888 u20 20),Z4941,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1846 100),Z5769,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u117 Z2852 117),Z6988,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z296,Z4084,Z296,Z296⟩,⟨Z1108,Z5269,Z1108,Z1108⟩,⟨(R u104 Z2070 104),Z6030,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7192 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z459,Z4468,Z459,Z459⟩,⟨(R u121 Z1270 121),Z5409,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6406,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3413,Z7382,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1601 u91 91),Z5544,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2611,(R Z6808 u28 28),Z2611,Z2611⟩,⟨Z3617,Z7614,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R Z7830 u116 116),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R Z4963 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1900 117),Z5820,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2878,Z7023,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),Z4263,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z5311,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z6126,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7244,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z491,Z4683,Z491,Z491⟩,⟨Z1338,(R Z5436 u91 91),Z1338,Z1338⟩,⟨Z2431,(R Z6494 u28 28),Z2431,Z2431⟩,⟨Z3470,Z7473,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4825 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5601,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2659,Z6888,Z2659,Z2659⟩,⟨Z3672,(R (R Z7650 u28 28) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z3984 u12 12) u76 76),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z1017 84),Z5039,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1953 104),Z5845,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z2947 57),(R Z7072 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4319 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z5345,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2185 u110 110),Z6210,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7279,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z628,(R (R Z4745 u12 12) u76 76),Z628,Z628⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5468 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6566 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3528,Z7513,Z3528,Z3528⟩⟩,⟨⟨Z798,(R (R Z4860 u12 12) u76 76),Z798,Z798⟩,⟨(R u65 Z1703 65),Z5635,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2749 117),Z6918,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3739,(R Z7696 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7753 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R Z4892 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z5737,Z1755,Z1755⟩,⟨(R u126 Z2816 126),(R Z6961 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z269,(R (R Z4030 u12 12) u76 76),Z269,Z269⟩,⟨Z1070,(R Z5219 u91 91),Z1070,Z1070⟩,⟨(R u71 Z2018 71),Z5978,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7133 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4368 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1223,Z5392,Z1223,Z1223⟩,⟨(R u100 Z2285 100),Z6350,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3359,Z7334,Z3359,Z3359⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4789 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1574,(R Z5506 u91 91),Z1574,Z1574⟩,⟨Z2564,(R Z6694 u116 116),Z2564,Z2564⟩,⟨Z3591,(R Z7588 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,Z7791,(R u1 Z39 1)⟩,⟨Z895,Z4946,Z895,Z895⟩,⟨(R u100 Z1853 100),Z5774,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2856,(R Z6993 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z305 7),Z4191,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1115,Z5275,Z1115,Z1115⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6054,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7211,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R Z466 u12 12),Z4548,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R Z1282 u91 91),Z5416,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2401,Z6422,Z2401,Z2401⟩,⟨Z3425,Z7407,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,Z5563,Z1606,Z1606⟩,⟨Z2620,(R Z6845 u28 28),Z2620,Z2620⟩,⟨Z3632,(R Z7630 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z87,Z3882,Z7839,Z87⟩,⟨(R u84 Z950 84),Z4986,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1908,Z5826,Z1908,Z1908⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z7038,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4287,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z5316 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2140,Z6146,Z2140,Z2140⟩,⟨Z3211,(R Z7254 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4704,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1358,(R Z5441 u91 91),Z1358,Z1358⟩,⟨Z2443,Z6510,Z2443,Z2443⟩,⟨Z3491,Z7489,Z3491,Z3491⟩⟩,⟨⟨Z758,(R (R Z4831 u12 12) u76 76),Z758,Z758⟩,⟨Z1659,Z5611,Z1659,Z1659⟩,⟨(R Z2663 u116 116),Z6892,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3708,(R Z7658 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R (R Z3992 u12 12) u76 76) u91 91),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5046,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z1963 104),Z5852,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2952 121),Z7083,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4332 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1191,Z5351,Z1191,Z1191⟩,⟨(R u43 Z2194 43),Z6278,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3318,Z7289,Z3318,Z3318⟩⟩,⟨⟨Z635,(R (R Z4750 u12 12) u76 76),Z635,Z635⟩,⟨Z1485,(R Z5482 u91 91),Z1485,Z1485⟩,⟨(R u104 Z2489 104),Z6590,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3545,(R Z7524 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4865 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1717,Z5641,Z1717,Z1717⟩,⟨(R u117 Z2758 117),(R Z6922 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3760,Z7712,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,(R Z7728 u116 116),(R u1 Z7 1)⟩,⟨(R Z810 u76 76),(R (R Z4878 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1739 100),Z5650,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6936 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4006 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z5198,Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z5861,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z7108 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4346 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),Z5370,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2210 43),(R Z6310 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3331,Z7296,Z3331,Z3331⟩⟩,⟨⟨Z647,(R (R Z4774 u12 12) u76 76),Z647,Z647⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5488 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),Z6626,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,Z7535,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,(R (R Z7766 u28 28) u116 116),(R u65 Z28 65)⟩,⟨Z859,(R (R Z4901 u12 12) u76 76),Z859,Z859⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨Z2834,Z6976,Z2834,Z2834⟩⟩,⟨⟨Z289,(R (R Z4042 u12 12) u76 76),Z289,Z289⟩,⟨Z1088,Z5233,Z1088,Z1088⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6002,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7152,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4400,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1232,Z5398,Z1232,Z1232⟩,⟨(R (R Z2318 u46 46) u61 61),Z6370,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,Z7352,Z3382,Z3382⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4796 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1582,Z5515,Z1582,Z1582⟩,⟨(R Z2585 u54 54),Z6713,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3609,(R Z7594 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7802,(R u1 Z45 1)⟩,⟨(R u84 Z905 84),(R Z4953 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5781,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u117 Z2863 117),Z7002,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4231,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),Z5298,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6074,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7226,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z484,Z4624,Z484,Z484⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5425 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u43 Z2407 43),(R Z6454 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3445,(R Z7446 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4816 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5575,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2635,Z6866,Z2635,Z2635⟩,⟨Z3645,Z7637,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3898,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),Z5010,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,Z5835,Z1924,Z1924⟩,⟨(R (R Z2926 u116 116) u128 128),Z7054,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4301,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R Z5324 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u46 46),Z6182,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7262,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4735 u12 12) u76 76),Z609,Z609⟩,⟨(R u84 Z1431 84),(R Z5458 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2452 u107 107),(R Z6542 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3505,Z7505,Z3505,Z3505⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4837 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1689 65),Z5626,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,Z6898,Z2671,Z2671⟩,⟨Z3716,(R Z7683 u116 116),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R Z7737 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z821 1),(R (R Z4883 u12 12) u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1744,Z5715,Z1744,Z1744⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6947,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4018 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5208 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1996 7),Z5868,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2965,(R Z7118 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z389 1),(R Z4352 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),Z5376,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 Z2245 43),Z6322,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3339,Z7309,Z3339,Z3339⟩⟩,⟨⟨Z652,(R (R Z4781 u12 12) u76 76),Z652,Z652⟩,⟨Z1554,(R Z5494 u91 91),Z1554,Z1554⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6646 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3569,Z7553,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,Z7776,(R u65 Z32 65)⟩,⟨Z882,Z4931,Z882,Z882⟩,⟨(R u100 Z1797 100),Z5765,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2848 u53 53),Z6981,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z293,(R (R Z4048 u12 12) u76 76),Z293,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),Z5245,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6022 u116 116),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u57 Z3031 57),Z7173,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z447,Z4439,Z447,Z447⟩,⟨(R u57 Z1244 57),Z5405,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2336,Z6390,Z2336,Z2336⟩,⟨Z3388,Z7367,Z3388,Z3388⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4800 u12 12) u76 76) u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1594,Z5539,Z1594,Z1594⟩,⟨(R Z2607 u116 116),Z6760,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3614,Z7601,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,Z7822,(R u65 Z65 65)⟩,⟨Z917,(R Z4959 u91 91),Z917,Z917⟩,⟨Z1893,Z5788,Z1893,Z1893⟩,⟨Z2868,Z7012,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z319 71),Z4251,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z6102,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7240,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z4652,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1328,(R Z5432 u91 91),Z1328,Z1328⟩,⟨(R u43 Z2413 43),(R Z6486 u116 116),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3455,Z7458,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4821 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1640,Z5580,Z1640,Z1640⟩,⟨Z2656,Z6885,Z2656,Z2656⟩,⟨Z3663,Z7642,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3974 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),Z5019,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5840,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z7058 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4311,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z5339,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,Z6198,Z2171,Z2171⟩,⟨Z3257,Z7275,Z3257,Z3257⟩⟩,⟨⟨Z621,(R (R Z4741 u12 12) u76 76),Z621,Z621⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5463 u91 91),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6558 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3521,(R Z7510 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z787,(R (R Z4856 u12 12) u76 76),Z787,Z787⟩,⟨(R u65 Z1698 65),Z5631,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6905,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3733,(R Z7691 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R Z7750 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R (R Z4888 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1752 100),Z5732,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u126 Z2812 126),Z6956,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z266,(R (R Z4026 u12 12) u76 76),Z266,Z266⟩,⟨(R u117 Z1062 117),(R Z5214 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5962,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7128 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4362 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),Z5381,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u100 Z2279 100),Z6338,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3353,Z7328,Z3353,Z3353⟩⟩,⟨⟨Z663,(R (R Z4785 u12 12) u76 76),Z663,Z663⟩,⟨Z1560,(R Z5500 u91 91),Z1560,Z1560⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6666 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3575,(R Z7568 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z7781,(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z4942,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1848 100),Z5771,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u117 Z2853 117),Z6989,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z297,Z4100,Z297,Z297⟩,⟨Z1109,Z5271,Z1109,Z1109⟩,⟨(R u104 Z2071 104),Z6034,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3045 121),Z7199,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z460,Z4516,Z460,Z460⟩,⟨(R u121 Z1271 121),Z5410,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6410 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3415,Z7384,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1602 u91 91),Z5548,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2612 u116 116),Z6818,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3618,Z7615,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,Z7831,(R u65 Z69 65)⟩,⟨Z943,(R Z4965 u91 91),Z943,Z943⟩,⟨Z1902,Z5821,Z1902,Z1902⟩,⟨Z2885,(R Z7032 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z324 71),Z4271,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z5312,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2131 u107 107),(R Z6130 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7247,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),Z4688,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1339 u94 94),(R Z5437 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2435,Z6498,Z2435,Z2435⟩,⟨Z3471,Z7475,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4827 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5603,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2660 u116 116),Z6889,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3675,Z7652,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z3986 u12 12) u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5042,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1954 104),Z5846,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7073,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4320 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,Z5346,Z1177,Z1177⟩,⟨Z2186,Z6218,Z2186,Z2186⟩,⟨(R (R Z3261 u125 125) u128 128),Z7280,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z629,(R (R Z4746 u12 12) u76 76),Z629,Z629⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5470 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6570,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3530,Z7518,Z3530,Z3530⟩⟩,⟨⟨Z799,(R (R Z4861 u12 12) u76 76),Z799,Z799⟩,⟨(R u65 Z1704 65),Z5637,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2751 117),Z6919,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3756,Z7697,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,(R Z7755 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R (R Z4893 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,Z5738,Z1756,Z1756⟩,⟨(R u126 Z2818 126),Z6971,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z270,(R (R Z4031 u12 12) u76 76),Z270,Z270⟩,⟨Z1076,(R Z5220 u91 91),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z5986,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7134 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4371,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),Z5394,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6354,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3372,Z7339,Z3372,Z3372⟩⟩,⟨⟨Z679,(R (R Z4791 u12 12) u76 76),Z679,Z679⟩,⟨Z1577,(R Z5507 u91 91),Z1577,Z1577⟩,⟨Z2570,Z6698,Z2570,Z2570⟩,⟨Z3593,(R Z7589 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R Z7792 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z901 84),Z4947,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5776,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2858,(R Z6994 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z306 7),(R Z4195 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1118,Z5285,Z1118,Z1118⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6058,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3071,(R Z7217 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z472,Z4560,Z472,Z472⟩,⟨Z1288,(R Z5420 u91 91),Z1288,Z1288⟩,⟨(R u43 Z2402 43),Z6434,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3427,(R Z7413 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,Z5564,Z1614,Z1614⟩,⟨Z2623,Z6849,Z2623,Z2623⟩,⟨Z3633,Z7631,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R Z7849 u116 116),Z88⟩,⟨(R Z969 u91 91),Z4989,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1909 117),Z5827,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z7041,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4288,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z5319 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,Z6154,Z2145,Z2145⟩,⟨Z3231,(R (R Z7255 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4727,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1362 u28 28),(R Z5442 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2448 u107 107),Z6518,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3498,(R Z7491 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z761,(R (R Z4832 u12 12) u76 76),Z761,Z761⟩,⟨(R u1 Z1663 1),Z5612,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2664 u116 116),Z6893,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3710,Z7663,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z3994 u12 12) u76 76),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5048,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1966 104),Z5854,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2953 121),(R Z7085 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4338 u91 91),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1196,Z5365,Z1196,Z1196⟩,⟨(R u43 Z2196 43),(R Z6286 u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3319,(R Z7290 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z637,(R (R Z4768 u12 12) u76 76),Z637,Z637⟩,⟨Z1487,(R Z5483 u91 91),Z1487,Z1487⟩,⟨(R u104 Z2498 104),(R Z6594 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3546,(R Z7525 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4866 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1729,Z5642,Z1729,Z1729⟩,⟨(R u117 Z2761 117),Z6923,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3762,Z7714,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36938 ok36938)
