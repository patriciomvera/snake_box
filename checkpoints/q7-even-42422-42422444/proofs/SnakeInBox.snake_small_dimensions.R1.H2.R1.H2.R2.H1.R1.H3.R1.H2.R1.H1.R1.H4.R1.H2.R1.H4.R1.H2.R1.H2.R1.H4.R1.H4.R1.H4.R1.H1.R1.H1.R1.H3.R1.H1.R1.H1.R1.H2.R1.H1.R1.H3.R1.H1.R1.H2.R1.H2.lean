import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s20018 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8486529206778466173004) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 675614716265152520) (lf 15369281669) (lf 15369281669)) (lf 5704933443) (lf 3244321)) (node (node (lf 24740957921293) (lf 1130494775062216712) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468971) (lf 7453250294686092181516) (lf 7449468971) (lf 7449468971)) (lf 1153045214564942040) (lf 123157517262902)) (node (node (lf 10537312403) (lf 1130494776270176282) (lf 10537312403) (lf 10537312403)) (node (lf 1548445) (lf 11140923430) (lf 1548445) (lf 1548445)) (lf 62129856929839) (lf 9150404801462079504412)) (node (node (lf 1302559) (lf 1130512369932877872) (lf 1302559) (lf 1302559)) (lf 5436399625) (lf 8121139288) (lf 1035951071677956148))) (node (node (node (lf 1597575) (lf 8486529211176512684116) (lf 1597575) (lf 1597575)) (node (lf 11879637129) (lf 7969741112153366380552) (lf 11879637129) (lf 11879637129)) (lf 52232641372183) (lf 3162439)) (node (node (lf 253969) (lf 1103512759717183496) (lf 253969) (lf 253969)) (node (lf 1974449) (lf 108861583835156) (lf 1974449) (lf 1974449)) (lf 57181383442468) (lf 981896878281670732)) (node (node (lf 84023517546408279781031942) (lf 16845635616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140750240579744) (lf 122058542137406) (lf 140750240579744) (lf 140750240579744)) (lf 62129789796400) (lf 9150611967044938924060)) (node (node (lf 12819095707) (lf 2056296) (lf 12819095707) (lf 12819095707)) (lf 58829979623499) (lf 1941693) (lf 1116992771199549494))) (node (node (node (lf 2483200005) (lf 136347495776342) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 8781505937789120135176) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 51683154083914) (lf 918820095219302428)) (node (node (lf 2214731789) (lf 134699570495500) (lf 2214731789) (lf 2214731789)) (node (lf 3557179412) (lf 87971265249306) (lf 3557179412) (lf 3557179412)) (lf 1108016365720846534) (lf 136348770959446)) (node (node (lf 118757994446984) (lf 1130514568150859812) (lf 118757994446984) (lf 118757994446984)) (node (lf 1613893) (lf 852048) (lf 1613893) (lf 1613893)) (lf 2007267) (lf 123156845740076)) (node (node (lf 1319069) (lf 1130534361507938372) (lf 1319069) (lf 1319069)) (lf 42336164282380) (lf 3187075) (lf 1116992771199942710))) (node (node (node (lf 1368199) (lf 1117019166458445926) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 972852293282758664) (lf 97318390292621) (lf 97318390292621)) (lf 15101305045) (lf 94567328989228)) (node (node (lf 3422773267) (lf 1130491477466808342) (lf 3422773267) (lf 3422773267)) (node (lf 105015642742935) (lf 7453250305681208459296) (lf 105015642742935) (lf 105015642742935)) (lf 61030076604459) (lf 126450951569419)) (node (node (lf 1286173) (lf 1103512761730449446) (lf 1286173) (lf 1286173)) (node (lf 1026937276964839556) (lf 972885278631592004) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 991351) (lf 8486322028001467220020)) (node (node (lf 11476983971) (lf 134706147213392) (lf 11476983971) (lf 11476983971)) (lf 6375989323) (lf 3244303) (lf 126450951569466)))) (node (node (node (node (lf 286727) (lf 981901273039814740) (lf 286727) (lf 286727)) (node (lf 125906229436549) (lf 6272586614173472079880) (lf 125906229436549) (lf 125906229436549)) (lf 14295916739) (lf 3211559)) (node (node (lf 81000833945388945089052676) (lf 1130500272620437512) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 130851279847436) (lf 1450033) (lf 1450033)) (lf 1153045214430691488) (lf 1080963975456096310)) (node (node (lf 117108525670547) (lf 1130507970409906202) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 104465013653546) (lf 1564735) (lf 1564735)) (lf 110620845065368920025317422) (lf 8486457122796149047324)) (node (node (lf 6375612447) (lf 1130525564072607792) (lf 6375612447) (lf 6375612447)) (lf 5973352517) (lf 2056411) (lf 8486529193584326639668))) (node (node (node (lf 1335443) (lf 1117009263874359380) (lf 1335443) (lf 1335443)) (node (lf 96768164659336) (lf 7010528434717234380808) (lf 96768164659336) (lf 96768164659336)) (lf 5973401685) (lf 3244363)) (node (node (lf 647215) (lf 1130494775330652172) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 891794095449096212) (lf 3691421747) (lf 3691421747)) (lf 1099008066820260004) (lf 112159515033676)) (node (node (lf 10134659209) (lf 137999447359520) (lf 10134659209) (lf 10134659209)) (node (lf 1597507) (lf 13153992772) (lf 1597507) (lf 1597507)) (lf 132507124990128) (lf 9150666010240467468316)) (node (node (lf 14966841503) (lf 1130512370872401982) (lf 14966841503) (lf 14966841503)) (lf 99740291233317385855918090) (lf 7986864191) (lf 9150539923744552026166))) (node (node (node (lf 10000375941) (lf 1117015867520909402) (lf 10000375941) (lf 10000375941)) (node (lf 94569476931722) (lf 7969876220142187741192) (lf 94569476931722) (lf 94569476931722)) (lf 122610379350171) (lf 1026906486276390940)) (node (node (lf 5435957257) (lf 1130488178797658132) (lf 5435957257) (lf 5435957257)) (node (lf 1098981675319574692) (lf 7231889373497756303386) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1108016365720617126) (lf 119853881704455)) (node (node (lf 50031738724379) (lf 134701181108260) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 130856782774366) (lf 55531042086981) (lf 55531042086981)) (lf 2023603) (lf 9150566939844758159404)) (node (node (lf 1319057) (lf 1130525565549002822) (lf 1319057) (lf 1319057)) (lf 121509793800333) (lf 3260675) (lf 119852807929914))) (node (node (node (lf 1122437) (lf 9150621013826612281444) (lf 1122437) (lf 1122437)) (node (lf 6936768500368374268044) (lf 7010429357724455305228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14832803997) (lf 1026919677798285323)) (node (node (lf 10403111059) (lf 1130500273559961622) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161174) (lf 130852622024736) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 60480320782378) (lf 1117019160754192486)) (node (node (lf 18143888187405) (lf 1130507971483648042) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007486173379) (lf 999907975236288582) (lf 127007486173379) (lf 127007486173379)) (lf 974951) (lf 1116991671687921716)) (node (node (lf 55528357404707) (lf 1130534362850115672) (lf 55528357404707) (lf 55528357404707)) (lf 7449862223) (lf 3195157) (lf 136347495776314)))) (node (node (node (node (lf 548899) (lf 1080980466318360660) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 693629116385280008) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 48384216547348) (lf 3162411)) (node (node (lf 112710479093893) (lf 1103489669972656136) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124826914795126800) (lf 6272586620770541846548) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7181492323) (lf 15033524282)) (node (node (lf 12147925125) (lf 137999044706330) (lf 12147925125) (lf 12147925125)) (node (lf 12819292319) (lf 130853293113386) (lf 12819292319) (lf 12819292319)) (lf 131957436235982) (lf 1116978477548617756)) (node (node (lf 4228112407) (lf 16443277380) (lf 4228112407) (lf 4228112407)) (lf 5973254153) (lf 2056381) (lf 9150620987438333214772))) (node (node (node (lf 1089541) (lf 126458870415446) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 107761266884616) (lf 1400875) (lf 1400875)) (lf 15101272277) (lf 3162479)) (node (node (lf 1302667) (lf 1130507969470382092) (lf 1302667) (lf 1302667)) (node (lf 3959840787) (lf 90170020102166) (lf 3959840787) (lf 3959840787)) (lf 1892455) (lf 1026937269984591883)) (node (node (lf 14563860617) (lf 1130496975964553252) (lf 14563860617) (lf 14563860617)) (node (lf 13356277955) (lf 13288210502) (lf 13356277955) (lf 13356277955)) (lf 974931) (lf 1008906383632285740)) (node (node (lf 1297054836638056464) (lf 138001460822078) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 981896882577490058) (lf 7919747134) (lf 9150566945342316298294))) (node (node (node (lf 13221666949) (lf 1080983764853407834) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 7969885227341442498568) (lf 26941055131661) (lf 26941055131661)) (lf 9224371956933029675162) (lf 1116978478823964700)) (node (node (lf 10805715085) (lf 1130496974890811412) (lf 10805715085) (lf 10805715085)) (node (lf 1098981675319459988) (lf 108861986488346) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 7047274597) (lf 125359359090788)) (node (node (lf 85232590957989897477251082) (lf 16845684774) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125908377247941) (lf 7969885260326791331908) (lf 125908377247941) (lf 125908377247941)) (lf 1859795) (lf 1026915280154820652)) (node (node (lf 2885984291) (lf 1130534361642156102) (lf 2885984291) (lf 2885984291)) (lf 8707854107422429315212) (lf 3227913) (lf 119853881704506))) (node (node (node (lf 221195) (lf 1080990361923174502) (lf 221195) (lf 221195)) (node (lf 8707709974640019669132) (lf 84671790792716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 123710025195727) (lf 1116991671687872519)) (node (node (lf 14161240211) (lf 1130512368188047382) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 8781415881189735350308) (lf 34638576050203) (lf 34638576050203)) (lf 16175177901) (lf 1117024658312331376)) (node (node (lf 86322065875085) (lf 1130514568553513002) (lf 86322065875085) (lf 86322065875085)) (node (lf 126457663250566) (lf 111057654382666) (lf 126457663250566) (lf 126457663250566)) (lf 7986667575) (lf 1008922876843819060)) (node (node (lf 11611185315) (lf 76974940848136) (lf 11611185315) (lf 11611185315)) (lf 14966972615) (lf 3227927) (lf 1026932871938097228)))) (node (node (node (node (lf 1335429) (lf 1035951073825439828) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 6272640657369000624136) (lf 15503646887) (lf 15503646887)) (lf 9003002018649834406036) (lf 3211569)) (node (node (lf 7527046280383705464964) (lf 1130514566271811592) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 87970862596116) (lf 11879686289) (lf 11879686289)) (lf 15504007331) (lf 9329000506)) (node (node (lf 7822230220957683957892) (lf 1130493677161185312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 17248542897) (lf 909820588586516522) (lf 17248542897) (lf 17248542897)) (lf 62129856913457) (lf 1035951070067343388)) (node (node (lf 10805829783) (lf 2007120) (lf 10805829783) (lf 10805829783)) (lf 7047094281) (lf 2105533) (lf 100061329965110))) (node (node (node (lf 4630585349) (lf 1035953265466703958) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 122054918258696) (lf 58827831877675) (lf 58827831877675)) (lf 1794139) (lf 3187075)) (node (node (lf 1695903) (lf 1130514566540247052) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 10067181590) (lf 12282388627) (lf 12282388627)) (lf 65428391780423) (lf 125353654517846)) (node (node (lf 14563942537) (lf 1103489671851704356) (lf 14563942537) (lf 14563942537)) (node (lf 13624729795) (lf 13556645962) (lf 13624729795) (lf 13624729795)) (lf 679987) (lf 9150503889449974857772)) (node (node (lf 1319071) (lf 134703328395332) (lf 1319071) (lf 1319071)) (lf 44535388921869) (lf 2105593) (lf 1117015865104990262))) (node (node (node (lf 319495) (lf 125359358820452) (lf 319495) (lf 319495)) (node (lf 26391299309580) (lf 909801898499457032) (lf 26391299309580) (lf 26391299309580)) (lf 15101305051) (lf 94567328825388)) (node (node (lf 1204243) (lf 137998642053140) (lf 1204243) (lf 1204243)) (node (lf 65425170161687) (lf 882790194729222170) (lf 65425170161687) (lf 65425170161687)) (lf 66528037642341) (lf 131956428857456)) (node (node (lf 711654513434574986) (lf 1130514568285077542) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1026937276964839618) (lf 909834883848290372) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2040053) (lf 1080958476085968940)) (node (node (lf 11208532131) (lf 1130534361910591562) (lf 11208532131) (lf 11208532131)) (lf 5436465223) (lf 3260685) (lf 126458870415418))) (node (node (node (lf 1269899) (lf 1103458883646619656) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 6272613637970259607564) (lf 4228259887) (lf 4228259887)) (lf 123160269373598) (lf 918834388870463542)) (node (node (lf 46731190509573) (lf 137998776467478) (lf 46731190509573) (lf 46731190509573)) (node (lf 34088820228122) (lf 972867686445547556) (lf 34088820228122) (lf 34088820228122)) (lf 1080994217999302828) (lf 810733701947621404)) (node (node (lf 8117414157133615939732) (lf 138000118644778) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047012421) (lf 1071975465952804952) (lf 7047012421) (lf 7047012421)) (lf 2039929) (lf 98963160743988)) (node (node (lf 12148121765) (lf 5682272789415183171592) (lf 12148121765) (lf 12148121765)) (lf 12396716465226540220432) (lf 3195163) (lf 9150566957436944203852))))) (node (node (node (node (node (lf 155653) (lf 9150611993433217990732) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 7969669054559328321544) (lf 99517413499013) (lf 99517413499013)) (lf 5704933395) (lf 3277089)) (node (node (lf 24740957888517) (lf 1103475376321282056) (lf 24740957888517) (lf 24740957888517)) (node (lf 4228243495) (lf 107761535320076) (lf 4228243495) (lf 4228243495)) (lf 1013431976714764448) (lf 1026920779927552054)) (node (node (lf 12147925139) (lf 1130496975293464602) (lf 12147925139) (lf 12147925139)) (node (lf 12685058221) (lf 7453376409769309945894) (lf 12685058221) (lf 12685058221)) (lf 7584211047) (lf 123155771768860)) (node (node (lf 2214846491) (lf 1130514568956166192) (lf 2214846491) (lf 2214846491)) (lf 7047159879) (lf 1153058410315284696) (lf 123157382774836))) (node (node (node (lf 1204363) (lf 9150611997831264501844) (lf 1204363) (lf 1204363)) (node (lf 11879620745) (lf 8191102041038283653128) (lf 11879620745) (lf 11879620745)) (lf 65426780905495) (lf 3227975)) (node (node (lf 253963) (lf 1130485979237498892) (lf 253963) (lf 253963)) (node (lf 16174686353) (lf 9932767252) (lf 16174686353) (lf 16174686353)) (lf 55531914428452) (lf 123158993657932)) (node (node (lf 12282159251) (lf 1130507970812559392) (lf 12282159251) (lf 12282159251)) (node (lf 1153025970829394080) (lf 12751536190) (lf 1153025970829394080) (lf 1153025970829394080)) (lf 62129386946608) (lf 8855473069064303984668)) (node (node (lf 14966579355) (lf 16443621486) (lf 14966579355) (lf 14966579355)) (lf 58829979607107) (lf 1810621) (lf 1008922876978036790))) (node (node (node (lf 4630814725) (lf 1117024657037197398) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 7305793433487435923464) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 51683154083866) (lf 981870490002604060)) (node (node (lf 3288473613) (lf 137998105378828) (lf 3288473613) (lf 3288473613)) (node (lf 29140413874196) (lf 7010483408616565243930) (lf 29140413874196) (lf 29140413874196)) (lf 1108016365720846502) (lf 123159932780555)) (node (node (lf 118757994430600) (lf 134701180911652) (lf 118757994430600) (lf 118757994430600)) (node (lf 5704884293) (lf 15972810832) (lf 5704884293) (lf 5704884293)) (lf 2056439) (lf 1026915279752052780)) (node (node (lf 15100813469) (lf 1130514570432561222) (lf 15100813469) (lf 15100813469)) (lf 43985633050636) (lf 3195139) (lf 123158993141818))) (node (node (node (lf 1630343) (lf 136354475212906) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 999873891047030792) (lf 95119232770189) (lf 95119232770189)) (lf 15101305037) (lf 1080958476085461003)) (node (node (lf 5570256915) (lf 1130493676490096662) (lf 5570256915) (lf 5570256915)) (node (lf 135802505322663) (lf 107762877497376) (lf 135802505322663) (lf 135802505322663)) (lf 58830516477995) (lf 126453166194790)) (node (node (lf 18143888236565) (lf 1130534359494672422) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 999906876395864132) (lf 1630279) (lf 1630279)) (lf 8121147495) (lf 8855256909476329340980)) (node (node (lf 12013887651) (lf 138004682096720) (lf 12013887651) (lf 12013887651)) (lf 7449731147) (lf 3260687) (lf 1080990361923141690)))) (node (node (node (node (lf 286731) (lf 123159530094676) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 84671522357256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14295916691) (lf 3227943)) (node (node (lf 81000834017446539126980612) (lf 16442785800) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695672337) (lf 882782499758440460) (lf 62125695672337) (lf 62125695672337)) (lf 1859683) (lf 1116992772475125814)) (node (node (lf 10537312389) (lf 1130511268944838682) (lf 10537312389) (lf 10537312389)) (node (lf 4228341815) (lf 108863060230186) (lf 4228341815) (lf 4228341815)) (lf 132507192058063) (lf 9150539909450900865052)) (node (node (lf 2080595991) (lf 138000521297968) (lf 2080595991) (lf 2080595991)) (lf 7047094341) (lf 2105595) (lf 1026919678201331764))) (node (node (node (lf 1597587) (lf 9150666041026793046100) (lf 1597587) (lf 1597587)) (node (lf 11141415048) (lf 7453250292487068925960) (lf 11141415048) (lf 11141415048)) (lf 66526426882133) (lf 3260747)) (node (node (lf 81605370723245044590002182) (lf 1130496974353940492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 81370840432660) (lf 3959857203) (lf 3959857203)) (lf 1099004218327990436) (lf 1080976068271767563)) (node (node (lf 14563860629) (lf 1130525562998865952) (lf 14563860629) (lf 14563860629)) (node (lf 5033746499) (lf 122058944790596) (lf 5033746499) (lf 5033746499)) (lf 1153054011731837104) (lf 1008905284120641580)) (node (node (lf 8191210140627843104918) (lf 1130514569895690302) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 99740291233317385788735498) (lf 7986733119) (lf 123157516828726))) (node (node (node (lf 11074117765) (lf 9150612001129799385178) (lf 11074117765) (lf 11074117765)) (node (lf 11476942986) (lf 8191237149027105013768) (lf 11476942986) (lf 11476942986)) (lf 122610245066907) (lf 1035913683047514123)) (node (node (lf 3288604689) (lf 1130491477332590612) (lf 3288604689) (lf 3288604689)) (node (lf 1098981675319574676) (lf 7305676349792728727578) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 9076870067985174806694) (lf 119856096428122)) (node (node (lf 50031738740763) (lf 1130534359360454692) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289283) (lf 15972810856) (lf 117111747289283) (lf 117111747289283)) (lf 2056419) (lf 1035951071141085228)) (node (node (lf 1843361) (lf 134703462809670) (lf 1843361) (lf 1843361)) (lf 130305886822541) (lf 3318163) (lf 15033090106))) (node (node (node (lf 1187977) (lf 1080989262411546724) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 5682272791614206427148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832738461) (lf 1035926877187244043)) (node (node (lf 12013723795) (lf 16845553686) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 882793493264105504) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 58830449360938) (lf 131948912394247)) (node (node (lf 17594132414476) (lf 1103489672254357546) (lf 17594132414476) (lf 17594132414476)) (node (lf 113263053914246) (lf 108858631127110) (lf 113263053914246) (lf 113263053914246)) (lf 974935) (lf 1008918478797242420)) (node (node (lf 55528894275619) (lf 1130534363252768862) (lf 55528894275619) (lf 55528894275619)) (lf 13893198023) (lf 3227925) (lf 1117024657037197370)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009263874195540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 87970057289736) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 46734747664404) (lf 3195179)) (node (node (lf 112711552966797) (lf 1103490769484300296) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369155862660497424) (lf 84672327663636) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 15504023779) (lf 125353654517818)) (node (node (lf 14295408773) (lf 1130525562596212762) (lf 14295408773) (lf 14295408773)) (node (lf 12819284126) (lf 8781505956480817807402) (lf 12819284126) (lf 12819284126)) (lf 16108085454) (lf 1008926173768138780)) (node (node (lf 6375596055) (lf 16443293766) (lf 6375596055) (lf 6375596055)) (lf 7046995977) (lf 2105589) (lf 1080962874132480052))) (node (node (node (lf 872488965) (lf 15033253974) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 108860778528776) (lf 32438747504683) (lf 32438747504683)) (lf 16711885013) (lf 3244399)) (node (node (lf 1695883) (lf 1103489670241091596) (lf 1695883) (lf 1695883)) (node (lf 12282405043) (lf 107762206408726) (lf 12282405043) (lf 12282405043)) (lf 61029942616135) (lf 1035944469373550603)) (node (node (lf 10805747849) (lf 1130500274499485732) (lf 10805747849) (lf 10805747849)) (node (lf 13624713411) (lf 118760544075846) (lf 13624713411) (lf 13624713411)) (lf 974899) (lf 819749697295401004)) (node (node (lf 158331889238032) (lf 1130534361105285182) (lf 158331889238032) (lf 158331889238032)) (lf 981897982089117834) (lf 7919616062) (lf 1026943872557416502))) (node (node (node (lf 13221798021) (lf 1117012562409242714) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 8191246156226359771144) (lf 24741897609229) (lf 24741897609229)) (lf 9224371956933029609626) (lf 819749699509993516)) (node (node (lf 11879456909) (lf 1130507970007253012) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 10335420442) (lf 1499191) (lf 1499191)) (lf 66528037642343) (lf 126458870415371)) (node (node (lf 85232590957989897410068490) (lf 1130507971215212582) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289221) (lf 8191246189211708604484) (lf 117111747289221) (lf 117111747289221)) (lf 1859763) (lf 1035922479409578028)) (node (node (lf 2886000675) (lf 138002265931850) (lf 2886000675) (lf 2886000675)) (lf 1062970472097415308) (lf 3293449) (lf 1080983764853276730))) (node (node (node (lf 352267) (lf 1117019159479009382) (lf 352267) (lf 352267)) (node (lf 8707709976289488437388) (lf 7010456379322219577356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 123710025195679) (lf 1116991671687872523)) (node (node (lf 7748434236364146507923) (lf 1130514567211335702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 104464611000356) (lf 32439015923739) (lf 32439015923739)) (lf 15906676941) (lf 1008900885000323100)) (node (node (lf 88521223348365) (lf 138000118448170) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035941177349128326) (lf 972888577166475338) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712130791) (lf 954862084163272756)) (node (node (lf 12148056227) (lf 5534689829625983565832) (lf 12148056227) (lf 12148056227)) (lf 16040714439) (lf 3277079) (lf 1080976068271849548)))) (node (node (node (node (lf 1597573) (lf 123159530258516) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 7010510420318724866056) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 9002984002601856041108) (lf 3244337)) (node (node (lf 7527046286980976582794) (lf 134699301863432) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686381) (lf 7010483405318030360596) (lf 16174686381) (lf 16174686381)) (lf 1876069) (lf 131950724382778)) (node (node (lf 1237015) (lf 1130494776672829472) (lf 1237015) (lf 1237015)) (node (lf 17248428193) (lf 972870984980430890) (lf 17248428193) (lf 17248428193)) (lf 62129856716849) (lf 1080987066341130268)) (node (node (lf 12819112095) (lf 2056272) (lf 12819112095) (lf 12819112095)) (lf 7047159817) (lf 2007277) (lf 981884780365168694))) (node (node (node (lf 1409392645) (lf 1080989262411497558) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 9127657480) (lf 58827831894059) (lf 58827831894059)) (lf 52232909905947) (lf 3219847)) (node (node (lf 927828394321723526) (lf 134699570298892) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1482805) (lf 130851950936086) (lf 1482805) (lf 1482805)) (lf 65428391780391) (lf 126450683002891)) (node (node (lf 87970997764232) (lf 1130511269615927332) (lf 87970997764232) (lf 87970997764232)) (node (lf 14161600707) (lf 130855440597066) (lf 14161600707) (lf 14161600707)) (lf 64877763379250) (lf 1008922876306948140)) (node (node (lf 15100813471) (lf 138001863278660) (lf 15100813471) (lf 15100813471)) (lf 42336231399437) (lf 17248952545) (lf 8486529194683838267446))) (node (node (node (lf 581639) (lf 1080989269927788644) (lf 581639) (lf 581639)) (node (lf 24741830492172) (lf 972852292208951304) (lf 24741830492172) (lf 24741830492172)) (lf 14832853205) (lf 981879286095626284)) (node (node (lf 1543675923) (lf 1130525562193559572) (lf 1543675923) (lf 1543675923)) (node (lf 531458844581576742) (lf 882790196339834906) (lf 531458844581576742) (lf 531458844581576742)) (lf 7584161893) (lf 125351439925259)) (node (node (lf 981871590655615114) (lf 137999850012710) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 954875284410613892) (lf 972885277557784644) (lf 954875284410613892) (lf 954875284410613892)) (lf 2007269) (lf 1116987273641803820)) (node (node (lf 11476967587) (lf 138003608223824) (lf 11476967587) (lf 11476967587)) (lf 6376005711) (lf 3293453) (lf 15033253946))) (node (node (node (lf 1400971) (lf 1130491476527284232) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 87970325725196) (lf 7449485359) (lf 7449485359)) (lf 1008928926708908190) (lf 954863185889493046)) (node (node (lf 46732801187861) (lf 1130534358420930582) (lf 46732801187861) (lf 46732801187861)) (node (lf 32438948806682) (lf 93469628776486) (lf 32438948806682) (lf 32438948806682)) (lf 1957999) (lf 9150395794262824747036)) (node (node (lf 8117414157133615939724) (lf 1130534359763107882) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4765294601) (lf 66528440295513) (lf 1116991671688151092)) (node (node (lf 15369347237) (lf 6272568599774962565128) (lf 15369347237) (lf 15369347237)) (lf 1728595) (lf 3277083) (lf 1035951073288568908))))) (node (node (node (node (node (lf 286725) (lf 8855473095452583051340) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 8191029983444245594120) (lf 125906229502117) (lf 125906229502117)) (lf 6107619411) (lf 3178789)) (node (node (lf 42334217805837) (lf 1130496974085505032) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 111060070252556) (lf 7449468967) (lf 7449468967)) (lf 1153045214564941984) (lf 1035927979182309430)) (node (node (lf 14295408787) (lf 1130500273828397082) (lf 14295408787) (lf 14295408787)) (node (lf 12685058205) (lf 8781559997477323096102) (lf 12685058205) (lf 12685058205)) (lf 7449960551) (lf 1116978477548388380)) (node (node (lf 2214846487) (lf 134701986218032) (lf 2214846487) (lf 2214846487)) (lf 5973270537) (lf 140754200477940) (lf 1080987067951743028))) (node (node (node (lf 1335435) (lf 8855473099850629562452) (lf 1335435) (lf 1335435)) (node (lf 96768164659336) (lf 8781397851398063046664) (lf 96768164659336) (lf 96768164659336)) (lf 4353854988144777773126) (lf 3293511)) (node (node (lf 385035) (lf 1130488178260787212) (lf 385035) (lf 385035)) (node (lf 16174686353) (lf 9932963860) (lf 16174686353) (lf 16174686353)) (lf 57181383196708) (lf 1026932871938015243)) (node (node (lf 12282224791) (lf 1130512368859136032) (lf 12282224791) (lf 12282224791)) (node (lf 140750240481440) (lf 130854635290686) (lf 140750240481440) (lf 140750240481440)) (lf 140753663541484) (lf 9150620974244193681436)) (node (node (lf 12819095703) (lf 16846274670) (lf 12819095703) (lf 12819095703)) (lf 99739700883462732043010058) (lf 9445858999802391134396) (lf 8486457137089800208438))) (node (node (node (lf 9463472261) (lf 123159932911706) (lf 9463472261) (lf 9463472261)) (node (lf 94569476931722) (lf 7453367386077380771848) (lf 94569476931722) (lf 94569476931722)) (lf 50033282596890) (lf 123155771523083)) (node (node (lf 2214731785) (lf 1130534357749841932) (lf 2214731785) (lf 2214731785)) (node (lf 3557064724) (lf 6272631660065350516762) (lf 3557064724) (lf 3557064724)) (lf 1071983720075411622) (lf 123159933182042)) (node (node (lf 1269787) (lf 137999715794980) (lf 1269787) (lf 1269787)) (node (lf 6778626117) (lf 14496366680) (lf 6778626117) (lf 6778626117)) (lf 2023651) (lf 1080958476085805100)) (node (node (lf 10805813393) (lf 134703462613062) (lf 10805813393) (lf 10805813393)) (lf 112713566560397) (lf 3227907) (lf 123159530078266))) (node (node (node (lf 1122313) (lf 1117024664016584816) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 6272559594774731063308) (lf 97318390243469) (lf 97318390243469)) (lf 15101304989) (lf 1116987274916986924)) (node (node (lf 10134659219) (lf 1130494776001740822) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 10738073632) (lf 855784546461073558) (lf 855784546461073558)) (lf 60480320979018) (lf 1080990361923141643)) (node (node (lf 18143888236557) (lf 1130500274902138922) (lf 18143888236557) (lf 18143888236557)) (node (lf 6912925767) (lf 8781560015069509140550) (lf 6912925767) (lf 6912925767)) (lf 8121147479) (lf 9150404814656219037748)) (node (node (lf 15235113123) (lf 134704670769240) (lf 15235113123) (lf 15235113123)) (lf 6375989319) (lf 3293455) (lf 1117019159478976570)))) (node (node (node (node (lf 286739) (lf 1026937269984608340) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 7231817306008113594376) (lf 1368103) (lf 1368103)) (lf 46734814781461) (lf 3260711)) (node (node (lf 112710479126669) (lf 16845438984) (lf 112710479126669) (lf 112710479126669)) (node (lf 1369121227842879504) (lf 5682272796012252938260) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 6913040483) (lf 9328836666)) (node (node (lf 12147990677) (lf 1130512368456482842) (lf 12147990677) (lf 12147990677)) (node (lf 4228341807) (lf 111062083518506) (lf 4228341807) (lf 4228341807)) (lf 131957436235982) (lf 1026906483659030556)) (node (node (lf 4228112411) (lf 1130534360165761072) (lf 4228112411) (lf 4228112411)) (lf 5436383241) (lf 2056429) (lf 9150611980239078457396))) (node (node (node (lf 1597603) (lf 123159932780630) (lf 1597603) (lf 1597603)) (node (lf 11812520072) (lf 8191120055436793167880) (lf 11812520072) (lf 11812520072)) (lf 8120901719) (lf 3178833)) (node (node (lf 1302673) (lf 1130500272888872972) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 5903651740395191353366) (lf 3959873587) (lf 3959873587)) (lf 9003074083391570215076) (lf 1117004867103031372)) (node (node (lf 10805764233) (lf 1130534359092019232) (lf 10805764233) (lf 10805764233)) (node (lf 5570650179) (lf 13154189380) (lf 5570650179) (lf 5570650179)) (lf 140753663541424) (lf 810742498040643628)) (node (node (lf 1318945) (lf 138001460625470) (lf 1318945) (lf 1318945)) (lf 927853687049044106) (lf 7449862207) (lf 1026920777310191670))) (node (node (node (lf 13221601413) (lf 1035947768177016922) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 882780300735184904) (lf 1417261) (lf 1417261)) (lf 122610245001371) (lf 1035913685531148316)) (node (node (lf 5436219409) (lf 1130493676355878932) (lf 5436219409) (lf 5436219409)) (node (lf 1098977826827436180) (lf 7453250302382673575962) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 62129454243941) (lf 1117012563684425818)) (node (node (lf 85231410240267290920763402) (lf 1130496976098770982) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311491) (lf 972881980096708670) (lf 125907840311491) (lf 125907840311491)) (lf 2056403) (lf 1117015864433901612)) (node (node (lf 15100813457) (lf 138001997692998) (lf 15100813457) (lf 15100813457)) (lf 1062970472097464516) (lf 3178761) (lf 136347495612474))) (node (node (node (lf 1138699) (lf 1117018059967381604) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 6125012663782550487052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1826911) (lf 98963160465419)) (node (node (lf 14161207443) (lf 1130507970141470742) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220062870) (lf 91270471270436) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16175177957) (lf 131948912394251)) (node (node (lf 15944663597068) (lf 1103490771766001706) (lf 15944663597068) (lf 15944663597068)) (node (lf 1035941177349128326) (lf 972886378143219782) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974903) (lf 918833287144243252)) (node (node (lf 55528894341157) (lf 138004682096744) (lf 55528894341157) (lf 55528894341157)) (lf 14966972619) (lf 3162391) (lf 8486457149184428113996)))) (node (node (node (node (lf 1138821) (lf 9150566961834990714964) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 90169080578056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 48384216432660) (lf 3244331)) (node (node (lf 6346382602072256233604) (lf 1130512367248523272) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450157) (lf 7010456383720266088468) (lf 1450157) (lf 1450157)) (lf 15369789635) (lf 126450682773515)) (node (node (lf 14295670933) (lf 137999044902938) (lf 14295670933) (lf 14295670933)) (node (lf 12819341489) (lf 7453367404769078444074) (lf 12819341489) (lf 12819341489)) (lf 16040902862) (lf 9150566931048665137180)) (node (node (lf 6375858207) (lf 16845946950) (lf 6375858207) (lf 6375858207)) (lf 7047159889) (lf 2105581) (lf 1116991671688314932))) (node (node (node (lf 1409359877) (lf 131956428636246) (lf 1409359877) (lf 1409359877)) (node (lf 58827026571307) (lf 111059801817096) (lf 58827026571307) (lf 58827026571307)) (lf 16711950553) (lf 3285391)) (node (node (lf 1302663) (lf 1103490769752735756) (lf 1302663) (lf 1302663)) (node (lf 12148170915) (lf 10066984982) (lf 12148170915) (lf 12148170915)) (lf 61029942616103) (lf 15033090059)) (node (node (lf 14563942549) (lf 16845668388) (lf 14563942549) (lf 14563942549)) (node (lf 14161584323) (lf 122059079008326) (lf 14161584323) (lf 14161584323)) (lf 811091) (lf 123156845510700)) (node (node (lf 158331889221648) (lf 1103490773510832196) (lf 158331889221648) (lf 158331889221648)) (lf 1679437) (lf 17249018097) (lf 1035951071812173878))) (node (node (node (lf 73735) (lf 9150666044325327929434) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 891787499989942280) (lf 26941055082509) (lf 26941055082509)) (lf 9224362949183415074970) (lf 94567328596012)) (node (node (lf 11879456905) (lf 1130512368053829652) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680279) (lf 122056126218266) (lf 34638307680279) (lf 34638307680279)) (lf 7584161895) (lf 126458870718566)) (node (node (lf 120407194837147) (lf 1103490771497566246) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907840311429) (lf 891820485338775620) (lf 125907840311429) (lf 125907840311429)) (lf 1728691) (lf 8855473077860397006892)) (node (node (lf 3422904355) (lf 1130525565817438282) (lf 3422904355) (lf 3422904355)) (lf 1695823) (lf 3178765) (lf 1117012562409111610))) (node (node (node (lf 614411) (lf 9150666050922397696102) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 7305604284502109274124) (lf 3288719403) (lf 3288719403)) (lf 123160269373646) (lf 1116991672963498036)) (node (node (lf 1220629) (lf 137998776270870) (lf 1220629) (lf 1220629)) (node (lf 34088820293674) (lf 118758262374436) (lf 34088820293674) (lf 34088820293674)) (lf 15906676909) (lf 9150359765465805717532)) (node (node (lf 6936696433977169445004) (lf 1130525563669954602) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5436399685) (lf 118754235842640) (lf 5436399685) (lf 5436399685)) (lf 16712130743) (lf 9150539922645040398388)) (node (node (lf 15369281699) (lf 666607517010395144) (lf 15369281699) (lf 15369281699)) (lf 16040845519) (lf 3293463) (lf 1117004865827684428)))) (node (node (node (node (lf 1204359) (lf 1080987070099226708) (lf 1204359) (lf 1204359)) (node (lf 11879637157) (lf 7231871349203642138632) (lf 11879637157) (lf 11879637157)) (lf 9003002017000365523092) (lf 3309873)) (node (node (lf 7527046286980775231620) (lf 137997836746760) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030833297) (lf 7231889370199221420052) (lf 132503030833297) (lf 132503030833297)) (lf 57731139018789) (lf 136347495383051)) (node (node (lf 10256632915856606773254) (lf 1130496975696117792) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466222547104) (lf 107764890763326) (lf 104466222547104) (lf 104466222547104)) (lf 62129454063665) (lf 1117015863360159772)) (node (node (lf 14966595743) (lf 16846143582) (lf 14966595743) (lf 14966595743)) (lf 1663051) (lf 2007261) (lf 123157516599350))) (node (node (node (lf 2483134469) (lf 1117018059967332438) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 130851011411976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 52232909840411) (lf 100064886702087)) (node (node (lf 1187857) (lf 137998105182220) (lf 1187857) (lf 1187857)) (node (lf 29140413874196) (lf 6125039693076896153626) (lf 29140413874196) (lf 29140413874196)) (lf 61029808136231) (lf 9329000534)) (node (node (lf 118757994446996) (lf 1103490771363348516) (lf 118757994446996) (lf 118757994446996)) (node (lf 15235342531) (lf 14496235600) (lf 15235342531) (lf 15235342531)) (lf 2023669) (lf 8486457131592242069548)) (node (node (lf 15100813471) (lf 1130525565414785092) (lf 15100813471) (lf 15100813471)) (lf 44535388872717) (lf 2105585) (lf 8855473083357955145782))) (node (node (node (lf 1122439) (lf 1117018066946818148) (lf 1122439) (lf 1122439)) (node (lf 26391299260428) (lf 999873890375827464) (lf 26391299260428) (lf 26391299260428)) (lf 14832853197) (lf 1035922481624170540)) (node (node (lf 1812111379) (lf 1130534358286712852) (lf 1812111379) (lf 1812111379)) (node (lf 531454995955236886) (lf 84669375315994) (lf 531454995955236886) (lf 531454995955236886)) (lf 8121032805) (lf 1080989262411497483)) (node (node (lf 981870491076804746) (lf 1130525563401519142) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1026932878448541828) (lf 999906875724660804) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2007253) (lf 9150666019036560490540)) (node (node (lf 12013838499) (lf 16442523728) (lf 12013838499) (lf 12013838499)) (lf 7449747535) (lf 3162383) (lf 136354475212858))) (node (node (node (lf 1663115) (lf 1103472077786349576) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 7010483400919983849484) (lf 3154468903) (lf 3154468903)) (lf 123160269275294) (lf 100064886964278)) (node (node (lf 10182836931262867980292) (lf 1130491477735243802) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1548469) (lf 8781415882289246978086) (lf 1548469) (lf 1548469)) (lf 62129856929895) (lf 1008906382558543900)) (node (node (lf 8117414155484147122316) (lf 16845766704) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 5973352519) (lf 66528373178456) (lf 9150566944242804670516)) (node (node (lf 12148056197) (lf 7231799291609604079624) (lf 12148056197) (lf 12148056197)) (lf 5839167571) (lf 3178785) (lf 1080987069562355788))))) (node (node (node (node (node (lf 548869) (lf 1117004865827848268) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 6125012661583527231496) (lf 125905692565637) (lf 125905692565637)) (lf 14698586323) (lf 3162407)) (node (node (lf 80999653353768227677749252) (lf 1103478674856214536) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 9395896332) (lf 7449600047) (lf 7449600047)) (lf 1153045214564909216) (lf 100064887128118)) (node (node (lf 99516339626131) (lf 16845586458) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992669) (lf 96768432144426) (lf 12684992669) (lf 12684992669)) (lf 7449960527) (lf 1008918477186629660)) (node (node (lf 4228128799) (lf 138000521101360) (lf 4228128799) (lf 4228128799)) (lf 7047012361) (lf 140754200461528) (lf 1117015864970772532))) (node (node (node (lf 1597579) (lf 9150621005030519259220) (lf 1597579) (lf 1597579)) (node (lf 11812520100) (lf 93467615510536) (lf 11812520100) (lf 11812520100)) (lf 1777753) (lf 3195211)) (node (node (lf 385055) (lf 1130491476795719692) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 882786896194338836) (lf 1466419) (lf 1466419)) (lf 1099008066820260036) (lf 112157300195339)) (node (node (lf 819742003734659206) (lf 1130514567882424352) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140750106263712) (lf 111063828348996) (lf 140750106263712) (lf 140750106263712)) (lf 1153054011731837104) (lf 1116978477548781596)) (node (node (lf 14966579351) (lf 1130511271360757822) (lf 14966579351) (lf 14966579351)) (lf 99740291179273090748661770) (lf 7986864223) (lf 8855392018564662329398))) (node (node (node (lf 13221568645) (lf 1080987070501879898) (lf 13221568645) (lf 13221568645)) (node (lf 11544125578) (lf 882780299124572168) (lf 11544125578) (lf 11544125578)) (lf 423388398255423514) (lf 123155772432412)) (node (node (lf 3288473609) (lf 1130485979774369812) (lf 3288473609) (lf 3288473609)) (node (lf 99517816152213) (lf 93468823470106) (lf 99517816152213) (lf 99517816152213)) (lf 1108012517094375590) (lf 1035947767908483083)) (node (node (lf 50029725442067) (lf 1130525563267301412) (lf 50029725442067) (lf 50029725442067)) (node (lf 6778691653) (lf 130856380121176) (lf 6778691653) (lf 6778691653)) (lf 2023635) (lf 1116987273641639980)) (node (node (lf 15100813469) (lf 138001997496390) (lf 15100813469) (lf 15100813469)) (lf 130305886871693) (lf 3252619) (lf 1117009263874179130))) (node (node (node (lf 1188959098322862084) (lf 8855473108646722584676) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130304007577741) (lf 81373255860236) (lf 130304007577741) (lf 130304007577741)) (lf 14832804045) (lf 123157383045172)) (node (node (lf 10403094675) (lf 1130496975025029142) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161190) (lf 10738270240) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 60480320978986) (lf 1117019159478976523)) (node (node (lf 15944730714125) (lf 16845717546) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 972886377069412422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121147447) (lf 123157382381620)) (node (node (lf 1351717) (lf 138003205652568) (lf 1351717) (lf 1351717)) (lf 7449731143) (lf 3178773) (lf 131948912394298)))) (node (node (node (node (lf 548883) (lf 116555346788436) (lf 548883) (lf 548883)) (node (lf 10846928735012479320070) (lf 693629114774667272) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 48384216547396) (lf 3309863)) (node (node (lf 95118293049477) (lf 1130507969201946632) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914795126800) (lf 6125012668180596998164) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7181475939) (lf 119856096297018)) (node (node (lf 14295474325) (lf 1130514567479771162) (lf 14295474325) (lf 14295474325)) (node (lf 11732412989545260630046) (lf 11409162282) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 16108085478) (lf 1080949679992782876)) (node (node (lf 6375596059) (lf 16845881406) (lf 6375596059) (lf 6375596059)) (lf 7047159877) (lf 2056413) (lf 1035926877456089140))) (node (node (node (lf 7158066364012550996100) (lf 125359358771286) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11812503688) (lf 8781415865796572561416) (lf 11812503688) (lf 11812503688)) (lf 8120901717) (lf 3318163)) (node (node (lf 1695889) (lf 16845471756) (lf 1695889) (lf 1695889)) (node (lf 3959840803) (lf 6272586621870053474326) (lf 3959840803) (lf 3959840803)) (lf 1099008066820014244) (lf 123159530078219)) (node (node (lf 14563942551) (lf 1130494776941264932) (lf 14563942551) (lf 14563942551)) (node (lf 6644392003) (lf 111063962566726) (lf 6644392003) (lf 6644392003)) (lf 140753663525040) (lf 9150395803058917769260)) (node (node (lf 1297054836638056464) (lf 1130525565012131902) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 981897982156300426) (lf 7919747166) (lf 1008926175512969270))) (node (node (node (lf 11074183301) (lf 8855473103149164445786) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 891787498379329544) (lf 26941055131685) (lf 26941055131685)) (lf 9224371956933029675210) (lf 85771235967004)) (node (node (lf 9731940489) (lf 1130494775867523092) (lf 9731940489) (lf 9731940489)) (node (lf 9002857884217955877012) (lf 765696604417376282) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 66527500755045) (lf 125359358771211)) (node (node (lf 85232590831888008332066826) (lf 1130500274633703462) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182403) (lf 891820483728162884) (lf 125908377182403) (lf 125908377182403)) (lf 2056371) (lf 8486529189186280128556)) (node (node (lf 1335331) (lf 1103512763877933126) (lf 1335331) (lf 1335331)) (lf 1062970472097464460) (lf 3211529) (lf 123159932780602))) (node (node (node (lf 106507) (lf 9150666049822886068324) (lf 106507) (lf 106507)) (node (lf 8707709976289488486540) (lf 6272586616372495335436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6376087639) (lf 1080962874132037643)) (node (node (lf 12013756563) (lf 1130511268676403222) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 93469494558756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175177933) (lf 136348770959466)) (node (node (lf 88521223397517) (lf 1130512369530224682) (lf 88521223397517) (lf 88521223397517)) (node (lf 126457193447558) (lf 1071965570348154950) (lf 126457193447558) (lf 126457193447558)) (lf 7986798647) (lf 9150503893848021368884)) (node (node (lf 10773348923200854310916) (lf 5534653800828964536328) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16040714443) (lf 3211543) (lf 9150539935839179931724)))) (node (node (node (node (lf 1204357) (lf 1026943874570682452) (lf 1204357) (lf 1204357)) (node (lf 12282290339) (lf 7231862342004387381256) (lf 12282290339) (lf 12282290339)) (lf 119311307415701) (lf 3178801)) (node (node (lf 7526974222789667537028) (lf 1103492968507588616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686381) (lf 6272613642368306118676) (lf 16174686381) (lf 16174686381)) (lf 15369789603) (lf 126453166161978)) (node (node (lf 99516339626117) (lf 1130534358689366042) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819243169) (lf 8781541985277836836906) (lf 12819243169) (lf 12819243169)) (lf 1974385) (lf 1026943870812586012)) (node (node (lf 10805829787) (lf 16845979722) (lf 10805829787) (lf 10805829787)) (lf 5973352457) (lf 2105565) (lf 9150666023434607001652))) (node (node (node (lf 2483101701) (lf 136354475212886) (lf 2483101701) (lf 2483101701)) (node (lf 32438613270563) (lf 9127460872) (lf 32438613270563) (lf 32438613270563)) (lf 136354476007636) (lf 3252619)) (node (node (lf 1695879) (lf 1130512367516958732) (lf 1695879) (lf 1695879)) (node (lf 12148170899) (lf 118757322850326) (lf 12148170899) (lf 12148170899)) (lf 57731273252903) (lf 15033524310)) (node (node (lf 14563844233) (lf 1130507971080994852) (lf 14563844233) (lf 14563844233)) (node (lf 15235326147) (lf 13288407110) (lf 15235326147) (lf 15235326147)) (lf 811059) (lf 94565114003500)) (node (node (lf 10805829789) (lf 1130512371275055172) (lf 10805829789) (lf 10805829789)) (lf 44535388921925) (lf 17249018081) (lf 123157516992566))) (node (node (node (lf 188423) (lf 1035953273654001764) (lf 188423) (lf 188423)) (node (lf 26391299309604) (lf 909801896888844296) (lf 26391299309604) (lf 26391299309604)) (lf 9224371956382669815962) (lf 954857684640038923)) (node (node (lf 11879587985) (lf 1130514567077117972) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 130852219371546) (lf 34638307581975) (lf 34638307581975)) (lf 8121032807) (lf 15033524330)) (node (node (lf 120407060603027) (lf 1130512369261789222) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182341) (lf 909834882237677636) (lf 125908377182341) (lf 125908377182341)) (lf 9224480056518695862450) (lf 9150620983040286703660)) (node (node (lf 6644129827) (lf 138002266128458) (lf 6644129827) (lf 6644129827)) (lf 5436465227) (lf 3195149) (lf 125359358771258))) (node (node (node (lf 1155211) (lf 1117024657037197418) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 7969687071156861091852) (lf 3288719399) (lf 3288719399)) (lf 1008928926708908190) (lf 100064886734902)) (node (node (lf 46731190509587) (lf 1130525562327777302) (lf 46731190509587) (lf 46731190509587)) (node (lf 34088820293658) (lf 11006705700) (lf 34088820293658) (lf 34088820293658)) (lf 15906480301) (lf 1008905283046899740)) (node (node (lf 8117288054694580748428) (lf 134701583761450) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5973270597) (lf 122052770775120) (lf 5973270597) (lf 5973270597)) (lf 16577781943) (lf 123157382610996)) (node (node (lf 125905692565667) (lf 666607518621007880) (lf 125905692565667) (lf 125905692565667)) (lf 7583965261) (lf 3162395) (lf 1008926176989364300)))) (node (node (node (node (lf 1335431) (lf 1117015867118256212) (lf 1335431) (lf 1335431)) (node (lf 11208532105) (lf 7453232278088559411208) (lf 11208532105) (lf 11208532105)) (lf 52232775721031) (lf 3244351)) (node (node (lf 139275) (lf 134699302060040) (lf 139275) (lf 139275)) (node (lf 1450129) (lf 107762072190996) (lf 1450129) (lf 1450129)) (lf 57181383442500) (lf 136348770959418)) (node (node (lf 10256777031044682629126) (lf 1130500274231050272) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140750240579760) (lf 118760007204926) (lf 140750240579760) (lf 140750240579760)) (lf 62129789796432) (lf 8486529180390187106332)) (node (node (lf 10671579287) (lf 2007144) (lf 10671579287) (lf 10671579287)) (lf 50032947060803) (lf 1941725) (lf 100062672142390))) (node (node (node (lf 4630618117) (lf 1080990361923141718) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 7453340364479616499720) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 50033349713947) (lf 819740903416971292)) (node (node (lf 1140957193) (lf 1130525561656688652) (lf 1140957193) (lf 1140957193)) (node (lf 3557179428) (lf 6272613645666841002010) (lf 3557179428) (lf 3557179428)) (lf 131407143297191) (lf 131950724382806)) (node (node (lf 118757323341960) (lf 1130512369127571492) (lf 118757323341960) (lf 118757323341960)) (node (lf 14161633475) (lf 14898937936) (lf 14161633475) (lf 14161633475)) (lf 2056437) (lf 9150539918246993887276)) (node (node (lf 10805813393) (lf 134703328591940) (lf 10805813393) (lf 10805813393)) (lf 43985633099788) (lf 2105569) (lf 9150620988537844842550))) (node (node (node (lf 1237127) (lf 1080990369439416422) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 74773770665992) (lf 97318390292645) (lf 97318390292645)) (lf 14832853149) (lf 94565113888779)) (node (node (lf 1812127763) (lf 1130488178931875862) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 972862188887408666) (lf 105015642841239) (lf 105015642841239)) (lf 8121098345) (lf 1117018061242564708)) (node (node (lf 981871590588432522) (lf 137999850209318) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276495052932) (lf 107759119499332) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007221) (lf 1008906384169156660)) (node (node (lf 15235063971) (lf 16845176912) (lf 15235063971) (lf 15235063971)) (lf 5302214727) (lf 3211535) (lf 1117018059967332410))) (node (node (node (lf 1155085) (lf 1130493675550572552) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 93467883945996) (lf 4228243499) (lf 4228243499)) (lf 122610177917086) (lf 981884783653765174)) (node (node (lf 10182981046450943836164) (lf 1130493676758532122) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548461) (lf 118758396592166) (lf 1548461) (lf 1548461)) (lf 7584211051) (lf 8486322014807327686684)) (node (node (lf 8117414157133615890572) (lf 1130507971886301232) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7047094343) (lf 8121139304) (lf 1026943872423198772)) (node (node (lf 15369412773) (lf 7453160220494521352200) (lf 15369412773) (lf 15369412773)) (lf 6107603027) (lf 3211553) (lf 1117015866581385292))))))
set_option maxRecDepth 524288 in
private def p20018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2c05580bd018e030c44288ab182a305a145c0590bc2171c305821305a60c4a0f8c07b048e092c0f88226819b06940a5872301d226944be827b0012033414584e10c122404284895c8c1301cc02c81d3180e08fc304863b0c2514264d2800912fa052c0d280cd051613842c4854b0a8610f4261884c851701cc0d287230b122e74074890f12b227540c783e917f2032c0638927025a2262066c0730e4616245ce80e904f6033428d851905161424487895913aa063c02c8c0707d22f4a2e5c5cb0c1514262c484e113b6142402c87e30d9114261f189db00e614242e3860b180e257a319c1c7064d14262f080ab031e2442066c72301d209ec06683e309c2142431985c70c161bac4ae8059180d1bae2c6858b0a4e16243758851180e1f8e21e8900819b01cc3918589173a03a413d890f12b2275402c8c0707d2063c30585c70bc202ac06689d28e470fc40504173868a12920a5cc110012302c2a1854b0996069407489a512fa09ec2c6858b0296240460386070b82185c2958911019a146c606414b8b1a304403980091816150c2a584cb134a25f42c5852b17fe0694074827b0b121c8c438884f0fc630542838173029530662ee86390ba9304660c8009182222144b78c1b870225ca608c07b048e30445f94c198b22162c0968326851f030c12a828e982f01dc02280948e47162442787e302921c8a60ac5910b1e04b4094817898270f8c1f389c2982301dc12382630449303e31b862282970694074831305a60a4c30b85c10bba181c05582130295303643887e304720a3a605c05900b6255a0a5c14b120130260e7824a980f074c10840f381e61832602c32b08420d9a5f7c029049524ee5fb891e8eab16241f183e7039b260c5ce898081d301e407440a18b1211fa004c9a501422fcc49d800903020c4c10c897d115e09442c6858b0a562ffc3aa85050eb100264d2893b01422fcc5ed806117ea066c18982e1043225f4457858904a200241ea83dd07d22fbc05d81cd08f6276a5f7c6610a0a1972004c07304a2030c0044947973a272249dc0a117e62f6c4b349338be20472471c06700060472053c0a7015518662eb863b0c3102862c8858b12760282466c61d01550a4614880aa8c6318dc2f8461d8be2172e31b85e08523178c079cb91023902865f788cd00ee078403089a50b22162c18980bb064e0b845fb80f3049a0282053c5e50522172c30e40a187aa16342c5858911c602840538933128e0a3430b85c10c6230041f883ed0a5630140c588f511e6146c27087e702962142602c911121e243428d84e10a1212cc48a4c019802244c0c988de9803062c0c788f691c725f42a683d50012087c0b9400984f616241468bcd0c2e002402b805b0b82239c4788611173a08fc44ec4e111e515360388073120505ce06680c7113903ce0ec804b00ee16442c6854f0a9a152c29f809902e60b2c079820b03be0d3425348cd80ee078403089a50b22162c466831305c22fbc19380bb17ee238c4b388eb12fa241c140818b00e20f5402b8bcd019a266a4a3c905031623a2499c9030316239a471c97d11c624d20b9c07702e62f1a471c24f12cd23362c8858d00ee078413589a5015a06040d481a50342066c4b380730502300449988e311fe24644a380cb07d22f9403b816102c6025402488cc980330044be4be580ae2f92601c057006e03145e5c06701562f2c2e64c01934a01dc0f08967033606940d48181049e300406580cd1251300614080731802185c2e085dd11d6267402b83e901553006140828f17ff146c4cd45fb8c6a17ea5fec3131277066c193487f927621fc1bd893e83c307841254bfb89620d9a5fcc27700b22f325fbc16f17d12376033803511b92e661468b99041d2fd62c8858b064d2fce2c8858d04de09cc5f8c07b03b6092a5f7c5910b1603441934bed87da11fa5f0c14d0bef2f842fb4beb81760f545f24be98b1201e40ad4bc99792059403b88c49783153c2a1805f00c20bac5e04be78b8217340334be581562f8e2ee8be18b8217f40d84bdf83422ef25eec11d00ce17b431c85cc97b701ec1234bd98bea074c1078bd78b96183a5eac48f09c92f4e30780ab0b961792074c58901d12f460e9820e979f11fc4f540e981d2057a5e6c28d0156185c5e5c6390bb92f260b0816302ca23744628bc7809202525e2c58907ca0f845e1c9d1173a27625e0c0b5062515a62b485b0977f07fc5cd4bbd8b122eee03c815e97730fc423f4bb78ac215fa5dac58d0b162ece150852e9763137c2be408d860211ac04642bd81ea079c15e4bad8abe2eb25d7c3fd08212eb615982ca975715642da858483bb07740174ba98ada16ca2c1c5590b052e9e0e38488854b0a9405d408d838a02340bd4ba5860216925d1c42917430ff42074b9f802e00ac1ad4b9d80fa0fac19c83b29737157c17e82c8949f293c52d837f14a1161e2db8586949f2e5452f8383149d2e663038b978c72185a5cac39506fa29525c9c06306d52e4631a85f283bf02cc05b802e83bb07740ef8556971f018c1f5836a971b0fd405d4b8b8b72161a1fcc3d707f12e2623183d2970f15642c344798abe07fc257447588f202e423a4b8588d60c1c2d2444187421102122c1e104892e0e23185a49703159c2c04b7f8812102c01745338b0214cc15f4b7d83c2086a5bdc3f70ffd) (ReplayFast.packedGroup 6 0x684476800b11ca1d6405c8515097e23c41c388f88017065c0d181a101d2060402a80a50016238447688f7018a0a0c61885c7186e02ac2f086370c1602c45e8820f1812239a2e3c1a1032e16442c583228017065c032800b0bda03142e3891e8bdb02940c085ed17bb0a0c07945d381622f441078c09123903ce02a85d30c5e183c107800d000a2f72005c0a50346060405880550bda0a0c079800b0ba618bc3078bd1041e238e60489748ba701542e985f511c503ce2f68283014a065c0c08055018a02fc4538c2b184a232c48e80db01e62f42005c5ed050602940c080b900aa30cc31a85e30c1a083c109800b096202ac28a8c3d87d22f122e5c5cb042530ce30185f30bda02940cb80b90b5a30e41508513125917b605281a1032e060405880550b1230b449180c500ce17342e886390c6e17b43008c329877249c5ce89249233247412f89189873060405880550b1230ce08e81af01b230ca052c0a5032e06842c8858b064603a461c88a30066068c47b8c31034223b4141819711c203140c08055186e2f2a5f3cbe70bb930e607481a311ee30c40d088ed0506065c47080c50302015461b80ab0bba18e42e68c2b0516231a61bc07300de239c61acc25114530c62c483e107ca23cc5ce88f0814b065c0d080b100aa162416b8c2d1246031403385cd0b9e18e431d85dd0bda175c61880a504ee09f44bf89690bce3094125824d116200a40438c3382c20572618c1a1032e248c06281a3135e060402a85891862234c06d811f084226a45ce89ab00ea0f840554c318342065c49180c5034626bc0c08055185622c403780ab0f6f0f841ed83e50f6d30be4bf82d711d1309e613891684bf076c12f4c2785e225ea612c07704c2091a60bc5df0155067e06280bf1236067c4544b9781ba036c48080e911c925f603d81e0915f05840b280cd115d097e03d825f0491221644281ae911f0bc40a647e781be0472174c0e90a9e150c09d8bdf05d1099602a80c5030a06bc08e86310c01033603b80d304ca03323f0c1cb09111d662d688fa8ea7242407488ec8ea323ac39bc0e9120d184615582c08a7f162c2c68c14846718445cb828c81fb03f44be888f01fb03f42a785430a7e241c074823305d60a5415082190eb2143c61387528e67143c4d2453f852a1f8448487370a7e153c2a585430b1a0c2c39982a10eb20b9c10e8219122a12a43a984cd0ea11f8607487370a9e150c17482950e660c2c4c74737852a1cda0adc3f30a2503f62a7854301fa305c0ad890701d208cc17582a104321f9c3f0850f184d056e07e89070d3216242c8858b0642065c0ad81c70fb5305e447897d8b22162c18f488f920e2ed44be47b78c1226aa2f4c9ab07c626ca2f3c079048d08ce0d0831281fb03f4483830b061203a403c85910b12153c2a1858b05d20c840cb815b038e1eda0cfc19717ed03f617b82f905620ab41558233033e30941268909111e17a445880e911da033c60b816f1246061461588d300ae04742f685f30c7218d42f3860d01fa2f440208953043e24da2f4c25304a224dc111897e833f3094484819f1246065c5fb88b1017e17a20cfc0c50bd103a60cf80e88bd330b402a824d00ce17342e786390c76181c2f48bd112a603f4458825304a224dc10e897e81fb01e42c48c2b11a603f40b0815b02ba02b400b8094985701e42c48c2a985b01e42c48033006a22c44698c2b81ce05c40ae4c25984a241a614c3e507c20f6c304890e984b16442c7858900f206845ef815b176a309403f817f062e25f2612c1a101d22f7c2c8853f0a9e150c61282a106260b2c17582190f26143c3c78c278a062692612c1a10b22162c4568bf7064d2ed60d080e90a9e150c14480bd06262ed41754c23920613844874c218b1616341fa8c158a5e144a5fec2890b22162c5fe8c15051216442a785430b160bac193812d0459307e2a58543098e145260ec3f508f5305614480bd0b22162c193819b06262ed610c8bb50a1d1f8e1f283e10fc530460678c1697bf039c5ef4bc7815a02c45e34c0d924e06144794c0b85560afa284c50911be060c4704bff830224740c18185120603a44734bf98b1225c45ce896e97eb18dc3054899823a239a442c60110f718dc2e8487180b20a2a3f1c959173a255a375c0570156187409044b98b12108423f895c817b02f400484b88d9302e418946098b122e744e345c78196031c43d4509830a062c47e44b983e22fd2145c03500cd07c62a7854303360bac18940bd801207c405e414b92b212f44e140bd817a00240a5828b0972256225dc63b0bad12e600489a50b122e744ab84b312bd0a2e4d280bd0296162425a828b173a275a145c9a5097a12d44e6414b834a03a405e8009134a052c48084b51229052e4d2814b034a02f4004830909761384145895d0e46255c25c85b28977269405e8309097614242d945c1938e1c8c4ed4509817a26940a584e1051716342c58589087a140c293885082970694074854d017a26944be827b001216244a6890300b212f44b78b9d0e460a2c4b8897507c6063c05585dd0b82185c2818292819b012c04a40bd834a03a44d2897d04f600242c4814b173a1c8c06681f1129a25d4481897107d201d41458059034a1c8c4ba818f017a2f32145c0cb018e24740968884817b06943918975031e01d402c80e9049a)) (q (ReplayFast.packedGroup 6 0x22940378213096212f41b6890c832f0fa409080870332060402a80710156177431c85cd04c6065c0cf8918832f0fa4090818100aa01c405582630bba18e42ea8087034a16b403880b112d2091c612824d032e22c2131c121010e16240d283e90302015403880ab0bbe18ec3138263173a16b4177c9ad051b0e044d4426380e20fa42c485ad135610f427087d1075607c617981bd8b4e06f20d5c4e10fa1048604381991871021e08d808700160604058805511be239447b8071035630c409088e7049600b40f888fb050a098c10980c7017e30d44744263817202d425884bd06e623c20f8c0870016237c08d88f7016202e409088e711ca091c61881ab00e2060402a85150a2612c40f8821304ee0a5c474421397a60842090c087023623dc61888e50356002c46f8071030202e402a827d024223ec28a84b10422183c31785e5015607c606488f48243021c472827d023623dc618800b11be01c40c080550b120484479843d09c21f442d385ad05e623b40f888e1018a02ac2ef863b0c4e0eac0dec32d065e14ea090c0b9016216245ce83b311e20ccc1bd88ee8237021c0d388e50356002c46f8071035223b4141819d11c203140c080b900aa16240908211096206f428a88e911f612f44788b9d11e60f8c05585dd0bbe18e431d85d50c26046c47382f109c2090a0dec5910b160a2419141ab8162073c0e9824b11cd04860d4819d0b22162c19181a7010e067447080c50016237c03888e5035223b4141818100aa183c31785e50156182c31b86150bb602e42c4854b0a86046c47381d305e2090c28388fb0a2a131c47a8b9d07ae23ca08dc00b034e237c038819d11c203140588247184a09340cb88a2810f153c2a1811b010e2544301830905de183414683090236002c0d5899d01be0b5c14180b90162015413182f10242084c10784b1039e145412585ad12f504860c085890c1e18bc2fa812108de06f43d7461b8b120f8c1f38c3a851b0a34306c00b12220e6448a42638b12098c3cd4603931e046c04381f112411766125891c8ba706740d48922851b0b5c141818100aa067414687e68ba3074c178830f849a08f2146c5f30c6a18342e9426388de1e62043c08712a2162c2c881ad064e06a40628181133a098c49a819f0ba218dc30081b284c7002c4838071018a060402a825f115e259c5f1827d01560f6c1f083e50c12265a0cfc055033d021e4668181051a021c0628bdc810f0a3400580c503020154480895301be1f9c04382650be222a40b081630c6e233c30f8bc704c6253413f82f1061d0a3648d895084c7093402a8c2504c6253c4978279006e0a34033887b0c35021e005890100e203140c080b102ca06bc498860305e218d44a685d9048e093401980869263037c0388be092370b5c466c9ad017202d41c0838d1352269c2e3c33106d5067e01b8066832f00cc0b28086814b25ec12f894a8017060405c80b10b12068c0cb800b014a171c466895d12362fec4a685e704960934014802d02ba0ecc0b0895900ea24dc0cf81af04ca180c5cb8635119e17646158087115123360528197034602e44be8c37126624c446649338b1e162c039807517f2108424286b4919b30dc4be85c7014a065c0d181a1030201544668969123a031462280ab0bc230fc31b8003126531164be80b90b1e162c143897b0a2a12fc242896f08420c343e54c3f832e25f448e80c51881233661f85c7014a06840c08055188a000c616811d04fe2332624c0551795311e13f827512fd311661b80a5028a03f40cb81a30342060405c80550b1e162c61f8c41015609fc140823b1366145425f84851352310e21087ca988301545f34c3f832e30e60628929819224a261bc97d0b8e02940cb81a30342060402a89af125625d4062807304fe30dc05585dd0bc218e431b85fd0be230e261bc1a30b1230cc4ea8b9d13920f644ed45c78346171c4ce49bd93aa2e741d989c906660dec4de4c3381720f7c1f189c913d6302625f85148fc713844ea45c78016065c0d08181017202c402a85890b8e067c4a9891b0fc624dc5fd894d0bce092c1268029005a05741d9816112b201d4604863b0bae021c4548c25129e09e45e64c098bfe06ba5fdc00b126e1f8c0d08953033e060402a807304fe2f2a49bc033006a22a461588ce8fc716243f145c78172171c498c3e907b60f945e286218a2a12fc4e345c7832e068402a85c70c4218e42e68931006e24dc5fd8922926f24c401b85c70c4218e42e6897d032e015449b891d17f7031403349a1850e25ea49bc5c70c4618dc2f08197030201cc4d049318b8e188c31b85e112fa065c0d0818112ce24c403989a1126d24c64be896705a6051407e80b9016a162c2c681d904360874498899709c230544d249a180aa09fc49080c5015524c605c85890a96150c5ce853f0981247e2c5858d0a5d171e2c485c7132e2e7447cc9a1070e265243fc0b9016201942c48941173a0ecc199887e8eb302e405a80b10b1226ac5ce83b3135200b4194842117f6086a2e3c97d028a03f42e384e112cd17b660189308b8f0b4c05280550b8e17b42588c05134a12fc4ca45ed817202d410d851503b2252a2e3c07512fa02940cb81a1030202e42f6851500ea25f402a84b1180a12fc4d489250b8e25ba2f6c9b3125a25ec2e3c27f1805029607481a311ee) (q (ReplayFast.packedGroup 6 0x25f44b4896f181216a20a6c0a90f36069c0d483e9001600144be854d030202e402a85890156177c31d85f90c2607445ce8c0904820b640a6800d01be090c44e88fa85b31e6c05482410bba18e42fe81a903020bc40d889228483177431c85fd000a25f430d891c83a323c44b789a901be223a054c24111c602a40a3c2d9125902a6002897d07d2174c054814702920584090800b0a9a02e405a805502c605943db83dd07c6182446b88b9138603345e38941049a00dc0e8823d0c2a18dc2e2801306d70ca41b547b791de18361eb89e28ba72fe41f1897a84831e6c0d381a9000a25f43db8241074f16a443f42418f3606a40d387b7029205841f48121001600144be854d030202b405880550b1202ac2ee85df0c7218ec2fe85f90c26189c2f6830f173a183449685d3124e181427083a704820ed4042824d0136229a306c18103650c3e0b0892502c6059446a88b7019a2f1c187893e8bdb002c002897d0a9a060402a80ab0bba18e42fe8121123a239c30680cd0bd91ede0b083e90242002c002897d0a9a060405c8c09124a23c44b789a902ca09fc45b80cd180624fa3cdc3e9001600144be854d03020154454891b11c6269414080ab0bba18e42fe879b0f6e06bc49547b78f3600144be83e91152002c3f188e3134a0a0448d854d0302162421e87b7173a249c5f288f28f6f0fa4005800512fa15340c0892517ca23c23cdc00b000a25f42a683e91236060402a88a911c6269414080ab0bbe18ec309858902c205243cd88db13911e6e0a48161001600144be854d02420fa448d818100aa22a43f188e3134a0a0405585e10c6e17c42ef863b0c26162421e879b173a249c0b1816511ae22e406687b7178d1e6e0a3818111e211bc3cd47e3800a0fa448d897d1152002c2a6818100aa16240d288af05e209fc05589190bbe18ec2fc861311c60534006824311fa27244f58b9d0fc523f61f488fc923702e42c4891b187a272461981d6923730244e483db138d24660b0800512fa0fa445481a5115e09fc178800b0a9a060402a85890156177c31d861311c624644e489eb11b724ac5ce816302ca275446d88bf09c22f1c1268240923322bc47ec43d0b5a23be2c48bc291c70fa400280b9119f30244e68399138d22be2c489a9135e2e7421e89aa91532fe421e8974914713844d5487f92d20a044d947b7849a002c002897d0a9a08f412081d11296138443f461f8c3e25ea187c1d1061d1e6e02a811e8f3300144be800b0eb303f46118916875713841d547558b5a276230dc181035d1836002897d123a002c4818181115605940d745a984fe268221fc38713bd0fa61c3838113bd048600280b902420fa44bf80091812262c1c3898087d3048405c858b0b1a0fa43aa8c1513190fa6002897d0242259413f800b120a0bc42a68181017201542c480ab0bbe18ec30983e913022e744c18c09131a13843e881d5848616a421f81d48c0b09fc178800f0022054c1d1824287d30484191c3871315048605c858b0b1a3054090800b000a25f42a6818100aa00240438605000a00242c8858b07d20c8a16cc3e305b10fa60ce89a50b5a267216cc5890c360fa430642d585b20b5429d461f8b5a25d2306c3e7033a180a0ebcb9d13a907560eb81d50a7518162e98923121226cc4b489af03321edc47680ab01be177c31d85f90c4e1814270843d07560cb40a9832f0b4f169c179853a8c0b06043db80ab0bc218dc311858913561d645ce82d31352098e21086ea8243162c2c881ad000a02e448f851300120c8a08dcc1313a20f7c4ec4087988e09e44b44005800a257c1cc895a800b098c05c81210a2a12c404381990236002c02a8005122624ac03880c50c0a02e428a85890a96150c26389db173a0f5c4ea4605830202ac2f086370c1602c41098c0711c5001613180b90242145425880870332002c0c080b100aa162400288fd018a30a4302824b005a073c1d9821300ea243a302c54d120617660e98212800b098c05c81210a2a12c40438199030201542c48071000a1764494821307c20f9461d45d98162073c0e985d8800b01c413180b9024214542588181016201542c4854b0a8603142638363173a18140e7800503a6092c5fc83e11795181610983db0beb0f844e9428785e21f3a131c0b90242144c04381a50162098c141827704fa25a40f7897e84c702e40908513010e0694058895304fe09e44a6894f03df0a5c1234121810e06940908197832e0a141438952832f258c14189b2824304840438199034a046c0058181016201540cb8963122e24b44d989eb178a01c405585dd0c721814131897b0496091c0e781db049a252c01b821303de13444f642638016245c038818100aa2f1405585df0c76184c2fc80b9015a02c42c482f103a608f41268bc902a210f44ec8b9d07662744199837b1381065e0908087034a046c0058589032e25744d7891304c625d417885f507c60f9c301c94713a917d6131897503a6002c4898071030202e405880550b1202ac2ef863b0c26090c27089bc84c7002c4898071030202e405a80b100aa1624125802d039e0ecc4ea83e3042612c425e836d1391065e2c58591010e06940cc832307d2048400580b9016216240cb80fd1202098c6118b9d076624342edc33306f6242a131c00b030202e405a80b100aa092c612802d039e) (ReplayFast.packedGroup 6 0x1e00783f107ea065c003838112ad001e038818d00aa02ac2ef863b0c4e184c2ee86390baa0fb41f880b3003e0e0428389c30ba20ea41d284e1000e1e62007c3810022003c1cc89b0802316241ed83d70c05003e0078381016e065c3db887f0b122e74038818d00aa02ac2ef863b0c4e007c1cb8011014a0b640c68071003e177c31d85f9050e02d409789e88023018c038818d00aa0ca400880a906d902962ef863b0c4e007c0388211014902de0028589183e144c28a8063173a12c414e80b7065a063400f8071000a01542c482830156177c31d86270732275c4bc83a507720bc4461868f01a602ea05bc0b7065b0e644af429d80f6091c14e80ba816f00440c6807100aa0a0c109400f8702007c03880550b1202cc1ea80b7135e26a40c78b9d07e626ac0cb89a5015617742ef86390c7617542fc86270756001c007832d065e054c3cd85a712d11e6e6128247116209341dc808a87570eac1d289690772309445840b787aa0e0400f807100aa16240c6879b032e02ac2ef863b0c4e1edc5ce87e3016e084416cc3ab05b108462d689d512ea0e9461283b9117d02de1c08055003e1e6c1ea8071031a065c05587b710fe178431b860b016e0ca4008836f096208423f1c5df0c76184c2fc818d00e223bc05286050fc521fe4ae85ad12c51f8e2ef863b0c4e17e40c683d5015e02cc00f807111de02941d282f1076a0edc1dc8151138223140b0804d012d1ede4e485ad13a11e6e0c683d5016601c41f783f31386255c14180ab0bba177c31c863b0baa17e430986270ba20e9400386050f3325bc6128247116e093404545d1850602bc0598071076a0edc1dc89b7116e3094026896f0ba20262143c58b0b1e121400f8589050e02922fbc0ab0c3a047a00fc01f0b1200142fb847e8eab05140c1850912460b84189461b862e26b230ac5890c1301f41d945f7803e0fc447c45ed8e4624922f4c3f1138d176603080ba8ba722f4612897283a301f42c483ed07660ccc0e8402180fa16241d9833300420ebc2c680bb01a62e222e2c54b0a86145439184c68a9b015405440ad80aa02b2283c3f107ea27421e9c14b0bb10dae1fa89e2861f001405042f3800a162460d8bb912dd02962ee86390b9a067c05240f385ae03ca13cc2790506253a0a6c589000a0fd423f401f933a007c0a6899a848316b44f1414d8b122e74090c3811329007e090843d13b2007c4b88281187a063c0388055029a02ac06280c7124e260c18b830e829b048421e89d9003e25c4140818f000a01542f086370be2182c3aa89ab06260b4c179814d12b1007e090843d13b230f40c7807106d6090400f436b818e02fc4c18c2511710c3e2d689aa803f015403d81e10496256400f802d039e0a1410984b106da052a179c05517a109060598121087a276461e818f00e201540f0824b12b2076c1428941015600dc5f3414d85c21f9c0a641d5818e02fc45641d186f626ea0decbc105490486090899c828f145c14941218b1a048403e858907de0ebc2c783b306660f4c01080050176034c29f4121887a265a056c515015312c4109400b849625ca002c00b0152032448880a90192001405c8589015a066c0ce81210c12051c3108615037a26bc4ea89eb05e206aa0dec615028e02a406481210c1202b40cd8589037a1f440e885ad1145074605c800501520324090862113c506f6056819b0152032430a82f11359051e05480c90172048430480ad033a066c00288af0c42051c16c80ad087a02a4064819d13b506664f5842111f506064f185ad13b5048605480c9087d02b661c80a9800a002c05c858907d202a44868b9d18121e62054c3e9001600144be854d030202e402a80a9015a06640cd819d0486246c05585df0c7617e43098627024230242c48121173a075405a85ed01be054c17882f3135e26ac0de83aa816b23ec05a89b2824323c44b789a9016b037c1788152815b02a41f4800b000a25f42a68181017201542c480b50352069c12188e3015a07445ce8121048217e431d85df015617142f482f10fa224c4283892c8483053c0a880df05e223b2090c0b9000a0fa40d48243001625f42a6818100aa174c12080aa815b238c05a81a901520fa42c4816106d602b40908b9d0bd20bc43e885070f6d04864e8811b07ba1822056c16106d6238c05c800507d202d40d48243034e02a4090800b12fa15340c080ad00aa162405585df0c7617e430986270bee0c3c5ce85ed01be054c17888cc8bdb23b4479860507550c3e4d482f1061d0dae47180b9000a0fa405a81a90486069c4be85d30bd902d6002897d016a238c4d2828112cd02d6471800507d2246c4d288f90c2a16245ce800b000a25f42a6818100aa02ac2ef863b0c4e02a405a83ab132d02d605c80b506d5185600285fd92fa259a2fbc92d13662f24178824d02a6003411e41d58c3e25a2054c3e9001600144be854d030202e402a85890152066c0ce88af048622a448d80ab0bbe18ec30988e3132a2e740a381d505b316b44ea41d585e213840ea414d91ee10f4479414793d610f447740a987d200140c080b90b121e6c0d481a70152090c0a682d903a22e7460485e905e2171449881468b8b23ec1f188f283a3069c0d483e9001600144be854d030224942fb81d085b325f44b78c090ba5090e121827f050226a460489b28487)))) (q (q (ReplayFast.packedGroup 6 0x14001831305a60084038805517a2183c303862f0c72179430b80ab0526063c28b80b50a25003600180e30042001418982d300aa25cc03d81e117b6092c4ad824d039e09dc5cc4003804226b4001800d0042001c00f82f10b121f442c5858d0a5604844f14003800625f40108972801b00840c6807100aa038c003800312fa021c05585df0c76184c2fc812f135a0084003801f00e21624178868f02a6054400680dd02c208f41268251049e236445e89450a7e013c0578094825f25f44b94003804206340388055028e065c05585dd0bbe18e431d85cd0bf204bc4d68021031a01c400f82f102a6000c0a6c05500cd029e124824d014d051e010818d00e20154003812f188e02ac2ee86390c2e05340c180e312b6074c2a681470a1906360c689ac829b04bc0038c47004201c402a895b135a074c0c6800f042504be071802112b625cc4d6828300f6091c0c682f281c7001c4c3802180420f641ee83d70022053447740a18b120732010c007025e02f4003858b0b1a04bc2958381003e00142c48211014200844be81f101c616b40f740e3825e00844be83a700e2015400f8381000e162c2c6852b042207c40c680ab0bbe18ec31386130bf205142c4828480430284002858901c604bc0cb807100aa02ac2ee86390c2e0844010851b05250086097801f0702001c2c5858d0a560844010806301420e342e389c081430844003858b0b1a04bc2958381003e02844be83a703e206340d541f18b1226944d489690a362e740f841ab80e2015405585df0c76189c30985f912fa001c2c5858d025e14ac1c0801f028a162414383f103550a1e2c489d112de146c17887d281430844003858b0b1a04bc2958381003e00841f880a10b12007c1c0812f000e162c2c6852b042200845ce8197016601c402a8287134a26ac28d8851014e1384126824712d10a1e00f8381025e001c2c5858d0a5600841f880b3050e091c179c24d00e20b6602a8bcc850f01c402a80ab0bbe18ec31386130bf2001c2c5858d025e14ac1c0801f028a16240d5c1ab0b5a0a16477897b184e18143e983f7074900862a5854313a2132c0104211800e04bc1c0897f13022634142830f04210a1600383f1042104be1c08007025e14fa121c39912f109064c083f30a7d008628d8020842316b44c441f193561384428412189fe1f4a054c989084223a2010c58910a214144274007800a001c05483d5024207c43108c3d134a0f8c01041f182420f541ef83e5004316244ed89d3004211ea090c3d50b120f641ee83d7002223bc23d8c090042270a054c007000a02a4090818d0c361d52090c0a9000e25f4038800500aa04840f8831305a60b841088621134a09044b9421180e201544b9821104830a0405585e10c6e17c402a87e711e907c609080a9000e25f400f82430c4226b412081f0848717a40c18211135a16b40d5421193c6060e1f989c6824302a421f40b587ea276a054c007000a162405480b5031a1d5418b80e388fe028205ac0a9016a0c3c4ce40b5816a0484003800506260b841698317015225f400f858f0b12162c2368183090a26940718513037a0a6c36582390cb502d60548007000a0e0405a88cf03e226bc39189a883e325f400f80050b1207be23f81ab8b1227244ba89eb173a0bc40d589d4816b01c402a80a9000e0e0412180ab0bbe18ec313897d003e16240f881ef12d226944d48b9d016a26aa0f8c0a9119e001a0f7c0a9000e25f4030801f028a00142c481ef01ae02ec34785ad184d07be23685ad050d075e1dc86a08153001c4be800501520c2418b83130eaa0b4c1708381025e26940c1c07100aa259c14080ab0bc218dc2f887e711d504be1f98994824317f400340e38b121f3a056c421023d02a61c080a9031a02841f889a881530e04003897d01520e9c00f807100aa162405585df0c76189c0568969135226945ce83f1135626bc05ac4e1075607c43e840ad800e25f405483a700e201540558381003e16242c5858d0fc616b405682f10fa213fc29287d2815b25d41f8896e8153001c4be801f00e201542c483f507de0fcc0508381135225bc4e489c305e209fc3e880ab09c616ac2ef863b0bf202d40a940a1831a063c4d74007800a001c1ea80a10152307c39180ac8153269461e83e70b8102861ea83d901420042003c0a9000e001418b801f0b1e16242c580a1090a211436281bd0a26211c27f89a4816f0a8428940a9800e001418b80e3016e060c2f680a8816f038c00380b7134a254400281210e462652090c00506260b4c18b858f0b1612140388055050a007c2c488450a0a0382071c007062e038c0c1892081c702dc4d28951000a001c18982d300e2015414284bd01c102de05b899a81c3172c05540b787e60482054c18f030624aa003c007135a001c002858901520f5423f8589015a30f44f583e707c6075c3db40ad87aa162460f8b9d0bea276a054c0a9000e0c3c00f85890a96150c05983f107ea0fb41b585e912b6274c26584bd109a138427f82f303de213a054c18d00e2001c0548181000a307c2898063053a256c4b9828303a602b2054c0070152060205ac0e301c214ea054c00707e610fc4e3400f896e277a003c007001e00142c4847f07e20a32003c00f000a001c1ea83d907ba0f5c2e288ee800f003c0028589000e11fa052c07d075d) (ReplayFast.packedGroup 6 0x3240078003000a16240cb801d01d200c40c880df177223c2018c00f0192002c0cb801d035603a40ea80c9032e003c005801d0062029c1f1860c814f179c03a858900f200140af80d9035603a402a80ab0bc218dc2f880a700ea0652053c05511d202d44a740318b1201e4002815f01b203a405f818a803b000c002891702a62414487890d120201d41f1801d0e46037a00ec0c700f6000c07e8055015617742f086390c6e1734305801d11be0b5c070820f09fa073c053401d818e000c00e80e510e2232200ec06300f6000c02a819f00ce23fc018803903b600bc198890a80170324007800301fa00744be815301d206ac0a885a901521624002800b08fd02a60a9858900f200140af80d901d20d8c08d800301fa015405480750156178431b85f101c6052c2708199023d052e02a80ad12e9038e07188fa815301544b888f313aa01cc21085f6803b000c00e80df03a2002e1c0800a803b003c0648197031a162403c800502be036401480e90356060c23f80c9032e003c0c6807901d206ac2c4800502be00a406c818306c6046c02a814b0156178431b85f1039a03240078197031a03a40a5858900f200140af80d903560d8c08d801d0152179c0cac24d05b1052e2a183630a96132c03a89d911e627540a584210d7502a64c18c2f11d202a403a86ea803b063403c80e903561624002815f005203640c18363023601540ca861f003a01cc1e941838496060a064c00f019214fa079c0f311e107564ac80f311e5074600180050b1211fc06f41ab800a0314063893b03a9065619583df00ea09e42c48079000a057c06c80e900aa02ac2ee85df0bc218e431d86370b9a170c2f8860b032a06ac0e6c8e50972047a0d5c58900f200140af80e701b203a402a81d3002600d446382d717a106562c48079000a057c07388d110e225320c6c003070e2452064c00f0006001402a858901660f541fa83f3003e037c064815f0052039c125808707d2270c46a8075006a2f2a043cc47010e2592064c00307e624441c0890c801f000c07e8589001e03244d2818d09c226ac5ce82ee831b0324010418b80aa23ec4bd896303220b5c5ec818a817f162403c800502be0364074800301fa015403a83e309c2253447382d7023a17cc31a85e30156031405f891d17ee22aa00ec00301be162403c800502be0364074805512f627ac0c58073187a17cc31a85e3003a02aa064c0c9000a162423f800f019200140978010803b031405f801c825f16442c78589025d054e0018758828f239c132891c819303240a3800b8166000c07e80050b120dac1f6891113a6057c27080290015051e00781810193003c1c08147019225f400180fd0c3e054c27080078b5a001a0a9c39913d903260018381028e037c00781970191051e059800301fa0014283872307da051c27089c2819303241ea80b3000a01542c4815301d2057c01480d90496060c1ce8b9d17f2255c478807305ae0a420c1c3d5000603f402a818300e602ac2f086370be2062c2708959016a23ca0c5c05511f602d44b1418387aa02cc02a8121129a239c03a82d70156187444c415381920f54059800301fa01542c4890d122e2e74611890f04be3094123807511fe229412680ab006e0ee460c808a82a3064447d88f301c7138447340b585ae047200ec92d17ee2312008c003122e16b4489400f800600142c8858f0b12004400180050b22163c2c4801d02a60074007800301c6054405a851282a300742898005183e018c15240e38b1e16242c6807900ee01f445283cf03ae243a05ac0050546176200ec00f003e000c002858901660f541f783f501be038c1c08911016a274c074815f00ea23d406c84210f920c3400e40e380060fd406f83f307aa02cc00f8055028e01cc13f80ab0bba18e42e68150803b0c2c375400f800600142c8858f0b12003c008c909135a01e45f4815f003a039c00883f30519003e00f8003000a16442c7858901c6003c0a9c911025f01e45f4815f003a039c008c12f0175003e00f80e3000600142c8858f0b120e040078c09121a01e45f4815f0bb2039c097400f8b12007c0718c1f173a0e04289800f04fe01cc001800500aa171406f80110156177431c862d02a60e644eb41538a2e007c00180fd07420fe2071c00307ea037c1f983d50166003c13f8073000a01542c480ab0bba178431c86370b9a17c40a88381122202d4074815f01c623d20a8c003000a01542c4890d02be039c14588d481c70364056400f800600142c8858f0b12003c4be8973120601e45f4815f01ce038c2ec812f81a6035c0bf40e38006240c03c83f30702051a010c003000a1624484896900f2038a007c005001e307c2898063053a090c4b9400f8042000c05983ef07ea0fcc09781470242037c141807507aa000c02a80ab0bc218dc3118381122202d400780e9180a23d20a3c003000a162448680e312dd04be00180050b122404071894c8243000c0028589121e25c4071cbef02bd037e0c8819511ee03a44894021817e03242e940038006007e064899a801b11fc4d74003800600840028589001a271c5ce89d307c21702006c00300420f7c1f289d303a2276a003c5890c05000e0038003017a000c0718021000e0014189800d04ea007c169807112b60b8429f88f5030602d406f818b04c5007e071800d04ea)) (q (ReplayFast.packedGroup 6 0x11843694279853a0b2c3598285084e09e40a942e588b6101c0a942cb8ac20b2c2c042d988de111a168c40701d10b3e2de82a10a4d0b362dd8488859710ac35d42c985fa1692151c35101f90a7636980f500e201bc0b6864b051b0a3434a429380ea01cc370829189fe13a2146c07100e60bec17c82ab061219ac18285bf0517071c1904287892e00ba13cc07100ea0fec2038278850b15842c042838b7a0a841934281882214c42c0427f892e12540174279888a1b1a13bc5650b0109d6087815284db03ec0b6426989f613a2132c07100ea116423086b304a21b1a131c2ab05f5097e03a8073091e13aa128c3ff08890236235808d060202ec03b817a8497013404b424988ca05fa123c045012d091627b83d0848702bc2894241890e165c24140ef81de032211fc17908d6026211ec33d0676155a11dc46b02f108d62a280d884670acc06f421b88ce169210ac1a9171903960728126836306c404484bb0bfd073e0e7835e84270fc405a42118662083e1f88b9280272e4400941f185560bd20f7c33117250786198835a83af00b41ae41d584da1684134414d90f605320e8c33106bd073e19b83350aad073615482be838b16d45c341bd85ca152417640a184ea0282006c1850019053e1cb8b94811701bc045411f80e2053a02dc05b06cd016602c821480af015c08f41ab80ea0e92044c06f0111067e31b85ea833318ec0cc40138b92004a0ccc5c300250156062803580aa00d20cbc5590b0d06562ac8b8a813b01dc04e409980ee02620c6c55b0951062e2af82cc8307157c167418180fa0eb20bbc07d076105d6030821a82bf01ec125415d80f609120acc07b0491054e2ae841882a31624228414b8b12114a0a3c58908a904be2c4844e824f017c093409780ee025a04ac0770129026e03b809a8243156c253411d8ab612ba08dc55b095503f62ad84ac81e7157420d40e98aba1072071c55f059503862af82d081bf157c16440d98ab21612064c07902b1031e03c815c817f162422b40bd80c60dba05ac06306e102b619c8b8e815701845be400380062252054c0031111029e0018880814308cc11f40878ade14ea033c4f30b4900d64428066806316ec297402182ee168c0ba401f89ee09aa00ec06306e500462cb85a3063d003e19285990639003606d811c8017000c446400987ea144a003c56b0b610016202844080070014003800d00160c4c16982e10006002418b8509001e0fb40974009803a000e0038011176a002c003800300120014008807900c22fa42c5859106260c9c0e280bb07ea0b8400688e903262622001c011000e002c002831305c20b4c4be8317025e000c00783f513490046003800b000a0c4c170897d001a14246008153062e3082001c00d000603f45ff84e11819003e2c48079000a057c06c8be902c203a4006800f04ca064c495400f91c2062447b400d800e0044005800d01520022006c0070022007c005800506260b84169897d00fa162418b800d17d2057c007812f02c203641f781470502269200ec007003a02f2008c01f000e002c002831305c225f40088021006200245da8323048100c60108005000e0c4c032831705d100860038005000603f40a9890304ea08ec11a8905062e008428981bd05361952010c8df0b1e162c1fa83f312261214621890c8023002c002806100aa16442c4858b001a01e45f4815f01b2003c19381c501760f5400880ab00e601d40904011800e001418982d300aa178431b85f1023a000c3a8400f8b1201e4002815f01b22fa40b0800717be0c4c17082d312fa018402a8317025e051c05783d500e62fac05588cb006a3102006c003120d002e0038003000a153c2a183130e6e0baa003c003000a01542c4800f000e24243a9807901d2057c0d580290056036400589ab173a0ecc4d483d507de0fb4010824b074e26bc0398193015a02aa005c003000e1d4c484800f035630b407e80750016254c4be8969010e13844d2800d1892064c61089ae801b0f541ef8c091351002e03a8003000e1d4c484858900f200140af80e711a62fa40b0800f035630b443885cf0c76175c0058185124626b45fb88b107720222005c00f000e25fc00189090b1201e4002815f01ce234c0d588710b9a18e42ee827700ea015405583d507c20032003c00f000600142c4800b014225f404380a9014e16245ce807d073a000c002801111de24340af802b07660fb400340118b1201f40028055002200c40af81ab005603641d983d507da02b4055807300de239c4ba88ab17ee24ca056c0550bc218dc2f8838111ea02b44ed4011800603a400840a987de14fa050c5890016000c00280a1014f2fb406f40a1801e09e42c4800b173a0e7400180a7014224344ab80c701d203ca053c00b003a162403e8005014e057c01583b307020fb40c040a7803a00c600180118022176c30a401187da004200ec589173a000c00283ef0c2a00ac1998bbd12160dec486400b800603f4064800b12fa054c07481510192002c4be81530b1201e4002815f01ce003c0d585a900aa007446b8971006a01cc62080ab07aa30f423f89d4803b0324005897d02a6162403c800502be039c00781ab0b52015403a801d01560f541f083e3179d007600180fd12fa01542ee86390b9a0074270828b11a100762ee86390b9a015446e400b8016) (q (ReplayFast.packedGroup 6 0x16ba0e9c1d30cde13b4336825f0cd1074e03a8073052219b2072c0e5028501660e980588907013c08c444788c2054a002c46f0009109626d84d509be21a220cc381084909f613e8a4e829f09f452f814f14c109f6223841881e303c413e447780ba033c5c64247819e091a22ec40702a106760ce815e853b0c0c14e444588ca0c1c2dd844483b307640ba4095809a025222bc5630afd1156235817e88a7119c0744425884a0e341c98b6a88a30e4c4da444f830a01520a6c14d0c0102260b480c101110c5e2a880e884ab119c1a8831701d1022e12a808a884b10945a7444b89da0bea21dca3308762cc220dc41b16a20e6c5aa441b8722106a1c2c37b070e0e145b0444787020e1c1c28b74888b13c42d2444394a229241bc8a60887f0bfc139441d887e1074221805d1475110e02e844186fe28da20ec41d087f018c21f8b31070e2d0221fc063070210ee1cc8b36884b0e645aa441d80c60174519441b871a2d9a20cc419072e0e645b6441996ce0e6c5b5440d892606321fdc4c90a8a13121fcc4ed02410fa62ba80f687cf13d42d243e38a2613221f0c45f0b490a7627a8205053a037a1eac493098d047e057851481bb03740b3811e84fb112c5dd405984fa0162130c26102b90ece29485950a590eae1a383a3891e127a1cfc46509090dce2b0857c86c714d420684a2865b16842cf817b02f2012404c42fb8926048216ac30709ee024c13742b1809a0272157c57301ed094600682ff016201dc03d829504de16541d940838106003207cc07700f613d41028270810701dc03d829503f20752040c1f901c101b62dc84330b05004e03b807903820082006c00d00261a7c036867706ce1a6c2b380b300fa01ec03c86990a2613fc55d8b1116762b5c2d885af09c60b54236843b07f602fc347406d854200340588313001e072c3484013801a16e419480d9016615cc04184750d1a1a5c0b586990a2a14145a4400d810203e42df800d002610d42c18661016602c42b9865d0a2a0c4c282830b1649004e1b580b100f6004c327823906260c2c5844013816602c403c80130872052423f8ad500da08e423786bc80db01ec03c8ac6802716fc0098251047201f403c806d0d95004e2df837308b201f403c801284a302c403d83131611003607c836b0102003405980b100f619943288251074a1bc41898513065a1bba128c6ad010a094411c86ee84a301dc03d8a7e81f3003407c8665010208de15686ee8327095453f416d81ea104207cc6b7010202cc05880f908ee0c4c0b5830b164105ae23786c481f316e404180d881ef16e406c4083816602c403e80790a8e11f405f40818d020034345808106d618fc0a483d50ca502062dc807d00f219fc036c4590027051c2a38011886a160a006c36700fa01e41d583e7002218fc34083e30cf6003433f84590296051c33e846d07f6151c2a88565085610942d7857d06c612cc27d84c10d09003633d863d00ee01b403d807902920ffc1288443010219e4042839f14de29ac0b6816b046e03e407b8013001902061f081490c7a01dc036807b00f20e94344868704720e8c5378aaf05f6020404181930a6e0ac415784e70332140460b43a588c60e921f1c3ad0cfe05241eac07b00f22b1c11c868687a7072c193401187560044156c2ad074f0c2c0f140118dae00442b385810b7e109c3f0437183960c82196c30b065900461d583e700fa01ec1d3845908c60dc411c80110c860fa43204011855a08e40f182fb061200441e9437187560f9c1d3846308b2193c03b80790d520dc41f143a78c8e0f5422e86c502921b5c15683a687ab191c351808500ee01ec03c8a7f14e208e41ea43e786d60f9c34043e987422c321f3c2ad00ee01e40e0802101ea0434160866680230044042828904b10f8e0428a7087670c4c18f416595322a4c0b28a668757194c2b38581085a19621d2c4ef07650d861d2836105e20eaa1eec5670afd0f6e0fd81d487530bfc03b807b05360ea21ecc2a905810dae180836a87af07b460543ab80ee01e41d5836087ab0dc422c86d687a719040a486a0876701f403b83ce8763123c25043a580f60e941d8816502ce2a5a1d8c3a500ee01ec532816314f10dc61b8864e875b01f403c845b07590ebe07a82c0875b101c0a343ab87560b5c5468aad02d229aa1d5c07700f22af4547816914d90ea6278826e874f08e417d43a580ee01ec03c8a6f157e05a45484373861619fa1b8c1490d950d8603b807906b30d841ac8a9b02ce29f21b0c36115850dbe11183268593157c164436d83820c821b5c07700f211940e1817a86cf008c0588126863b0bfc18e4361952a05a4539435982c6059453442f5809a02620f2c5050ad1078e11c82f4833b078c0f2855681af035c0ce80ba867b0fcc05a433b891e128a187c3eb061d0cd6159830501c50cbe04283c284cf099c0698098865b08e427f8b12865310d40cb4325839611842444323891a128218ec295064d0b3608680e2852707e406f428d822a038a13cc0e70191099627f85b0835b0a4c372827900de0a34325807102d606b4369826505990a3614686d2862f1544090427984f21b9c21a86d2861f0ce400e430d80de01cc17cc1ed04b50bce29b84a285df13b429742ed80ea01bc1e042e986b2006c1b042cb93ce169214ec55301f909e613c82cb0d66) (ReplayFast.packedGroup 6 0x8c4135463785120c7a31ac2ff04bd0cfe2dc833e848b024c12243eb860a0faa16cc2fd0505045e1828116854713dc16c415d89e60a8a061c1a902b9022e061808a8c5f15d4008c5b700210c962df83248c070614301462d83f61032149c3030525172609382b701c5111e2188446888702e428943d180ee01f41e840f981f2110a091c12305d50d5627683550b91189e2bb82190b1d033e06780988c4712541a781208c4304e40bf461f823a063424a835a82131074084461d8b3214ba30dc4ed06ae172230bc4ed0a1118562bb84c68b8b17143dc419b83360082309c15f04e102a65fe80a88c1f13b40c64193960e064c577411f823e0eca302c07d0c09183623e814a83b7076c0ac42578472095a305c1a11775181e11c82628c0b0ccc017460381b6015a2fbc5f70e5d17f629f88488bf3302c3ea41558aa2051a0a8c15502a1155e19885f28143028409d40ed85d603b42ab45f78ed208e43ca45f586fe0e645194107831a154c24a84970306041c01745f3856a0adc01742f196362d341788ade836f11d423e8155036e05e2084c46916fe00bc084815287d7043407041bf837e0faa122c46b048917c621687788bdb10bc216880e8bd710bc21688088bd311942df8ba68bcf0f3404c45e5866202f22f1c4d110e917863ae81ed0f2d121e27f84868bbf071c2db8465086a1222127c4db049d106e20d881689c71244273434b869603a2267c5bd09c507f60f981fd005d09de13b87ac8647133c191424f8762148412785da8bbb07f40c14091812211521d7c3af02f1176e24784e6822f045c104818281a30344026817c8bb30d0c5d145d797021d8a2eac4ed0819174e276811c8ba30d0c2e540d182f205f406880988b9f0064016835a8b9b011c11445cb8b0214c420745c98402047207ec34d01f9171e3c3842f0ee1171621787a28b87171421785c28b8b202c216881e8b8710a441b45c1892213f427345ad87da11f22d5c19b02f116a626f87928b4f16540c645658aca159c3d54507821e141a2c8c5770432124c26144e98aca13a2243c46f090d163e26384c307e62e4a003c4ff000d1636279835105f50dce26f83728b0f124c08d453b86a213cc29d458589be1374435457d89e604822b7c4330329158e2cf85248a9b08841fd45478f6212b625687488a7f11bc41b44a788d2129a29dc497024105c60b880e88a6b109c2be452d872a0e3c1c18b4e8a5710b4417451b8586146c251452988622172293c49703ea063228dc34101ea03a2286c04f01d114262de8bb28a0f07040bf439f83860e7a179c2f3057d1406029835e898314f42a084c089f3118c24044e9885a1602143c11d031a0d5414344e385420c7a265c57705d512a62498577095113262da84ae898b2e043b044b9885e2e02257c57501b112b60f681cc89570fec10e83b289530864263448d852e11da245c1e7057d12162de852e850303ec14043ef87de145223bc1fb04d509b6136864488af16e40e9444d8ad611bc2d9442b885a20ca20dc42b105d10160e385bf073d0fae0db80ba877f10b440843ab89a62eda1c2c4291081097e14a825e810f0aa4043433f83720c8213ec4ff0a0a217a0a7c27d029d0ce62dd8484866b14f42d240e581ca0502186c30903e10be61a38ba285db03ec1ec42d986aa081c07e42cd8a6a103a148c5030ad10a3607d82c084d3135c42b426783f6047212fc1fb04e5096e26d83aa83a70a5417f831e835b109c20a4181852e14ba050c1a7024d01ce03980a082df133c22b415d80ee11da045c03d011503e61c2841a81e3101416c40af860a0b32044c03b0111029617e828c81471334191409f834603c2024c30301f100d6086833480030c340e98291076a09a4000825b09ea12a2000c06f000201cc03a8035150213c45ed4035806a0004037807314fd00d60e9830d067209a40ae8291076a0564016818107de0fac03a807307f612b40d6400183a60c34133826905220ed402484ab04b600042cf859501a2121413484ed04be1b3a000c26909560a441da8099008a026c0b0809f0002028c038807500e611345668a2b02de00d4570404983a60c34133826905220ed42cf8049015e02940c0802d00360ccc19f815109560be404e817101d2096c0e98291076a0274276820b05d901261348291076a167c19c82f50136026400c804b0092056412d82ed8522167c2ca807100e613b417683bf158a05bc24286cf06921aba1dfc3bf06861ac21dfc1ed077d0ce6255826980de01cc134417780e201cc131404980360124168817685f302bc0ac802d0301099e18681d300de01cc13382698dda123427682f90db5099e0e9830d09160ce4257807500e601bc540829109560ed413480d304ce2c6417a8045162a0e34515426980e601d42ca82690a5912be18684ab17b511361da80990032056219cc1d3061a0a4425583b500e201cc1f68181014a00b41998339089a05645648acb06ea2b3a256c49109d5122e14884ab076a096e33184f900ea01bc039825b078213ac0f383410916046a255c4f509e212a612f86dc894f043c074448d8dda13c432f43bf8692195a186c1d3077e0a4603a8073061a13b427986a705221aaa186c30d0d4a13bc36e86db00ea01cc148430d861a129c27b848c894f097c32f448d84be1a9a1dfc07500de0fdc1df44878ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc0aac49109fa037611c84e681af0944011805900ca01dc14a83a901ae08b437886df04321334374405b802a00942bb821907aa18f2006c07700f20c040e0817b0b2e0c9c14a800c80b302c41f4831304dd008e06e83e90046063c02d815500f61bbc374866500b21a7c11c816a80b3008c0c7805b0cca1bbc34f82390cda01dc03d8058825b003c09681bc831f055406e80b300f60fa415082950dde1ba434f85110de2199411c84fd145e2c5c11084b715f905ae57d84b71615055606e84a9004503760118077001a02fe27a863480b701dc03d83da8047008c02d80bf0dbe136c32e86f0817f02fc2da80b100ee009403c80d9170e04e42b98131026e0084189817501ba1344326869706b21a1206ec07700f20084341864906c21a4a05fc0f7017e15cc0cb80dc817f15cc21a80dc80b702fc2648575095e16dc02d80dd8daa1b6426686d0817f1b7c05f86f1099a1ba42bb805b8432016a05fc6ef0166005403d802505420ea434f8665047202fc242820b0b4e1ba428a850515e102fe01182fd05b204cc5d64059843e064a011c059004602fc1f486e8817f01645198015004a12cc05f84cd07d21bc415083a9045e082c17e8569099d02fe1f486de80b3008c519802502ea02c418980590d0e1b8c34c84b70616286a02cc367004a05d4059807b0a2a016405f80dd096e1a14185869681bb28642708a24817f28a42708a4080b300940ba807d147e27fc50f84d905ae1a12011c0b10cd6008c2bb8312804719ac058802300b2016e05983e28047008c3358309146602c418984c90d82108c21085b280b3086418940239466009c00a80590046198c1d6837906be27f2011c66b016602c403e802300f2049c23e847f05c211640aa861480b319ac03e807b00f201645048a2b13f628b421e805a80b3037402c807d14690166335805b016602c401180590742049c2bb82e107f6144c5d586ee80b702c40118127016601f403c857705c20fec30a85130aa202fc5d586cc80b328cc19583df0cd612c4058802300b605ac0d5862917ea0de409382d305c2016450e416b80f20de4506843d1495016e519866b0962063c21c866b096228cc05880270046005403c835d00b618945eb838280b70cac1ef84b1016602c4011805b024e0b841fd8513074a05ac51c4383824e0b4c1708059140e10f4511418f86560f7c0588027004600540d5862917ea0e0c093835f05a60b841d68059144210cc36640dd896228cc03e8077004e005403c89f913de28144ff843d07ca063c195866f035618a43158c0f0bf6016c06e841f06f227cc50189fd082e0d7a337c07d13fe01dc4f783b9140119b603d8a268cd709bc2bb866884df01dc03d800d05fe0a540e9859504dd19a610c84c70aa60b9a331c0b3016211fa143c4f3050d0c5e2338351062e057204bc0d3012d07de24b81f702b9198618181f904d5158e2b184808cbf062402a4659913e19644ee465787020e3432b465d8752003232dc5930b3614ba32bc657139519661c089ca8a6f14dc15f4569861215a232bc9bf00a6193a00ec027003919560e582828ca71c7407d881e8ca3011c0e8464f8ab615740e841438382050a31cc1e71815033e0678524885710ac431463796022ae416b8b228c5b13ec2ed443f851218e20ebc01903ad035e0fd84f5087d033e1fa80d6808b0114067448b89ea18b20b1c6370916058a325c4f30239191e23480e88c6f05a40b145a78432089a26cc4d9160612cc58244d9896e12d45b2416394f6058c538448b82ce2b021acc30b06b1121636f866503da19d20a6c033029911e6180817a836b05340da43dd802e00ac1ae42dd89da0b3a16dc11501c108d60e0830105050736029820a832307fc0c880df0b42166411a818c832315242a985a701b105be27681ff0a4e11e40c6818b066e0144081802e80af0b6c16e819100ad028e24285a1014607340b7871d07ba122c38d43dd85420f74141448b8e32140c1f486fd0ad20c2c38143dd832a04e4117416f839a1c64242816f07561c6a0b7c4ed02de1c5a0e6c48501460abc38e81cd054213b438b822704321bf432383dc839b073424243238c6e09920e6c71b055e1c740e6871709e61c1c26f83f71681073638e84d9176e1c72051c1e709161c5c0518719055e1c742b084dd0afd028e051871b06461c7432584c9039a1bda245c1ff0dee122c1558702891707fc24586f68c97168416c80f7032a152409a80e28c6f0c2431b450985fa08ca269c2fd03fe08ca242c4850de6134c284871b0c961c745db83ab09b21c6420687168c970abc07b87190a9215145cd818d0dee1c5c0f684cd15ed191e26884dd0e320abc38e44d383ce193c38c86510e36191c38e816f0e2e07fc26946478542079c32586468ca3193c38c81e707561c7432880a30e2d19460f381ff0dee0fa40e6c1cd0df9193e157871d176e142426f871a8c970bf4269c70318161bda242c2ff052a134c38b8647090a1c72323c2af0b721c6418f8309052214bc38d4485976e136424244d3852a0bfc0fd826b0c8a1c745db818d09261c642698485890a1c6a322c2af07d2190e05582268c8307040074639891e18e425041b78b32165c08781b688bb116c22e463f95fe0b5c58f463d841608a213ac46904e918ee2348ba485d7018402f85530a8a0baa31cc5db03ce) (ReplayFast.packedGroup 6 0x34c04d42b5883a11fa0eec41d03b9044e20e8112819f1074067418b883a062a08dc41d02350ac620e83ac854f10741f2404d883a013213fc41d04fd01ee20e807a82df10740b741bf883a06fa083c41d020d0a9620e8604850f10742f94275883a0a1a046c41d011909c620e82a48177107405d402f883a00ba128c41d16fd087e07d8bae8413157c15983fa84070514118826283fb07b417541e589ee024c1384173887e14820b5cb6316b210f456d4153883a108a0a7c2fd0b7e0dc20a4c4f308c60b22079c5bf060218ca063c5050bb5029622d82d080db0c1c04984f704e5017631f8ab6809702941d4805d056e012c02fc41d03f9012e025843100be031c03684df09ba216a036c05f009610cc21880c700da136c43240c785fa2eb414184cf010306e4189406d809610cc294405f809610cc218805f10ba012c21983a9014a15541a5843103ce05cc3ff405f809610c417e8bad0aca14d4025405d85fa04540b5404b85fa04545d6805d0106012a02ec05d00be04fa025c115075202942aa80f300a610240a984670b2e167c13a82b705ca111c025854900da0bf45d682b5005e0d3c0638bb30102052418f8223029d05262a98549054e0c24075813f043e131c1ef8b450856078c2168740818f0ea415b80c700a6102438e8849029202043ff871d06820ac43a6808514ee29d41be83c280970c94025409d8832079452a404b85fa04545d68251014a152403683a903ce0adc15a841d0fba012c029802f069e1f5c26e83410949012e0528555022a0adc20e82fd175a09441d4854900da1f74025802f06961f0c0f3809d053a1f5c1a283a4813b107408a83a9014a155417e8bad0a9201b43ee8251009611fc15b86470e06167c017834b0f861cd404e80850406188c3eb420389ba0d14545404b86a60824101805300961f0c3eb87350c8e0d14381808515050ad615a80a484ab13cc12a447b88f6147a258c4db0fd512a62c2886d09b621da250c55d0b862792246c4370b862d12242c4f3081907561bc81d489032d845b6837516e900c6278803088ff2dfc07443c98792092a040c303010103be0d080ee88f70edc272421b8aba086a23bc2e102e9097659e825d166511ce2cf8595174d02562dd84630a5e0f3c069809485df15242a984c2812b0f3c04a83cc851f0a5c2cc82ee8117022c30c828e88a70a5c17741198056006c08c40eb81d6049a212c03f028d044e0828113005d07961bf81e48697119c1a54107860a041a076c2b901d90d9617f8612864b10c4192434989ea123218ac0ad079d077602781dc84bb0dfc5a24213862a0c642d241c58b7613e2008c783038a0d240088794838b1de41a4879504ba07143c985730a1e1e3c109850309aa0d945b74373886209d21a4c1c50b522eda0aec49302b909762df877906920dcc0e287930a3e140c3c7825d0f2a10d42b985828693071419485a90f2909762b5825d084a120212ec3730b3e168c230846508c61dcc37c876d03960c9c14482950e5a097419781e706820d2408e878a86e70dcc23184530ed90dce0e287930902109c21a83730f29114e0e283f70f250f9e2ad83e6884b07143c98427176107160e287950be20a120e2c4350389108e0fa811a88430d44225441f89ea0bfc14a8476882f105c43a850510ed105e27f850310e50976042825c859316fc16440cf819e14ba1d0c2ab0585072606f85490b05018e0e4806285d714dc25042d78a0a138a10acaed15e60b5c558406180c2085418083f5074216fc031c29f064d0186031806103520fd418982eb0c2a145210ac1a9042a01e423c836b08be3072204c0630aad00fe06480c7034604ba019c033007a00fc50b43fb847a2e4a1f2c029005a173c143835e87c701440e7435986b206f20c5c461022a054c2aa84090816062a1efc42507be137426b886687bf10941ef886e82a311cc0a843df893610942f1411b84fe046a1edc4ef0b762e0a1e8c4090c4d06062de84f103010eb618185f303050d4e1a9845287530bf4070428b8b7e0c04145424586820e74122423f847e00821d2c4dd09490e860d4847c870717f42d7419b8342066a1b3c2fd17590136026860486c30f1417a401d80c6007405d435d88721822093c1a5024d0d66110800e8657043c13c416589e20a5c330416382c605920a8c45f02a10b7623583cc85a70b4c25a84b7139d0b4e4b084b312a90a4e026864e84df19641bf8399112506ee0dd8240846f1d7c39881ed0f6501ee23d807b0175062e0fe818a83cb0e041ba8a4c83ab0e2c5b34197886a11d20c7c019005a0d7a011c18f0c2e008c26e819683570a841174197804613a435c4193843208b20c7c02309be13a435f40d789e6035a0b5cbad010501de03b807908d211e206bc46706a20f4205bc4ef0a4901ee05980b100fa01e43064023804602cc02dc0271725016627b8b848047016402d807b00461ba426982fd0dbe133437884cf06120794377407b8106016a011c0590046019402d80b700ee01ec06b81f90092075436f829709b61bc206bc68b0d3e08dc33240b78d3e0acc10c8293045a08ac332828903ce095c377405b80460194059825101ae05ac10c805b016e0fea0b5c02300b2035c332869f00ca005401286e902d60a84117820b05ba1bbc27d80dd892203720b5c0590dd2035c332869f0de2)) (q (ReplayFast.packedGroup 6 0x8e439f40cd884e02bc0a782fd06a6072c394884302c620aa024c2fd053a13d4102804905320f9c1e485cf06c902be17e83530b7e18bc21a81c9044602ba062c0c5019a219421b85c3103e096c42e8b3d06ae2dea095c4ff168d033621b85c302dd03160ca82af0a1e09f42dc82fd01ee15245cd80e3026a04dc095832715d228f455d80cd018a0614544814d036505be20b816e83f32ebc41441f7870a20a20fac81b085220ca0eec3f706860cba0b1c1f5011f038404780cd02c50766099836e839f20cc40d82f910b106d6138810881fb2d0451b83931651037e166849e80930c0c07e8049040a0a7406f81110369060e18b835103ee081c15a40fd840a13dc0c181cf0aa603f20e7c2050092060c1588553054506d61a68286834b122c0fd84f50c8609aa063c239018d05be2878b46815702ac1124117804a045a0b2c12104e9012e17e804a8243125412840eb85be03aa08fc0c50369045e00c82a6822b0e6432b40e781ce1d32084cb2d166e0dd45a040e7885e1cea025c0e70095041e2af83e30bba073a077c4ff06461482072c031176d033e3e282ad103502de2ca859904d502be0e5814f01ca06940a040a185fe0a541a94095854208bc0ec822c811f03bc0d0827901c501463958011055a1d9a018c4df00a2135c018808f0046217c04a81151049025626f805109ae00c4047857907be0254402842f0ba1025626f806b09ae1ef40ff864b06a212e441240518062023c04a802300a2028427681ff020e183c2a98116814300c4047809500d6014405082e6812b01ac0b281f9052e190a028c0af012a014404740af812a023c173802309da188c30d828702dd02560478023012a07fc307855302dd025604a84d709ba00c44108801085e0d0c20783fd107102560578031012902be27782e7011e008c1aa8527076e0adc0b7408f89ae137c018806b011e1ef42b38581085a20fa047c08f015e0b4404780af08d200c401182e709da188c09080b7084e149c08440af811e033c08f85bb08a602ba08fc03104d207742788297051e099c0fd811f04e50776278835104cd033e04780af019e13b4230812103b9033e05784d70062033c125838f072a1c643a5832f0ff5092e01880b7970202da067c4ed0752023a05bc4d700d61ed2057c03109ba02da047c0cf0062137426f84d7011e219c41284f503f610bc08e8341104a103c1fe883e811f033c01880af011e16ec26b84dd04ee092c229882084ef135c26e84530f11092e2dd8453085e135c26e82810e3d02be06780310496023e057830709e2135c26e8821052e07ec0368273011e187a057c617085e02ba125c4d700621e0401884d7103200c403584d7085e2e0412540cf850a00c426f84d704ee109c217838f072a09fc41280cf0fda0cbc11a8708850b00c426b83b904ef135c018806b04ee131426b84df006201ac5c087a50f7a14cc2e581e70682174a13bc4d709ba01ac5c087ba84970a0437f405180460452018c4dd09be00c40288285085a122c41d421b89ee086a028c2770062137c26e8051050a10b441d824b0062014426e84df050a10b441d858d072a0e3c3f98745065e1c3a125c2db06e6188c205824a85b710c423942778062137c142842d1069039e0ff82da8063039c01880e709160b9a138c5f5146e0e1c59841dd8c46008c29381dc81cf185c02880af01ce0b4413840e789ba02bc1ca842d071e109c1388743019e13743f8832f0e1902be5c084dd00d609da028c34900a2137c03587a7077e2e02028c0af060a07fc02883eb0609014618280af03fe0c140578587081a13cc5cf85cf0b42167c1a080df01c2155407a8051082a104c15283ff01ce17aa1abc1ff09090c16182806b0692137c21785d6860b10bc057853303ce0c142c343498c2e02ba182c3410b9502be14284dd085a10bc40640a18abe02bc182810d0a9e0282188c28f069109fe26b873c84a30d342be424389260f54198858e840313cc1d6406b89be135c1dd806b09d220fa0fac3fd02d901ae1dd806b004615dc10c859107aa090c22183f3017500be10081f5005d092e011840d0a4e080401741dd84a2044c2234121802e0d5c13f86230ab6008c09085510a9615140ee411f8496034c08f4125862204940de43bb8c2e01aa1dcc42f103109fe011811d031a0d5c13f43b7804600bc13f834d07f10eb6011811d069a09d21d4c0230c460d4412a8121092e044a035c4dd00d602de26b83a8812b02dc27783ef012909a626e8268875313a441c43a588b216920e2c2a103890dc6180850681cf10940738146838b168430e41c388fa068c0a341bf837e042c09d40b78b7602da067c5bb004613bc0e280cf038507760ee80e88573014c2e6406b850a0ae4173857b084e01ac18485bb0b6216cc27d846d0ac500c614b803085cf0a14138c4dd0a5501ae10c857700460b9c33481bd05de0fcc09280bb04e201ac0c942b989ba0dc2091c2b902450dc626f84e910750ce6238840481430adc05042498396003a0e1c5bb08c61222050c4650386092422283db008a028419c42d18b760b421a9c5bf07a50b3e31682ce8317157431d41158862062a025c11500950d3e1a7835307720edc5414353964e0ef4542434f950e2ce41dd8b2883cb0c1c0f2434b8aa20f42172c1a10b550b462348431174d0b2614f80ba8137) (q (ReplayFast.packedGroup 6 0xc4a013c30101de11942248474803b004c11181c1060200dc00e8137047d00760e0813d019a0404087811703be0cdc00e832d031a0ba200ec5e9032a0c04235816502f60f7c5ed83cb003a0c642e1814d059500760de80e305e20174040879e802b0a8414f81c100d20034009822304420c0414a8007059206a40d181a7067e04941458321036e165c04b81790132040409b816501c60f7c02e823715f1004e0e08079004e02c40598077002602341ad813701990036111822100d20a7c0e0802306020a541f8805503520074006400b80160fc402d8014803b030c030400d803a0b241778079001a00dc0d2405587e20704180828b064216542cb807b036e02c40d1809702f20264080816503a20b7200ac02303820c0414a829f07e20b240d481a3034e0c8400a85950b2e025c10885e68047070403e83ed0592008c0328301034606a41908097052a0a7c1b0806280470704180807d07da0b240d181a90642165c0bc828b012e0a5414f8361000e0cfc0db8595034e008c02a806b044604dc08e808e81c7171407180e70b8e07b410a408f811e08dc02e80e301ce07b42e3408f842a171457a406b838201f41f682c9034e05040d4828b06020c840db833f086d0156110808e808710e423a4023838204941ac821d0046285201bc129047604a40a1402383ce070411a830102c2086401b80430256008c14583210b2a16e408e805500d628ea02ac055030e0f7c5914023825605840e080370086047c0e08219042e11dc09d83e9021604040f382351476008c08d83de825705840e08037142607041c98ae680d701ac24e885c806f2b8c5188037089e0154559818705c22c7205fc1bb0e5d02ae245841f017e0a540fd812b015507562b98baa839f28d451c843d141500ae00b802a82b700a400b820a824308c42e040ed8a7603b2089c5770896086412140ed8242044c12a40d98432124c2c8815b0c2900e601c8054805f15d406c859505f610342c584930ab208641ea80ed066200ba0e6c20b039a1432033c46b00cd072615283ce837f1c9c07d882883771cfc07d86f483730e8c12284e483670d1c07941b18b2a168419340918602070404841ab845604c40de41a58432132a0c9c3b100210646135897d044900f601e80c1036105c6235830108aa11e4080860a82df0c4c190416d88d60f2c0b841538a860cd2048c10b0121054614a813f860204fa026c1d707ba01320a7c1190179009615085a6803300640124015802a06fa012c02502a505362ac84a0820f0dac19c8106829313fc23d40f9860203e20a1c045004104fe0e0832681bb141406e413388d20dc2077c13701dd04ae1838295034902a62df80a88223105440f410d80d615fa083c1510175040e19e852481fb20a40a687c681f316241f040f3882a0d8c20740ef808a1882071c41b10b90336071852d019a2d7c1be8b5481d704dc0da40e3890207545ad837f16a103361c4837716d5031606280cd104502ae12380aa81c305d411540cd86860d1c40140c5868a0d1c3f740a98b120e9204bc597063611e2041c2390e0902065b980ef1635013e21e8a588097012c027839b071e0e54523404b809e012c1c8838914bd012e526839716bd00ae015835e800f02040958081000e012c079822307d5012e003804b021a020400382fd06ce03840718223056e070400781270279020600380830b720202041c083000e012c2df80808097012c21b4083800e04340a1404f809e020c1c5838d14c1020e52d839316e902060e0810d0189001e025800680c702b40da405f96f62192027cb6116b60e645244007800e0bf402780fd0b7a0bf411181d9064e0c7c5d68080809f001c0d5800701d6040c17e804f058e2efc32a84cf05b20a840f98135045a02a40ca85c300be025c17180cd020e03e202fc2fd05420b640dc85bd00c6040c0c9808300be02ec1b4850b095503ae2de82fd01c615245d580c50372072c21b80ea818b0bf4062832081fb0384099828281d72eb408840af8d9202d2003c0af000e0bf4095813f02920d4c1118b9b01c20adc07a8137168a03ac254820101fa20a41a1880682570bf40ca80f7026e152407140af800e0bf409f80af029e072c06280f5025605262f681f6827f001c17e81f5027e052407080f5025703940954149800e07d409f843703fe12a45a2413f800e06440e7412b83f22102088c5c9027d03f620a882881df13845bc40eb85fa03bc0708233026e00c42bc8b450b86053c075831281df00c42bc82fd04460d4c246400781ca001a075c1a903750336159855f041208f40ef40c581c603ac09d409782ea08b2047c0fd011e0e641c58a30811f28ec1c68b2c801709c4005404996862ce42708b0e801728ec5a08381166d001e06280070396053c17e8353001602bc18485bf019a03bc095816f08521c4427f808f134a04440a480970fea2a2402480850e8d04ae0e580cd001604aa077c30902de03bc214825b107903360e5814f05fa0d4c0578729108620ac04783fd085205b2005c0090481001e06280cd084e02bc0a7830905fa0d4c2df81cb01de001c21380af029e0c2417e83530b7e072c04780f5026e002c0a4816f00922ebc3fa81dd0e8d03be184816f01de001e003871081df0bf404780f5082214c41fe883d09b603ba0b7c0071025058e1ef8b4a829b) (ReplayFast.packedGroup 6 0x151a029c04701ca185c42a404b800e011c072877c808f065421a856f000e002c38987af05da016a015c02b0ab615744cc899f07160dfc4c88651132500c60728836805700c4015865a806300c401582290ab61574023804b1122226c280833111260dfc44f404b808e226c1c5889e808f011c02589b901da2772025c0470096156c2ae803100560ae40e84047822a011c018c053133e156401880ce80a7267c0158053110e0e644c240538116014c28c851d13c212fc03b40538116156c2ae80ed070e0e644e289b903a212fc174829300a627841da88bb00ca250a045c55b0aba226c28e80ed06fe224444982e90526074425f83b510f2014c450887d00cb09ec0454047845200ae4cc804700560fcc0f780d1133d00ae04d899f00ca156c2a0853d0ab2131c1ef8297015a224c4e2822301de00aa056c99f06fe266204dc0650135011e03280470137088444540478136156c2c985590b36011c08183df133d011e04d80470ab615644cf83df05a60a5c00984dd0e9d026e2a0853d098613042cd80650b3a156c2ac855d04420874450889f10fa00c404d831505d20314448409b8062019405688970ab6156414982611122220c24e84e110d9019604d859b015a167403280f1062901962ad855d05d20194066839901da26e2066c0cd13b9026e0328659073201de1c389c4808f156c2a0853d0aba157c126804700d2088c280821d0b1e02f403b809b08a2224a04dc379070e2242023c0471331012e4e2838713b9011e0718047049a03bc13780d30b3a166c0568293079a026404d801b041e164c2ac855d073e10dc02540ef8b3a166c02280ef015a03c614983cc81df264c1bf899e808f16742ad855d0b3622ec07788b305d20c541e788b506660e041af804710f103be1c588c081db0e4c1c5889a81c7156c2ae859d0b3601fc12680e301da03bc015831505d215640738990805716742ad855d0b3627141c58399136a00ac44940ef81da01fc2ce855b0ab215742cd89cb062a0ba407389be81db03bc1c3837b01da26fa077c99f00fe16742ad855d0b360de41bf89b9113600ae174802b022e03e2076c55d022e0562071c07f0b3a156c2ae859b01c60ba4015831501da03bc1c3811701e203e602381c881e3220c129887c81c701fc2ce859b01c603c418a80ed06f203ba078c55b0ab21574062803101df2524129897681db24f4129896c81cf039406240e39272094c4b540d78fd613fc3f440d187162642067c50f082e268a066c38d137d030e15582c10c0e302c07a814503ce0554009840d0b0e167c27980d08167122c20f81210025008e2df80228013002409f40b190620ca404fc0e5002501d631c85d4800300040cc40718932163a037c00718161df202ac0f500a9000607280010652027a000c00100e201d436180f10d690006038806f013e15642dc8195000e002c219805b000203e4136409f800e19cc0bb869c811f0d14179408181ae0202014c0d701d90066014801880a303943cb402f89da149c0af83108017002c3c28181005d002e008802f05fe01443bf848f01ca1e1c00584ff02e60e8c27b81490ed50146017848b0f02023c1f48050812f0a5420f81fb0c89023e3af87770ae201ec18582648017126c28b800b055e1e02028c3ab0f0d00be00880970f0a00bc3bf84ff049e1caa017c0e50f0e199c0478051005e1d7a047c08f0f01025e047878101ca07543c3408f80221cac06e807a811b13fc00840878b720db2040c467030501ee03d807d8fba13a43e5407b832a10cc003876707d20abc3ce87d90f96016c1fe808709221f6a03bc89f13960dec4df406d98161fa2035c50500210036006876480c313fc030405588d60c1c049805503c901a6016801b0415016e035806d0e7601a402d406d80d60fa406787a280d7039440f406988ae060418482911039019e175819280c7070c23a4061891e06e202ec55b00cd016e157881880ab080c0be403780da2fc416a402781260c1c27a825e8027009c0c080130b7e2182009c02703a6004c3df856d0612105c2d840278eae004c3df8873055a1f92009c027006e1d5c2cb87e5002600d43c882ab03820c0416080f502f205143038872806f009c2cb87e5002600d43c882ab03820c0414a83af0c82051418482f6804f2184009802383820c0419380090809004e3f2800700261e4200ec50f162100565f8850880271c94155828d104e0c94430400d8e0203ec3d4400b8f0a13343bf4009854200240e0800b00d200341118301052a009c0ca85e9019a0d04009804502660ba430f80e50b3e05fc07a85c30221004e01385e90016065400382a1053e0a540118069044200342a68015003a004c111803707be05940ab8474806f002c0138b41001a2cdc1be800d04b9009e00382a1053e0a5401181c1001601a4110800d0a9a005400e801304460c040988027006e059402a828b064206ac2dc83df0c6e08dc57b405585420a7c0e08069001a0a54011854d002a001c110801d004e00dc180813708aa0c6405c8bbd053e2eec04f81070d9212bc21b816d031500de180813703820a540118069001a153400a800705420a7c110801d004e11540ab8037079613cc0cb83df021100de14a802300d200342a680150172001c150829f044200740138157006e0a2c23a403788d60c0418c81530246)))) (q (q (ReplayFast.packedGroup 6 0x7040f583a315d6032c039830d001d008e000809700210076011807b0002145c008804117b602ac00e82ad0149010602080518002016426d82ea8083016418082bb0002145c02083530512136c03285208083050c02c40018002014402081e70119014611a80508083001c061800100a206040ed81030082185c006806902b608d4043850109062a72020c00700a2060400080110082033403681e7055a0434062811300b1010604f8051000e0604008810300d6138a000c00700a2060430b80590002030c05681ed008200341d0808e8083014430b8059000e00040618181015a07b42e1843715e90006028861700b20d1c02085c317420002020c0510caa0714028400180a2185c02c8347030208d400382a1082a02fc079840f01be01040f681e90a6214e42008403022a03bc0008227004a17bc106805701890146054800700a1051e2458058821b030c2e381b2810f185c043408d98160234162403f807e0432084c3d70155009e1808109004d026e04d81cf07022cd4568843d165d051623780b0822304441c384408223044451d414383da02aa0a0c3a3002104fe56e8b77087a2dc209ec9f515560e1c554412f94ae10f452e401d802202ac03d80d9047203e400e412b8676004208dc11b01a1023604680fb011d04a61a18ba081db001c015409b82522ce2028c00d01360142072c0ed014310a45d7409b8c22026a043c34700b10196043808b03da04aa009c38b154500360e58329064a008c00380a1017e003400880e500ca185c150805903620b3a006c013004603ec04682ab064a001c05080bf0022019415681e305ae0034184809f04920f5c15080d900b1004e1928023000e02840618013025e0a24047813f02ce04f209fc023000e0c9405080bf0c0e004209ec0bf00ca0962097c007064a030c011808f0556092418480a1017e078c008412b8022022c12b80d6809f298c0278a108203123c25183a309b60402094cb3f087a2b4a090c06300eb03ac03a405580da0cbc02a411f828a043208ec093057d046e19780aa822b027c268805882230e045a0410f80da039604380e4802b052c00a410d828e0052084c45f002903ae22d80148167162400a4097812e02ca015c02b03020142015c011021203ac08685950b3200ac00540eb81d60992086c30903a503ae2b580ea8213004400a848701d5039600880cd055a031408180110212004408180d901c9042604384e3013d03962ed805881270aac154809281c703740f680e280cb0394032410781ca194a02cc0e500b1035e07280d681670394059400d81ca003205fc0e5017d040e07285f6820303942f0405f81ca017a07ec0e5096103e6072841681e3039429f40ef81ca19c2076c0e50f9903ae072877a81c7039439c40dd81ca1dba068c0e50ffd033e072871c819b03943b440c581ca1d92061c0e50ee902b6072873e815703943a640a981ca2192052c0e50f71026e07287ea812703943d0408f81ca1f1a046c0e50e0901b6072872e80ab039437d401381ca1c2a008c0e500220284431401181ca001c008875b002601640f6806c80270394046808f00261f0402a8ba908da1012009c0e50c2e21dc04983090522004a049c08f05160232047c0e510c5004e06c8012811b03940038011011a06fc30887e8811b03941928862811703943ae84ff0eb5021e04680508107039402f8b428103101c00a4077814a005203ac12f002901be22e801480cb02fc07e85f701f6020c0df405d8b16054202cc0650e420164037882301f60172037c32510b90196011885c80c316fc0e3831c80bb18443ef4059800e1e3202ac7c106161fa2029ca0d087a2912025cc0b0c22079c02a402b805602a2023c02b033900de0158212806b00ac02c40278056169200ac035002a009c2b7805a804f00d441685d9004d00d600a85df008d009e00a80470bbe1fdc00a8047004e03dc157846b0b72065418081530382021c0b8816f015e0f2c07582e4805f16e4180805d0a8603da013c3e9002b039401780271096215426d80150ff20d1401a402f805e13c414b852f0b76212201ac3a310a500be003877d002a1fe4013884b0e9207b4047402790a6009c01a802f10a900d60598027808e1d2401388550faa214c003877d0602030a013c749008e1f5402980130baa079c42982ad0f62302c01a877c802b009c42a80150c2e212a00ac7d5002a1ec40138855008e214c01b82ad0e9100de14d8036802b00ac013885509de011c23583010b7a169400a874901260a6c5f940158056011c235802710aa0c0442985bd09de16943ea823907ae1df400a8966804f011c030884b004e13cc42987490faa012c20681e700dd018626d804700ca0184429404b82aa004a023c07500961584086804680eb0fa4023404b90920284025801300a71d243ea80dd10a5012e02588550e921f54003877d00a60f5c425405380ea1f52025c7490a2e001c3be80470096212c42980d9002605543ea404b83da17e2023c007008e03943be87b100a6212c256804701ca1ec42b6804b10a613fc050838280cb001c3be81fd0e91014e02380e500a61d24003877d0f621f5415483a710a5014e055804701ca1c54003877d00a603d407d80811029014e02380e50f62001c1ec877c8097011c02580e510a9012e07280530096011c4258181008e) (q (ReplayFast.packedGroup 5 0xc8402082e5026e068415780b9016a002404d4041800216e4014830102dd00e60c48038804b00040ca85b90542009409c81b10a5d00d600085b900ba00d201fc2af000100c600080f70a8a15f2015c3290001002e00080070652002a012c00109920092014c3e90001009600082af0129008e04e839907160dfc521401f96d60dec52f401d803a007c0118025072604bc507402596ae10f456c402387320e2c029401f803e0e641c58a4a803f29741c98b5c803b013c0b5838d027d00460088a4b14ba0dd4529401180220e341c08b5280232d741bd8b68801f15bc0004005817a06d2000c001064a00c4007807b000a0294185844c800b003c0028029000e0004015801f003a0044087809300460d041a8810100b1008e0008011010201dc07a82c3020a079c011815d073a01645ea81ed0115007600f80070056000400780050052017c0058093003a0d0403b8025057a161a00fc0010102129c1a080070056001401f8351003e016201fc001000a017c04084a7068203441e1807f026500ae0148147000a00ac06883450152136c0a0402b85fe02cc000821b000e00ac002800f0126000404080eb0022123c28d81e7052a02dc11885db09d6035c1ce811f04c5007e0808010803b046c067400f803e003c00e801109ee00a400280d900b2136c1d1834501a1007e00280a8803b0014003802901b20164005810900f5003e002801d00be00a42bb8001003e02cc0758081007e003c03183f50022011c024403f800200a400e801f007e15dc10c8125024601042d6806e80830204075832b019203a40268132807f001406c8028803f03c40218b3e803b00a400280d90052001410c80250022001c14a802b05fe016400e81e7003e0644118812d0bb60c240f880d6804b01640558005000e002c0f6801d80ce302c07e40058052001c0008181000a1084233801d0aee009410c834b00d201c40e6401d800a00a4000842100b200fc003800b03da0472002c2a1003a08d400880070302185c02c803f0b7a00a4020838b0a5e0ecc2cf850b000a037407182f2800b000401880cf000a021404083c1073a0482020c0d1068a04ac0f68054803b004400381810c2e01640a0801d076100fe0c080aa805300fc01481810156010430b8028808300fc04f801100b2031c03e40298a1e03e4020816300520002020c03f01f2143c041403f864a0002011c0eb007d00761a280e2801f020403a4001801e001c0008517021e03b4007c00f00f6003c047800d01ca003e15582c1001e0034083400f803a003c030807a801f0074025801d0002145c030802300b20a5412684db00a2039c174805f0a46) (ReplayFast.packedGroup 4 0x2a9a006c0a1082a0d1c4174009800a00040048195026e00fc552801306fe2a7c2f28aa08013000400185b9063a30440ca8131026e109c5518ae5156a2a1c06d818502d200ec06081af0c0217fc0cf8631097603fc30181290111001600680030016003c02d80fb0145000e0e08001060216e41938003000a088c190800f055e0fa408880110012078421d4009815e06d2002c001060216e419382950002000c2dc830106420c9c0ca8005008a035409b8021033601e405d83e90d910016000800f055e00141f480e1022e0062002c0010b72002400182af06020c9c0028161001e0ba40da830f069e005c00a8a8315c62cac019865e802b0e3400a40179472285450989f1031200f200aca37167e00e457240118002005c2dc83010642042c09d83e9024d001600080d301320bd400d82af0009000e000803508d60c042dc8321000e003c0ca8091001200bc02080b903420b9423c81370022000c1058069031e0052001c0010b7200241808321008206842358479002206541728137017200a4157800f000605d40168117002b0d7400e4011800211ac2dc80b3004e0f1c00a40038002065423585b906020c8402082e5026e068423c82af017202d411a8009064e010c1e283c7002200dc0a28733014e12f400140438002065423585b90602))) (q (ReplayFast.packedGroup 2 0xac0ca8427000a016c0068009082a00fc0018007001e0d041c5838d0046053c4fb400d801a00ac007805b000a009401f8003000e00240088119017a004c1a0834300621fec3fe84d5003d004e000802b001e016c00281ad03290036000802b001e016c0028195084e0032008c03f027a2aac4fa85e50726) (q (ReplayFast.packedGroup 1 0x4d401f8003001202c426a80051549000e0008003032a0094015800b084e003410f80a2801b00ac41a400987fa00040ca8427000a1042003c001001e) (ReplayFast.packedGroup 0 0x2b001e016c0008195000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20018 : (runProg 6 (evenMask 217) (s20018,get4 s20018 0) p20018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h48 h54 h58 h61 h63 h64 h76 h84 h87 h93 h96 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u96 (R u84 (R u76 Z1437 76) 84) 96)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s20018 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),(R Z6759 u104 104),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u57 Z2091 57),Z3471⟩,⟨⟨Z261,Z5980,Z261,Z261⟩,⟨(R u7 Z1145 7),Z6976,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2501 u104 104),(R Z4344 u48 48)⟩,⟨⟨(R u76 Z467 76),Z6244,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R (R (R Z7595 u28 28) u92 92) u116 116),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,Z2829,Z4964⟩,⟨⟨Z705,Z6508,Z705,Z705⟩,(R u36 Z1825 36),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5398 u48 48)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1002 84),Z6814,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2207,Z3642⟩,⟨⟨(R u7 Z304 7),Z6026,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 (R u84 Z1226 84) 96),(R (R Z7130 u28 28) u92 92),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4524⟩,⟨⟨Z519,(R (R Z6312 u28 28) u92 92),Z519,Z519⟩,⟨(R u96 (R Z1655 u92 92) 96),(R (R Z7738 u28 28) u92 92),(R u96 (R Z1655 u92 92) 96),(R u96 (R Z1655 u92 92) 96)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5045⟩,⟨⟨(R u71 Z745 71),(R (R (R Z6564 u28 28) u92 92) u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1879,(R u126 Z3208 126),(R Z5429 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5812 u107 107) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1047,Z6855,Z1047,Z1047⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4080⟩,⟨⟨(R u7 Z336 7),(R Z6094 u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z7297 u28 28) u92 92),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2660 u116 116),(R Z4616 u107 107)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z6380,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1712,(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116),Z1712,Z1712⟩,(R u121 Z2951 121),(R (R Z5278 u48 48) u107 107)⟩,⟨⟨(R u96 (R u76 Z796 76) 96),Z6628,(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3318,(R Z5504 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5845 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z6879 u116 116),Z1105,Z1105⟩,(R u126 Z2386 126),(R Z4240 u117 117)⟩,⟨⟨(R u1 Z404 1),Z6176,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1384,Z7428,Z1384,Z1384⟩,Z2735,(R Z4695 u117 117)⟩,⟨⟨Z652,Z6446,Z652,Z652⟩,⟨(R Z1764 u100 100),(R Z7813 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u63 (R u57 Z3019 57) 63),Z5322⟩,⟨⟨(R u65 Z849 65),(R Z6686 u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1992 7),Z3385,(R (R Z5577 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5753 u107 107),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z910,Z6767,Z910,Z910⟩,(R u121 Z2117 121),Z3500⟩,⟨⟨Z269,Z5988,Z269,Z269⟩,⟨Z1182,(R (R Z7000 u28 28) u92 92),Z1182,Z1182⟩,(R Z2506 u104 104),Z4360⟩,⟨⟨Z473,Z6260,Z473,Z473⟩,⟨Z1553,(R (R Z7643 u28 28) u92 92),Z1553,Z1553⟩,Z2848,Z5016⟩,⟨⟨(R u7 Z714 7),Z6524,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u36 Z1829 36),(R u126 (R u121 Z3156 121) 126),Z5403⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5784 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6820,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u36 Z2244 36),Z3665⟩,⟨⟨(R u7 Z316 7),Z6052,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R Z7153 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2608 u116 116),(R Z4540 u117 117)⟩,⟨⟨(R u76 Z574 76),(R Z6332 u104 104),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1659,(R (R (R Z7743 u28 28) u92 92) u104 104),Z1659,Z1659⟩,(R (R Z2927 u104 104) u116 116),Z5054⟩,⟨⟨(R u71 Z751 71),Z6576,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1895,(R u63 Z3229 63),Z5471⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5821 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6859,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2325,Z4100⟩,⟨⟨(R u7 Z341 7),Z6108,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1336 u92 92),Z7335,(R Z1336 u92 92),(R Z1336 u92 92)⟩,(R Z2664 u116 116),(R Z4633 u117 117)⟩,⟨⟨Z609,(R Z6394 u116 116),Z609,Z609⟩,⟨Z1729,(R (R Z7767 u28 28) u92 92),Z1729,Z1729⟩,(R u121 Z2957 121),Z5290⟩,⟨⟨(R u96 (R u76 Z801 76) 96),Z6644,(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,Z1968,Z3323,(R (R Z5551 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5855,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1123,Z6892,Z1123,Z1123⟩,(R u126 Z2393 126),Z4291⟩,⟨⟨(R u65 Z424 65),Z6192,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1390 u92 92),(R (R Z7452 u28 28) u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4704⟩,⟨⟨Z663,Z6460,Z663,Z663⟩,⟨Z1803,(R Z7824 u104 104),Z1803,Z1803⟩,(R u63 (R u57 Z3029 57) 63),(R Z5338 u93 93)⟩,⟨⟨Z871,Z6700,Z871,Z871⟩,(R u7 Z1997 7),Z3413,(R (R Z5582 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5758 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R Z6777 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3517⟩,⟨⟨Z291,Z5998,Z291,Z291⟩,⟨(R Z1206 u32 32),Z7056,(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u57 Z2518 57),(R (R Z4396 u48 48) u93 93)⟩,⟨⟨(R u76 Z480 76),(R Z6276 u104 104),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u96 Z1585 96),(R (R Z7651 u28 28) u92 92),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R Z2874 u87 87) u117 117),(R Z5027 u107 107)⟩,⟨⟨(R u7 Z722 7),(R (R Z6538 u28 28) u92 92),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u36 Z1833 36),(R u126 Z3199 126),Z5410⟩⟩,⟨⟨⟨Z35,(R (R Z5797 u48 48) u107 107),Z35,Z35⟩,⟨Z1023,(R (R Z6840 u28 28) u92 92),Z1023,Z1023⟩,(R u76 Z2281 76),Z3818⟩,⟨⟨(R u71 Z324 71),Z6068,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1254 57),(R (R Z7205 u28 28) u92 92),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2613,Z4567⟩,⟨⟨(R u76 Z581 76),Z6356,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1689 65),(R (R (R Z7749 u28 28) u92 92) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2940 57),(R Z5215 u48 48)⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z6596 u116 116),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,(R Z1922 u117 117),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z5486⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5832 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z6865,Z1079,Z1079⟩,Z2344,Z4116⟩,⟨⟨(R u71 Z362 71),Z6124,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1340 u92 92),(R (R Z7355 u28 28) u92 92),(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R u36 Z2669 36),(R Z4652 u48 48)⟩,⟨⟨Z623,(R (R Z6412 u28 28) u92 92),Z623,Z623⟩,⟨Z1755,Z7799,Z1755,Z1755⟩,(R u121 Z2961 121),(R Z5299 u117 117)⟩,⟨⟨(R u1 Z817 1),Z6652,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1975,Z3353,(R (R Z5562 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5863 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R (R Z6922 u28 28) u92 92),Z1127,Z1127⟩,Z2429,Z4305⟩,⟨⟨(R u65 Z431 65),Z6208,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,Z7511,Z1461,Z1461⟩,(R u126 Z2813 126),Z4724⟩,⟨⟨Z683,Z6472,Z683,Z683⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z7835 u104 104) u116 116),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u57 Z3034 57),(R Z5375 u48 48)⟩,⟨⟨(R u84 Z891 84),(R (R Z6721 u28 28) u92 92),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u71 Z2021 71),Z3425,(R Z5719 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5769 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z952 84),Z6806,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2185,Z3546⟩,⟨⟨Z296,Z6008,Z296,Z296⟩,⟨(R u96 Z1222 96),(R (R Z7072 u28 28) u92 92),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u121 Z2548 121),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z491,Z6296,Z491,Z491⟩,⟨(R u96 Z1641 96),(R Z7673 u104 104),(R u96 Z1641 96),(R u96 Z1641 96)⟩,Z2885,(R Z5037 u48 48)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z6550 u28 28) u92 92) u104 104),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u36 Z1837 36),(R u126 Z3203 126),(R (R Z5422 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5802 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R (R Z6845 u28 28) u92 92),Z1032,Z1032⟩,Z2295,Z3866⟩,⟨⟨(R u71 Z331 71),Z6080,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z7255 u28 28) u92 92) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2630,(R Z4600 u107 107)⟩,⟨⟨(R u76 Z590 76),Z6370,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1698 65),(R (R (R Z7754 u28 28) u92 92) u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2947 57),Z5266⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R Z6610 u104 104),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,Z1928,(R u126 (R u96 Z3303 96) 126),(R Z5492 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5839 u48 48) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6872 u116 116),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u126 Z2377 126),(R Z4220 u107 107)⟩,⟨⟨Z387,(R Z6152 u104 104),Z387,Z387⟩,⟨Z1360,(R Z7372 u104 104),Z1360,Z1360⟩,Z2677,(R Z4664 u48 48)⟩,⟨⟨(R Z646 u93 93),Z6428,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1759 u100 100),(R Z7806 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u126 (R u121 Z2992 121) 126),(R Z5307 u117 117)⟩,⟨⟨(R u65 Z840 65),Z6672,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1984 7),Z3376,(R (R Z5567 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5954,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),Z6934,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2450 u107 107) u127 127),Z4328⟩,⟨⟨Z458,(R Z6228 u116 116),Z458,Z458⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7562 u116 116),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R Z2821 u117 117),(R Z4948 u117 117)⟩,⟨⟨Z701,(R Z6488 u116 116),Z701,Z701⟩,⟨(R u36 Z1821 36),(R Z7851 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z3071,(R (R Z5386 u107 107) u117 117)⟩,⟨⟨(R u84 Z901 84),Z6748,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z2054 u48 48),Z3443,Z5730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5741,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,Z6760,Z907,Z907⟩,(R u57 Z2093 57),Z3472⟩,⟨⟨Z264,Z5982,Z264,Z264⟩,⟨(R u7 Z1146 7),(R (R Z6993 u28 28) u92 92),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2502 u104 104),Z4348⟩,⟨⟨(R u76 Z469 76),Z6248,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u126 Z1544 126),Z7612,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u63 Z2830 63),(R (R Z4972 u48 48) u93 93)⟩,⟨⟨(R u7 Z707 7),Z6512,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u36 Z1826 36),(R Z3118 u116 116),(R (R Z5399 u48 48) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5777,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1008 84),Z6815,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2209,Z3645⟩,⟨⟨(R u7 Z308 7),Z6036,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1227 84),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4528 u48 48)⟩,⟨⟨(R u76 Z522 76),Z6316,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u96 Z1656 96),(R (R (R Z7739 u28 28) u92 92) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),Z5048⟩,⟨⟨(R u71 Z746 71),(R (R Z6566 u28 28) u92 92),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1888,(R u126 Z3209 126),(R Z5466 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5814 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1049,Z6856,Z1049,Z1049⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4092⟩,⟨⟨(R u7 Z337 7),(R Z6096 u116 116),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z7298,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R Z2661 u116 116),(R Z4623 u48 48)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z6382 u104 104),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u36 Z1723 36),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u121 Z2954 121),(R Z5279 u107 107)⟩,⟨⟨(R u76 Z797 76),Z6632,(R u76 Z797 76),(R u76 Z797 76)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3319,(R (R Z5535 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5848 u48 48) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z6881 u116 116),Z1108,Z1108⟩,(R u126 Z2388 126),Z4243⟩,⟨⟨(R u1 Z405 1),Z6180,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1385,(R (R Z7445 u28 28) u92 92),Z1385,Z1385⟩,Z2738,(R Z4696 u117 117)⟩,⟨⟨Z653,Z6448,Z653,Z653⟩,⟨Z1765,(R Z7815 u116 116),Z1765,Z1765⟩,(R u57 Z3020 57),Z5324⟩,⟨⟨(R u65 Z854 65),(R Z6688 u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1993 7),Z3386,(R Z5578 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5754 u48 48) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,(R (R Z6769 u28 28) u92 92),Z915,Z915⟩,(R u121 Z2119 121),Z3501⟩,⟨⟨Z270,(R (R Z5990 u28 28) u92 92),Z270,Z270⟩,⟨Z1198,(R Z7014 u116 116),Z1198,Z1198⟩,Z2507,Z4364⟩,⟨⟨(R u76 Z477 76),Z6264,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u63 Z1566 63),(R (R Z7645 u28 28) u92 92),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2857,Z5019⟩,⟨⟨(R u7 Z716 7),(R Z6528 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u36 Z1830 36),(R u126 Z3195 126),(R Z5404 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z6823,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,Z2245,Z3666⟩,⟨⟨(R u7 Z317 7),Z6056,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R (R Z7165 u104 104) u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2610 u116 116),Z4543⟩,⟨⟨(R u76 Z576 76),Z6340,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u1 Z1672 1),(R (R Z7745 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2928 u104 104),(R Z5201 u48 48)⟩,⟨⟨Z754,Z6580,Z754,Z754⟩,Z1897,(R u63 Z3230 63),(R (R Z5474 u48 48) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z6860,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,Z2334,Z4103⟩,⟨⟨(R u7 Z342 7),Z6112,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1337 u92 92),Z7336,(R Z1337 u92 92),(R Z1337 u92 92)⟩,Z2665,(R Z4636 u117 117)⟩,⟨⟨Z615,Z6400,Z615,Z615⟩,⟨Z1743,(R (R (R Z7768 u28 28) u92 92) u116 116),Z1743,Z1743⟩,(R u121 Z2958 121),(R Z5293 u48 48)⟩,⟨⟨(R u96 (R u76 Z803 76) 96),(R Z6646 u116 116),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,Z1969,Z3326,(R (R (R Z5552 u48 48) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5857 u117 117),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1124,Z6901,Z1124,Z1124⟩,(R u126 Z2394 126),Z4295⟩,⟨⟨(R u65 Z427 65),(R (R Z6196 u28 28) u92 92),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1391 u92 92),(R Z7463 u104 104),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4709 u117 117)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6462,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z7825 u104 104) u116 116),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u63 (R u57 Z3030 57) 63),(R Z5366 u48 48)⟩,⟨⟨Z873,Z6708,Z873,Z873⟩,(R u71 Z2016 71),Z3415,(R Z5584 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5759 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R (R Z6783 u28 28) u92 92),(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3519⟩,⟨⟨Z293,Z6002,Z293,Z293⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z7058 u28 28) u92 92),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,(R u121 Z2535 121),(R Z4400 u93 93)⟩,⟨⟨(R u76 Z481 76),Z6284,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z7659,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z5029 u48 48)⟩,⟨⟨(R u7 Z723 7),(R (R Z6542 u28 28) u92 92),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u36 Z1834 36),(R u126 Z3200 126),(R Z5412 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5798 u48 48) u107 107) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z6841 u28 28) u92 92),Z1025,Z1025⟩,(R u76 Z2284 76),Z3821⟩,⟨⟨(R u71 Z326 71),Z6070,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1265 121),(R (R Z7249 u28 28) u92 92),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2619,Z4571⟩,⟨⟨(R u76 Z583 76),Z6360,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1692 65),(R (R Z7750 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2941 57),(R Z5218 u117 117)⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),Z6600,(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,(R Z1923 u117 117),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z5488 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5833 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,Z6866,Z1082,Z1082⟩,Z2345,Z4196⟩,⟨⟨(R u71 Z363 71),Z6136,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R (R (R Z7357 u28 28) u92 92) u104 104),Z1341,Z1341⟩,Z2671,(R Z4655 u48 48)⟩,⟨⟨Z625,Z6416,Z625,Z625⟩,⟨Z1756,Z7800,Z1756,Z1756⟩,(R u121 Z2962 121),(R Z5303 u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z6656 u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1976 u104 104),Z3357,(R Z5563 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5864 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,Z6923,Z1128,Z1128⟩,Z2431,Z4307⟩,⟨⟨Z436,Z6212,Z436,Z436⟩,⟨Z1464,(R (R Z7522 u28 28) u92 92),Z1464,Z1464⟩,(R u126 Z2815 126),(R Z4930 u48 48)⟩,⟨⟨Z689,(R Z6476 u104 104),Z689,Z689⟩,⟨(R Z1817 u107 107),(R Z7838 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z3046 121),(R Z5378 u117 117)⟩,⟨⟨(R u84 Z892 84),Z6731,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u71 Z2022 71),Z3427,(R Z5722 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5770 u48 48) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u87 87),Z6809,(R Z969 u87 87),(R Z969 u87 87)⟩,Z2186,Z3547⟩,⟨⟨Z297,(R Z6010 u104 104),Z297,Z297⟩,⟨(R u96 Z1223 96),Z7073,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2560,(R Z4412 u93 93)⟩,⟨⟨Z493,Z6300,Z493,Z493⟩,⟨(R u96 Z1652 96),(R Z7683 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2888,(R Z5039 u48 48)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z6552 u28 28) u92 92) u104 104),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u36 Z1838 36),(R u126 Z3204 126),(R Z5423 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5804 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R (R (R Z6846 u28 28) u92 92) u116 116),Z1038,Z1038⟩,Z2308,Z3868⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z6082 u104 104),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1288,(R (R Z7256 u28 28) u92 92),Z1288,Z1288⟩,Z2631,(R Z4603 u107 107)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z6372,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u65 Z1700 65),(R (R Z7758 u28 28) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5270 u48 48)⟩,⟨⟨(R u76 Z791 76),(R Z6612 u104 104),(R u76 Z791 76),(R u76 Z791 76)⟩,Z1931,(R u126 Z3304 126),Z5494⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5840 u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6874 u104 104),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u126 Z2380 126),Z4224⟩,⟨⟨(R u1 Z389 1),Z6160,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z7375 u116 116),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u36 Z2678 36),(R Z4679 u117 117)⟩,⟨⟨(R Z649 u93 93),(R Z6432 u104 104),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1760 u100 100),(R Z7808 u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 (R u121 Z2996 121) 126),(R Z5308 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z6680 u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1986 7),Z3378,(R (R (R Z5568 u48 48) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5972,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z6936 u28 28) u92 92),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2451 u127 127),Z4332⟩,⟨⟨Z459,Z6232,Z459,Z459⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z7568 u28 28) u92 92),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2825,Z4950⟩,⟨⟨Z702,Z6492,Z702,Z702⟩,(R u36 Z1822 36),Z3079,(R Z5388 u107 107)⟩,⟨⟨(R u84 Z903 84),Z6752,(R u84 Z903 84),(R u84 Z903 84)⟩,Z2083,Z3446,(R Z5733 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5744,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,Z6761,Z908,Z908⟩,(R u57 Z2095 57),Z3488⟩,⟨⟨Z267,Z5984,Z267,Z267⟩,⟨(R u7 Z1148 7),(R (R Z6995 u28 28) u92 92),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2504 u104 104),Z4352⟩,⟨⟨(R u76 Z470 76),Z6252,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1545 126),Z7622,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u63 Z2836 63),(R Z4977 u93 93)⟩,⟨⟨(R u7 Z710 7),(R Z6514 u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u36 Z1827 36),(R (R Z3119 u92 92) u116 116),(R Z5400 u48 48)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z6817,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R Z2210 u171 171),Z3649⟩,⟨⟨(R u7 Z309 7),Z6040,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u96 Z1228 96),(R (R (R Z7135 u28 28) u92 92) u116 116),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4531⟩,⟨⟨(R u76 Z525 76),Z6324,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u96 (R Z1657 u92 92) 96),(R (R Z7740 u28 28) u92 92),(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩,(R (R Z2925 u104 104) u116 116),Z5049⟩,⟨⟨(R u71 Z748 71),(R (R Z6568 u28 28) u92 92),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1893,(R u126 Z3210 126),Z5468⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5819 u48 48) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1070 u87 87) u93 93),Z6857,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4095 u48 48)⟩,⟨⟨(R u7 Z339 7),Z6100,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z7308,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2662 u116 116),(R Z4624 u48 48)⟩,⟨⟨Z599,(R Z6384 u104 104),Z599,Z599⟩,⟨(R u36 Z1724 36),(R (R (R Z7764 u28 28) u92 92) u116 116),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u121 Z2955 121),(R Z5282 u107 107)⟩,⟨⟨(R u96 Z798 96),(R Z6634 u104 104),(R u96 Z798 96),(R u96 Z798 96)⟩,Z1957,Z3321,(R (R Z5544 u48 48) u93 93)⟩⟩,⟨⟨⟨Z141,(R Z5850 u48 48),Z141,Z141⟩,⟨Z1114,Z6889,Z1114,Z1114⟩,(R u126 Z2390 126),Z4248⟩,⟨⟨(R u65 Z415 65),Z6184,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1388 u92 92),(R (R (R Z7448 u28 28) u92 92) u104 104),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4699⟩,⟨⟨Z654,Z6452,Z654,Z654⟩,⟨(R u36 Z1773 36),Z7822,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u57 Z3021 57),Z5325⟩,⟨⟨(R u65 Z856 65),(R Z6694 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1995 7),Z3388,(R Z5579 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5755 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z6771,Z917,Z917⟩,Z2145,Z3503⟩,⟨⟨Z288,(R (R Z5992 u28 28) u92 92),Z288,Z288⟩,⟨(R (R Z1203 u20 20) u32 32),Z7037,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u57 Z2509 57),(R (R Z4388 u93 93) u107 107)⟩,⟨⟨(R u76 Z478 76),Z6268,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u63 Z1568 63),(R (R Z7646 u28 28) u92 92),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R (R Z2872 u117 117) u127 127),(R Z5023 u107 107)⟩,⟨⟨(R u7 Z719 7),Z6532,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u36 Z1831 36),(R u126 Z3197 126),Z5406⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5789 u48 48) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z6826,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,(R u36 Z2250 36),Z3689⟩,⟨⟨(R u71 Z320 71),Z6060,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),Z7173,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2611,Z4548⟩,⟨⟨(R u76 Z577 76),Z6348,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u1 Z1677 1),(R (R (R Z7746 u28 28) u92 92) u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R Z2929 u104 104) u116 116),(R Z5204 u117 117)⟩,⟨⟨Z758,(R Z6584 u104 104),Z758,Z758⟩,(R Z1920 u117 117),(R u63 Z3231 63),(R Z5475 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5828 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z6861 u116 116),Z1076,Z1076⟩,Z2336,Z4104⟩,⟨⟨(R u7 Z344 7),Z6116,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1338 u92 92),Z7337,(R Z1338 u92 92),(R Z1338 u92 92)⟩,Z2667,Z4644⟩,⟨⟨Z620,Z6404,Z620,Z620⟩,⟨Z1744,(R Z7792 u116 116),Z1744,Z1744⟩,(R u121 Z2959 121),(R Z5296 u48 48)⟩,⟨⟨(R u96 Z804 96),(R Z6648 u116 116),(R u96 Z804 96),(R u96 Z804 96)⟩,(R Z1971 u104 104),Z3351,(R (R Z5557 u93 93) u107 107)⟩⟩,⟨⟨⟨Z194,(R Z5858 u117 117),Z194,Z194⟩,⟨Z1125,Z6919,Z1125,Z1125⟩,Z2401,(R Z4299 u117 117)⟩,⟨⟨(R u65 Z428 65),Z6200,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1392 u92 92),(R (R Z7491 u28 28) u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u126 Z2809 126),(R Z4711 u117 117)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6466,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1814 u100 100),(R Z7828 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 (R u57 Z3031 57) 63),(R Z5369 u117 117)⟩,⟨⟨Z882,(R Z6712 u116 116),Z882,Z882⟩,(R u71 Z2018 71),Z3422,Z5712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5766,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R (R Z6796 u28 28) u92 92),Z943,Z943⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3521⟩,⟨⟨Z294,Z6004,Z294,Z294⟩,⟨(R u96 (R u84 Z1219 84) 96),Z7059,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,(R u121 Z2541 121),(R Z4403 u93 93)⟩,⟨⟨(R u76 Z482 76),(R Z6288 u116 116),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u96 Z1634 96),Z7661,(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),Z5034⟩,⟨⟨(R u7 Z725 7),(R (R Z6544 u28 28) u92 92),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u36 Z1835 36),(R u126 Z3201 126),(R Z5413 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5799 u48 48) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,(R (R Z6842 u28 28) u92 92),Z1027,Z1027⟩,(R u76 Z2287 76),Z3823⟩,⟨⟨(R u71 Z327 71),Z6074,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z7252 u28 28) u92 92) u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2620,(R (R Z4595 u48 48) u107 107)⟩,⟨⟨(R u76 Z585 76),(R (R Z6364 u28 28) u92 92),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1694 65),(R (R Z7751 u28 28) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2945 57),(R (R Z5228 u48 48) u93 93)⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),Z6602,(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,Z1924,(R u126 Z3301 126),(R Z5489 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z6867 u116 116),Z1088,Z1088⟩,Z2346,(R Z4200 u93 93)⟩,⟨⟨(R u71 Z366 71),Z6144,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1353,(R (R Z7359 u28 28) u92 92),Z1353,Z1353⟩,(R u36 Z2672 36),(R Z4656 u48 48)⟩,⟨⟨Z629,Z6422,Z629,Z629⟩,⟨Z1757,(R Z7801 u116 116),Z1757,Z1757⟩,(R u121 Z2963 121),Z5304⟩,⟨⟨(R u1 Z828 1),Z6664,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1977,Z3372,(R Z5564 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5866,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z6925,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2448 u107 107) u127 127),Z4308⟩,⟨⟨Z440,(R Z6216 u104 104),Z440,Z440⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z7527 u28 28) u92 92),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u126 Z2816 126),Z4935⟩,⟨⟨Z699,Z6484,Z699,Z699⟩,⟨(R u36 Z1819 36),(R (R Z7844 u104 104) u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u121 Z3048 121),Z5380⟩,⟨⟨(R u84 Z894 84),(R Z6743 u104 104),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u71 Z2023 71),Z3428,(R Z5723 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5771 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z997 84),Z6810,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2187,Z3550⟩,⟨⟨Z298,(R Z6012 u104 104),Z298,Z298⟩,⟨Z1224,Z7110,Z1224,Z1224⟩,Z2576,(R Z4415 u93 93)⟩,⟨⟨(R Z514 u12 12),Z6304,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u96 (R Z1653 u92 92) 96),(R (R Z7733 u28 28) u92 92),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,Z2897,(R Z5040 u48 48)⟩,⟨⟨(R u71 Z740 71),(R (R Z6560 u28 28) u92 92),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1871,(R u126 Z3205 126),(R (R Z5424 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5805 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R (R Z6847 u28 28) u92 92),Z1044,Z1044⟩,Z2310,Z3914⟩,⟨⟨Z334,(R Z6084 u104 104),Z334,Z334⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z7294,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,Z2632,(R (R Z4608 u107 107) u117 117)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z6374,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u65 Z1701 65),(R (R (R Z7759 u28 28) u92 92) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2949 121),Z5272⟩,⟨⟨(R u96 Z794 96),Z6620,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1937,(R u126 (R u96 Z3305 96) 126),Z5500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5841 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6875 u104 104),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u126 Z2382 126),Z4236⟩,⟨⟨(R u1 Z392 1),Z6168,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z7390 u104 104) u116 116),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R u36 Z2680 36),Z4683⟩,⟨⟨(R Z650 u93 93),Z6440,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1761 u100 100),(R Z7809 u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 (R u121 Z2997 121) 126),Z5310⟩,⟨⟨(R u65 Z845 65),(R (R Z6682 u104 104) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1987 7),Z3382,(R (R Z5570 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5974,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z6937,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2452 u107 107) u127 127),(R Z4336 u107 107)⟩,⟨⟨(R Z461 u12 12),Z6236,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z7577,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,Z2826,(R Z4959 u48 48)⟩,⟨⟨Z703,(R (R Z6496 u28 28) u92 92),Z703,Z703⟩,(R u36 Z1823 36),(R (R (R Z3092 u58 58) u64 64) u188 188),Z5395⟩,⟨⟨(R u84 Z904 84),Z6756,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u57 Z2086 57),Z3469,(R Z5735 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5748 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,Z6766,Z909,Z909⟩,(R u121 Z2115 121),Z3498⟩,⟨⟨Z268,Z5986,Z268,Z268⟩,⟨(R u7 Z1149 7),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2505 u104 104),(R Z4356 u117 117)⟩,⟨⟨Z472,(R (R Z6256 u28 28) u92 92),Z472,Z472⟩,⟨(R u126 Z1546 126),(R (R Z7633 u28 28) u92 92),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u63 Z2839 63),(R Z5005 u48 48)⟩,⟨⟨(R u7 Z713 7),(R Z6516 u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u36 Z1828 36),(R (R Z3123 u92 92) u116 116),(R Z5401 u48 48)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5781,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z6819 u28 28) u92 92),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,Z2242,Z3663⟩,⟨⟨(R u7 Z314 7),Z6044,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,(R Z7147 u104 104),Z1235,Z1235⟩,(R Z2607 u116 116),(R Z4539 u117 117)⟩,⟨⟨(R Z545 u107 107),Z6328,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 (R Z1658 u92 92) 96),(R (R Z7742 u28 28) u92 92),(R u96 (R Z1658 u92 92) 96),(R u96 (R Z1658 u92 92) 96)⟩,(R Z2926 u116 116),(R Z5052 u117 117)⟩,⟨⟨(R u71 Z749 71),Z6572,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1894,(R u63 Z3228 63),Z5470⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5820 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z6858 u104 104),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,(R (R Z2321 u61 61) u173 173),(R Z4096 u48 48)⟩,⟨⟨(R u7 Z340 7),Z6104,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1322,(R (R Z7333 u28 28) u92 92),Z1322,Z1322⟩,(R Z2663 u116 116),Z4631⟩,⟨⟨Z606,Z6392,Z606,Z606⟩,⟨(R u36 Z1726 36),(R (R Z7765 u28 28) u92 92),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u121 Z2956 121),(R Z5283 u107 107)⟩,⟨⟨(R u96 Z800 96),(R Z6636 u104 104),(R u96 Z800 96),(R u96 Z800 96)⟩,Z1960,Z3322,(R Z5549 u93 93)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5854,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1118,(R (R Z6891 u28 28) u92 92),Z1118,Z1118⟩,(R u126 Z2391 126),(R Z4288 u48 48)⟩,⟨⟨(R u65 Z418 65),Z6188,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1389 u92 92),(R (R (R Z7451 u28 28) u92 92) u116 116),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4703⟩,⟨⟨Z657,(R (R Z6456 u28 28) u92 92),Z657,Z657⟩,⟨Z1791,(R Z7823 u104 104),Z1791,Z1791⟩,(R u57 Z3022 57),(R (R Z5333 u48 48) u93 93)⟩,⟨⟨Z864,(R Z6696 u116 116),Z864,Z864⟩,(R u7 Z1996 7),Z3412,(R (R Z5581 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5757 u107 107) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R Z6774 u104 104),(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3505⟩,⟨⟨Z290,Z5996,Z290,Z290⟩,⟨(R Z1205 u20 20),Z7055,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u57 Z2512 57),(R Z4392 u93 93)⟩,⟨⟨(R u76 Z479 76),Z6272,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1574 u32 32),(R (R (R Z7647 u28 28) u92 92) u104 104),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z5026 u107 107)⟩,⟨⟨(R u7 Z720 7),(R (R Z6536 u28 28) u92 92),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u36 Z1832 36),(R u126 Z3198 126),(R Z5408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5796 u48 48) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z6828,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,(R u36 Z2256 36),Z3756⟩,⟨⟨(R u71 Z322 71),(R (R Z6064 u28 28) u92 92),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1253 57),Z7176,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2612 u116 116),(R Z4563 u48 48)⟩,⟨⟨(R u76 Z579 76),Z6352,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u1 Z1678 1),(R (R Z7748 u28 28) u92 92),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R Z2930 u104 104) u116 116),Z5206⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z6592,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,(R Z1921 u117 117),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z5481 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R Z6864 u104 104),Z1077,Z1077⟩,Z2342,(R Z4108 u117 117)⟩,⟨⟨(R u71 Z361 71),Z6120,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1339,(R Z7338 u104 104),Z1339,Z1339⟩,Z2668,(R Z4651 u48 48)⟩,⟨⟨Z621,Z6408,Z621,Z621⟩,⟨Z1746,(R Z7798 u104 104),Z1746,Z1746⟩,(R u121 Z2960 121),Z5298⟩,⟨⟨Z811,Z6650,Z811,Z811⟩,(R Z1974 u104 104),Z3352,(R (R Z5559 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5860,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,Z6920,Z1126,Z1126⟩,(R u63 Z2413 63),Z4303⟩,⟨⟨(R u65 Z430 65),Z6204,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R (R Z7502 u28 28) u92 92),Z1393,Z1393⟩,(R u126 Z2812 126),(R Z4716 u117 117)⟩,⟨⟨Z680,Z6468,Z680,Z680⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7832 u116 116),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u57 Z3033 57),Z5371⟩,⟨⟨(R Z887 u20 20),Z6714,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u71 Z2019 71),Z3424,Z5715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5768 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z945 84),Z6798,(R u84 Z945 84),(R u84 Z945 84)⟩,Z2177,Z3545⟩,⟨⟨Z295,Z6006,Z295,Z295⟩,⟨(R u84 Z1221 84),Z7070,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u121 Z2542 121),(R Z4404 u93 93)⟩,⟨⟨Z483,Z6292,Z483,Z483⟩,⟨(R u96 Z1640 96),Z7672,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2878,(R Z5036 u48 48)⟩,⟨⟨(R u71 Z733 71),(R (R Z6548 u28 28) u92 92),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u36 Z1836 36),(R u126 Z3202 126),Z5415⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5800 u48 48) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,(R (R (R Z6843 u28 28) u92 92) u104 104),Z1028,Z1028⟩,(R (R Z2289 u100 100) u107 107),Z3854⟩,⟨⟨(R u71 Z329 71),Z6076,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),(R (R Z7253 u28 28) u92 92),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2623,(R (R Z4596 u48 48) u107 107)⟩,⟨⟨(R u76 Z587 76),Z6368,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1695 65),(R (R (R Z7752 u28 28) u92 92) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2946 57),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u76 Z785 76),Z6604,(R u76 Z785 76),(R u76 Z785 76)⟩,Z1925,(R u126 Z3302 126),(R (R Z5490 u48 48) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5838 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6869 u104 104),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2347,Z4215⟩,⟨⟨(R u71 Z368 71),Z6148,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R (R Z7361 u28 28) u92 92),Z1358,Z1358⟩,(R u36 Z2674 36),(R (R Z4660 u48 48) u117 117)⟩,⟨⟨Z632,Z6424,Z632,Z632⟩,⟨Z1758,(R Z7803 u104 104),Z1758,Z1758⟩,(R u121 Z2964 121),Z5305⟩,⟨⟨(R u1 Z830 1),(R Z6668 u116 116),(R u1 Z830 1),(R u1 Z830 1)⟩,(R u7 Z1981 7),Z3373,(R (R Z5566 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5869 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z6928,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2449 u107 107),(R Z4316 u93 93)⟩,⟨⟨Z447,Z6224,Z447,Z447⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z7529 u28 28) u92 92) u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u126 Z2818 126),(R Z4945 u48 48)⟩,⟨⟨Z700,(R Z6486 u116 116),Z700,Z700⟩,⟨(R u36 Z1820 36),(R (R Z7846 u104 104) u116 116),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u121 Z3059 121),(R (R Z5383 u48 48) u107 107)⟩,⟨⟨Z897,(R Z6746 u116 116),Z897,Z897⟩,(R u36 Z2042 36),Z3441,(R Z5725 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5772 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z999 84),Z6812,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2194,Z3609⟩,⟨⟨(R u7 Z302 7),(R Z6022 u116 116),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R Z7129 u28 28) u92 92),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4416 u93 93)⟩,⟨⟨(R Z515 u12 12),Z6308,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u96 (R Z1654 u92 92) 96),(R (R Z7737 u28 28) u92 92),(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z5042⟩,⟨⟨(R u71 Z742 71),(R (R (R Z6562 u28 28) u92 92) u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1876,(R u126 Z3207 126),(R (R Z5427 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5808 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,Z6850,Z1046,Z1046⟩,Z2313,Z4064⟩,⟨⟨(R u7 Z335 7),Z6092,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7295,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2658,(R Z4612 u107 107)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z6376,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z1703 65),(R (R (R Z7760 u28 28) u92 92) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2950 121),Z5275⟩,⟨⟨(R u76 Z795 76),(R Z6622 u116 116),(R u76 Z795 76),(R u76 Z795 76)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R u126 (R u96 Z3306 96) 126),Z5501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5844 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R (R Z6876 u104 104) u116 116),Z1103,Z1103⟩,(R u126 Z2384 126),(R Z4239 u117 117)⟩,⟨⟨(R u1 Z398 1),Z6172,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R Z7393 u116 116),Z1379,Z1379⟩,(R u36 Z2683 36),Z4688⟩,⟨⟨(R Z651 u93 93),(R Z6444 u116 116),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1762 u100 100),(R (R Z7810 u104 104) u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 (R u121 Z2998 121) 126),(R Z5320 u48 48)⟩,⟨⟨(R u65 Z847 65),(R (R Z6684 u104 104) u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1990 7),Z3384,(R Z5575 u93 93)⟩⟩,⟨⟨⟨Z247,Z5976,Z247,Z247⟩,⟨(R u7 Z1143 7),(R (R Z6972 u28 28) u92 92),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2453 u107 107) u127 127),Z4340⟩,⟨⟨(R Z462 u12 12),Z6240,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z7593 u28 28) u92 92),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R u63 Z2827 63),Z4961⟩,⟨⟨Z704,Z6500,Z704,Z704⟩,(R u36 Z1824 36),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5397 u48 48)⟩,⟨⟨(R u84 Z905 84),Z6758,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u57 Z2089 57),Z3470,(R Z5736 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20018 ok20018)
