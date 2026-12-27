import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s25368 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819749698234925100) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 1103490773510832196) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979639883) (lf 792723697592205344) (lf 58829979639883) (lf 58829979639883)) (lf 2007221)) (node (node (lf 684626317392527492) (lf 1053941276905127988) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1417261) (lf 891787497707929608) (lf 1417261) (lf 1417261)) (node (lf 14027448525) (lf 7969885243834116915238) (lf 14027448525) (lf 14027448525)) (lf 3293463)) (node (node (lf 1812111379) (lf 123153356161096) (lf 1812111379) (lf 1812111379)) (node (lf 29140480991253) (lf 8781650052977196253192) (lf 29140480991253) (lf 29140480991253)) (lf 103972048137830297584074776) (lf 83567715745803)) (node (node (lf 18143619768329) (lf 1103472077786349576) (lf 18143619768329) (lf 18143619768329)) (node (lf 1153027620231119024) (lf 8781397857995132813332) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 531485236082262086) (lf 864774699392434200))) (node (node (node (lf 1597573) (lf 1053936877918961708) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 5534653800828964536328) (lf 15235113123) (lf 15235113123)) (node (lf 43985633099844) (lf 107764488110112) (lf 43985633099844) (lf 43985633099844)) (lf 991320)) (node (node (lf 112710479126669) (lf 100063611928630) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693858444) (lf 7231871349203642138632) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 7969885249331675054128) (lf 1744981) (lf 1744981)) (lf 3309867)) (node (node (lf 1220629) (lf 1008922871206690900) (lf 1220629) (lf 1220629)) (node (lf 531454995955236886) (lf 747674506507845644) (lf 531454995955236886) (lf 531454995955236886)) (lf 1826911) (lf 112159246352456)) (node (node (lf 972878684850667668) (lf 1103500665357533196) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 15235375299) (lf 7674755343157132083220) (lf 15235375299) (lf 15235375299)) (lf 15906726093) (lf 83570937479192))) (node (node (node (lf 1409392645) (lf 864790090541957172) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137507) (lf 828743704423596040) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465227) (lf 972888576092618784) (lf 5436465227) (lf 5436465227)) (lf 3227907)) (node (node (lf 1187975) (lf 1008911876090413120) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 7305703361494888349704) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 7674728344649111994430) (lf 52232775721031) (lf 52232775721031)) (lf 3293511)) (node (node (lf 86321931657349) (lf 123151745499222) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416622745) (lf 999900281742016524) (lf 12416622745) (lf 12416622745)) (lf 53332690018385) (lf 123154362794070)) (node (node (lf 17594132414476) (lf 134703462531104) (lf 17594132414476) (lf 17594132414476)) (node (lf 112163408068740) (lf 7674638250666331865110) (lf 112163408068740) (lf 112163408068740)) (lf 1958125) (lf 8633895967397272535068))) (node (node (node (lf 1105927) (lf 8634031088580233429044) (lf 1105927) (lf 1105927)) (node (lf 1450121) (lf 8191029983444245594120) (lf 1450121) (lf 1450121)) (node (lf 14966972615) (lf 828755801064947750) (lf 14966972615) (lf 14966972615)) (lf 3326221)) (node (node (lf 3288473613) (lf 116554004594760) (lf 3288473613) (lf 3288473613)) (node (lf 1581233) (lf 8191210127429340741640) (lf 1581233) (lf 1581233)) (lf 66526963769431) (lf 3244399)) (node (node (lf 47830836387863) (lf 123153356161114) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362592287) (lf 747678904554356756) (lf 4362592287) (lf 4362592287)) (lf 140752589619408) (lf 7084252369413516525592)) (node (node (lf 6375596059) (lf 1103489672657010736) (lf 6375596059) (lf 6375596059)) (node (lf 13826056326) (lf 8191327228716233981974) (lf 13826056326) (lf 13826056326)) (lf 974931) (lf 1053928081825906716)))) (node (node (node (node (lf 155655) (lf 1008900880974020652) (lf 155655) (lf 155655)) (node (lf 87046201075363972919820304) (lf 1103503967650562116) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 129206509478091) (lf 936838887815544864) (lf 129206509478091) (lf 129206509478091)) (lf 8121147479)) (node (node (lf 614411) (lf 100063611781174) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 999873890375434248) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 8191327237512327004198) (lf 14027432081) (lf 14027432081)) (lf 3277083)) (node (node (lf 3422740499) (lf 8053899336) (lf 3422740499) (lf 3422740499)) (node (lf 3557064724) (lf 6493920523659648335884) (lf 3557064724) (lf 3557064724)) (lf 123159866671256) (lf 83571944390680)) (node (node (lf 48930482233365) (lf 134702523547656) (lf 48930482233365) (lf 48930482233365)) (node (lf 1597507) (lf 7674638249566820237332) (lf 1597507) (lf 1597507)) (lf 61030076604459) (lf 83569595187224))) (node (node (node (lf 1597575) (lf 1053936877919043628) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 6493884492663606050824) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724082829) (lf 122058139484192) (lf 114912724082829) (lf 114912724082829)) (lf 17181868268)) (node (node (lf 112711552835717) (lf 100063612010550) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 7969741112153366380552) (lf 4228259887) (lf 4228259887)) (node (lf 48384216547396) (lf 891820490707484740) (lf 48384216547396) (lf 48384216547396)) (lf 3309873)) (node (node (lf 46732801155093) (lf 1008922871206723668) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 891789696731185164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510338127) (lf 123151745351691)) (node (node (lf 50029859676187) (lf 1103489670777962516) (lf 50029859676187) (lf 50029859676187)) (node (lf 55530505150531) (lf 8191327227616722354196) (lf 55530505150531) (lf 55530505150531)) (lf 15906480301) (lf 1008889886126374936))) (node (node (node (lf 4630683653) (lf 864790092555223092) (lf 4630683653) (lf 4630683653)) (node (lf 11745419427) (lf 7674512142180183867400) (lf 11745419427) (lf 11745419427)) (node (lf 5302214727) (lf 1071978764487606304) (lf 5302214727) (lf 5302214727)) (lf 3350935)) (node (node (lf 1302667) (lf 105559827890240) (lf 1302667) (lf 1302667)) (node (lf 35737416622125) (lf 855785093397463048) (lf 35737416622125) (lf 35737416622125)) (node (lf 47834326425623) (lf 7969885260326791331908) (lf 47834326425623) (lf 47834326425623)) (lf 3342667)) (node (node (lf 117110136316053) (lf 123152013983830) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819259547) (lf 8191291194421656813580) (lf 12819259547) (lf 12819259547)) (lf 53332622901328) (lf 128649974726667)) (node (node (lf 86321998758028) (lf 134702523777060) (lf 86321998758028) (lf 86321998758028)) (node (lf 47833655337027) (lf 972878684648833046) (lf 47833655337027) (lf 47833655337027)) (lf 1958097) (lf 954848888547246108))) (node (node (node (lf 581639) (lf 1053941275965440052) (lf 581639) (lf 581639)) (node (lf 25841543503907) (lf 7231817306008113594376) (lf 25841543503907) (lf 25841543503907)) (node (lf 1712209) (lf 882806693175001126) (lf 1712209) (lf 1712209)) (lf 3260687)) (node (node (lf 5435957257) (lf 1053958868151468104) (lf 5435957257) (lf 5435957257)) (node (lf 3691405347) (lf 7969876220142187741192) (lf 3691405347) (lf 3691405347)) (lf 66526426882073) (lf 3187075)) (node (node (lf 84023517546408279848181766) (lf 128650914381914) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953575599) (lf 891794094777696276) (lf 12953575599) (lf 12953575599)) (lf 7181492323) (lf 702645112806801432)) (node (node (lf 12819095707) (lf 1103503966308384816) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 999883785980084250) (lf 48933703852103) (lf 48933703852103)) (lf 679987) (lf 1053928081825939484)))) (node (node (node (node (lf 548875) (lf 954857684774584364) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 1103500669249847366) (lf 2885984291) (lf 2885984291)) (node (lf 1053955576194228362) (lf 882796790993436704) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 974903)) (node (node (lf 1663115) (lf 8265096208204882935862) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 828752500516749320) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 882806693846089776) (lf 5839167571) (lf 5839167571)) (lf 3277089)) (node (node (lf 12013707411) (lf 112158239834188) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 7674512144379207122956) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 123159866671256) (lf 1053928081825431563)) (node (node (lf 84122774184073) (lf 1103492968507588616) (lf 84122774184073) (lf 84122774184073)) (node (lf 13356277955) (lf 7305793440084505690132) (lf 13356277955) (lf 13356277955)) (lf 58830449360938) (lf 954846689658306584))) (node (node (node (lf 1335443) (lf 7822239241346715402292) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 7453115184498247565320) (lf 12148056227) (lf 12148056227)) (node (lf 130306155323589) (lf 936856480001851424) (lf 130306155323589) (lf 130306155323589)) (lf 7919747134)) (node (node (lf 7527046280383705464964) (lf 1008911876090298432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 7231889363602151653384) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 936857586492899398) (lf 119311307530389) (lf 119311307530389)) (lf 3195205)) (node (node (lf 83418980732527781374738436) (lf 1008922871475208276) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 7674584201973245181964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6376087583) (lf 9329115208)) (node (node (lf 10537361555) (lf 134702523662358) (lf 10537361555) (lf 10537361555)) (node (lf 55531042086981) (lf 936831191234117654) (lf 55531042086981) (lf 55531042086981)) (lf 7449960527) (lf 83570937610264))) (node (node (node (lf 11074084997) (lf 1053941275965325364) (lf 11074084997) (lf 11074084997)) (node (lf 1515687) (lf 675614713043927048) (lf 1515687) (lf 1515687)) (node (lf 7449731143) (lf 909828290805055524) (lf 7449731143) (lf 7449731143)) (lf 3260681)) (node (node (lf 1695879) (lf 8634085138372831739968) (lf 1695879) (lf 1695879)) (node (lf 1369129474381430800) (lf 972878683709308936) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 4353854988144777773126) (lf 8191327254005001420868) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3260753)) (node (node (lf 117110136283269) (lf 6845923414) (lf 117110136283269) (lf 117110136283269)) (node (lf 12752142490) (lf 6493929535256949604372) (lf 12752142490) (lf 12752142490)) (lf 123710025179345) (lf 9329115226)) (node (node (lf 10537304204) (lf 1103503965503078436) (lf 10537304204) (lf 10537304204)) (node (lf 56630687899719) (lf 7969876227838769135638) (lf 56630687899719) (lf 56630687899719)) (lf 16040730801) (lf 918820093944234012))) (node (node (node (lf 1630343) (lf 1053941275965472820) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 8191047997842755108872) (lf 11745468587) (lf 11745468587)) (node (lf 44535388905489) (lf 972878685722574886) (lf 44535388905489) (lf 44535388905489)) (lf 3195157)) (node (node (lf 9731940489) (lf 6711590984) (lf 9731940489) (lf 9731940489)) (node (lf 12148170915) (lf 8191246156226359771144) (lf 12148170915) (lf 12148170915)) (lf 66526426865737) (lf 105562176487435)) (node (node (lf 711652314142883974) (lf 123153356210272) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 864796144030826654) (lf 6125057704176870785044) (lf 864796144030826654) (lf 864796144030826654)) (lf 6778798148) (lf 8264952076524132401176)) (node (node (lf 14966841503) (lf 134703463465030) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 891813891624452122) (lf 44535120437257) (lf 44535120437257)) (lf 2007219) (lf 1008892086491807772)))) (node (node (node (node (lf 1106053) (lf 1008900880974135340) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 1103500669920936016) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 101166881308704) (lf 44535388921925) (lf 44535388921925)) (lf 2023606)) (node (node (lf 81000833945388945089052676) (lf 100061598629942) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 6272640657369000624136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586627) (lf 7674728336952530599984) (lf 6107586627) (lf 6107586627)) (lf 3309863)) (node (node (lf 14161207443) (lf 112158239916108) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 7969669056758351577100) (lf 65424633159703) (lf 65424633159703)) (lf 51683154083866) (lf 98962757812235)) (node (node (lf 119307280490633) (lf 1103512759717183496) (lf 119307280490633) (lf 119307280490633)) (node (lf 13624729795) (lf 7674737328758622568468) (lf 13624729795) (lf 13624729795)) (lf 1071986469458690218) (lf 954846691940007960))) (node (node (node (lf 872488965) (lf 8633895980591412068404) (lf 872488965) (lf 872488965)) (node (lf 12148056197) (lf 5534689829625983565832) (lf 12148056197) (lf 12148056197)) (node (lf 1062963875027697860) (lf 936857579513495584) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2105537)) (node (node (lf 647199) (lf 954868680159297600) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 8191120055436793167880) (lf 12819243183) (lf 12819243183)) (node (lf 1098997070630109332) (lf 972888582535184458) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3162439)) (node (node (lf 117108257235091) (lf 116556286427220) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526455) (lf 8191102043237306908684) (lf 12953526455) (lf 12953526455)) (lf 123160269275294) (lf 116557293060180)) (node (node (lf 18143888236557) (lf 1103503964563554326) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 828753600967917590) (lf 117111747289283) (lf 117111747289283)) (lf 13503516619794991923246) (lf 8633886960198017777692))) (node (node (node (lf 13221601413) (lf 954862082821095476) (lf 13221601413) (lf 13221601413)) (node (lf 1450149) (lf 7231799291609604079624) (lf 1450149) (lf 1450149)) (node (lf 14966989007) (lf 7969885242734605287460) (lf 14966989007) (lf 14966989007)) (lf 3195149)) (node (node (lf 7600842271574581133446) (lf 105561170165824) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 7305766411889671651336) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603593) (lf 8191327260602071187536) (lf 48934106603593) (lf 48934106603593)) (lf 3227993)) (node (node (lf 7822230218758660702340) (lf 128650914381910) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564735) (lf 7674521155976508391444) (lf 1564735) (lf 1564735)) (lf 1153045214564909264) (lf 123153356161035)) (node (node (lf 4228128799) (lf 1103503965637296166) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 8191246163922941165590) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1712305) (lf 8634031075386093895708))) (node (node (node (lf 9739988966106397196292) (lf 1008905280631341108) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15772000427) (lf 792708304429383688) (lf 15772000427) (lf 15772000427)) (node (lf 12396576851988690042896) (lf 7674728331454972461094) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3162391)) (node (node (lf 14026940553) (lf 123151745499208) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 8781559980984648679432) (lf 12282388627) (lf 12282388627)) (lf 53332287234073) (lf 123154362793995)) (node (node (lf 1253401) (lf 1103458883646619656) (lf 1253401) (lf 1253401)) (node (lf 4362584096) (lf 828753600833699860) (lf 4362584096) (lf 4362584096)) (lf 56631493189671) (lf 819738703118647320)) (node (node (lf 35736342732825) (lf 134706147819630) (lf 35736342732825) (lf 35736342732825)) (node (lf 396360752573235208) (lf 7969885237237047148570) (lf 396360752573235208) (lf 396360752573235208)) (lf 1859763) (lf 810742498980167724))))) (node (node (node (node (node (lf 90117) (lf 864785694508711980) (lf 90117) (lf 90117)) (node (lf 53330676293657) (lf 1103492972534120516) (lf 53330676293657) (lf 53330676293657)) (node (lf 99739700883462732043010058) (lf 855774093314916384) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023543)) (node (node (lf 106507) (lf 864791190724673590) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 909801896485847048) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 8191246172719034187814) (lf 15101206735) (lf 15101206735)) (lf 3162395)) (node (node (lf 3422724115) (lf 6845923400) (lf 3422724115) (lf 3422724115)) (node (lf 3557179428) (lf 5534689831825006821388) (lf 3557179428) (lf 3557179428)) (lf 103972048137830297449857048) (lf 83571944112152)) (node (node (lf 48930482233367) (lf 1103473177297993736) (lf 48930482233367) (lf 48930482233367)) (node (lf 140750441922744) (lf 7231916391796985692180) (lf 140750441922744) (lf 140750441922744)) (lf 531485236082262054) (lf 954846689523990552))) (node (node (node (lf 1138823) (lf 94566053789740) (lf 1138823) (lf 1138823)) (node (lf 8338730055520019054755) (lf 5682227753418909384712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336164282380) (lf 108863999754272) (lf 42336164282380) (lf 42336164282380)) (lf 2105589)) (node (node (lf 112711552868493) (lf 1008906378800791606) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 7305658325498614562824) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 8191246178216592326704) (lf 48933972369429) (lf 48933972369429)) (lf 3326251)) (node (node (lf 29139004465171) (lf 116554944135252) (lf 29139004465171) (lf 29139004465171)) (node (lf 531458844581478422) (lf 792710503452639244) (lf 531458844581478422) (lf 531458844581478422)) (lf 53332690034775) (lf 116553870278663)) (node (node (lf 972878684850667656) (lf 1103503963892465676) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8338874188302428700867) (lf 7969930269934786052116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906726061) (lf 1008889885857890328))) (node (node (node (lf 2483134469) (lf 8265006135112823734324) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 7231790284410349322248) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465223) (lf 972891874627551264) (lf 5436465223) (lf 5436465223)) (lf 3252619)) (node (node (lf 1302673) (lf 105559827857472) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 7453277314084833198088) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 7674737351848366751806) (lf 52232775720983) (lf 52232775720983)) (lf 3342663)) (node (node (lf 99516339658901) (lf 6711623766) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526425) (lf 7674737324360576057356) (lf 12953526425) (lf 12953526425)) (lf 53332690018337) (lf 9060679766)) (node (node (lf 15944663597068) (lf 134704133701664) (lf 15944663597068) (lf 15944663597068)) (node (lf 116561454579844) (lf 882806692101259286) (lf 116561454579844) (lf 116561454579844)) (lf 16040960209) (lf 819740902141902876))) (node (node (node (lf 73735) (lf 954862085102796852) (lf 73735) (lf 73735)) (node (lf 1515657) (lf 693629111553441800) (lf 1515657) (lf 1515657)) (node (lf 16040714439) (lf 828759099599880230) (lf 16040714439) (lf 16040714439)) (lf 3162383)) (node (node (lf 5435957261) (lf 1008922871206674504) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 7305793433487435923464) (lf 1466419) (lf 1466419)) (lf 53332287348761) (lf 3285391)) (node (node (lf 47832447000599) (lf 128649974808666) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309039) (lf 792714901499150356) (lf 4228309039) (lf 4228309039)) (lf 1859683) (lf 702645110793535512)) (node (node (lf 4228112407) (lf 1103490772168654896) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 738675003700281370) (lf 44535120453701) (lf 44535120453701)) (lf 974899) (lf 85769960734748)))) (node (node (node (node (lf 548871) (lf 94566053642284) (lf 548871) (lf 548871)) (node (lf 87046201075363972919787536) (lf 1103512763743715396) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 129206375243971) (lf 999889283538255904) (lf 129206375243971) (lf 129206375243971)) (lf 8121147447)) (node (node (lf 1155211) (lf 918834387595395126) (lf 1155211) (lf 1155211)) (node (lf 26391299309604) (lf 1071931485487104008) (lf 26391299309604) (lf 26391299309604)) (node (lf 15101206673) (lf 7305703380186586021930) (lf 15101206673) (lf 15101206673)) (lf 3178785)) (node (node (lf 5570224147) (lf 128650914381896) (lf 5570224147) (lf 5570224147)) (node (lf 101716973625493) (lf 828743704692031500) (lf 101716973625493) (lf 101716973625493)) (lf 123159866671256) (lf 85771235688476)) (node (node (lf 48929945329673) (lf 1103486371437723656) (lf 48929945329673) (lf 48929945329673)) (node (lf 4765294659) (lf 891813891221798932) (lf 4765294659) (lf 4765294659)) (lf 60480320979018) (lf 1053925882802536472))) (node (node (node (lf 1204363) (lf 94566053871660) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 828739306377019400) (lf 55528894341157) (lf 55528894341157)) (node (lf 130305886871749) (lf 891817184522125344) (lf 130305886871749) (lf 130305886871749)) (lf 7986864223)) (node (node (lf 112711552966797) (lf 100063612026934) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 8191102041038283653128) (lf 7449485359) (lf 7449485359)) (node (lf 48384216547348) (lf 936856486981271620) (lf 48384216547348) (lf 48384216547348)) (lf 3326257)) (node (node (lf 29139004465157) (lf 116554944168020) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 909804095509102604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510338079) (lf 9060515912)) (node (node (lf 10404098780955983101962) (lf 1103490770289606676) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 46734412161093) (lf 7305604289999667413014) (lf 46734412161093) (lf 46734412161093)) (lf 1957999) (lf 8634085116382599184408))) (node (node (node (lf 4630814725) (lf 98961818452020) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 7969660047360073564168) (lf 12282355879) (lf 12282355879)) (node (lf 6375989323) (lf 828753601907441700) (lf 6375989323) (lf 6375989323)) (lf 3178761)) (node (node (lf 1433739) (lf 1053947873035239488) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 882806691161735176) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641372183) (lf 8191246189211708604484) (lf 52232641372183) (lf 52232641372183)) (lf 3178833)) (node (node (lf 99516339626117) (lf 123152148201558) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819194011) (lf 675621310113693716) (lf 12819194011) (lf 12819194011)) (lf 53332622901280) (lf 8053800967)) (node (node (lf 10537353364) (lf 1103489671851704356) (lf 10537353364) (lf 10537353364)) (node (lf 56629748359235) (lf 999900282413105174) (lf 56629748359235) (lf 56629748359235)) (lf 1958065) (lf 85768618442780))) (node (node (node (lf 1122439) (lf 98964100268084) (lf 1122439) (lf 1122439)) (node (lf 10994466657705893576714) (lf 7305604282303086018568) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 53331750412365) (lf 891813892429758502) (lf 53331750412365) (lf 53331750412365)) (lf 3293455)) (node (node (lf 3288604689) (lf 116556286296136) (lf 3288604689) (lf 3288604689)) (node (lf 3691405331) (lf 8191237149027105013768) (lf 3691405331) (lf 3691405331)) (lf 53332287332425) (lf 3219847)) (node (node (lf 84023517546408279781031942) (lf 123152148234336) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953575583) (lf 936830091722489876) (lf 12953575583) (lf 12953575583)) (lf 15772442819) (lf 8264916047727113371672)) (node (node (lf 14966579355) (lf 1103512762401538096) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 828753601236353050) (lf 44535120453641) (lf 44535120453641)) (lf 64877763379250) (lf 85769960767516)))) (node (node (node (node (lf 286739) (lf 8265096202707324796972) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 1103503967784779846) (lf 2886000675) (lf 2886000675)) (node (lf 1053954476615417994) (lf 891803990382395424) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7986798679)) (node (node (lf 1155085) (lf 954863183272247350) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 7010501413119470108680) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 891813893100847152) (lf 6107603027) (lf 6107603027)) (lf 3326241)) (node (node (lf 14161191059) (lf 8634085144969901506636) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296204436) (lf 828744804203675660) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 52232909840411) (lf 94567060389932)) (node (node (lf 119307280507029) (lf 1103496267042521096) (lf 119307280507029) (lf 119307280507029)) (node (lf 13624713411) (lf 7674728321559367811092) (lf 13624713411) (lf 13624713411)) (lf 131407411765419) (lf 954846689926742040))) (node (node (node (lf 1597587) (lf 819754094268170292) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 7674476113383164837896) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912724033677) (lf 972885277557686304) (lf 114912724033677) (lf 114912724033677)) (lf 7919616062)) (node (node (lf 7527046286980976582794) (lf 1053947873035092032) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 7305676339897124077576) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 972886383511928902) (lf 117112149942421) (lf 117112149942421)) (lf 3227973)) (node (node (lf 83418980840614172431630340) (lf 8634085149367948017748) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288719541) (lf 828753600296828940) (lf 106115288719541) (lf 106115288719541)) (lf 15034212558) (lf 954875280248963148)) (node (node (lf 711654513434574986) (lf 1103489670912180246) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926090784102505085681668) (lf 972859988789952534) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449960495) (lf 1053925883742339096))) (node (node (node (lf 13221568645) (lf 98964100153396) (lf 13221568645) (lf 13221568645)) (node (lf 1368201) (lf 6051207670890045292552) (lf 1368201) (lf 1368201)) (node (lf 7449862223) (lf 1071957877390688292) (lf 7449862223) (lf 7449862223)) (lf 3293449)) (node (node (lf 1433759) (lf 1008911877701107776) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 999900281473581064) (lf 11879702701) (lf 11879702701)) (node (lf 4353854988144777773078) (lf 7969930297422576746566) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3293521)) (node (node (lf 6641530511650192507012) (lf 128649974808662) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12752076954) (lf 828744804740546580) (lf 12752076954) (lf 12752076954)) (lf 141302345490649) (lf 123154362843232)) (node (node (lf 1302559) (lf 134702523793446) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 8191237156723686408214) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941713) (lf 954848888681562140))) (node (node (node (lf 1122313) (lf 98964100300852) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 738665108095631368) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750395921) (lf 999900283486847014) (lf 53331750395921) (lf 53331750395921)) (lf 3227925)) (node (node (lf 11879456909) (lf 6845808712) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 7674755336560062316552) (lf 12148170899) (lf 12148170899)) (lf 48933972287513) (lf 112159246352395)) (node (node (lf 819738705199775878) (lf 1053965466160939104) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1581121) (lf 6493992585651732906004) (lf 1581121) (lf 1581121)) (lf 6778798116) (lf 810731503863889944)) (node (node (lf 999903581552459926) (lf 134704134553680) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166948361) (lf 7305793443383040573466) (lf 48933166948361) (lf 48933166948361)) (lf 2023635) (lf 1053928081826021404)))) (node (node (node (node (lf 1138821) (lf 1053936877918928940) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 1103503968992739416) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 882802288551657504) (lf 44535388921869) (lf 44535388921869)) (lf 8121139288)) (node (node (lf 81000834017446539126980612) (lf 1008906378532274230) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 6494001586253917896712) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916739) (lf 7969876242132420296752) (lf 14295916739) (lf 14295916739)) (lf 3162411)) (node (node (lf 12013756563) (lf 1053954470105104460) (lf 12013756563) (lf 12013756563)) (node (lf 279253416822489110) (lf 828747003226963980) (lf 279253416822489110) (lf 279253416822489110)) (lf 51683154018330) (lf 1053941275965161483)) (node (node (lf 119309428007061) (lf 134702523580428) (lf 119309428007061) (lf 119309428007061)) (node (lf 14161600707) (lf 7969885233938512265236) (lf 14161600707) (lf 14161600707)) (lf 1071986469458493610) (lf 83568924213272))) (node (node (node (lf 1409359877) (lf 819754096281436212) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 666607513789169672) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062963875027697804) (lf 972886377069330464) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 17248821441)) (node (node (lf 647215) (lf 954868680830386240) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 828759097586614280) (lf 16040468655) (lf 16040468655)) (node (lf 9002984002601856041108) (lf 972891881070067792) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211591)) (node (node (lf 99516339626131) (lf 1053958868151615572) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639129) (lf 7231916387398939181068) (lf 12416639129) (lf 12416639129)) (lf 123160269275294) (lf 116554944118795)) (node (node (lf 15944730714125) (lf 1103490770692259866) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 7305658333195195957270) (lf 117111747289221) (lf 117111747289221)) (lf 16040943823) (lf 810733702887145500))) (node (node (node (lf 11074183301) (lf 954862083089530932) (lf 11074183301) (lf 11074183301)) (node (lf 1515685) (lf 7305586267904576503816) (lf 1515685) (lf 1515685)) (node (lf 13893198023) (lf 8191246171619522560036) (lf 13893198023) (lf 13893198023)) (lf 3244301)) (node (node (lf 1187857) (lf 1053947873974894656) (lf 1187857) (lf 1187857)) (node (lf 1450157) (lf 7453340364479616499720) (lf 1450157) (lf 1450157)) (node (lf 66526426882133) (lf 8781650096957661364312) (lf 66526426882133) (lf 66526426882133)) (lf 3277145)) (node (node (lf 7822230220957683957892) (lf 123152013983834) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738356211759) (lf 7969669061156398088212) (lf 35738356211759) (lf 35738356211759)) (lf 123709958062288) (lf 9329115236)) (node (node (lf 6375612447) (lf 1103512761730449446) (lf 6375612447) (lf 6375612447)) (node (lf 113263053914246) (lf 7674755344256643710998) (lf 113263053914246) (lf 113263053914246)) (lf 17248690353) (lf 954848890963263516))) (node (node (node (lf 79791760533807327459983364) (lf 98962892423220) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 101164196823048) (lf 15772016811) (lf 15772016811)) (node (lf 12396644407632502292496) (lf 8191237165519779430438) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3211543)) (node (node (lf 14027202705) (lf 8053801032) (lf 14027202705) (lf 14027202705)) (node (lf 1466531) (lf 7969930263337716285448) (lf 1466531) (lf 1466531)) (lf 66526963769369) (lf 702645113813434392)) (node (node (lf 18143619768341) (lf 1103463281693196296) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738289045536) (lf 7231871355800711905300) (lf 35738289045536) (lf 35738289045536)) (lf 65428391780423) (lf 7822284261949826400280)) (node (node (lf 53328528777241) (lf 1103490773108179006) (lf 53328528777241) (lf 53328528777241)) (node (lf 396360752573218824) (lf 8191246166121964421146) (lf 396360752573218824) (lf 396360752573218824)) (lf 1728691) (lf 819749695953223724))))) (node (node (node (node (node (lf 155653) (lf 954857684640268332) (lf 155653) (lf 155653)) (node (lf 87045020344130017658339344) (lf 1103496271069052996) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99740291179273090748661770) (lf 882795691481792544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 991351)) (node (node (lf 221195) (lf 954863182198407222) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 936823494652723208) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 7969930279830390702118) (lf 15101206733) (lf 15101206733)) (lf 3195163)) (node (node (lf 5570207763) (lf 128649974808648) (lf 5570207763) (lf 5570207763)) (node (lf 3557179412) (lf 666609712812425228) (lf 3557179412) (lf 3557179412)) (lf 123709622493337) (lf 1008889888475185176)) (node (node (lf 48929945346057) (lf 1103475376321282056) (lf 48929945346057) (lf 48929945346057)) (node (lf 140750441922736) (lf 7305703368091958116372) (lf 140750441922736) (lf 140750441922736)) (lf 1925227) (lf 83568655663128))) (node (node (node (lf 1204359) (lf 8634085127377715462188) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 630578716770140168) (lf 1351717) (lf 1351717)) (node (lf 43985633050636) (lf 114361557975072) (lf 43985633050636) (lf 43985633050636)) (lf 2105581)) (node (node (lf 95118293049477) (lf 8634085132875273601078) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 7453232278088559411208) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 7674755358550294872112) (lf 46734814781461) (lf 46734814781461)) (lf 3178801)) (node (node (lf 29139004497941) (lf 1053958868151484500) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841239) (lf 101164465258508) (lf 105015642841239) (lf 105015642841239)) (lf 6510338139) (lf 9060401224)) (node (node (lf 972878684850651272) (lf 134700106776596) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1613893) (lf 8191291198819703324692) (lf 1613893) (lf 1613893)) (lf 1941709) (lf 1053925882802683928))) (node (node (node (lf 4630618117) (lf 864790091213045812) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 7305577260705321746440) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6376005711) (lf 999913472794427424) (lf 6376005711) (lf 6376005711)) (lf 3260675)) (node (node (lf 1433745) (lf 1053947873035206720) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 7674638242969750470664) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 7969885257028256448574) (lf 48934106488855) (lf 48934106488855)) (lf 3162443)) (node (node (lf 117108525703317) (lf 128649974726742) (lf 117108525703317) (lf 117108525703317)) (node (lf 864792845495992472) (lf 7969885229540465754124) (lf 864792845495992472) (lf 864792845495992472)) (lf 53332689952801) (lf 8053768203)) (node (node (lf 17594132365324) (lf 134704670638112) (lf 17594132365324) (lf 17594132365324)) (node (lf 116561924366468) (lf 891813891356016662) (lf 116561924366468) (lf 116561924366468)) (lf 16040960177) (lf 8633941003393546321948))) (node (node (node (lf 188423) (lf 1008905279020646452) (lf 188423) (lf 188423)) (node (lf 828759099600830600) (lf 6125012661583527231496) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040845519) (lf 7231916401692590342182) (lf 16040845519) (lf 16040845519)) (lf 3211535)) (node (node (lf 2214731785) (lf 116554944118856) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 7453367386077380771848) (lf 3691421747) (lf 3691421747)) (lf 66526426882121) (lf 3342703)) (node (node (lf 84022336846697872777953286) (lf 8053882970) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228309023) (lf 101165002129428) (lf 4228309023) (lf 4228309023)) (lf 6913040483) (lf 702645111464624152)) (node (node (lf 6375596055) (lf 1103496269726875696) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 101165404782618) (lf 48933166964805) (lf 48933166964805)) (lf 811091) (lf 1008892084881145884)))) (node (node (node (node (lf 155659) (lf 8633995055385167888428) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 1103492972668338246) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 792724797103849504) (lf 927853687049044106) (lf 927853687049044106)) (lf 974951)) (node (node (lf 1269899) (lf 954863182332723254) (lf 1269899) (lf 1269899)) (node (lf 26391299309580) (lf 6272631650169745866760) (lf 26391299309580) (lf 26391299309580)) (node (lf 1008921229322190992) (lf 882806693443436586) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211553)) (node (node (lf 10134659219) (lf 954875279242330188) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319140) (lf 7305577262904345001996) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 14564360344) (lf 85770967482396)) (node (node (lf 48930482233353) (lf 1103489669972656136) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033730115) (lf 936849887495585812) (lf 5033730115) (lf 5033730115)) (lf 60480320978986) (lf 83570937364504))) (node (node (node (lf 1335435) (lf 94566053888044) (lf 1335435) (lf 1335435)) (node (lf 55528894275589) (lf 7231754255613330292744) (lf 55528894275589) (lf 55528894275589)) (node (lf 112713566560397) (lf 999903577189629984) (lf 112713566560397) (lf 112713566560397)) (lf 7449862207)) (node (node (lf 6346382602072256233604) (lf 1053942376416755766) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 8781397851398063046664) (lf 3154468903) (lf 3154468903)) (node (lf 46734747664404) (lf 1071964475802632260) (lf 46734747664404) (lf 46734747664404)) (lf 3350935)) (node (node (lf 46732801187861) (lf 1053958868151517268) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 936825693675978764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6376087639) (lf 8053653511)) (node (node (lf 85232590831888008332066826) (lf 1103496267847827476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 101165136347158) (lf 55530505183301) (lf 55530505183301)) (lf 7449960551) (lf 1008889887468552216))) (node (node (node (lf 9463472261) (lf 1008905279020531764) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 8191020976244990836744) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 828755800930730020) (lf 7449731147) (lf 7449731147)) (lf 3211529)) (node (node (lf 1302663) (lf 105561170067520) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 891813890416492552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65427317907479) (lf 7969930296323065118788) (lf 65427317907479) (lf 65427317907479)) (lf 3211601)) (node (node (lf 117108525670533) (lf 1053965465221333078) (lf 117108525670533) (lf 117108525670533)) (node (lf 12013887643) (lf 6051207677487115059220) (lf 12013887643) (lf 12013887643)) (lf 53332622835744) (lf 9060679770)) (node (node (lf 10537353356) (lf 1103490771363348516) (lf 10537353356) (lf 10537353356)) (node (lf 47834058006599) (lf 7305793441184017317910) (lf 47834058006599) (lf 47834058006599)) (lf 17248936145) (lf 1053928081825792028))) (node (node (node (lf 1237127) (lf 1008905279020679220) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 7453178234893030866952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412361) (lf 909828290939273254) (lf 53331750412361) (lf 53331750412361)) (lf 3326223)) (node (node (lf 5436088337) (lf 6040502344) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 7674737322161552801800) (lf 12282405043) (lf 12282405043)) (lf 66526963769429) (lf 83571943604235)) (node (node (lf 100615582834835) (lf 1053965465221365856) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819292335) (lf 972858889278324756) (lf 12819292335) (lf 12819292335)) (lf 15772442787) (lf 774702706844860440)) (node (node (lf 12819095703) (lf 134702926594110) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 7305658335394219212826) (lf 48933166964745) (lf 48933166964745)) (lf 2023669) (lf 1008892085149630492)))) (node (node (node (node (lf 548883) (lf 8634031084182186917932) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 1103496271471706186) (lf 3422871587) (lf 3422871587)) (node (lf 1053955576127045770) (lf 936839987327189024) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7986798647)) (node (node (lf 42334217805837) (lf 8634031089679745056822) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 7674584199774221926408) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 7305766433879904206896) (lf 6107619411) (lf 6107619411)) (lf 3162407)) (node (node (lf 10403111059) (lf 1008918474770874444) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 7305586270103599759372) (lf 1499191) (lf 1499191)) (lf 50033349713947) (lf 94567060668460)) (node (node (lf 119307280507017) (lf 1103500665089097736) (lf 119307280507017) (lf 119307280507017)) (node (lf 14161584323) (lf 8191237155624174780436) (lf 14161584323) (lf 14161584323)) (lf 129207851638955) (lf 8265096191712208519192))) (node (node (node (lf 1597603) (lf 8264961099116549947444) (lf 1597603) (lf 1597603)) (node (lf 12148121765) (lf 8190984947447971807240) (lf 12148121765) (lf 12148121765)) (node (lf 130306155323533) (lf 999906875724562464) (lf 130306155323533) (lf 130306155323533)) (lf 7382745150)) (node (node (lf 647185) (lf 105561169920064) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 7453250292487068925960) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 999907981276201030) (lf 119311307415701) (lf 119311307415701)) (lf 3260741)) (node (node (lf 86321931657363) (lf 1008922872817385556) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639157) (lf 7231871351402665394188) (lf 12416639157) (lf 12416639157)) (lf 123160269275294) (lf 112159246549068)) (node (node (lf 1286173) (lf 1103490770423824406) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 828752501456273430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449927759) (lf 774704905868115996))) (node (node (node (lf 10000375941) (lf 8265060178308352278580) (lf 10000375941) (lf 10000375941)) (node (lf 12416589989) (lf 6493929528659879837704) (lf 12416589989) (lf 12416589989)) (node (lf 14027448523) (lf 7674728330355460833316) (lf 14027448523) (lf 14027448523)) (lf 3326217)) (node (node (lf 1695903) (lf 1053947873035321408) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 1071957875511640072) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 8191327255104513048646) (lf 1777753) (lf 1777753)) (lf 3342673)) (node (node (lf 7822122132367603810436) (lf 8053882966) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11946770586) (lf 7231799298206673846292) (lf 11946770586) (lf 11946770586)) (lf 141302345490641) (lf 123153356161031)) (node (node (lf 2214846491) (lf 1103489671985922086) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 7674737329858134196246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906513073) (lf 8265096193911231774748))) (node (node (node (lf 40133852209157) (lf 1008905279289163828) (lf 40133852209157) (lf 40133852209157)) (node (lf 11611234467) (lf 747672307484590088) (lf 11611234467) (lf 11611234467)) (node (lf 53331750363153) (lf 1071957877524906022) (lf 53331750363153) (lf 53331750363153)) (lf 3277077)) (node (node (lf 14026940557) (lf 128649974693960) (lf 14026940557) (lf 14026940557)) (node (lf 1499315) (lf 7969903241739952013320) (lf 1499315) (lf 1499315)) (lf 66526426865689) (lf 116557292929035)) (node (node (lf 819742003801809030) (lf 8053899364) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 35738356162593) (lf 7674584206371291693076) (lf 35738356162593) (lf 35738356162593)) (lf 55531914428452) (lf 7822239225953552613400)) (node (node (lf 35736342749213) (lf 134704671424600) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933703852041) (lf 7453376403172240179226) (lf 48933703852041) (lf 48933703852041)) (lf 2023603) (lf 85769960849436)))) (node (node (node (node (lf 1204357) (lf 94566053756972) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 1103512765488545886) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 891809487940616224) (lf 42336231399437) (lf 42336231399437)) (lf 991350)) (node (node (lf 81000834017453136398098442) (lf 1053942375477067830) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062946280693907596) (lf 828753600028393480) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 8191237171017337569328) (lf 14295916691) (lf 14295916691)) (lf 3195179)) (node (node (lf 14161240211) (lf 1053954471044661324) (lf 14161240211) (lf 14161240211)) (node (lf 531458844581576742) (lf 7305604284502109274124) (lf 531458844581576742) (lf 531458844581576742)) (lf 50033282596890) (lf 98964099989511)) (node (node (lf 828746454143238280) (lf 1103490769752735756) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15235342531) (lf 8191246162823429537812) (lf 15235342531) (lf 15235342531)) (lf 1062978719843958954) (lf 1008889885857857560))) (node (node (node (lf 2483101701) (lf 7822284277342989189172) (lf 2483101701) (lf 2483101701)) (node (lf 810742502000967812) (lf 6124985639985762959368) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1062962225558880396) (lf 999907975236206624) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3162371)) (node (node (lf 81605370723245044590002182) (lf 8634031095177303195712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 7010555456314998652936) (lf 11745452199) (lf 11745452199)) (node (lf 1098995421161226388) (lf 999917876880851032) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227975)) (node (node (lf 117108525670547) (lf 116556286443604) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526453) (lf 8191147079233580695564) (lf 12953526453) (lf 12953526453)) (lf 14966964382) (lf 1053958868151468043)) (node (node (lf 18143888187405) (lf 16443179040) (lf 18143888187405) (lf 18143888187405)) (node (lf 116561924366530) (lf 7674593214670058078230) (lf 116561924366530) (lf 116561924366530)) (lf 16040943791) (lf 819740900128636956))) (node (node (node (lf 13221666949) (lf 8265096207105371308084) (lf 13221666949) (lf 13221666949)) (node (lf 1351817) (lf 7674521149379438624776) (lf 1351817) (lf 1351817)) (node (lf 14966972619) (lf 7969930278730879074340) (lf 14966972619) (lf 14966972619)) (lf 3260685)) (node (node (lf 1140957193) (lf 1008918473160097864) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 7674701293364533772296) (lf 12953460909) (lf 12953460909)) (lf 48934106603545) (lf 3318163)) (node (node (lf 7822230220957885309060) (lf 123152148201562) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362592311) (lf 828747003763834900) (lf 4362592311) (lf 4362592311)) (lf 140752589668568) (lf 128650914381831)) (node (node (lf 2080595991) (lf 1103496269324222506) (lf 2080595991) (lf 2080595991)) (node (lf 113263053914246) (lf 7969930271034297679894) (lf 113263053914246) (lf 113263053914246)) (lf 1153052362329948336) (lf 1008892084881113116))) (node (node (node (lf 9740205138888510980100) (lf 98964100382772) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15771984035) (lf 855758700152094728) (lf 15771984035) (lf 15771984035)) (node (lf 12396644407632502259728) (lf 8781532975879558823974) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3227927)) (node (node (lf 936845489248239752) (lf 123152013983816) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1466515) (lf 8191291192222633558024) (lf 1466515) (lf 1466515)) (lf 66526426767385) (lf 774702707851493400)) (node (node (lf 13745439023113) (lf 1103464381204840456) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362469408) (lf 7305658332095684329492) (lf 4362469408) (lf 4362469408)) (lf 61029808136231) (lf 8265006119719660945432)) (node (node (lf 35736342732817) (lf 1103496270666399806) (lf 35736342732817) (lf 35736342732817)) (node (lf 1663051) (lf 747687700647411744) (lf 1663051) (lf 1663051)) (lf 1108019663920054450) (lf 8264961094718503436332))))) (node (node (node (node (node (lf 286725) (lf 94563771940908) (lf 286725) (lf 286725)) (node (lf 87046200935750735069642768) (lf 1103500669115629636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 113813212455107) (lf 891802890870751264) (lf 113813212455107) (lf 113813212455107)) (lf 8121147495)) (node (node (lf 352267) (lf 1008906378532159542) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 972852292208558088) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 8191291208715307974694) (lf 123709085556881) (lf 123709085556881)) (lf 3244315)) (node (node (lf 1812127763) (lf 8053882952) (lf 1812127763) (lf 1812127763)) (node (lf 29140413874196) (lf 6124985642184786214924) (lf 29140413874196) (lf 29140413874196)) (lf 15034163412) (lf 83571944243224)) (node (node (lf 18143619751945) (lf 1103478674856214536) (lf 18143619751945) (lf 18143619751945)) (node (lf 140750441873584) (lf 7453277320681902964756) (lf 140750441873584) (lf 140750441873584)) (lf 61030076801099) (lf 1008889885857742872))) (node (node (node (lf 1335431) (lf 1008900882584829996) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 6124949611188743929864) (lf 29140078338083) (lf 29140078338083)) (node (lf 114912724082885) (lf 118759604551712) (lf 114912724082885) (lf 114912724082885)) (lf 2007277)) (node (node (lf 112710479093893) (lf 1008906380142968886) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 7674593206973476683784) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 7969930285327948841008) (lf 48933972254741) (lf 48933972254741)) (lf 3211569)) (node (node (lf 46731190542357) (lf 116556286312532) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322647) (lf 882782497342226444) (lf 135802505322647) (lf 135802505322647)) (lf 6510338135) (lf 123154362794056)) (node (node (lf 1269787) (lf 134702523645972) (lf 1269787) (lf 1269787)) (node (lf 46734143692867) (lf 8781587009179482718228) (lf 46734143692867) (lf 46734143692867)) (lf 1941677) (lf 83570937511960))) (node (node (node (lf 2483200005) (lf 8633941016587685855284) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 7453151213295266594824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449747535) (lf 999917870841004064) (lf 7449747535) (lf 7449747535)) (lf 3318163)) (node (node (lf 1695889) (lf 105561170034752) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 7969786148149640167432) (lf 1450033) (lf 1450033)) (node (lf 52232641470487) (lf 7674737355146901635140) (lf 52232641470487) (lf 52232641470487)) (lf 3195211)) (node (node (lf 117108257235077) (lf 8053801046) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819259563) (lf 8191246158425383026700) (lf 12819259563) (lf 12819259563)) (lf 53332287299617) (lf 123154362794074)) (node (node (lf 86322065875085) (lf 134705073340448) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 936849887629803542) (lf 1630279) (lf 1630279)) (lf 2105583) (lf 864776898415689756))) (node (node (node (lf 319495) (lf 98962758090804) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 828747002958528520) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 855785095410728998) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3244303)) (node (node (lf 3288473609) (lf 116555078336584) (lf 3288473609) (lf 3288473609)) (node (lf 3557187619) (lf 7674728314962298044424) (lf 3557187619) (lf 3557187619)) (lf 48934106505241) (lf 3252619)) (node (node (lf 84023517438318590189256710) (lf 8053899354) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575607) (lf 882786895388737556) (lf 12953575607) (lf 12953575607)) (lf 7181475939) (lf 8633778871607937433624)) (node (node (lf 10671579287) (lf 1103500667773452336) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 891797393312579610) (lf 40136939708425) (lf 40136939708425)) (lf 811059) (lf 85768618590236)))) (node (node (node (node (lf 286731) (lf 918828890037256236) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 1103496271203270726) (lf 2617548835) (lf 2617548835)) (node (lf 8634004080183119200394) (lf 101166210138144) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 974935)) (node (node (lf 1400971) (lf 954863182601158710) (lf 1400971) (lf 1400971)) (node (lf 24741830492172) (lf 6493992579054663139336) (lf 24741830492172) (lf 24741830492172)) (node (lf 1728595) (lf 7674737340853250474026) (lf 1728595) (lf 1728595)) (lf 3244321)) (node (node (lf 10403094675) (lf 112158239801420) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 7453151215494289850380) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 15034163352) (lf 85768618082315)) (node (node (lf 396334361072549908) (lf 1103490769484300296) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 5033746499) (lf 7674701299961603538964) (lf 5033746499) (lf 5033746499)) (lf 60480320782378) (lf 918817894920978456))) (node (node (node (lf 1597579) (lf 1053936878858616876) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 7305541231908302716936) (lf 11611185315) (lf 11611185315)) (node (lf 130305886871693) (lf 891820483057057824) (lf 130305886871693) (lf 130305886871693)) (lf 7919747166)) (node (node (lf 7526974222789667537028) (lf 105558888218688) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 828755799051681800) (lf 4228243499) (lf 4228243499)) (node (lf 48384216432660) (lf 909835988728627270) (lf 48384216432660) (lf 48384216432660)) (lf 3178821)) (node (node (lf 83417800140907063963435012) (lf 116556286345300) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 999876089398689804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6376087631) (lf 9060679752)) (node (node (lf 10671595675) (lf 1103500665894404116) (lf 10671595675) (lf 10671595675)) (node (lf 55531042054213) (lf 891795194289324054) (lf 55531042054213) (lf 55531042054213)) (lf 61030076833839) (lf 83570937593880))) (node (node (node (lf 10000343173) (lf 98962892193844) (lf 10000343173) (lf 10000343173)) (node (lf 1450151) (lf 8781316786604770230280) (lf 1450151) (lf 1450151)) (node (lf 6375989319) (lf 7674638258362913259556) (lf 6375989319) (lf 6375989319)) (lf 3227913)) (node (node (lf 1433735) (lf 1008911876358930496) (lf 1433735) (lf 1433735)) (node (lf 1369121227842879504) (lf 936849886690279432) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 65426780905495) (lf 8191291225207982391364) (lf 65426780905495) (lf 65426780905495)) (lf 3244369)) (node (node (lf 117110136348821) (lf 123153356161110) (lf 117110136348821) (lf 117110136348821)) (node (lf 12752142506) (lf 6124994653782087483412) (lf 12752142506) (lf 12752142506)) (lf 53332220182560) (lf 8053800971)) (node (node (lf 86321998758028) (lf 1103496268921569316) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630151028807) (lf 7674728322658879438870) (lf 56630151028807) (lf 56630151028807)) (lf 17248936113) (lf 85769960620060))) (node (node (node (lf 1368199) (lf 98962758123572) (lf 1368199) (lf 1368199)) (node (lf 10994736874783114616842) (lf 7674539163777948139528) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 53331750395977) (lf 936849888703545382) (lf 53331750395977) (lf 53331750395977)) (lf 3178773)) (node (node (lf 5436219409) (lf 123151745466440) (lf 5436219409) (lf 5436219409)) (node (lf 1482931) (lf 7969885227341442498568) (lf 1482931) (lf 1482931)) (lf 53332287332377) (lf 85771235328007)) (node (node (lf 6715326495144419672198) (lf 123153356193888) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292319) (lf 999880487445200916) (lf 12819292319) (lf 12819292319)) (lf 128658095751330) (lf 810731501582188568)) (node (node (lf 14966579351) (lf 134703329247300) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 7305703371390492999706) (lf 48933703852101) (lf 48933703852101)) (lf 2007267) (lf 8634085118581622439964)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857687056285740) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 1103503968053215306) (lf 6644097059) (lf 6644097059)) (node (lf 1679437) (lf 891806189405683744) (lf 1679437) (lf 1679437)) (lf 7986667575)) (node (node (lf 80999653353768227677749252) (lf 954863184614424630) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 7969732104954111623176) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151123) (lf 7305793455477668479024) (lf 5839151123) (lf 5839151123)) (lf 3227943)) (node (node (lf 12013723795) (lf 1053954470105088076) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 7674521151578461880332) (lf 34638307581975) (lf 34638307581975)) (lf 51683154083914) (lf 98965106786356)) (node (node (lf 119309428007063) (lf 1103503963624030216) (lf 119309428007063) (lf 119309428007063)) (node (lf 15235326147) (lf 7453376399873705295892) (lf 15235326147) (lf 15235326147)) (lf 1071986469458690250) (lf 8634031073187070640152))) (node (node (node (lf 7158066364012550996100) (lf 819754094939258932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 8781280757807751200776) (lf 11611185285) (lf 11611185285)) (node (lf 130305886822541) (lf 909835981346619424) (lf 130305886822541) (lf 130305886822541)) (lf 2105569)) (node (node (lf 385055) (lf 918839885153534016) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 7674611221371986198536) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070630109380) (lf 1071965575314260038) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3342661)) (node (node (lf 99516071190675) (lf 116555078467668) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 7453232280287582666764) (lf 101717107974297) (lf 101717107974297)) (lf 15034212510) (lf 112158239719431)) (node (node (lf 18143888236565) (lf 1103496267982045206) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115943860034904068) (lf 7674584207470803320854) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7449927727) (lf 810733700873879580))) (node (node (node (lf 11074117765) (lf 918833288083767348) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 828744803935240200) (lf 11879620745) (lf 11879620745)) (node (lf 14027448519) (lf 7674737337554715590692) (lf 14027448519) (lf 14027448519)) (lf 3178765)) (node (node (lf 1695919) (lf 105561170149440) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 7231979435594699227144) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348821) (lf 8191327257303536304202) (lf 53332287348821) (lf 53332287348821)) (lf 3178841)) (node (node (lf 7822230220957885309074) (lf 8053899350) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 104465551409306) (lf 7305586274501646270484) (lf 104465551409306) (lf 104465551409306)) (lf 141302345441489) (lf 123154362990688)) (node (node (lf 2214846487) (lf 1103490771497566246) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 7969885235038023893014) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2105553) (lf 954848889621086236))) (node (node (node (lf 40133852274697) (lf 8634085131775761973300) (lf 40133852274697) (lf 40133852274697)) (node (lf 129204227498147) (lf 765686706262507528) (lf 129204227498147) (lf 129204227498147)) (node (lf 101553310987325458780586000) (lf 7305793449980110340134) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3326229)) (node (node (lf 11879456905) (lf 8053768264) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 8191264170624869285896) (lf 12282388643) (lf 12282388643)) (lf 66526963769417) (lf 9060401163)) (node (node (lf 819742003734659206) (lf 128650914381924) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362584112) (lf 6494001592850987663380) (lf 4362584112) (lf 4362584112)) (lf 6778552356) (lf 819738700836945944)) (node (node (lf 53328528793629) (lf 134705074077790) (lf 53328528793629) (lf 53328528793629)) (node (lf 396360752573235268) (lf 7674737332057157451802) (lf 396360752573235268) (lf 396360752573235268)) (lf 1859795) (lf 1053928082765594652)))) (node (node (node (node (lf 1335429) (lf 1008900880974168108) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 5460866824533992112136) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 936845484885409824) (lf 44535388872717) (lf 44535388872717)) (lf 8121139288)) (node (node (lf 95118293082253) (lf 100063611895862) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 7010510420318724866056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 116562394103954) (lf 7674737344151785357360) (lf 116562394103954) (lf 116562394103954)) (lf 3244331)) (node (node (lf 7748434236364146507923) (lf 116554273046612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 531458844581576726) (lf 738667307118886924) (lf 531458844581576726) (lf 531458844581576726)) (lf 423388398255423514) (lf 105557948629003)) (node (node (lf 972861642219094152) (lf 1103496267310956556) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161633475) (lf 8781541973183208931348) (lf 14161633475) (lf 14161633475)) (lf 1941739) (lf 83569595301912))) (node (node (node (lf 4630585349) (lf 864790090273521716) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199971) (lf 6493920521460625080328) (lf 30239724199971) (lf 30239724199971)) (node (lf 1062963875027648652) (lf 936859778536783904) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3195139)) (node (node (lf 1187979) (lf 954868682172563520) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 7231916385199915925512) (lf 12819226795) (lf 12819226795)) (node (lf 1098997070629994644) (lf 7305793463174249873470) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3260743)) (node (node (lf 117110136283283) (lf 1053958869091172436) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288703129) (lf 891813890684928012) (lf 106115288703129) (lf 106115288703129)) (lf 1843297) (lf 116556286296071)) (node (node (lf 17594132414484) (lf 134703328296992) (lf 17594132414484) (lf 17594132414484)) (node (lf 954875284410613892) (lf 7305703369191469744150) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407344681134) (lf 819740900799725596))) (node (node (node (lf 13221798021) (lf 954862083760619572) (lf 13221798021) (lf 13221798021)) (node (lf 1515697) (lf 7969669054559328321544) (lf 1515697) (lf 1515697)) (node (lf 16040714443) (lf 8191327236412815376420) (lf 16040714443) (lf 16040714443)) (lf 3293453)) (node (node (lf 2214731789) (lf 112158239719496) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 7969849198544423469064) (lf 11879686289) (lf 11879686289)) (lf 53332287348809) (lf 3162479)) (node (node (lf 1237015) (lf 1053965465221333082) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 738671705165398036) (lf 4362592303) (lf 4362592303)) (lf 140752589668560) (lf 128652189565034)) (node (node (lf 4228112411) (lf 134702523875376) (lf 4228112411) (lf 4228112411)) (node (lf 13356253318) (lf 8191291199919214952470) (lf 13356253318) (lf 13356253318)) (lf 974947) (lf 85768618557468))) (node (node (node (lf 9740205143287027277830) (lf 98964100399156) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8633859947400709554314) (lf 882780298318970888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573325) (lf 7674737338654227218470) (lf 123709085573325) (lf 123709085573325)) (lf 3277079)) (node (node (lf 1543675923) (lf 1053965465221333064) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 8191327221019652587528) (lf 1482805) (lf 1482805)) (lf 103971162662587912732344344) (lf 83571943997464)) (node (node (lf 48929945346069) (lf 134699301470216) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115624272048) (lf 7674593213570546450452) (lf 106115624272048) (lf 106115624272048)) (lf 65427854647335) (lf 8633941001194523066392)) (node (node (lf 53328528777233) (lf 1103500668712976446) (lf 53328528777233) (lf 53328528777233)) (node (lf 58829979623499) (lf 765702099425329184) (lf 58829979623499) (lf 58829979623499)) (lf 2007253) (lf 8633895976193365557292))))))
set_option maxRecDepth 524288 in
private def p25368 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x370e1c883c29b73025c32f826c9b5f353c03c4da1872e0e542fe41e183c21b7a6cec2c506e1366617283029ae7038402182891ac10cbe086817086530ca42fa832e9ac3020c6b04d65810636e26a1c0671a85358e06f8d729ab3075c6ac4cdd81d236ba34cc4450d311b7615486dc915f112c6b246eb915e3372374c1d71b851b9e0eb8d9c8dcb075c6b146e38106368203ec06300f901e6031807880f7018c03d41ab810a06aa122c0670489026e041809a84db021c13641ad810a06b21eac06907a9025e0418096880b022420243d380d20f4a1ecc06907b10f5e03483d682cf01940b3416980ca05a20b2c06502c9100e04484028133020c04c409d81060272137c08704dd190637386408db31b9c36c46738dce19ca36fc6e91b3118f6374863c8db71ba436f46c58dd21b12356c6ad0dc91b5635686d48d6f1ab435b46b18dc61b6a348c6e30d2118fe375863e8c8b1bac35840178c8a005a320c641002d18fe31f80168c7b18f400b4d8d81ca018c6c64dd383aa374a15ec08f057933b60388cec881b024420640b1811602c2188c6010621103e048840e88270244209427f811e09fa25cc5ff097105be036816e82ef01b40bb40af811602ba056c08b015902ce04580b282e301b40b844bf8bfe12fa25dc5ff097512de2ff84b6897b17fc25e430f8c020c3a189c60106250c36300830c823b023408e41b3811a06ca1efc07107bd34263008d089a0b0e64682424d80de09326eac18d040d36366c680789ba7021408081b7035537462b580369b9f04340b9c06d02e535f60738d7c82eb01b40ba4dcd8b520a6a6e5c2a901d60dd41664dc98b5210e26e3c5a305391b2635686c88d071ba43414dc5810603841448043012d370e07f817b02c93706019801d078536fe0b6811e99e3014c67846698c2217aa28ac5150bd5091e0338246810301ac04040bd8cd202f26dec49519d136ee07d845901b136e66b7809a8ceb1b8c33a4db786ea08126cfc6b90c95198e05e8d9f0cc50f8603883e09b6b149c4a246c78dd61b1a208c091082136ce16f80d89ab702f46ad81669b630b142df4415812210526d7c3f108ed36b622c853c9b5711642a885389b530c5c0034da7858216fa6d2c4650a79368e30b85ea9b4300e404d469f8c9e1a7a6cfc6e90d9611e2336c66d01793676031818102cd33de2a28cf69b37193c3674d998cc602f26a1cd43048d36560318d949b2f039403fc06300fd365601e80789ac7060407282a7000d35460318d4c8dbb0dd416846998a8a11f2003c0631ac61b7434c82450026001c6a84d6380c6194c3408d629aab005c05e8d550c7d364e0868d9180da07bc0b846b38dce1aca6c7c21905391b0e35686c29adf35bc05e46658cca02f267bc0bd08fa33dc3314d8d9afe08126c5c64f0cb535e624a85230a3109ae043826a8d431b5435686608cbf1a8436e865e852b022c07982951af1192632486d48cd719ac05e4d89890a17726c3c60f1b0b149c31946718ce21bac3264d83892617aa6c0c4650a7135ae0788d6a8d371ba434d46978dce1a5a6bfc68f0c9f1b9c3274d7d80ce35f20b5c065017a356c0b546e1872610fa321c6970c861b842dc46a799c6236a34ec69d0d4e0b3a6bec03b00f135ee671882e8cb31bac32c4d419a820b3a6bcc057015935de375869c9acf019c6b34d75875a15da6b9c1d5037235c605e80991adf198c37486569adb038414482ce9ad7022c02680ac8c9302f4324866c8ccf199c05e4d69817a0f5433386bd8dce1af26b3c213048d35961c784cb07b1358e03c800502c9358604b82cd1abf1964353c6eb0d4d3576048845501b11aa635480bc8cfb1b9c33e4d5b8cfa1b9c33346a98cd219fc0b246478c8e1aa233cc6e90cf13566032803d01ca06046a6c0791a7f02f469f864a8d131b8c34446959a9a1a526abc6e90d291a1637586848d731ba435c4d558dd619926a9c68b040d35460b280791a9f19e46a6c6e90c95352e3468d498dd619c2681c0911a05351e32386989a8b159c2c54d438d3202f4323866a9a8302f43528d3f8dd2198a69ec4d50c3534ee30686309a7311a421c4d3788c214f2303c6070c3934d6303861a9a6718143194d2d8c0234b2698c2c706ed187e270861e9a5f12442554d2d85da0c3a695c60d0c6534a668380369a4f183c3194d25892a1462691c20106f134863088632829317fc1778149061d347e1a8835305f609fa2e0c5c10c5134760b184d2857b0af413f431d8c220d7418e4d1b89b2346624884a89a2f007401983be9a2b086c10c83549a270d441aa808f04320afc13f4cf5873233d2688c09108b60e6420a4d0f8c020cf41864d0d8186031c29a4d0b88c207bc29a43db80e20f6a33fc6e30cfd3426177830c9a0f086c10e85fc9a0b01c422d83da9a07117420a4d0188ca036267fc113093d33f6220847a99f714942a64cf9821a055267bc6e90d9533d6048845b081915562aa862899e718ec3144cef81220e4c677453788ae0f76038839107b914ce29b80d50a6533c603580f9010133be2138455081933b622b83da99d7182c27d861e99d30ffc28b4ce78b5218a2672c3ff0a39338e302861c823b04740d94ce18c16187a66fc49b093a00da126c21f057a0932460c5231163125428b48af915e138427288b0915f22bc27b88c099bb231c46984df1169) (q (ReplayFast.packedGroup 6 0x2bac5308b01056a190c538808503ba1994342850f033629346e98a888c8701ac03780d1019a14e45558b010afa0ad40368a6100c200940d9850f02f2066c0e88a4d15123c4c07f81d715ee022432186a915720d2c5704f4f87c60fac06880cd00d63d3c29a8aea9eab066c2874f53871e100a7a8c49309513d3e014801907863d1c7284f4d84be17727a5c3170d51288e5118a250376298a511c1bd036e288a7a4c22b0aed3d1e01480190b4a0f02702c0991c0a04c22e5c2b5054e2b542e58aba9e8b3d0c5664a4380e2290c1f583f11721290e038806b148a0f8c5214f2f80da01ac7974f4387d60fc46544f41805200641e14f3f825212ba79ecf351e7701c40358aff07d63352393c1811875090e6ca864b04861b7a392c07100de01ac1f483f515451bfe37f87270e8213e4392472789c6139c39346ff8e0a1bfc26f87029e7319141d94f3780e201b40358aff14c213145784f3581a2033429d4f3395a2060c52b4f2f9e563cbc520806d00d63cc60bd8a569e5f01b47958f2d80d629ea795cf2b0302061c5a94f2b96ca05f45d64ae180da01ac530831715c13ca61ae8d209e4f06040c38b589e4b01c4036806b178a2b340c08c228e0f1c1c37f83d10e053c8e2a487049a9f353c0b446c1854e1b02790c2a71a853c7e17a83509e3b079c78dc19502e13c661c583e507a5379e23b8de70d9d3c5e02680f1010112ee0108029005e00d466f84ba88c7118c1ed4f15818e03142df4f13885a3c461c9840c9e1f0aac07086669e1b021c0428ab7069629ba785c06503ca19aa784c3a10bf9190e2c482130c86091a356c6ad0b713c1e19c8382866305c41984f058052006431b8561090a0f02781c09503893c0625f849b07813bfe1d78efd8ace15c219bc3371a593bee1d685709df3177c30e44a58bca12942ba4ef7839a072c02a80b09deb15942b84ef38c4a10fc2ab84b69de30bcc09f83109ddf149428b4eed8b5202ac14e4eeb86ba0de2656ccad15aa0f9c65b4ee9953a31a41f38c6a9dcf3184636858918e93b960938ed69797058c5e54b5d8ba610f2585cb6516ba06e45854ee38c16187276ec2e51db93b8617283049dbf022c04681ce9dbb04941824edb89de3b0276cc121039d3b5e24884dd09553b5609683049da7185c0b184dd09a53b460e7812106093b3e1ff85909d9b159c2b94ecb892614946744ec98c160c7a763c6010c513b1629285189d87022c04681cc9d83124c2554ebf80b202c2110c5fd04420d52033c067041e18f275ec08908961b7a75dc0e101d6289275cceb90a82151c61a4eb999a215146194eb781e60a440584eb58b0a09fa759c46307c1014602880808e6b124c28c472b8ace15d2390cea501b202341aa432386461c841d7873486470ec41d5872a86370c6c2f1832297030a9c1558b808d3b162434e4eb18072106c04c4eaf8a26100a756c3f507e22f42755c58908091a26344865d01313aa60ee810703553a9e6ec865a9bdb01246f64ea5811e0afc06c4ea38b421662338c3f3094e01ec33881309ab718fc326469f80ca356a135c69f04d53a861428e9f842609aa74ec05f006d3a6e108828704d53a661528211050609b274bcd5f059d3a560f3811502ed3a4e04a84249d2316341ac8267069d3a3e2ef862e9d1b0d9c17a834e8a5f14bc2d8862e9d17124426b84aa9d1315942f54e878aca15ca742c143061d057611a830c82af057400e81569d070afc1b843c58b3e18a21dec3bd00420f12740c42d078939fe07a80b09cfb0bbc1aa451f8a5a147a73dc2ef062139e605581d09cef0b841bf4e7589da186a739c6370c5139c6172835d063d39be13c83549cdb13542ac4e6b89b612aa734c35906a1399e292851a9ccb181430d4e638c720b841c34e618c7218a272fc4ab0bc2186a72ec4690a9136ce16a8db29cb7053c1884e59828a12e272bc12d0385395613c85989ca7182430d4e518bfe18a2727c279069d393610c827e9c970cf46844e498c06186a723c201038139162b385909c87124c28e46c180ce1b0435e8d47001f199c00782469c83022422686de9c7f016405746e188221b8420a4c9b837a025a64bcc9b19420fcc64b4c9b87ce0fb464d4e3d809a02ba71dc5a90879382e04b8e0b040d36361ba81d91b1938e60f1831702c91a7614182110d3938de0f681709ba315b46e84e358c1e1254268439d873a0e6c2fe4e33821a06440b84695841e365434a82449c63111436f4e2f80720fc420f807b1c5b362c04c4e2b83de05ba714c5a10b39354e33c8d528bab176c2ea86289c4f037401c80789c4b0ac43334e238b4a18a2710c3711c3f0bd41aa4e1d86d603626ddc2b903e236ea70dc1f11a0138662a384769c2f0e2c1e94e158b760362709c10d02ed38460b88e0f80660f6a706c2070132382e32c868c9c1336841e14d01858a3402703c46107c13816339865a9c0701fc6cd84769c0307b41974d7f9afe081a6ffc3911bfb11841ed4db981d606f40208db89bf7107c04c4db9850a36e26fcc547040d37de22b848c9beb175c6f9c5d30c510a5e14b86289be31b7c6a94def874e04c26f6c4a7026137ae0f885348cbf197c04b4de986e60dc26f3c64f00f937961c583d49bc7168c14d4de183da377e086816e8d3b0a9434e826c9bbb16843144ddb8c9e01fa6ecc64f00f1375e07a84330161) (ReplayFast.packedGroup 6 0xdc237fc07119761bfc5088df48dff32ec1f386fe9e0b113c03081e509961bdc702c0e7054e1b7c34f864b000a01e265dccbb1997137c2728756996708546658e051966130465d4cb380e201b40358cb29c0b01ac4ca8df49997085429086370ab932ee3a084f70e8532d62a18a849967296c54084c30a861d02649c21500e201b4035825f196a01c4036806b192632cc5e284c3030a068c3814c9380da01ac1f68bc90996068c6498702990301c46658c8107da0fac65d4c8199660fd46584ae180da01ac5438afb14be15142658740947b0f9c1f686ff990237d210aca3d15c21bfc10a8e049d4f08ac1844e0587ce0fb46408d638c6e37d42b04c8195e2281a0b0c28902c21a5a570c6ff042a18dc2b08a3d042a01b40388d6317ae30ec0c080e519662b847028cc9007e01e4036807117ae30ec0eb818101ca01bc64080cf019a1944348820b06e6097c65086e506ea0c541b88cc49c0b358c23483a507ed358e51e83f30dfe08547828071140237d269ac2891d4e1b8a389c1611ac91bf631b856082c31bf40b08712999701c40358acd15a20fa45674cb5959a295c5688a7b03463812622c2891a812f6600c8e7f171f169c3144697854e083c1448d6501360f3c32d8697048d28f610a8b8f14792a66037806b054e0a9454c4a8d850a0a245464af1805200642ff83c2947b01ac0388af115fe0fa45ec8afc842b1bfc51e82150aa201ac5ecc9971be9085651e821500d62f645c78afd15a60f8c0cd8aeb096a143239cc0250032180439c4c3d9d8e009400c8e5102b11ce62ff81588e67066c286432386461ccc1d6873897b328f40358071173b2bc45c7c0d1019a14f251ec4d50dfe0854570807100da2e3c1f883e7173a14145ec8bd5147a30e25ecc4d500e201b42a88bd9147a30f25cec3e707e20e940388b9d0aa2284c6fa4b9d80e201b4012801919062f540cd815902aa30e418581b501ca06040eb8b9d18ad2e3e37f821515c201c40148019188a15445c7819b0a0a0f0c7a18caa971f085437f8b8f09aa3d6262dcc2507d6308a62ccc2f07d630c2622c029003231145cd8c34988b2e3c038806d004a00640728c45199632d45ec84b50336075c0ac8155061606d45ce8c5a988b2e3c26a83eb188a31642828f58995f394c3844c9d84be327262ccf41141237d2622cccf17a712d47a04b9d9afe36525c7c02900322e3c5cdc4b507852e4e62283eb18792e3e038806d171e0fac7a78bcc971f2e3c5e7818118612e3e2a88bd3030230d2526c5e306091c96038806f19021c9463f475398b20fd462b421595c20854038806b148a1d4c5cc83f5149a2e363ab8e530e81293610a807100d629143a98b9907ea2e6c5218d4300d601c4522806d16ae2da451ec1811eb11d4e0358071042a29145ce806d16ae1bfc2a88b9b033e061438184e50e111bfe57087570ea61bfc27287408dff34d43ab4215842a0f9c57086ff147a32bc6fa4a3d87d601b45ac8b8d147a1c140c08b6a947b2dd41a1825f171e2e2237fc21507ce0fb41f5806d0dfe28f45c98ba316d63c9c5268d438a0a3d02526c06d16b21c0c5278708947b01b4035855116b62db40cf81810e0d1bfe6578ba9174a2e54264c557042e10c43144217805200641e0421580d629346b182150dfe143c525421580d601bc51e806d147229040688a3b1c0a292c2a88a491486110c0768f3507a213242678215147e085c0418089143e3c4c5234a3f80d601bc51e82a704be28fa10ac06b00de085451e421783ae350a10ac217042a17aa79acce30e8538160c184c50e05358e0358a4d00da067c6b185510a0a29247a08a429ac71354036806b14722b845c0c7410eae293e267861a802301b40358a3903ae01bc51e8071148a01842ec85c9147e293c5c080eb08a215f46b183d90022005434f4d638d7e1af433f8667001a059a570c53f15c115fe12d8a948af317fc6fa410b84be2b12084c2a700c21994790863f0afe15e4084810b0bd535360428d6295c309545708548974f10a45864b7584b62dd25c7c06f16fe0a9c073820f00da2d640668b6b1e4e075c3728d951b520c543258b8f1aae3674123857d174d1c563108714995f00a400c85ff078626a2651c0391a9930865e181811841324e5e48181184d0b4620b807100de01b403083e7007e31ac5e28c2319260ad407281d700f2192c32686531c8219643238caf05a210a41008099167d320e65886c187ce32aa236c6c100220f6212ac07100d611b412a8acd07ea3d0c6598c83171612d42834c8384aa01ac0368121033a3d5a5fdc13115731284283425588da01c403682551e6a2f6212ac46d1e760344066807104aa14ec5ce425588ea11b455c8f5b1e7a141c2508179019a01c401280ff1e6a30f412a81b5036e06cc5fd425580de01c4641803b026219d43288d951afa316c12a8ca297cf06f47024b1d963a2f9c0dd8b28963b06f40db8b1c9e7b0fd479e4f5b9e762ae41fa846d00e201b42878bd7173605f47acc6210e113cee06880cd15720fd47ab819b1e753d5e55c83f501a203342878f3b8a763cea7a7c181185d2c06038806d175e05f45b44af78c0a18ba570c4f709be1d0a55cc46d00d601c479a8af094e316a4055843e8c87083c790446d87c60fac1f4846d08ea3d3c2e380d1019a01bc036806b00c214e457f8ad31556))) (q (q (ReplayFast.packedGroup 6 0x2bbc2618b9c947f01040dd8130899b01b4035819f0e1100460358071000e01b452d801102f62a02008c01109aa32ba008c0110a0a01ac038898f099a28f62d28e72945706f470644cd80d601c40148019077e0c8c57142158082042606f8be680ef01ac038898f1be900460358071131e37d4035807115da01b452d8ccb150200442a284cd00eb186c3ab4011999609547298756800f01c40358215000e01d403b8109145600447aa8a44802301b40358f55147228ec265801102f2143a515c10900ea01ac37fc9891be9042603a810900e201ac37f8acd15960f8c56746ff821201d437f4a1f80e201ac4ebca7f150a0f8c54046ff8dfe001c0cd80770a1d22be1f18aa68dcb28cc1f18a2c8b972afc1f18ac480ef01d40848007042a01c403580770b962a0403586e514fd1d4e12f8a788dcb1d4c2ab86e508db11b4314475387c601ac54245cb80ee01d4796407780ee01d40848007042a01c403581db0ea626245668acb089e0f8c1c58acf115e172c3a38a2a8b9701ac030808301be172c336497b8696299a457c06b00e22b340368a570996113c36183d90afa172456a475380ea001c10a86e50a4237d412147478aae18a4312843517b111b6290846c8e7301b40358a590e670f8c52e46ff80d6290c52446e580d6009400c86010bfe25ec0cd815888db18943138df50abd0b46036806b12fa29641f18df514b901de03a810900e201bc0358aa315420f8c553806b00de260c6fa407580e201bc03a807707e20b4437f8c7e85a301d4003807108da1b9416885570e6627c431447338aae01c439989ab0c511cce0cd8c3c85a31b9403a800705a21ccc0388f5516d11cce03a807113e237d2168c0d10dca03042468077007e01d4003821500e2018407281db0e663c942e485d900f232dc168864b08a60ad437c86de8e67076c07280d101821234038806d00c23d545ab81810ea617245cf845300f2192c75e86df172e020c5d346e580ee0fc403a8007042a1484038806d19622e645ea819b03ca097c64f850f054e039c036807117aa033c0668c390abe0604372863b1b520c541b88cc28e4b060437bcd7f00f111b603b83f100ea1bdc23680710ba62e6237bc07707e2042403885d3190511b6003819b042a174c31285210abe143a1fbc289013501de03a8109000e08540388ca9172201dc7aa8521048718dc2af407780ea001c23484d507ed01d6084806d07ce090c610824300ee0fac1f38215089e0424037806d08da2f3c63c81e509961bdc12d825f00e911b612183e7021201b42368b5503022d9a236c00708da155c12181790e7237ca236c24302f2143c003424387d60f9c10a844f0212001c038806f00d6018412181e509961c946418c690b9217646568c910afa039c2368e048e4b0854003810907ce090c037872503362dec12f8f0517051c9610a800702120f9c121869789961c0a264c25f1931090e26a806d17862d540cd8f5880eb315464c820f00ea0f2c79041098052006408483c08483132c310874282131c940038109096a1cca0b5c06f00d62a9c0768a748213001c3a383a509aa0fec392821509921d1c08484cb03ca113c037825f02d60904219842d16fe2e245d08089071e01d2120c06f00c22c445838b09084e2c3c5828089030238120b5c44f082e04240f2825f099601bc030808301ba05ac213825b0d2e2ddc5b18b73048206046ca82431a9d1a5e06e8039010601bc03086970302381403c8b710c9a0a2432c809a8d2f01bc0308b610d2e2d7a120c06116c62e1c5b98181115e367c6ca416b93ae2e22084c41700da2d642198b031696076c084825f16a10426036806b1472037401c806f169e018434b825b169901d615380e700c2381433380750d7a04241ec8013048205aa4ebc0dd007201bc5bf80610d2e2dd23a6c64908f51d1e26483eb0e4a085420b844f0e8e01ac51f806d147207940688061147603b423d86cb1d7a1b7c52380831e26287a3a3c4c900d60fac10a854514751326392821500e213243a38b990e9a15145b4474d80e201ac522875300da2d5c0f2844501d2018401480190e9a19b436a83c1082e11ea3a9c06f00e22df4153825f17091d360688071010602245868f13172d1d1e5e980068993001c3a38af109911d1e10a874d0e8214b43a3474d800e085426a85250c421d32392c02900321c941e147278aae18a2392c007042a01c403684b517162d4c2658b6500da2d4c0358a41030206743814007842a1484037806d00d6324c0038c810e4a1c9c2278753158e2bec52f8aa901de0a9c26586f704b63c2c54b8d47041e091418a831715be2b8479d85588ea71c9c290806b07d213042ad8cb50e811c9e038806b0a4201b45768aef14b61504261855b0e811c96640852100e201b4393872507ea2f5426187430ab613dc3a0472580e21c94290806d19a632845eb8445054e096c3a9855b1876151437c8d588e4f3204037806d089e0fb41f58c8517ba329c12d81e50996039c7828c5d0dee01d41078f2107960422003c007147a32ca003c07100de001c37fc9d71be9001e038806d000e175e4da8df4800f324c6598071000e325c4f18f470633175c3144007996601c400381850e4d001e1538cb301ce08540f286ff0a42001c6d4831506323314261861d0e8533160388cc50aba3cee06780cd0c76) (ReplayFast.packedGroup 6 0xf246ad4247848e096c604424780de305401d8061041e085c216825f187e307c044838f1ab635f205bc20f010603746ca864b0cf2355c0338167079602dc12342ad8a0a0f9c1f582ad04be00a400c83c319310ab60bc850504b6039c01d80790c96355c33c80ff00de3d041f583e718f230c462a82a70dce083c1e88246847f0ab411f800702fa048426642ad847e00441f68620847f001c11f801102fe1314090806d00d6290a11fc00700220484036806b055a067c11f83cd0e0508fe156806b000e0484036819f0dda2a1c0378aa9008e00441d38315062e2b7c0eb806f00d62aa407f80d1019a018412f8ac7054e03ac05e869f0d22132c79b853b019e033429f823e874f1bb40eb806b01fe01842dc86a901d60e9a2ebc25f008d16e6037806b15520a9c1d3c25f158d0ab6035800702f62a1a023c00702423cbc02342458a0a1c0a023c24500d60e9c56780110886001c0368a5701fe01bc54e8121019e0334030819d14f61bb40eb80ed0df60ab433e8e390dd2059c56483150792011c05e8691047f37a410540478dda01ac0368a5701fe01bc54e8061054e08fc55d8641008e096454842ad80d601b452b81d700de2a74030868f0cce081c15982ad036e2b244bd8aae874f01ac12286fe852b010404180ff03ae291c06f865b0cae19f432086df047e0592135cf4701a203042198e730919091612280e501ce30642ec8071048a039462d4245800e00ec03c82450c9619e43268007007600441f6812100de01b40358061033a1bb41d38295184e2f246388cef0dd2075c07f8cb908920e3c13543a780d6001c090806d033a1bb432586790c9a00441f5803b00de01846128bc718de1ba40eb80ff02ce0f241e6826b84d618fa14ac06b000e0484036819d15e2193432c801107d600ec1f680d101823d1c393848d082e10cc1d382950a423c8a1d3cbad148e2c4a14ac06b000e0484036819d0dda192c33c801101fe0a5461482cd83ca132c0b34295800e03fc32586790c9a00ec008806f00c21b9c37481d70792132c1e6863f18e609ae11f86de848b00441f3806f18d20fac65586530c8e192c36d8d57019e01c403580270b9217646568c9108a215f415582cf1ace16e41408eb51919040e0608029003202bc1df81b50bad01de12d8310802301c403b8c230022097c60e4011800e01c40368077175e03fc0378c13184604840088b011afa0a9c325869b0cf238e46158103048a2ca458e834b1d42305a122c007002201dc0388c23020606d40368baf01fe0484580806f182635f432586791c72194c32382a701ce030400c80ad05020de4166410380e201b45d780ff02422c040378c131afa192c3268d490cb2039c01d81310942040c61c8245185e0eac1d380991652096c603806701121bcc2148c36848b01c40148019077e105c21980991651040e0388029003211a41f883c318b101de0038011007601c4037806d030e01dc13582950dee02dc0eb81d917762f545df83f107ea1bec6be8bcd17ae192c3268d571a923d0425081310026040c1228ec90eae141438446f78022001c0c380e5007601c4037806d0dee31fc5ea8c9f01fe35f4325864d0e4a19e46a4853f0dce04c466584a10a0e334a37bc011000e061c072803b0df61bda2ebc4a102610a56135801101ca001c01d807100da0a5437d825f0bae2f1237dc53f152d0a5603b807104be32c2135c0770022001c0c380e5018201c4037806d003206d40de81b70df631fc5ea8b4317ee075c05682810e1a0a541488c57191e365410782ad04d51c36036807117aa01bc63f8c9f0e1a35f46d4864b19861a6c1a58e9f191d26ee0fa82cc8df7001c0da801107e21bec066802503651c3603882a705660ab464a834b19151bee0db81b5030e039403880c100de01b40308019163a2fb45f88bab17e602bc0eb842d17ea097c044844117de35f41538d3e8baf075c392407780ee075c2eb468183a21bea2ebc06d00e2175a03bc011000e061c072803b01a2030403b848d082e1a043868df4936b362c6be470d824201c40368af1136a28044ce81d101fe06f45f383af0e191a0606880c1091a01c42198df50bfe28041f98507142101de0088007030e039401d80771bb21a3a03bc53f0022001c0c380e5040e001c0088077037a061c09085d300da01c458a899d00d615543148b470aae067c3408b4480ef06dc0da80cd0182009400c80af086606cc03b468189861c0a03bc07113762fcc3a383f317f10046038806b000e01b44c78a5b01fe00445228aef150205ec0eb81670cfa1a3c03b868115da29ac06f8a2e94d714fc035807100da296c0eb817b131e081c0de8a2f8e8e28ba340c53f00d601c40368a5b03ae03fc0bd81670cfa1a3c066802501da081c0da81b7036629aa03bc06b00e201b452d800700222a040eb80ff02f6059c33e868f00ee2bb40768a97040e06d40de8681145d2a5e2a282548d0301ac038806d14b6075c07f817b02ce1a0432380c1003202b41408ac1152e2aca560c06b00e201b452d81d701fe05ec0b3867b1aee01bc55182ad1d3d2a5e0608019015a0a04037807100d62a8c1488ac1054e03ac1674a47837a291a533c0c100320a4c0564213810e084c31f4a498082291e06f8098948b01ac038806d14b605fc26a81211487067c381401180d601c40368a5b0022)) (q (ReplayFast.packedGroup 6 0x75c06f80bb148d009605b802900320f042eb80248177196c32c867d0206059c05d83c90529009605b842d047e0ab4033806b0052006401280831466289437d86f9048314141e14025816e10b420b823f055a019c0238011000e0484066806b004a09045428a79144a110c077831903ba298c0e881b286330104035806f14ea0a9c0308d6505121b92120c0b7085a105c11f82ad00ce05e400380ff00220334037806b00c200940eb83191466289c51480ed0df60a9c1208207036a06cc511431983ae019c0bc800701fe0044037806b00c201040de80df149228ac32c86fb02062a9c1538ac4855b109c26640b780ce08fc0bc800701fe004406880c100de01ac03085d7016e0c642bc864103ae0c8c246841708520ab45508abf145a0a9c07581bd1492196408142ad81a203042468429082e075c07f806b00c20e2c02482ad017602d422881030cb2291c2e48a36855b0344060848d085201ac1e680d10182123420b81d700de01ac03081bd01be0a541568a9b05561724556432382f20c6432080ff0a7e154428286db0716012419181d700d6105c214857f016a113c5158a348aff01bc03580610afe2a6c14a8a288aff075c07f806f00d603ac5158a270afe28d236dc1d700de01ac5508abf15d60a9c07584cb089e1a7a320c06b12fe37d22bcc011047e019c05b83190bae011c0bc800701fe01bc03580610af21b6c224838f0c822a8453f8abf15ae0a9c0eb80eb1e95190607f806f00d60184024864114ea29f471c867b0c7e083c372c25b14e5190602480ff00de01ac0308641157a2a6c71c867b0c7e083c12d8a8e8c83075c02480ff01a20334037806b00c203ac3208a9f06ea0aa42e582410996082c555853f0a69190607581d701fe01ac03082a70cce1aa43208317041e096c54946db80de01ac0308a83154a2b0c56d81d701d60a9c18b86a908a2172457c4579802208fc03380b70632175c0bc800701fe01bc03580610af22a0c5528ae51586075c1c5804901d60a9c081868504262ad41a58a6d036e3aa22e5c1d701d61a7a2bcc011047e019c05b83190bae05e400380d1018215e42e58b5d0919172e2828df500d6189c4c6843d064515e622480ff00de01ac2bc85510e8e265c4bf8983130e15fe0f284cb01d60a9c34f45798af2141a21ac5ff0a0d0c662bf808900d6172c214843513220c622e5c0d1018201ac24686f30a0a1d1c37a83ab131915fe041806b079b25e46fa40b78022019c05b806b0bae172c1538047143e03ac0eb8179000e03fc03083cd15ce0e2c024857f0db609040818205042618fc0da81bd156e083c3728a6715291b6e0358087010a1bc455b8a6f0c7216e61a583848aff02dc15380eb00d60dd456e8f0d00d62b9c024838b03ae02dc07f8061020618fc107857e820719ec0818664879b004403380b700d6175c2e582a7143e03ac0eb8179000e03fc060806100320f8c22186fb0b720dd456b83cd040e06d40db8a6906962ac404381bd0e9a1b9420b80ae8b730a9c07581d700d60184105868f048219f404380851c722ac4534834b15ad0f360eb80ff00d601841208087010a2ac41a58a68855b03fc36f866f17f50906347868b0cfa1b7c081c3cd02cd02de037806b115e2a82033c01107ce040c1208067048e26fc6fa40678482040c00883e7000e00ec11f804702f201bc0338c111642096c26680dd17fa105c12f8d351819019e023825f0482040c11f80470022001c156806701ba039c5914067899a109c20b817900ce02da266c0d1018200a400c848d0a0a0efa05bc03b01fe018459180b704b63002033c03b01fe35f4153864b0ca6191c16784cd1656096c044838f00ce2c7a266c0ff1afa192c33c8e390c9a196401d8061016e026414281bb04b6300c5ff834b17c50ab6120801107ce001c01d804702f203fc0308b2701ba02dc12d8c048483040c00883e7000e05e411f804700c2090400782ad099a176412389e11be91336072803b1b5e0344060848d082e018400780ff019a0b3437383c9079a0a5429d85d916790ab60eb80e5007605e407f8029003214fc2a88505079609ac1df841714560ab4166825f167909ae0eb80ff04d619f43478207037a097c59d43cb81ca091c6d7826b859a3272123caf104d50906072810300220f9c003803b02f208fc07f806f048e15442828241055a0b344ec826b18f50ab60728dae848308fc2a8853f03ae001c07f801100de090459a8c7b037a354c1664241847e154429f81d709aa001c008806f005200641df84171456090459c424783ae039401d8247055a2bc46fa43a78106022459b42ad81a20304246841700de018459a85c90bb2020c5238c7d18ca195c22882ab0dbd091e06880c1091a01bc21989d51be9040e0088007007608fc0238179055a091c07283a7020601e41f5806f01fe0344066864b0cf20b3429a8c86820703941f383eb00760184007825b00f21324030800f07d600ec07f864b0c9a19e46a486e702060f24216825f194a313c0448066801f075c07280ff1afa0a9c325864f0cf2355c37383d1079a003a1d3c25b01fe0e9c07283eb01a203345988d950c9619e4166853b16910e9e072803b01fe06f403c864d1a922fea05bc083016d091e1f383eb007603fc038806f00c2316460a8247165a020c06e825b181202de10780b71b2a) (ReplayFast.packedGroup 6 0x236c69187f68e8f1d1c4a488a310be25ba3a3c9250e8e361c3ef49259b0e255248dc8451266361c4924845908a22be4a68973114a217e26d8ce0908b1d043a387539b0e1f823a3c4ed0e8704b425547419b0e256239cce4510891c9631b84850abd1c5e16e80b68e2b0894184471399c625ca386ce450b2224c43f685e71da91c2609683088e0f13b47324705800e1c5a381c4eb09da241a37fc4eb09da391448346fb89d613b448546f9840206fa371c12d0dc51bde1008c488deb04b410089a48de704b41008b648de304b41008b6c8ddb13ac27684d711ed1ba6270879085b30b6415046e79b4e1772372c85f1c8a2182371cb6d174615145d446dd8bd20c1236dce6511b51a5e26a86970a82151c75c84a716dd1a5e34b8ccf0a8630c234cc4eb09da214a34bc4a7174a150c5b5454f8402153a34ac0e91bcd1a0627d86208c83037c70545d783de05da2bfc0e11ac104ce02481328177037c05d457981063c3a2abc3ad1de914ee0728dd48a3f0a946dc406b811601aa023c5a3008d133e0808a3e87ef010c1fb44cd81c637ea264c4911da511d60208c9a88db125428f443781c638ba215c0ed0d31100e07586dc80eb110403a406f83d601ba1fdc1eb036500960798024879b010452343cb822a3c721e4c0dd0dc50cde177834e8647050c19b431983d60472168c5e50a390af623282c101b10ab62b48590852b0ec4211426b85ea0caa12ac60f0c5d04ce2538132848f0bbc1a8424582ea384c0d240b381ea02ca120c2831b9508fe2328dea843f016c0ad421787621caa109cf2b15a105ae74385730ace246a0b0c97712ca24644aa810b8a5a36f2035c06b01e23402084c0f11c790336027810d03220552060c0e3088e359205bc6390bb901d61c68419080501c610f82bc80df117429c406d8b4215ac205859680c318dc5c7404784f20a6a012c29100b202b200cc4dd09c613a449a401180a60202007c2e50bd5001e00c800f0022001c036802507da0f9c5e8806b07d62f741238b190242067c5d981bd030e1a02012c06d00d6048452f83e907ca297452c8f471976009453084c10e8601b40358a5f09fa290a012c06d00d625f42aa401980da01ac0078011003229441f380b71bea0fac0368bb0803301c4036800f008e0044003806f00ea00ec1f383eb030e02dc00c8417004a37d45de8b1704be291c4da8bc0804b00641f380b71bea061c07283eb00da0344066806f00c200945de842d04be2f6c5e0808908920a9c6be864b0dbe076c29c8bde803303440608029003212341e0802480eb01ac007806d00e2135403a8a5d0df62e3203ac06b00da25f46fa4071801e0044038807507ce02dc2ab8df2816f01b457889b280eb01c4036806b001e00444be87271e8e0b42038c4d500da01ac0078047002200a400c802500e2097c52a8075078210dc2d4825b1442294c144871480eb003c00880b7004901c6008800f004a13540368007024200a400c83eb17623c9c0728241001e004403683eb008e1c24038825f178101c6007806d00220fac0378bbd008e0a9c12d8bb719c21a52012c06d0e720f9c1f58bce801f0044038807502120f9c0128c59008e004408483e707d601d4012806f18f2001c0be8061001e1322012c025047e143c0128007021205f4376801107ce00ec03a823f01fe011c03780610a7e154408580e502c231ec00783cb04d50586003810902fa00440128696821701bc0308c351822079422784cb04be381460d410980ea009411f8007021205ec287850d0bfe287c03585570aa211b45444075821208fc26a8075074a001c0be83fa821300943838010817701045154075800e01d40bd8025047e1c2437d87050022135401480190786293c1224075804a08fc2878075002200a400c83c100d60fac5128437016f2bc473940758022110c1f58469004a001c02380cf00d6009c049804101c601d4541841b042e10ec2d485a104fe097c53c825b00d6018454c8a8d0e2501d60038011008e00940208075042e105c07183eb04be096c0358a7900de29d4049806114e60a840b040758052006421583c080cf0d7469940258022001c023823f00ce02dc01280bb088611a4037806b00ea05ac53a8aa50df60224084825f15350426035806f14ea075c0bc80ff0212059c34f867d05522a643478a9f040e06dc1a58a64821301ac03780d1019a132c5558d430a7501d605b823f1a8601d2081c6d508f501d60088007008e08fc03380b7004a02ec221817901fe01ac03a8a830112040c12a847503ca132c34f82a70ea5040e11f801109aa2e0203ac0070022011c11f8067016e009405d86fb0e82133c0088007008e08fc03380b7004a02ec26a86fb00e902ee0bc806b005200641e185050176040c0848af3150a03fc035810b0892022406880cd00d60a9c2e584cb0a6a2bf2084c179005200641e185050176040c07f80d1019a01ac1238a31144a0224224825f14520a9c2e584cb0a6a28d2081c06f00d62a9c1238a268177006401483c1082e0f0c25080ff00de01ac02080bb021229d205dc093003200a41e0841701a20334035806101762a145418449071e084c12f8a791d76040c0f2853b1511084e15382b514f21744545410380c202ec0208093010603fc03586a902060c5c32c821314fa026453b834b144502ee020808301fe)))) (q (q (ReplayFast.packedGroup 6 0x342372c3590c65084e109826707fa1b943eb82ad0c0a24ac4ff8923144e24c2491c6050c36138449149ff84ce3912495c60507fa1f34722861b09aa24ac4b5c4850c6e1562495c4db12910ab61fe82ad1c8a25d23ebc27112d6099c1fe89ff0fae391449547d78c0a1f5c13383fd1c8a39d44ad49ff87fa276672289648dcb084c05586e507fa2764492893f0c0a27fc4998a27890a18dc69e855893ff399c77781a70bd23b42492c493124a121431b8a710ab20e9426a84a893cf069c721492587fa279c30287cd124a186a4f3c49307fa3bbc4b949d984e225ac49689690c0a39d43eb895e938b089416d82a0936b18441ae8630935f0e9477e496b8156024422f841500520e4c538848901b206bc0e640d181a21052372c26707fa1b941fe826712d602ac72189a1834e07323ebc4850c6e1f5a4b5c8711c8a21ba4a8c637090a156426a84aa85a30b442c8494b85c6228a492c4db1299247e1ac835d1e3e22b2481c1e7022a06ca46ac5230a9520e6670883891971c4c38388c38f9a25a2452ca4d0c39217e73a885e9147069c1a848938402071243dc49309591f7e2d68cac8dcf1494293891e84271b9c10947d785b617723e5c4e109ee23823dcc86f10fa21ec29287b88def1bdc47e894912b61f5c4b546f78f9613ac37b852719aa33641f18cd08def250c3ef89510a4a1bda3e5c8f112061f2c29386f78b5a1bda423c52d1e511b9e22f84070902034416d86e6906f21c43e688768dcf0dac13a809107fa177431b86db087e02a437380368fc314b44a547d789b214b42d68cda8f7f361c4a347b98b5a2bda37fc8710f72211c43b88510a4a08045c98a888dcf0bf404982670dfe0d441ac86e31c8a1b9a371c6e312be25cc39cc6f512991bfe13381a7145e289a373c6e712de256c4a486f58a5a34ca373c9251b0e34cc29289428dc71d0469985251b691b6e21682a10bdb017c1e1421385b6084a2bfc83712e5084e10986db052628fc20a80210066056c1c9802906d609c4133809107fa1efc06c843f0dce224c2bf8e450bda24c44ad87ed12de23f4249812d09e212aa2f6c3fd04ce391420a80330042056c2f687d7125608042928b2f17d206ec5b745ed87fa099c722809104e2105401480d907420e7c37f86e306b20d1c1b785ed0de91b8e1a88f1f03e60b8c0af86e28aff099c386857f04ce1bfc3f0836f0e71224e459889312661fbc4b6897311fe04b41d784f1095d224e3f083590ea7348c3a948838a4a34ca41bc52512d11f861a885f11be91b9e51f83fd04ce1b9a3dfc48904ba03f237dc8c30fc11b9e52288368db70ff4688836b082a00a41c980330042056c10982a10852024413880a301b2090c0e98267082e1b9c1ac836f0df61b6c4418e450f7e24c44ad84930e8d1efe3df892b112621162928f288f7f09343df46db8db6228c499895f09262112451c8a31a461f62451c8a30f831fdc45287c0914704b41008d8716de14944a246fb91461bea452c69719c1228e1338a448df7218443887b9108e21dc34b86f38a4a1bc6100854a8dcf099c1a88f1f03e60b8c0af86e70df6220c72286f11262256c451849306ba1d1a378c6f10fae24ac52388928de3057c34b86e38de60d140cb86f10dc5220e386857f0d2e1ce23e6c4931ddd1ce6722888319c2235a37dc6db0df624cc4af88a509260d7442246fb8df622544968a470fb11bee0af86970df60d140cb89d90de21f3429387f3075e334236dc8bd11b6234427686da8dcf232c39c8e450dcd232e43887b9108e21dc5238838918704b40e248bb9c8a232446088c28fc31fa446087e0906f21c443b88c110d11efe3be87e70f7e1494690477d825a08045b78b6916ce2d8c5b08b6b088a01a41f182a70cc703bc33146f58bfa1bd43a384930fcd1d86100852518511bce37986e38fea1b8c3df46fb8de61fdc37187c08dcf21f441b86e386ba3b22109c2db042515fe37188bc8427105401981b303ce0d2c1a681a706d60a0437382a11486084c37d454f892226d2109ca3f082a0e4c13383fd0426391421f84690a9e24c4733892a8a9f153c721895a8a9f1c0c2a78a34842728fc20a80330042056c1c983a1073e084c2bf85ed8bda37d2371ce45117515fe2fe85070dd627144d08a07135e27fc4f38049037a0aa42bf421384ba096c0ce850f0dd6084c3bd87610dc61df237dca43034e0dac51f8415006600840ad839307fa10fc23486fb125a399c49946fb91661bec721895e8df71bec2a78a2c91671f1446888d5117a232c459812d0a4a0ebc5ca4a43947e069c13383fd148a290a523c52504020d746164a459c8a21bc43a88c110cd290e1fe88611c8621c251fc4850dc11b9e0d3836b04ce0ff404984290dce090c517ca2f1c8a28cc51b89311c8e1f5a51bce57146b390c3f34a33919e399c4644a318a5a2f2a517ca2b145e1f647238932945f395c516ce430fd128ae4688a299cce232a373c2670dce18dc513ca270dca391443785b910e9289e430887110ee16e62498ec486d709c4048863905ba289420a8029072616e41b58e61087e17c42448e1d06a10dae16e8a250122028c06c8e6106d617c41a84a258902117c05b4a23848a068a30fc6090c3d28861d78d1a943f0b5c15049d98fc2253437d86f093ab338c49f49b5825a39aa4d2cce312b125ee0968ee090bf) (q (ReplayFast.packedGroup 6 0x16cc10b8423084208b474d80e30cbd1fce1ac8d308fdb138442c47e78c220d746c247e589b613c447747df914e1e2441347dd90f2361c43547d984561c2205bc2e1016d1f5e75387d39dfe202a3e0c12d11491efe6a285ad1dfe213a3dec4db10c91ee611583028f6f185430e47a984563b32334c2e50cd11e261158d988a9f0ec47228423050e085a14ac3fd0a9e04b41fe8789123a025414a8423075624123c5c39f1e111e264068829076212b4248881a8a9f04b40da87890f16025421183b10a9d1e2e75389168f1304b44068829076212bc26d881a8efb20b42c5c5690b5a162a3b2c22b076215da3b0c2f506ce0d423a9c3b10e930254211474780ae02ba39ec4e10fa51cee3ed86050c361f4c27287c88e3735142d6893c8dff0b6c14d46fb9dc2229a1bdc20106aa0d3c0d383591c8e0dec04982c705391bde1d886f5825a1a02379c45508be1772340c6dd0959153e4bb89530a9e1fca14bc491043f0ec425441a98732116c207416d83663882033c72504260a5c1fe81a9058605b410f80670d0224a44988935112224842b386050dcf0b94371c4950bd51a0634086e70dc60d74460888c8dc70d74447468191721bdc292835906a6069c28d4067925a24fc49988bd00ce225210fc85b107a20c442e886300cf1494033416d842606a406a841507261bcc21f8093058600cc010815b07fa05b410f86e30d020d640f4835505c61bd424987470ace17ac3028611114d1bd63f289410a9e2582379c4290e1d1b8e161843f0d2e024c34083590f9a361c3df8ce111311a061618353034e1a0437186050c36395c36dc4db0fb91a0634b8e571c861ef467087ea843f084c16180d5082a00cc010815b043d0b0e17a836f069d087e14b821f06b2246c2f0849310be257a10fc29701aa10541c983fd069e0d4c2f881a70d0210fc4e2809314561bec10087c082db06a406a8415006600840ad839304260a5c1fe816d06b207a41b783550be21a0439d86970e361bcc3e68ce1106505b606a841507260a5c1fe834f06a617c417a81a70d0210fc049821f108621e441a886d10ca18141ae816c843f390c3db8e47108106a610982971a220ff420b86db06a60d541ac85f105ea0bf43408d9d06e2035c16a82c3082a0a6c14e8393044a087c049825b04ba06a437a89331d9a24c237ac6f51d9a24dc3ef88e48deb24b43ec88bd11d214941008c5b15a506a637a81a9115e3b3451f41a98dfe1a5c766873d146e188404287f512ca06a43be473d8f9a232237fc75311651bd637f86f51d9a21d237acecd0f711b6e1098297034e06cc17e834f06b21b6c3738929126a1bd449046e78e7a1b9c699473d9b0e249a37bc8b9110622fa371ce570fe11b6e1fe82131a2200cc20a848108be1b8c39e82db00660a6c36d82251d9a141c37b473d85b60a6c1128ecd14651cee43c886d0dea2192379c7bb0de621ca38dcd87107d0a5e31c82dd05360a745128297082a17c401983550e330d3c388c1e903651c3e16d829c8d0310a42ea829c855b02a414e42138d02084c13383fd0e1e1f5c156892b13fe1cea387c749124a1cf2340c2130e220214041826707fa1a04722873b1cae1c3a388c08501061c6c3888e570e791a06722871888db109c22a84b70936105208fc11f00521fa413a80ab07420dac0488cdf097a05142ff86291de6143a1d0c09119be12dc25c8393027a00da1b5c091072612d401b81b1039d047e2ff86290c6e09d404880290fd2337c08f4347840223520f9c60f02db14b4319411f84e209d4236836b0fd2099c08f816d005207cc01982fd082a0d4406a83710a1e04e46df41f387fa099c72284d504ea09c42ff8091006e143c1d08393080e12f40c98199033623140f983470bfa180c30d896f0fea25943b088d682db00a404883fd096e12e41c98037027239140b686810eca1fb44a4895b119e1ea429681f9188d1d963c488bb0f16080c10087648f131f9c4a188c90402149c62346818d0223f427e87a88d0313dc27d878882db25bc3fa8965120e235c3d78525040213e4623411f86d611b413a868109aa1cbc138827506d61fa401480910a1e23fc20a803701aa0bf409c8351023e05b41b848ff89aa09c42ff809107420e4c20384bd0326066446281f3068e39242fe48c581b236cc051848901f91fa601083bb01521e9620a8481087d1ce606a83708e5f1fdc46d89690de625ca340c0291a2202441fe84b70972109c1dd8393082a00dc06382fd027202041a883590e5e1fa434087a50e722314101876784021d9a462c8c1150e310c61d83eb11e91e9646888c111891a064af86810f491fa63fb88db12d225cc100878b8a4a311a397c7e90e5e23fc27d878a8fd3242c4b984df12b111b613a80290122291466f836b04ea099c2ff86290c6e29140d3802901220ff43f48e45128a043c01b839308da12da4a2c3fd1c8a069c25c846d89aa25144ad846d129125167328e6712c91fa62ff86290c6e069c1fe8945097a04844e28a290df21fa24a2c1a707fa10b44a289c5929a11b44af494594521fa41008e67128a27142938c0b04b630a23f4ce670fd1291600e8021148706cc06a8414947f338c4b7472f89ee13944a64007800e1cba51ac96912e623044ac4a2f8f9a21e2516c70712bd289e29688689247136c276894881a317a428e40298052) (ReplayFast.packedGroup 6 0x352435d40cf85de23bc01b88b9019e0dc419b490586aa3a0c1a848ff85960b2405e48f5922a1ffc4b08ce512e50b461ff82d091db1bb473248e9914e13ac44447ff92c2124c49a47ed8fda214c43c84eb10c51fb63ff86998d321fb23ffc84d09e221723f2c89109e2221a3e5c0c90ffd008e046802311851bb63f286ed0f9623a2471c8a3069d2316671800680331f9437688bb0f32006449347e591c61f9447648b9918a22e2471c921126a139447148ef811a00b415f48ed920213644a748e9924e137c47548cf8ec20d9c0d7832982e20ca2465cdf50871212e42584f709be21aa425c85309c2212a464c52d19d1210642084b6918b033c13f47718ee213a443248c386a20d4c04788a2917b02340478352917713ec27084f70f0922e64518037116706c415f48af915e13a427e88ee915f1e1c272879c914b208c6bc881c91470bec17e80369137226430d47a58f4a10f244cc6090c16226a446c1311a96081a441c3ff0f8121c636e851890df187c73284f711d9219e2b485ad1d2234ea12ac52704a91efe13387be90bf05140e8485b9146146242ac52d04a920c60d38ce48e2b048438a482199c62582406cce312291ffe06981f11a3d1fa667189348f8314947338eef034e17942f085910c66099c4064307860e0a3c0498ed88e2304840e5446d812a224a209c3591e3d0e86144830886d7182430e429580aa02b2014c29500510d5e2928632805300a41fe8ce3146905b67328880823f20bc068c7891159019e27084f711e900a614a80d119c600a4439885710f214946de886a805303442098393073e008401a802900ce047c42083a0823f0344208845f08aa047c38b84130066035406b8ce307fa05b41338e4513b224644b788210a4a1ffa161c22b0f81047e0688ce307fa217c0b040d199c6034443c887307fa230443540d180ce16940148091023e03443f482c30e22337a161c11f01a202ac2d280670fd200a4161836b14e10b0e0338cef108211b2068c06719c603441ab82c28efb22841ae88cc86af17ec24783fd06ae0c0472242c399c60ff416143578a3a0d5a068c83f07fa03442c585670df61f7c41887c104561c3e401884510011bee45087891045162e4b2896f11ae211445440d187fa0bd416185671c8a099c3be83550456069c3e080d106af162c4b342c38b1625d208fc0670b4a338c1fe885510ce047c1ab870f097a0484161885b0df614947778e670bc2069c406863290cf0ff442fc7a90ef9216e77088a090b314b4292894e90ab338c1fe896512de23044aa484f80e20d3a161c2f50586043c1aa4843814e0eec21f42bf86aa0d4415f827e908312f40a2850e907f17fc41ec5a51cc120de0b1822b176920ce2378548906317a4777436b86d61c4613a86f286af17ec24e83570e220d52414c5e90f81206e40d835286d70dac1d0482182da206e1338590901b0d641a943578bf6126c24e8a4306ad1ffe2f28ce88fc308041be470f8b4a10b438747d78bf20d3a3e0c3070f8215d23e9c1211dc11f061d2812109791d9617a836d069d1d4e1128ecc8e1b069c734406780ce1c344ea471b86ba0dda38bc5a70e2d1c36386806719c60ff438d472f86e20d3a386c06719c624e232fc495124d18ae670822b0ffd08b62498491128d019e03385a508221154121822c88470ec47a8422d80ce16942d383fd045a108c41b87cd104a244c3b2896c8947159c00787fc80cf0a540334423945a25a2033c06707fa232a210c4eb0841019e03382958486115414a4421875e12a2116c3fd08420ff4383822d0926162c3f085168603069c1338354845b162c4ae42138b5a183431740b7875613ac7a8406780ce0ff405b8213092608b438685671a8a391413385171c8618ac211422d892618141808567114a08b4732430192463992109c3fd0426208c3d4870c842718141098567114a3994251822d8bd6129c180872a84271c1c4ad40b7816e28bc24986050f9a21d42b385910bd6099c171865e816f21b4383887280cf02dc109806705020ff4671872f12de08b448a472f85021cbc3e6822d12211cbe4b28ecb1231084e033821310fa215c439887909261a6410f42138e0e21d442a886d09261ef410f406780ce084c379c2db1dd91a5e01a827e852b121420840b7816e1a5c379812d07fa0a54417897712d21d4c24988c3123a25444b94295825a0ff414a872f090a1f5c3e0472f8fa61cbc3ebcea710421f3441247d38f821cbe72f86371cd91bce1fe88710926289c28b4697836a019c20980330822035422a845f0e2e02dc010815b03660e4c67186970c6e1bcc16388db123e0dda34bc72f0d2e25ca3e0c9630f9a25b2256c3b109591efe0d383528b1f09fc1a744218b1625c43e68966816f163c0da80b700ce108409687bf0c6e12142ac84d50f821ea43e947c19d8225923dfc12d0fae0ff4386c96f0f9a25922c7c7c108410b0e17a8355058606ca05bc4110826035c22a845f006a00cc2c7827f016e035406b81b502d9163e20980330822117c22a80d501ae10840da83fd0e2e05b41338ce30e1a1bcc1638e451232235c4b2858f092633a431683768e1b0ff431b8e45036a24644b28ecb0e1910861fe87bf0841197e4f38354884717ac0d382e306a905b60d9816c884321bc24985170a5a219a0b6c16d06a508b61d88d451c8a))) (q (q (ReplayFast.packedGroup 6 0x9ac4a4428f80ce03444b78e531291034603380d112ee0a3c2708952851f0344033895300ce0344729897681a30344033861f1cca13dc47840d180ce0344147896511060b0e41f8918851f019c46b828f05ea22a4308835d06ae2592147c06712ca14943838954819f1f4c4544067819e0b8c1778067051e21dc3dc8824851f019c06785fb051e0c1c21f84d5097212dc0a283a509460b0c3b584fd1011128e14780cf0bf610fc26a84b9028a0c1c03382ef0ee110fe1838067019e0bd444d430780ce033c17788790bf60a3c41382e3060d0a3e147863501a2019c06782f5087e204c3fe881f0c16124c251443f944a2242147c0d10ace019c06782f505de0b8c41a885d0c16360c4364067819e17ec1478515087e135425c814500ce1ecc27c890a887f033c147843f0bd60bd4171862b06051a662c3882e8bd710fc147882f0a2a033c2fd8586887f0a3c06782ef087e220228ac28f019e0bd417780d10c6a13b443088950f12205221fc2f510710b0e115872a851f10fc1478567019e0bd417185fb0a2a0b0c3c9870e8a2b0a3c06782ef1096399221fc43f051e033c17a87a90bd61c3a21fc28f019e0bbc34c8e64860f159c161428f851e159c06782f5060e200440e86170dce208a183c28f01a2159c06782e30bf60b0a147c0cf05de10fc43940cf851e033c4af894d04d714b438340cf84d60a3c30280cf10321e5430d40cf84d6033c18385151cc91e56272880884d70a3c4b080cf0fbe033c1478307104e08ac42c894f0c1e1dec3ca833b0dca09aa3cac859129e1d5c198c8b3069e0d4403881af06611dee2f9852e8eaf183c3724707892a07cc1ac885a8c6b1884068430791da0342067c28f019e0c1c31a886509ca2132067c707029e0c3c19e83070e0e053c18786050622344c0d788b30c36135425c849b019d1c1e147870710ba0c1c3de86348e0f245c183828f0c6a27fc49084e90f2918d6732830686670ee425e4307851e21e414780d1029e0c44187875711de0cca147c3070e0e0a3c31a85250ef61e4e27b84e1100d1dee302822b0c660d641a8877586061d660d387538bd2146228ac4d504560c2439581210a291d0636a86928e1f394c67087fa851f1c1c147884a8e0f399418346e9867239da31ac86f060d17ae27084ed1021161e115852f86120c0c09085e7067f254425e4307867e0344147843f0a4a1efc1338307034e229428c852b8456123c2f28828860f0d441ac81f30c6620742f183068a2b0e9425f443f910221ac2b389c4867f25a44a385270426259a147c07701a21c1c14740cf846208e419a80ce80ef053c03b4333868208e41188cdf0a1e12e218dc231047200da147c0d1051e0cfc199831b0f2e33ac44a431b851e1d4c687428f81a20a3c19186e91cc90a3e73284fb0ef61dd41ae860506ae1e4a068c0d112de24e44bb89650f8218d42c3851512a903460688827051e21e41158ecd12e50b2e1a18e6281a3034441788230ace1f0428a881c81a328d414782cb05c60bd40688a2d0b72069c24985670bd61f0431a86110b120c1c41d42cb946a0b2c4b485b9034e0d441ac8740859728d414782cb034e16e4175c7a910e50b2e147835504ce0d441ac8d87128e149431985e3060e1f72147c2ef0c020a3c1658e4b1a26069c41e88f485970a3c4b98567104e0bbc51a88d312c21ffc43382cb114e14a4112872b075e2402174c5a5087d0b2e3ac861106ba3ca44da85eb0a5e0ddc0f983790a6216cc17482eb05963c8418d869f02f6060c255433385de0cfc4598332851f28d414782ef0a56392c4678d128a5728d414782ef0a560bbc19f87a70242279a295c33d061d0a3e51a828f05de1c3c51385b9034e14aa513c3230f4e13bc1018a3f0a951c3e466870f119f069c2dc470f85de14ae6898529866a3422147c28f0e1e208a147ca35051e22b445085670f82145444f428f85de0a3c46d835d144d0a3e0da8a43048e0cdc0d382670c22291c1ae8e450c66233c2dc80890a5614a4112874b136a0a3c145872b042e16cc5224a478b722332522c0e1008a35c2521c3590ea6233a51fc527128d233e17783110242050c30888cf06f218cc1018a378a4a1e9a467c7811db62332199ce8d066601c44674a35926a24fc2b3892f0f821454493493392662552519cce9123128be350847681a303444404a2d8df621ca515c789111528a63628656944f236c1bc8203122e1eca447c23906211dd648b87748ef7245c3bd4793911e338427d89170f252896115872b094e0c22388c1a70e2127fe27a84db0f390a5e14b89108dd313ec37449e79d163b6c4a349d9834e213e24a852d0a3109ae17a884f04d522ce01888b291231e2444849d585ca368a4e2c4950a2a3bba4b6c5210c65258e74a817300620bf415f494b89ae0a5a28ac60f1b0e35e428a83591295153e1ff854e8f7f14941a7835506b2069c31985e18bc2146231ac5251d1e149431a85b90b1a0d643df495d82520c224a8c3a50ae90c1e11583068f371494293879a928b2934319422184420afa0a0c141014e073a4a1c22b12830c0c2f38572926f159c2c6449f806a127a499c1a71af124b627583af1ea124ae115821692530b9424a8da2924b0e741ed407780ee0c3a48fc0d50919246e1fe8d38922f0d04742433f867e3a12489c45d082122e622a84108d77) (ReplayFast.packedGroup 6 0x9c00f88e2946b141425f488d81fe075c44647a3809a1e8a515c0571cfd06ee51a81bb145528fe2428438946b06f45154a3183b203b43364a2d88ae0f822f0c5250bc218ba515cb25036e2c6a0ddc1bb17c9289e799818d03022f221e7c069079e1b7a512c039012d27fe083816693cf117478849c58aa207bc25c849d02e10e1631d838492c7131427f495f807201ea0bac1ef02e9256e35b866092a703b46fc47ff822a1ffa4a6c01d010125261f48e189263189414d42659e2e0992495c5a70535248e1a18e769243017c11e47d588ba103236dc6db0fa921de2b388770ae5247e16e8639070923d62898bea91df09ec138806691db071c0d946ab81de0b3c23c86d50d5523a60f284c30fc9230e2278f189177110c2628f18916711241c783d28a77150c0ed853a915f04541fd4671807619c2452c38b07ca129c1d9489d81f21544395489b81ea115421480af09a70084206449781fe125c269489587fa165a448c593081d0c7e1ac831e910f31ac441c4cb18e521de49b822504ce0a6a19bc279066d21d643782790fad21be2d18e5490cb05ec432486d815638ea433c63b0abd01ae0f8806a87ef03841fb447581be11d2354c0650d5121960eb87e490c30fc401f807a87430e841be485d80ba345c0aa485b8bfe14344fa484d809e0202425c05d077d211e20c8c42907322b41b5889c906f141425c40cb8a0a1572064c08b012210f2011c08d011e03240658e2100451e8e07880b08f231e4427e88e08b8718142e146998f461a6209ec13d006d20d608981ce905f01740ac4829806e06c44614135826a36fa412c5bd0b31207e7958a7b1e62290240cc08d011e0d523fdc0910ff520560f88350902306c409d81ce900f030c48f47ff83ce05c2266c04509991ff6177830e82df079c08a816e8c57251c31589588ff70e4c01b47df8fbe2db4525818116b51f9607f81668fbf1f7452f818717651f760bd817d150d1f4e2c4826c8f9721644a3852712c11e8e3f284f70f451a5e3198d210d2d128e06184a28b87183c2e147c1838e06923dfc6111ce104f609e87bd8362072a3d1c885110e13b4444479d807601ea3cdc5d703391e5e45d88ae82330cb408c85fc8f2704ec01b477b901213b4402475785e20bcc01b42f785ee1d5a3b5c0591bad13ae405882709d6205a3abc2f9006d1cae22c848c8e4311bc212470599be00dc09e84b88dcf02ac21d46e182860c4a34cc8e9112d1a5e30688aa8cbf1e6c3d1852d0f3918d630c85fc8bd7233429288d28223044408985fc89c31814270454f8d361a2a26ec5a319e50a5e00384d50a5e019a08fc297023e13cc26e88f68a5f18dc28ac4850ac10da621d86e1080e340a1a2c4f109fa1e4214bc9270f32139c475411f8f1a13643d040079cca019c003863b0a9e001c08f8369107e0d140338505052d11fe5e78a5907d62f3214bc51508fe0a5c3dc85e905ca227c464888a852f207440082970ed911fe488882308fe23ea28ac969115a256414b87b286d3019c08f85ff000e18ec31a83690a9e14521b4c0671d8618ec2b0855d0906122c2ea85eb070a0da438280d88a2b019c08f86350a0a21ac3b9883b10e60a5e30b8296800f1884003443f84ce1e5a003c007068b019c31b855d0ac217ac198c4830a7909ae1158309060604842f38951097d001e31a811f0bfe019c28286371c460d1417a8515087e09ac003877b0661001e08f85ff00ce18dc711834505ea14bc0e5836d06b214540d781a7000e1c1c0e8865f0486016429084bd091e1a5c6728757121d1a5e69389468a5f0d1417a811f0bfe019c31b8e230c6a12c428a852f087d170e3068956887f21ac439852d10d621cc6de8856868b019c08f85ff0c6e388c31a87bf0bf61f041a284bd074a1ef421f81a70b861cac34c45c3845620744278822887f0d4c34b81ce868b1f043df82fb0c6a047c0338505068a258c00385ff0c6e18a4711814d047a1b9c3de8ec3087e06bc1a687210b8608ac3c988228e4314f422e84610ed5170e01482430b861c823e0c7bf023e019c2ff86371c461e541a48ef68f7f18d43de826b1d9a14523dec84910d620ec4238872887f073421f8d1e8f2f0ff42c84795818a030c1b84793903a2004518876c8a5f14bc135c22b103a09ac4114771844a1caa3b5c5f90bf6053425a83a311451a5e02c8ebf0782031434b469588321a52390cc4d18a61624628470f87220f7a383c48309161c82373c82f110222b44ac88370f65197e0e88e7f0162128c121463580ee047a315c3ff121d01de1778076852f14b414b461f8c76153e1b38f06867b0cf4731411f8c42047a243c31b06190a5e24a8d1c823f047c14b44238762121a08fc0670be218dc71182f505de108c2a7811f0ace18ac249861f0cd22002315c8231256244230fcf51076228aa2a7c85711021fe42a78872887f03140584423902e10fc43142eb8d4211ea14bc2eb0c3e0a5c211826b121d187e493826b125d17ae0d787ca85d70bac28ac95904d625a2175c0670c6e169476382eb10d61ea440e42eb84d60bac41144e18c1e184444f44a3818e14f2243c3af11bd11fe11583ad0e5510fe3c48896852f0a5c4a343078ace003a147c4930cbd0346243847f01b1019e14784d500ce03444b783070bf60b8c1778875060a048449184b912610c1e03380d112b6)) (q (ReplayFast.packedGroup 6 0x2a562fe8487918a374209bc137118a121a41acaed15290e7e2d18628872b09d40558835072a0e7c71d4835918a20a401b834b10692cc61dc84b68f2723140a58792965f0f9c63c4b2d8c761582595c38b07652ca631d838688e711cc6aa4b27878a019a592c3e718712c8e0a784bc964316b449b4b1f88860f4a58ec2351cb52c6e0558ad09633076c10349ff8bfe044425989fe962f04246e48d6a962b2594292896e8d430e4406383da87af11441eb409b8882106c23b86a101352c4e03484511ad12c46223847c961f2b1422f886e8917122c2ee42778b4615b413b8598912309e46e3480988be224215ec08f0579078604281e089e313c427688088cc7111c3314b0d9146241203cc03b01ca061c03c4aed8f2e2404271878c95cf18942b04ae3866a34b2554c5fb0936127418d8e5a952b1e5c3d088f709f2253a3d2c0ab0b521e92546c60d06ad29be1ac8d229473024c537497187ee357c6b642b381c60aca468c18314712296019802102b51eae3d5868e8fdf017c6e1422f845e08dc01b47ab8cfa0772159c41b08823592093c2b3114a049c092886285671e643b4812d0ee5084e4b8821312e50abe15982af18c11d9e3b388d10fde07e43d54117822e05da0a3c495028d13462ff8e22828f14b426841398272051c01b45e583aa179253dc0ed151929de2248f52819718ec0654a4f88862aa251fc1991099257e2d28a3e925703744af48e985ba24aa0bfc17f11d1230e26088c2804700bc01147dd81ea293a34bcd330d2d0d160bf87dc8047006c011411f868a047a512cd050a6e10ea4ffc05b1a51179606f85e483bb07744ff46c38d86195403c491b850a28920f1c06503c619aa470c059072610b41e040e181c23112440c1e91d491f160708e97012d1e0e3c18a9507da0fa41f28ae68f071e0c3e283f307de2bb23e2ccc707ea2b8a3c1c78319911dfe7a28cb08ecf1d9c0fd82030f891d9e3b3877e90d3152448d8516869b169c72842ad8b520d3415688a290a3141472c47859a0a3722272c5ff1ce505b60b688691102139442845818aca16023c1ca7b19a513d602f8a77047913a61de83c300b210ea26dc08300c60374651434589b613941a244db89b613a427a88e089b71e0c26d8784961701745cd418f82c6063a111c27d04452c266078bb903022a721b8c1e906e1256e02283b312b602622e7c1d7040d17162e785c50c512c1e0c48dec956b113455a4b05803e00c40aa4b0380ba382205ac4ff0dae1b6435c868f07a602e405a82068f23113c2a184c107a61e4427f49538312254c6a58dec8ce304043384b0188963aba57ec1cd00aa072a57ccda71b620d3a57bc10f03652bce02a80ae831f04940c743df873a0f7a578c63707891a2602280df03721a240d646e186821b82577c5a304f20a7a11dc14b04752bae0a58e7a95cb16f470a4ae18eae0c4256fc3bb09792b6e0fc837895a708d42944ad18b520a8211dc23b1cf52b36019802102a52b2622a842908210e063128380870718ec1c14a7b952a0fc45774a27944e29ea563c67302611dc615083a50ee12b162d182790b392b0e11d815106212b0601b8cdf06652afe2d085a900cd2af63128439087a03d405646e78b521b9a476c10f11d92ace0758ab2957707a40e44ab781da38c255ac38d1d5517062e385c085070a94141407d87d601f2559c2ab0ccd2ac61a5837e955f110c1f18de4955b0e442314a9f83b62a7a0c6c0e5031a01ea3e9c2b10fa52aae36a847695530f8c70b417783da05da552c38d08092a7e2228cf69537076415486de95330e746764a97873233b22dfcda11d3901f6074807c859f0b0422f85930b7d0a0e14182ce952b2a5457483eb19992a561f183e715f5299e2d382db14cd06ee0dd8b0a94f7309c53d818517592a4e0c2818b031a2d2a548c8bf0f8e04b44244a8f832e2622546c4430a8e0fa423e4a6194c22862545c05502b52a2602c85ff1d0100b6016829e950f1a8423c4a4980b2292253ec393078529e600a83d283570d540f4834e820f041c32b8683035529de01a83c294eb053c76f4a7387fe3912016c01b005a0b6c11e4a6f844a0a62536c08f011a387a2f2c1b9040d123e047808d1cf90cfe24785e5067d29ae14882b906aa07a406c4a6984f2011c14f80f3015d299e11a829a8793362c1e44a5d94ba218a532c3eb1399298e204859694c30fac5084a5d8762215a493c0e901ce27923cfc5e706051e4635c86d686630cc43c884a7124e04a43d0879f1df215c252ccd9f1165249e300886b0c0213d43b74791866217fc3c8892693d70ad415389ea94af096c4c44a5588660ef2529c6b90d5d293e2198e3e9497338c4a7486181d22182198c2cb066120962f7862710490cc652784d511ca17c41a88ce30c4618044358a4b035e15741988560949f293c79a84d511ca294c2f8862306da1c1c2b04a4f89aa23945278a538c4607c42ae4a4f89aa04840cf85f11d2a2412526ca4d140227bc1f68263131929361f283f313e2098c4c74a4b8bfe249c09687e2833f067c13181a091fb1fc4096893491cb17fc376470391fa1c0c4724a498bfe370a523c77304561eba452c7db02521eea195c049114905c608783fa82330cac19681ed023205c2522c27506a9290e0738d94902b07ac40a42098a8a0822520c375055235ca013c035005a) (ReplayFast.packedGroup 6 0x9346848177049a0524283416b8c6218bc3be85eb0a4a26d4453413782d60bbc300848f049a0e7409b416b849a18140a483bd1a1208943fe860104ba13ec6fa878315e2338c0b5890689f70ef409084d51bea13ea302c48f049a04dc17781490ffa3424112860104ba18141cec6190739181609086c1077a141c30287828d83197c31a86990e063b8c59a465f91ce23ac3db888489f713ec36086359cca241c21184ae89f70ef436084fa8c0b201c51144fb91d63384442417784ba05da1d5c4fb075624e227ec60115e10eae1d583af123113ee1d683af121912ae0fd81f911a50dc6243863486271eb41008780849b0dc4189824d01f2128c121437186e209343008d6286e314343fe84b5049a0cf43008637078a37d42af8e070cbd0c3e30284fd0c350936247824d061e0dc417784fa86e30cf41878ce305de34243fe8d1306e2048425581a7018a1dfc2878a270ed21eb437c87808cbf338c3608909116a222448585ad1369093611a824c861f2a142848d0904720bbc1878155021e29c419e80190a66241406180510cbd2a16684823904621d5c2b58b4b0c020bbc31a493b87722a14728457783662412255c16f1bc20d42116c22d095505ae766857702d63a1c1d8893a82ef05dc17783511d2a068a56ec40b1c512b6622e859a8d2f0d6434b431380a20204027831295af2d0c033485d896a2172567cad7159e0f9c1f88cc295af330456b83eb197d237620c88dc94bf2f747568a5e862317ec24d813f06212b3e56c83e315b9253e30c8da08e672c3454e447f88fe2b3c39948358f4214b43d347338e66296a3cbc79710691d5e3ab8ade8f2f1e5c4a74b118c720f12586cc6b07d631ba582c5990b3602442434b0380ba0f0a553c29306a90a1e6258b33050e31821d1ceb307452a865818aa0954700cc010815495432a9c55083e315452c0e58183f107d631da581cb2f18fd2bd6072820a959f0fc41f38bd49537255429689648eff0144040815106251b063bf8a9b0d822b3a4a7c94f09f2137c3d0494f8f5a139c4a74adf827e0c3a565c8f70f9e23ac772878c956f1e844a781fb0fc52a6e7a183e3159529c6186830f00b633e2534cebf1cfe128c2ad4819828a29c2239c3a508490ea61d48472805b169c047808b005a0a7217dc82914d200da09cc145103204e417d827514eb0d540d58af694e307440528e7910a214147804a6b9a0600a2534c1b1160a2c323fdca710ff61b9a4a4c51113e9093616d85a70499246e076879a84cb29d4591424d85360a84126826491c7381c2af42f18bf60bc209bc2ef026d050e1918142839f053c0e7448b8c6e122a409c0ef1621051e30781468ef7037448d44f181da13c2104c0ed04110c9631d8af485d312141744117864a045a199c49b0665198e155866283bf022c535410783be041a338c03d1b19062e0c586708e7b03ac54d46db83b62ada27bc5a314d113c622189488413076c10444eb89e213aa21fc8bd11c50a7e14f843f10d913c63bd84f109ee204a276c6db09da1cf255ec1b1063522662d384e4911f16a416cc0a305b11cbe0d5872e8eef1804581888f1c11038604180e085e30bc409f8adf0ead182e26a8561003113ee55e8d08893b188430e86090c16226427d877682e705cc6e7849d097105de0d18b5b02ed04de1a081370ff92d7e18c85fc96bb0b5c5154b5b834a04340d141118c3204425acc1e91b39197e513865e964f2d6411c8231164d2d66186831302961d5a593c7930eae0c3a1b8c2ef1a122b9c1b88d1295cf0bbc6848e4d069d27fe17889fe906320c41aa47478e8e0a6a370c5050a5d0bce5938ae682870d04300891702860bcc3704b5780ae016c0e8436786ce0dfa32fc65f19791d1e3a3829c8913122424080d8964f1dac0e84afb85b609e477646e986ce1ba257ac5050ac112f602784bc95d30db41b780d8827f054409f4ac1958212e425b83b902712b0624d8b4b02720eec25f4a7d83e2036209fc13f006d0cb6086832c80bf121458d86e714e2017c53e4abd8472344c3fe8aa9821e0552542c40b157928ae1a18b28911b07e4775479b82f62232179c2f30f3525b6308896c923f0d6448f479b83a2018451e8a2b0f461e6c1214a7594ea2aa2478c14f14ea23c24b6c96d0ab92a0e05581cc94ff0d5c48048f1955212e2423c34d0bfe2c9a271c78910a5063e0fd84e3031d0616483836b11e1060e423818503062a0c53f84191509211e423818115d22bec20c8af4908f30cc4238c40839f02ac0e781b11dbe08ec73d823315812d560a787fc90830ee44204b0583d2072a4ffcb050621231646289fe857b231415e4aa9918a2aa2117c8c5045d04e64628138961b23145864881918a2202156c8c505592b864628ae095cb23145724b53918a35722dfc8c50b7d2b064628ac094d7231453548e3918a238a414c8c5105104f6462813c8ff723143fd4705918a1c123abc8c50ead034646280d08e0f231438342f7918a0bda18dc8c50635228e46288a296a323147524b4f918a386a5a6c8c51b75036646280d8806f231401b4b4b918a337a5a4c06115e2001a5a3c48710dd2d161a1850c968718041e24b3d8a1a158259dc60114792ce61fe895e90d33d441d28868966f0b5c58d4b359d0e242214fc5a901560a7a24fc031093d1f5e13c87d715892bb64758423120d))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2017c5d50875009e13a80268037006c01783c3019101b61dc806d08160e8a19ac5a110860c34191c5a10772102c21c407f9b3601fa087c0ab1cf20734087882e863701b4751827d006d0c5e2d085391b02298a11cc23914210c36186882886270e0c12f838483bf09e40238aef057e022c05488a3087e12940ef430b85c60894185424b84f20afc43a8e4f06a61714125431184f21cba186c27d087d0c2e72787f3008d0bee1ac835685a717fc6ee42bf8ad62b7215ac49b16610ab60768a9e84cb023c1ca424b811a0ab2124c1d50d11077e07981de84730f9c503423584f213dc00e8021046a17e438c8e6e846b2b14587840c846717fc26e413b806604ec57042318c72211a116c2ab0e99026e071809a82fb05f45d742238b562252110c7a30349071e3828037096a1ef20b5c27d027905761e88b3e82a30f24713414f921a025440b40b3816615820a5c7a707fe1e3a0a4cd0508c6166a09fcac3061a08cc3ab413792de1fd410088d682231fc43ed84d70fc503565a58836814324d41d8891480ef035419a8d2d15a60bbc24780770c022cec2d281111c462c9c033806d081616ec2e6843b038e02840b5411181aa0cd45698529046234b4177859500ee0354294833516762b4c1188d2d027e1bb467185330f96141c65e40d3803e02b203bc14f026e338c177815d1a1204443fe813b024208c448b8b550c0201dc03380d302a208841b68707169218dc30540778222053c671807709fa04dc1918ae30a5204841128019045a24f4743893880ef01dc088c2ef029e1ff4684823102ba1654671860102220ef40c18af10a66141c376814a8223338c0a782ef02ba0cf43fe8121029204440a7860105de3424118815d0ffa2bc42ca42038c1e0f442c0418387562bb2088c7cb0a66080c28787970306044462342219272255476b87ae84071e043b6878f0ed211b43d6418390061f1c45b830b1e0501f601e807c82df2b942cc416b95d20d420b0c4850a0d05461768d090462034c573824b0651053e19a80d4828712147a6413f891e054409f85a11275044610181f90fe1035e255830b04061fc206ac13701ae092419e8ce3022208d416d8b1b0c02018417785a7054239ec0e38161120a03542088341163a299c133816f003214441de8f17100e050c59089091dfe24f20a1c7b3121624740c18a5e8223035c11a8e7b0b4e0b6c15080550492044459d80af1e2a122a088c0d7046a39ec2d382db0542015419e82ef02223bc40a180af018615da0a1c0d7044608d473d848f022204fc1dc833d026e0d041248ce314ce099c2d382db0542180478b8df51b920ff468882d30b15044606b82351cf6169c16d82a100aa088c12481370682180455181550ade044206bc0d705de18040a18067167605ac0a78265129e0c6a0b5c0d70c02050c033833d026e05ac5a48341023d05ae671897712ea22a42c785ad0c2a18c20a1c0d7067a0bbc24786010b3e39cc0a18e5b029e0994478823104720bec1cb8da10726135430185970b56186c0b541438c02167c7398137068200640a1414b8f9633420a1ce6501ae050c19e814b0b560e741108423095e048473d822502ed08864ba858f1a75050e0a1833d05de16f439785930c02167c71185cd087218643bb414b81ae04dc12d86010b3e0bbc2478e7b15d604ec0a5848709f5050e247806d029639ec55e81ca81af0cf4110814305de2be406a80d7006215da0a1c1370286088412d833d05de16f4397827d091e180473d8ef1062205441b8414382862cec09b833d0682096c73d8121023e399415a85eb0846181215ac7af11ae1fd42c78ada828704dc1a085110442096c13185c91cf62a8c0a184630f0612745654221867a04dc1a082ef02de180412d825104c639ec1ef82b50c6e0afc27285d30ac212c42e384b50c320884121852109c218d4671834b0c5e197c550847f159e0c5c2fe83128cbf242c2d689088c6b1a5c1a742bf8c6e39ec1778601154627fc15f856f1bea18642868b5f0ab10b4e1698e450ecd17f62d688aa856b0cf409b834104b6094413183df19c639ec1778595003e00c401a857701aa105415a4595857e034c57b43df8c022bc430082ef0c320f7c28787971cf6123c53a827d0b2a17f4778815106222a522fec121028637d43c186350cbd16561778e7b14ea09f42cf8619091e1804036813f028633fc2fe859511950c2e3c084ab0f8d0b4e16988b51dd62222169c9d718b20fc459240d381a609fc0d542b58a1e1e5c0b785770a661f2c0618c8919ae336c6238c5f17c2020415a8089089a356457f42999216237c1ff88fa844709d411a8e7b05de0cf43978355018a0b4c6e68299038e2bca0a5c2ef091e04dc19e830b029604ec3c9848704450c6e73d823904620bbc247833d063620a40d88795120a02c455d424985de0cf411a8279008e0b4c3974223844609f4124872e82df05bc48281ed83da0d42146c0950519181625785eb8fb6225c45f888d0f31163e46b835d11510c4e46d835d1159035e06b84a50b1d0936189876882872a8c5814137826e0934300863702862d546fa8b3c8b8f381c516855e849b04dc300848f05de2c9c0ae80670ad609342cf84fb8b2e18643c544a581ae1ce21cec8bf136a225a126c13705de05742e38ad682ef12bc25284a8826f05dc59d813682ef) (q (ReplayFast.packedGroup 6 0x31a203ac23f01a201d463742ad81a231bc222823f01b6031c14986cf08ee105c20d841f18da3c44634429380e608fc0618292847b31d411e8c6301ee2a74607823f01a231bc061842b0d9e0a4e327832e847b020c03480d118de08fc15582ad181d01f60bc87fe8007002c6358c73000631b40788a9d01a231bc639823f047a01f4634423d888a00fc34a407d98da022460780f318c601a40688c6f047e01f463082a5055901f602c80f101a231bc27d807d052608f203eca9d00fa312a27dc6550daa13ea001c0d118de111411f80db000611f227dc23f01a231bc222807581b611f2001cc0f01e22a7403480d118de111411f80db0d96000c0798c63018e0aac1528c7518c2164c57c400b98e6002c03a82ea813706e45f5407581a231bc222823f0186026c36786cd0c9e1b1c32c807518c603cc07b8b33181e2a7420d83cd09f624aa03ac0d118de0aa41528c6718c201d43508c6880eb01d428981e186962faa04dc23f01a231bc06d8477083610645998c6901e6318c155809a801703446378c73047e002c59980f101e62a7463181e11026341463a8c6d155a0d1463441e1953a018c60780d118de111411f80db0d96000e00181e102f22c243ff8bea8007018c36786cb0c9e1b6c001807a8017002c607409b955a31d2005c08301a231bc6398445047e031429486c50db6018c000800b153a03dc6318d0518da106c04d840505020a241428585189639346304529847e034463780db0d9611dc20d82eb9a0a31b211fc0d118de031c11f8c7107de0fa463483dd18d508fe11f8eb3047e031c63a82eb07ba31a227ec1bd1aa62192175c4fd18e60344637844701b60fc454e80f701e2318c5998c0f083e14a42a282ea89fb03446378447047e036c06380c31bfe34146348c6d07b60fc4044841900662a7407b80f11e36303c6318b33177214a4155806503ae35ba11fc0d118de036c3998c6b01ee03c4034844307c6318c5998c0f18d2020c29c8659047e31d41558665082b07540eb8beb07962ee211fc0f718c601a40688c6f0886303c0788b33010614e432b873d18ce198436a805301b615dc2c08c73082a31b411f853f19f9105607b8c63072615e4630841509f9162e0ca8bb88b0303dc63180f11666014c0688c6f181e14e42bb86610daa110c06d854508f515e62c98f14882b1a6c0638e990b0a10522bbc0d118de105c20d8c6d0adf0e4c1e0453980a614a420d8c6d07260bba294c3f709fb097462544f787e60fb46348aad18d5127e634821d9bfe31aa07dc1b503722bdc5f540d181a203e62e48c7481eb0fec5f540d181f22a7407a8b330072303c06d821d093e31cc27b8ee901a201ec0bc8b09030e364c5bc40d189ee31ac228849f18e603ec63182ab01f22a7403180f51666020c60780db0c96034436f81d517d513de24f8c73043a31a407d8c63055603e454e806301ea2ccc01c8c0f09ee3414636844d083a35345f580d11c4d127e10e80fb18c60aac07c8a9d00c603d459980390106303c06d80c308a6076c2bc864f093e3ba46a884f781f2031c06181791c222c2224fca9d181e0cbe495824582f22c240c3832e81a3193432c864b01f6318c15580f9153a018c07a8b330106303c06d80d10e7a1b7c63381d7177222bc0da877b06963182068c0c3018a02fc228844d18d631b467a80d11a19087607d8c63055603e454e806301ea2ccc01c8083181e036c4e9853718d6114427b8c7107da0634325864d0ca61cf436f86590c8e319c0ea81d717d62ee410e8c4b1b8a0a244dd421d81f208740d287fe843b045407c80c3017e091408b83270b7e368410e8d07118a127a27bc53718d6114407d8c63055603e454e806301ea2ccc01c8083181e036c06184f70af2193c6a8807909f705e4584832f865e2de227bcc0f03b631cc2a88d0c85df0f045858417079a2de214fcc0f153a2c240c38ddf16f10a765378f1e838b0e840e2428b8ace0a7a09dc23b05de06c44088aa7027509a614e8359051623641ae88ab05ea0d440d3826912cd0a7614e896689db0ddc1638e790e2a2c6a14ec1f312ad0a2e1458639069a24f403b887f05961ec4484897509e60ebc79f427184e20a72145c28b12e9088e29287cd044618ba145c82d00ee21fc3748789115509a64278956844f1f0c0968896840b01dc0b640bd8cba112c04480df08ea02f4102822704d223fc14544e5871a10745808a290131137622c8a7c897b06bc78f4087810e3892127c26115aa15f41278a9c872f0e5c3fc436786720d9a258c61d0c1212aa257c52d095723cc30388f6822313b4088449d83022182247cb57047b086403b823c853f3bf476683a5044a0a7a245ce6f0bf22b121c0c2c7070111fe0a28a34868b110420c8cdc865b19e435c84cb089e29e416641898fbe2a4c196834503122942196ca9311a228ea17bcacd02a60bdc196446d948e1db208cc5f3023110fe67187ca8873338c3da442385c22ca2205cc6b089e31ca1efcce3024d0f26040801109790e8e244843a873b124c434437b84f20dea1cbc817025a1ed21cac6e707fa1f321c1c22b12b9028e05180fc82df0bd416d85a71122393c7378279013e0dbc0b7856b0362121c11780a515dd07ee3cc893503f61f6a08cc5f70bf604621b8c2b50e0a0eec0a684be86830bd472740c99a0a289421e406d8936) (ReplayFast.packedGroup 6 0x319c22c8881169a31843bd8c6281a3024c4d040c58abe37fc3994005981e001463780e1008a31a408c800101f631c404981b50a7e000c2ad81cd03d6034463583e9088603140eb85cf098a0b2434540d180ba03cc0a28080800b01146348cf1028a00140798c6a800b011463480d1177206d400180e10a7e046460785cf0d1a1964347867d03ae33c40a2800101f631c42628167000a026420b83bc808b011408cc0df181d01160228c71036a000c00089d3147e2a7421b8df518dd01161d289d309aa0a145dc8045022e2a7403a819102e6046425b411797d6038429f800307e624ac3288691017317946074045850a2ee40da800103ce02e463583e50716011420b841f083a31bc6368b53117209ec3b28e12808b011400182f712b62a7425080748173303c1428bb9008a06d4070853f0006274c05c841701321974348820703b607646398c6708c23a5408b8327124902e6607808d008a06d4070853f000600040d480990cae19743628691040e02e40ed81d918e6319c2308cf511022d3c6368ee715490a1614284c518d6038402281b50a7e000c1978099059e1972197c41d05d50a160708045036a0cbc35f865d050a026463584170353107463681a901c2274c578432f836a038429f8003059f1a442e78c0e850b0e2c1f280450a7e000c45d83d3116631bc05c845118da31d460786410ba2318c14282cf18c10bde49580dd1c590436086807715150bb615180d885931ae433c83d3002a059a14fc0ed000600045798417085a31b42208e02813703b400180391256193432c80991d62105c04d407f81da000c03f4075821a013c0c88074848b000455982a918ea2d3c633423f953a000c6ed42098002105c20f816995e62cca070c16901c2141a0b4c0e10dda31c207dc1990021031e54e800308662ccc2138c6d018e11241c780dd074e105c07d83d91c4e075c32583cf0cf21b140b484050c2a15a42d7858281f72a7406e803900061b0a079c05d1b85038600180f118de03cc638820918d608fc5dc80e1048a03ec0d1878681f7082463580fb072203c463780f318e20a4e2a08dfd18e503ee1228a9d01e231bc0798c71041231ac63480fb0006095e43086550daa0d14175424581e231bc0798c71041231ac11f8bb901c2019460780ed0a8e075c394825718d209141cc82b511ba31b212bc0f118de03cc638820918d608fc5dc80e1181e151c39481d701da01941c8824584c2118c6318c751026111c155864881c3019400083ef07ea31a454e84b304ba098455683c91896318c63a8145181e03bc22382ab0a8e075c0708b331c7e105c216874d011231b211fc0f318e203c46378001047e0fbc1fa8c69153a12cc0c883c8847f03cc63880f118de08246358d0b18e615040018787028a34146368c7311f2240c47a420981e631c40788c6f07d212ac260853318e50566262815903222ee20f6c0031256195436a81ed098231cc60784f108361f5463641ed800624ac32886b101f613fa0acc4c1098a31cc6c98bb881f7151c60740f381f6105c07940fb81e231bc25a8c6901f6128400181ed033205620f6c0f118de12d463480fb0942000c000884d02b32a7401f88610c9a191459583b318d60e3417540fb80020fc451f8a9c81e712d463480f118de1284001800101f631ac51f8d05153a31b41f8803f10c210641c680f281f712d463480f118de128400083e30716143c0a2819303322bcc5dc8c0f153a2ccc01f849d083e03ce79c864c81e3274c6fa40db85120542068c19119e1031e52c892a817f131425540038006303a028c0e3150e0262001c1790002000c54e8051177205ec4268b7880fb107c4ad405182f21ffc0018a9d02f2000403e8050813b0004028c94d16f200045f581b700a23c5c6258b3304c2318c5208e3718cd01f60bc8003153a013c00080808007000c0398b0900fa07b4039824480fb01cc03e8b0880eb01dc0ac400380e6061c5bc8b0902f20bd46e74001817e030c00185f5181e000459980f1153a01d40da809d02f2061c14f8b7905da015417b409d80022ccc0788a9d094631cc60780d118de08fc6cb80f30ca901d60008075166500062518c73181e03446378545088a08fc06d8083018e11dc36686cb0da2196434880fb04120264000804300721b6c6258a9d04ae318c164809c81f70a4c5bc8c0f018603ea063c0d118de107c0638c688527034463784a318e6303c2a28445047e036c02081bd052631a40638a2f0131031e0688c6f018e105c20d8f1118d90a4e20f8a2f099903ce36a842a80eb034463784a318e61114001823f01e203cc54e8c63181e018c149811718ce0dd410480750d150a4e0688c6f094631cc607854501e2036c5dc8b090b9e1a3c3278292855b07640eb8c67022e2ee2149ca9d047e365a11ec07702b507862208c6c81ef3acc63a40c59c662ee2001c4a30005026e4f38c6c80eb0d641ba873d06fe1c7a001c00301a231bc005cc730a8a303a001cc73001631ac0018b33181e020c03480d118de111411f80db03b601d436d86670d960a4c23b8a9d082e106c20f8c6d18d2014c2b74075847a03446378445055a2a7407b8c6305520a946338c6100ea1b343638659013631b41c7841b1602078204dc0d118de036c0628593065e0fdc6258e4d05020d2c04d809c865f105c20f88090726))) (q (q (ReplayFast.packedGroup 6 0x179412484cf094223040ee8bb9032a142204dc09b03d636aa04dcc6b00d200145bc8003000231cc20581db010219943f282a31772079c5a9407998d6115400089d3018a01e454e889d091a31cc0638b33009a026a03cc00516f2039403c86510d22044c0da81bd11362cca089c45500021234086c0030a7e154410381db18e501e6002807916f103160028b790006031454e803b01ca0434347864f00f633bc774410d818a2a74072800516f22fac0ea81b708aa000c00082070a7e1232062cbeb08aa0014000848d018a2ccc02681cb015d03760028b79036e04040018c711bda0372081c00516f2105c21480fb879a2cca07ac00516f21a1c6e940e180060aec1628c63019a319a06eccef18d1034654b8c6a819b03ac6db40c78a7e303c041844f00d200145bc80030002076c06f81bd1be2081c151868f16a619f40f38bb909961f92062c00516f214fc0018c0f0bca1a343428dd28173230c35d8dec8103132c02d87ff177101d65dc80ff059901ce6378261000209740298081007231ac255805b18e601cc29f84431896318c077800108fa1b4c36886470d220a0c02a82bd18c101ce31b85dd0b4a0ef202dc4c10996162c638403980720e4402d80530785016e637803907223414636805b153a03a40028b79007614fc0018cfd1bb21b3a02dc41708360efc02c8b3280ab00145bc800303de07ac5dc8c0f17d606dc2e74039807231a429f8c6f0006303c02a80051a0a016c5dc83cb032a027202dcc6918de31b420c844101da14fc0028b790006075c05d8b33162e06d42e781030d25015612b8a9c809f21846cd8344807300145bc8c6918de31c402a8bb901fe303c2ad81d708c2254c0db8beb03d614f2002c0e1007202e4635804f1772001402ac55b03de34da002c0b918d6115c1ed80b918d601d401c8005073612dc063404f809e015405c8c6b01c200e42ad84611c1d01560278033017233b4635404f817231ac03a8c69007231c4002805507de0fcc6378a9d009e01dc0ad84b7093633b202ac15f017231ac03a8039000a03844e9805b17d6015454e804f00ee056c25b85f30bf62a642ad846112490156607807518d200e4638800501c214fc001800100e602fc0d186510d221794599808b00aa0a54579815502a60ad4178813e80b7016c639803918e2130c255405b82be01d401c8005063212dc02d81a3009e08f202dc15702aa016c68440bf807e063205cc07518d200e4638800501c214fc00183e50172128425b8113017e2ee426289630dae19e419681dd01ea31ca05fc0e1017201d401c84b702261284634838b18e20f94002853f000600044818c0f17d61e446398d9103222a7401f80e500f6193432886450d222cac2f2841702d102e600280b9166602fc0868bb8817f00e4638807518d20f9405f40b98172038403a809305d102e6000800515e62ccc1e3803918e2038429f8003018a2ee426280b90816303c066817117d503363d585e4818b00e4638807518d20f940028003019a2a74495864b0d72230c63988af022d02e601c8c7100ea31a41f280e10a7e000c2628e170d7e1ac4671850080eb01d40788c6e80eb1c3c635803918e20014001800108860fa405c80d10d9e1b2c32780c518da0374599892b153a01d45dc8c0f098a075c16440dd885a2bca068c70f18d602e4068803918e2303c27884171095034600280c780ee2292062c03918e20fa400280e10a7e000c35e864f1166056454e892b181e0a7c59940b98072001400080c500660e4c15a8c6d1c7e2ccc20d80b9018e2a72062c4a118d600e463883e9018e2a7407480fb01d200e463883e90886038429f80c508ee2ccc20b81ec818f31ac01c8c7107d2056425540b9800600e463883f51256195436a86510d22037400280e10a7e11dc2228c7307f602e45f540c5800a1f74637800115e600e463880e10a7e03a41fa80448073031c01c8c6900ba12d46e140398002038451f8a9d01a22ccc01c80dd0a7e000c0628c6f0aa2303c63981db023231b40b38beb02e62bd400289d315ee07a463383750baa318a0b9c0030d1e193c713416783721392062c0c7000228fc54e80c508820baa08ccd05018d034600080e1000a274c14a8af30b5203443938c6e81a311a4000800515e60a5406387850e1e031e00080e1147e2a7429f8c6b018e31bc399844301d2031463484b501a2105c23b80fb847e1b3a068c0c518d203a400280e10a7e000c0008e3f10962ccc1c9892b18da195420d8aaa818f31ac00080e1147e15446078c7301a231a425a80fb03262ee426580c7077903ee00287dd166612d402e80e10aa231cc607800310ba2aa42138beb18da06e4289876281a30384607855118e6076c0008a3f153a03942058c6b00d214fc00183e7007e01ec32586510c9e0cb43488bb915ea064c700870118ce0d7c33340c5800a038429f8003041221846cd8cdc800b274c07080051666000402a809b01c2274c51e409b80c202c2022c417085a078423b400581c206d429f8093008a31a40028a9d181e0344637809b018a1ccc1fa8625072231c425a8a251095026e06e80031256026c3288c730d222c62068c0d117d6303c0028a9d008a31a407089d301f631c425a872708620ef207dc08d01ba06d429f8003000214dc63583ed1256193432886590d22081c29d81d918e6) (ReplayFast.packedGroup 6 0x2c454e40b580fa02d400689d301722a743d180c50aa60e7c48940c581722a7408480b5000a01bc0e540b9813231bc00e8c69016a1484607800516f20ff400188610c961ae43418a4f017214fc0378beb020207540db88b1035902e6001809918de007463488610ca21a4405a8c0f01da015429e40b5981e026463780ed003a31a40018c7303b615140578207036a042454e83f1016301fc21540af80fa1a2c0578003003a31a4347864f10c22a7435e8c73181e0014527808100b60cb404ec09d177102be00e8c6907c601f204dc0610f450266607800d1a0a01e202bc4171d6d00e61308c62803b00145bc88e116660074062800a803b0034682809a801b0344599801d001a31a42168cf4801b02c400e80d11666015c026800d17d631c40028b79000202bc214842d097e00e405a8110803b03445998057009a00746398c71000a2de40008c6b098202640578417085210b46378c69149e294c1954099803a31cc6388c6b098200145bc800d17d6040400181b5017231a46778c6f013212aa02bc01d18e60ff4070401d803a03445998057015600145bc8c71085a31a4253842918de0fbc25f800d17d61f240028b79016b06dc6074057800a0344599801d085a12fc634800116f200345f58101082e10a46378057015a06d40018c711bda19dc35b832b00f9015e0028b7918e2129c02483ef0006013402b8a9d1896218432686451a920edc099822b1009007622e84d3003a31a40688b33000202bc058c1b5181e00145bc8c71001a2fac08080031bda19cc07a401d801a034459980050002072c71f400d81a22ccc6388091000202c4637800d18e611740f580d91e260a8c63483ef016a06d41fd801d0066046c05780ad1a06393c20b8281169e0ae463a8c63088e1aaa05ac0b118de31c40688b33001a31cc22e8f1318d200145bc84a7009202d45dc8c0f0a8e246a05ac00d18e607ac22e80d11666024400088af022a02d42eb87c115d20ca205ac0d11666003463988af181e045422e8f1318d207ac000809101b202c46378c71009a02d420b842f018e340c13d830d169e2c12063c3ef000a2de4253804907120e641d98c6b0d661b3c27840b581a22ccc026800d18e6045422e81eb01221e8c2088da5168d00360588c6f01a22ccc63883fd000a2de40018541018e03a460781db016a03b4103868f0d1619f436c817f1772079c08a800d18d210b404c80e30122000406c80dd081d003607685410006076c103868f0db219cc345809107fa00145bc800107de2c1c004800d01c60bb436d40e981a22ccc1fe80b118de031c6388541088a00145bc8003036a042420b842d18d2129c1f780e908ee1b3c36c8ce30a0503a60588c6f01da303a063ca9d01d2031a070ca9d018e039460740dd8b0a0a8c02687a3006e0a04139820d04ee3184136854f01c102d62a1800516f2000c1c48393073231a463584a707ca130405a40b193a600040688b33016231cc214845518e200145bc80031e2633d42068c6918d60e2460784a707ca1e42058c42903d61f5456480210ad602c42d1886f0aaa3602068cc71000a2de40498041181e037c0de80d1001631cc06e8beb19de31a4253810317721e6c29f806e8207074445740dd981e00145bc81bd001603d433980dc81a300145bc8c710006037c0ed81bd0a86002c1038cef0d1e31a435e88c301a1031e0638c6c81c71ae42a08c6d0006116c22f8c6b18ea13041eb857b0c3a1402063cc71018e31bc2a08a9d07ea000c0028b79007601ec32886b11a0a31ac67184c10a01031e6388a9d00021154063848d000a2de401d8003082e10a42138b3318d20fcc06282f6818f274c31b8df2818b06f460740bd8a6e31aa05dcc4b0512318c2ec800a81330fa403ecd0518d50146032800516f2010400080991a9a041c1518a7d18cd00561148e86801731bc071800516f20104001800b18e2014463483ef094e133403e865b002a2b1a028c00b18e231bc071800516f201040288391017631b420d84410132198436a829308f502ee6828051801631c4637800516f2010463583e90886014420d8c6d0726303c221800516f201041f48051083631b420b80e30006151c53d86d10d22081c0ed87d518e5002e63780e3000a2de402080bb18d63414636841b0882026433086d508f614fc6378533001502ee637800516f2010422180bb18d2107c1f18050817731bc05e800516f2000c0008011181e06545dc80ff03ae0314636841b0176085429f8ab8818b00145bc80bd000200440ca8bb901fe303c029804100060e4c17783c30cb6128456340bd98de00145bc804100062a7421b8c69017a24ac17b8655082e106c36a8c6d018a279c63940c58856303a05ecc6f00062a7421b8c690e1e1cca04dc42700f2303a00bc00516f2000c5dc81d7002e026c20b83cd0176195c3628d7914ee28b4635409b9772005c0eb800516f2000c05e8c69083a02ec29f809a817b2ee40028cf10a6e0684635889d1105026e0008df70e56221a00bc1d7000a2de407f8065037a037c02080890006000443284fd0cf619f433f853f0cb2352434783cd026204bc20b841d094231a402983bf0e560e2463980bd002d020e20b83fd084e10a40818c691666196c32e86590106037c339867d0d2203145f58a970135031606f800516f206f408680030202)) (q (ReplayFast.packedGroup 6 0x2a7478b801707de0f8c6388c6b032a09845dc8c6300ca08b407b4017874a03b423b86d10d22081c0da8b168027002400280810996016c04e4011832a31c2004c00d18da00242248c6b089a03da004c01118e60024009801718dd004e0098c75002231c400484f7153a015c00e8c6703b231cc0068c6d01120014000803918d233c40d081ef1bfe0af46358c61055e01a4335864704ba0984625824118c500e60098c75002231c400483e51d6631aa004c01318ea007463381d9002231c4639800d18da02240028b790002002454e803b01ca0634039865105520abc3488c63057a011402a81eb1666151c5f5829118de06dc0c5876b18d1002600e8c6700ae002402682a9007100260088c7118e60034636800516f201940048069177231ac0288c6f1bfe31a42538419009101460348c6b18e200145bc8dff19da31a425d84a70e450136639801318ea119400e8c6703b200346368089000a2de4000866b0dbe191c34580451666022c0268051036a06dc0568beb050207ac06c82bb1b96318a028c1d9001a31b404486df0d16000c0668038808b07640028b79000606f400580cd0ba2318a009c01d18ce07640088c7118e600346368089000a2de400185ab056e004c63480451666010406f81bd00a201cc6ff8c6b00d20e3c5898e41049e1a2c0668c6280e7018c0394051802631a40088c7118e6014454e83ed043901460228b33000a2de40de80df002631a400e8c67056e0764639800d18da02246ff8c6b00d2199432c825d017611d2022c01318d20044639800113a6011400b805080e734fc0c64045802631a400e8c67056e00446388c730002274c6ff8c6b00d20114028cc6f08b21dac21985a70aaa1232022c1d9001a31b40448003000203b42a38a311be21b540da80451c7d004e009806900a101260068c6d071a00145bc804900060ecc35a8675026206d40db890317d5004e0088c7100260f94028cc6b1c0e31ca009c00d18da02240088c71003a319c0ec82b700a22a74009805781d600e2009c00d18da02240ec82b700a22a741c6800516f2129c02480030cce199472086730d6635dc34583b3082e1074599804d02121e8c0da8281019a37b463180131d6e1f4c630405180c60fcc0728d3f017d00760088c7118e60034636800516f200040f8801d08b22d44630805118d20124253838d00ae2a740d2806307e6039405f864d0c9e19141d9841d1666022c5a78c75010e07540eb8beb177204545748e2a80af00145bc801118e2014463484a718e6003463680030002015c63a806b169e2ccc046841d042a04045f54057800a2de40288c69009231cc0f88001003a11645a88c61001a31b41588057169a02340458beb039206ec59986ef083a353202bc00d18da31842c48c69000a2de400089d318c6097462582111d32147c3518b330d922ad420b809b09190146639801d00a22a740f8800108b22d44630825d04c2312c63180f901d6003434e8c6c80a300740088c7100a20fb405e405181ca00145bc803b18e607c4000801d08b22d44630801118e20634326865900a22ccc0de80970ef60a1c12c8c6280a3192c34d81f1000211645a88c61001a022c3b58b4f09ba0a0477382a304dd00760088c730dfa14ca00bcc7107de0fa424f401198e600346368089000a2de40018e0718d601a4224801101e231bc005873301da2ccc20a8f1704c206546318bb901fe005c633806b18ea0aac35485cb0c2e18ca00bc00d18da022400ac4030e7a1a92008cc73000a2de40018001002a004454e803b01ca01ec3268659002e11642a8848d082e10cc07d4017800600145bc8c7300222a7401d80e500f6195436a864b0d06193c00a8e0718d631bc0058b3300b200745dc81d7002e07ac6e98bea803b31cc00a800b166601640458c6f0956381c635800d18da11241c78003000a2de40088a9d0076039403d864b0d720f5430986550daa193c03484d50112274c0f7801703aa0ab40ec8beb18ce045474a83271b4200dc10684970c79005e045800d18da1124034808900021b7c151824501b2318c2328c75010e318402b84788023005400b8533000200442828072801700145bc81bd0015005e0008015002206545dc800d18da381c6358449000a2de422c8551091a105c2198b3301be06f400b8051034e072438540158a6631a40068c6d1c0e31ac224800516f2000c29f855118de03b420c804f08ee2a7436686d10cb21a441e68b33162e3c5c0da81950b9e2ee2006cd05002a2ccc607800516f206f4005801d18d20124006800300f2105c0418a9d1dd20bda00ac07d181e02642148c6f082e00145bc801d18d2000c0578beb010a04040ea81b7002a02d403f80b10122000415180d903e2319c15b82af055231d463185930522034c13f40b5800a02bc0e5401587c6110c1c5806901da012436f86671aaa19bc35786bd025e0ed400a8aae815f01fc04c842f001a274c314855300dd01fe04c842918de007463483e30886303c0768417000a2de40018c73015e076c2a2820708ee06dc367807f17d61af454e8081149d02c604c842918de007463483e30886303c0768417000a2de4001845d18e602bc0ed8545040e11dc0da81b70d962fac196890317710266607801d18d2000c04c8c6f01da02d422d845d18d631cc05783e303b6151410381b50212) (ReplayFast.packedGroup 6 0x96012805b00be202c0c2863700ee214c47d807b11d617fc2688af111be242c2958ce880f7061403b885300be202c11588fb0e6a1c44184405f80b6061403b885311f62264475849300f6018416d805f11be060c10f868102420cc44ec81ca80f723ec02d889911d6124c03b88530f9e01ec29087430dea13544b5818280f7016c00b889911d601ec485834104d20d64695407b91f6124c02d807710a633a437a851711be0e9459c405b802e22d417a88fb0e5a240402d87cf040201ec292810112160a74691854d034e0d842f08e6706fa0ffc07241018b4e0dea03dc80b116a240402d87cf11f601dc429872d0a4a0614100822b1a461534184830306c20d7c09581230bce178c173837d0aea18bc03d80e480b723ec480801700ee214c17a805b101614940c2822b060617a42f1851901231c341ab405b802e1cc40b785a711f6240400b8077116a214c398852500b60ff414c84ed01560d6402884bd0745016e47d88b10955005e00b80911112184447d82e500b6360c4754091830a1594134405b80b618e41a6809080b7222445a835d0c2223ec53f8091111218440c288fb113223ac249830700b6242a048c889030a202c03b84e2811f023c0488e28811b17b404640fb94d600a420388150a6903864da8f2908a60d74172837706f2366418e80eb03b6038207ccce304d103de67188be810b22846cc8872802b021400a407b810a01ea01ec085007903d604281e281e3021439e40ed810a2aca074c0851aa10396042866281c702146aa40e1810a190a06fc0850b950376042874c81af021434f40d3810a18fa068c0850cd9031e0428664813b02146a04073903e0674004404f92c21f8446640478bfe143200ec1a71a49002602387b300921eb400e800900e620fc3c0400980ee002409380490f32037c3d640098012011c02480668013013c03b80ab00120ff40878e3a809f1ebc3c780490f32031c3d640098012099c023809d0f6500260398781009e002411288e8801301cc3c0804f0f5e0b5c02387b30f3201dc00482170f1e0c247768126809f01dc236804e813b39143d7404f808e01dc004804900ce049c1844049808e035c04e80730f02011c0248b37052e1eba024c0730f0201dc00480d10092013c06e40498092034602387b300ee049c3d785670bfe01cc3c0863b19ce11b42b9409d8f5e08940238ecd0f6502063cf8574808f01cc3c080770102089423682dd008d020603987810dd21de403b8d99001101ce03987b30f5e034c04080d105160272069c081013a169c039807701a61e3c24280ab0dce0da401440d380e61ecc3d380d30f4102763d7808100ee00243b4809d01c21e3c37b88990f31038604e86370f4e020429784d501c23b04268879881c301dc44c8126813b1e9c3b487ad0f2e0d1c3d040818f5e01cc3d9876d00ee0202039c26900e61e3c3d785570f1901ce3d38077013a038413c848f08da038c51e89c900e616ac42a87a081c71e9c03b80090f5a28dc18481210eea072a070c077013a1bcc3d7846d1d0e09a204ec0e10f3217fc03b800906e602743d7846d12810276125806106b20272070c76900ee00243d787d90eda3b54185870881bf3a2c3d040dd9dc21de204ec781013a0de206cce5d0729035e3d087b30f1e1e9c069c8351b7903463d687b3003b00743d040c792961e82044c8570f7602543fc408599c61d3c0428089018d03360d78a82818f147424a8744818b09e42d187d709162d642cd40bf91de122205ecce3030502ee2ff86ed129102e62d28d88816b1f4445b8201122902c66c782a0815f00dc4518a44815b18e41a6409d81ae0932013c02700cd026e4d386288133338c40e40978436086438c8d14811b0ef41e1805915a1022e40c8296810f152426a81d1097e024c2394083823a12e2040c7a9001101fe27c84f30fd100ae015813a80fb0be409a40738b4a01ca03dc46b075101e602c8a6880eb023c0b5403d807a3542039c6370285016e03082790be22094188405795d20d0202acce310f1014616a8270809f0b5c1b3404d8eda1fe40948816803b16143d3801d1181012603b800908da0c22022ca391c8d00ee3fc8817072e1a0201cc039150205ec52d4039830e05f2012c4af11f500760a587b2802f01dc42940139b4a36b42ee4011844e20ea006c2a1126202a413a80368017069c20940098ede0dac3b94005815607341a182d715623bb2000c001181d000e2328db0800300145bc8003000200240ed80f118de002c07685451666005c634800d082e38fc0da82070d1e19f40098c6b002201d2009c0f100162ccc00b8c69001a105c02c83910781003600b8c69001a01a43878c6a801b00240788c6f0a8a03b40068c6d0896076c044874d01e2002c599801718d20024637854501da0034636844b03b6000c00e8bb9007200445568c7505560ac46318c61004a06d423d8741040d0046078800b166631bc63580130e660fa40088f1680270034636838f0c9e1af40788c6f01da00145bc8003163e004c3ce8a9c807303c40048c6f0a8a03b40068c6d0d9e33f200ec00516f203fc00b8c6901e20024637854501da0034636844b03b6000c23d86cf0da219f43488165059a082c18a8c6b06e60d6c1ee84a518cd005e078800b16660024637854501da0034636844b03b602240018419009e)))) (q (q (ReplayFast.packedGroup 6 0xc00a8ce3125e1fac4bd88a0802b338c00189650df60b742d3801512d221dc2d68268802b18e4169891104d2004e2ab8016800701dc67188728003006c00b80010026000c05f85ff13f2277c155801513e600f44f883e513de09741de89c9082e25c4072403d802a28b44f94015802e00041f483ef13e203244f7400180060004131803d032a216a000c03d0002004c05f86230bfe189c08385dc8003000c131885b0006097413180150002272200ac003033227d2000c03f0006010c00a817904a6098c00b81a100a606d402380130c46189c4fc89b113ee27bc04d8001137a0aac03281e508a6012c07f820f01d603b406380d30ce637ba029c0030026188c05f85ff021202e4283404380060974129826303a2189c05f82a1008e010c4cd4047817e277a021c013017e010c15589eb13b5010e1448043002e17fc30089710f8a105c671814f01120eac37a403f802602fc31186270bb900f6001826313e9004e009801b84c6000a00ac5ff14a9004e00985c9002a3acc4f8401593e6005c2ff83e90a0e27d2009c5c90c46004c47189f0802702fc001801713be27cc077853f0bfe189c034844307c627bc1de80530786105c12189bd072611ec21d86cb00d603c44f6400380fe006c001801700260fb41f983f5002a1214507401b91ca000a009c003002e17fc009898d07ca263c68286ed12be011a009c013000617fc1de84850dd9004e0018017017e188c31385dd13260fa41f7898f155a2632001c013132a00f42ff801b131e005c001898d07c6041c4c940038026265401e85ff1b82000c4be8a8f1b21000e2ff83bd0026265400d898f00d202fc4c386230c4e00fc2198059151217744c983c30226295c08289811322110405f8987007a17bc313806300e226142ce82830006191c07a898a80e300d401e84170bde17c4160881504fe0c5c4bf853f03ae0372031c03d017e189c140888f053602740e982bc807f004c2ff83bd082e02fc4c38979007e2664155897114ae260201fc9790bfe0ef420b80bf130e189c2e4843b072617b4046898112e20a9c152898300e2261200dc03d017e188c31384350aa200fa009c0130036018a03fce070079018e05f86230c4e00fe75985dc803728b4009c0170bfe004c00a86210755005600b85ff077a00540524013802e00f42ff8013014a006c1f883e7020e283a00dc017014a17fc00ac03d020e0452009c417007a02fc2ff8601002a28444f180130aa210cc288899d02f20544140828909ea2732009c5ff0a0e02fc31186270bba17fc00d8017007a27040098a0d07262a2458185ed01fa26744d5810f169e06f40814013807a270429f8a0f017e188c31389e301ce105c031844119fa1b2c07889fb03e2004a00ac5ff1b82189c00d8063002e00f405f862307d600fc24280b9138601fc2748a15006a0e242248015139e027c0bc81811b2226da00ac035138602fc4f2803d0c0224840518015169e27f204fc9c3017e2794493841700c600f452180150c96194c4fe86c50c8e2d3c16284050506028c2c2827f13b901fe4e180bf13ca00f42ff839315122c0c2f6899f01fa26b44e78b4f030e06f433889fc807f17fc00b83eb0a0e00f450c84850a6500f62ff8111013e005c01f803d00fe02941de8485087d0296526823880ff28b4088403d8bfe00f40888161077900f608880bb007e027c01e8435002e17fc242804799c60eaa01ec047007a112c6828a02807b26fc01e85c9141500f608089b30302076c05f89e101ce0aac01e825b1395011e4df81db017e27840318a010b92113c50580ed0cfa04044d98047099606040cd87e5135100fe05d809f022200fc4dc807f0202286a03fc0bf13d2005c04f81110bfe0fcc1f68a0914260ef421987ef082e12144d1807f13a100fe4e3818103ae02fc4f485c9143a0aac0738017014a282401f83e701d2284c2268d05142d029605f89e9055617fc1de84270866285c05289a28177027c08885ff002e02ec21a848509060ef44f783e707c227c205dc017013e188c2ff89f50aba0fcc1f680bb13de27c407981a480ff01fc06d409f8c4617fc08b8997023204444be85ff0a0e046c4c784cb013e262208dc01709aa11a41e383f8823317fc08c811b0a1a265204fc98f089e01a405f89870bfe12141de897f131a076c1c585c9133203b435e83d904a2027a08dc5ff023d04664c486230bfe065c08bc9950aba1bb2088c111017e188c31385dd002e3acc08c8a610c4617fc08b41198222188c2ff8995022f157c2834115940228141f5898c820b0a9c0828982822702fc49380ef130d044631184d50ab22392064c5ff077a189c52480c8821f29944e740718b2601c2086cce3104d041e2a88506820b09444c44103817e278c4fd89c114822672080c5ff032e1432072c9ef0866266a05fc261017d037e671800881b30ec40bb40bf84be17fc31389890bb227cc00b83f107d627bc4f883bd1a0a292421d40a5889a136a04fc983131e15f44cc407b89de149406c400f8c1a159400789b51dc20d743df8f2906f21c6c08285b70b6a05ec26380de80bf027c052834105ea2ba47378b0f0362121a00bc4b1002d016e249852510d100961a8834f066a06bc05f4017802e1ba403b885300b6061402f880b045600943e787d9061223ac0908125060600242f389511469) (q (ReplayFast.packedGroup 6 0x1ca008cce3002102d667180b4809b338c026403b99c600ea07acce30afd03ce67181fa81e3338c52e40a199c60282077cce3156d03b6671821281d7338c54840e999c618aa073cce3051d0396671885881c7338c38e40e199c61d5206ecce3113d036e671886a81af338c46940d599c62432069cce31115033e671880e8193338c42b40c799c6243a05fcce3116d02ee67187368173338c3e840b799c62122059cce3107502be6718862814b338c40b40a399c6200a04fcce3114d022e671880080f7338c3fc407999c61eea01fcce30fc50026671873e800b338c001808b00f201844b98005123a005c05b8231127d0016671808b00f202ac2d4800300c225cc3af82d7000a287c77680b1001208dc03d8265007e210449f407999c601dc0b687f7011601e476e8009013e2d744b9409f99c61fdc03c808b013e184400185250c5e16ac05181b70a9a11a438b409f80ee05b403c82e5013e0c12051c07702da3b8403c409f99c61fdc03b816d011604940048b5d19c601dc0b687f701160494091812b00f2000c140875d12e615fc04f861103820d5c733854d06ca0d8c159409f99c60b9430880030eba25cc2bf81f703fe0d5c31783631b3235e428c8e670932113407180d7041e0c8203ccce3115a1d840d3808b00c225cc67180790005022e03b8ce301161fdc165801500122564003809d89ce005a04acce3052e0052045cce3011625cc30f88ad02da338c76e80bf0011022e374808b067a05b2045cce30a7e15fc4ac88ad0c22019c3fb818f001218cc1ac892280f335e44ac40598772027202bc5a914da09e402b8059057e052420485bb0902119a029cd790005011615f822e803b0514282847f10be014c0458078802b255400a849500050056001801d0fea255429680151056011446b80950dd222a430785170c5e18cc1fe85ab06b234940d3835306a2091c13385f910fa165c76e85a10f5e24641a183810519007602288d71536000c4aa801d0171025600a804511ae02543fa80bb00cd025604a807710fa000c49c8955092a013c3a1409592aa000c24a8a9b12ee011446b8ce90585005604a897712aa011446b80031536125400a896f123e361a00ac04511ae0054519409580ee21f44aa804511ae1ba445482e515360254119893909922d743d740958006183c4b782550b5621bc2b186e2808b027c0228003012a24e424980af0fea1d0c06484d50a5d011605787f5012a24e4096804510560dcc4b78137018d025600180af012a2c544aa80a5002d0256022882b015e1fd405187af0a0a18dc04a88a906ba25b204aca9b008a02bc3fa882b01461ebc19d8505008618dc0598919012a2d0419d826912aa005c703815c814707e409281c4808b011405180ce808b02bc3fa80030eb625dc4aa8a9b092a33a448c804312de1f9c45482f501a6049409687af12720d1c26a804481a702bc3fa837312aa000c4bb8a9b092a33a448c804312de1f9c45481370c1e06fc0d386e51e3d02be4aa8a9b0c1e18cc069807f015d034e069800312aa125454d897700ce33a4021891881a7033c03080ae819f25543078a9b0c6503260c186f4818f0e8444940bf85c228aa05dc373017622a403b887d05ca0b2c170861112aa1ebc1c28163063d02ee37488d6815f25bc1ac835d11520bd4057835081730cf43b081cb019e21f2057c933000502964b784df11aa20cc161813681470d641ae83411151027e03b887c813b0eec0e3409b8b7203da049cce3118d000600085c0805f0004017408d8002092a042c0011621020e0008b4880c30004030407f80022bc203ac0010b8901c60008e7280d7000441e406980021752032c0011be9018e000862880bb21ac09287e280b3168c536834104f2015c5a78ad880a71414428885f08fe3b0c40c82f30bee238402c859d04fa0352024c0cb03de14140cf40158c76006a001cce30092005c11280150b4e0b6c1508093000624444b283ad00a61c844b040538002259431b83c51dfa25a2024c003122225946ba8016802b01dc439801512c900961d68016800700042d280031ce625844b2804915f6208c03b88730456009449783030bd2108400b40258002000c2d28e730ea225940248afb104601dc439822b010a0bd4012836f06da12241918843027a01d42b6859904d216ac4a38203002d012600189650ea20a5c02487a500a6017473c405380021e9405585a51ce60f0c451803f039e03ec01780b080930a5c2d280ab00a200d401980210ff60334244403f8f4a071c1e14003807e338c001826912ca18dc00b85570a2a244201fcce3000600fc4b28505125e012400b404f89b2005a024ca21128d00fe01f800319c60122023c3af002d01165608031003e0ad409c8275015e06ac0414043800228f201fc017000200fc0308002807f0c3c4b2803f008604947538822808701dc1878872807f0c3c3f5403d81d60272007c00f01c1000e001803d19c6233201ec82100ee338c3f58003007e25944b48d23009e0aa41638873002a01dc3f580031a460d64439856704021d2c140803d04ce1634722877d06c218b414e854d034e1be4723812b056500fe6718965007e208c2cf87eb008622843f3894680870bd41bd403f99c601dc4a18872807b0d3c1a982e3034e0114181401b8002339a001c6e9000500564a188228007) (ReplayFast.packedGroup 6 0x2c033801500ee167c0118003003a007c02884930c1a3a2401785b905c60242017c007002a01640248054803b00c401a856d0039007e003801500b2002c01b802300ce04f42b5802f003e0152017cb4b0b0d007e003800b0006019c05085250b56165c1fe88b101b50006003802f000e002c033805f003e00c42b68001011d017e005800700ce01b47618371027a143c053885e806f01ac003801500b200dc115800b0dd2019c118859f09c2000c02880e700be034c34c80d880bf0b9474480f8806f00dc0038230806f01ac003801500ee1fb406d80f11a3202ba017cabf005d001e038805f00fe001a00ec03704fa2c142ce845f0819001e001806500c601640058015000e019411580c7003a035418484a7010100760058007003a027406f4065802a001402c83ff00ca08ac722830304ce17a4171883080cb018403b80da80c3042c00240598016000c02c80050132125400a82971192033a02cc07f00b1017e00585a101290166005805900be01ac067405f802a002c02f80a5021a252c04c405f84620166005810d0006016417a8525001603e4546835906a2069c692809880b3002c00a80590145016e2cf806680b3022c007807700f5013600582ff0942000c2498049019e12b4007821f0242013404584d50676002c11081d080af158c2ef822280a3002c0528077015e000c03887e9002a149402b87590f7100be005802b002a01440058015005e00ac001805700b6149402c405b8016019c761801500060e0c06f8141092602d402d85f70ac6121c26b866900fa037202bc00b000602943dc82e30bc60bec1a8402f8056002c00181a7002a014401780a50f7214943a9402f805e000a028c10d00921fa2017c0e50e6900ae00a8077015e000c249802b019201dc05787ed043d00ae03b80550a4a02bc3f6839c8053125401483ff0a2e2754291809e8053275406940278ace39141ff80d31252031a00dc66901a5002e03080030016006c13c802106a5006e00d800b002a00140178021048e3c7c04b802707fe03a405f40278ace206a00dca830017069c00d8027101a1494014800b0e6a0352005c077001500a601087d707fa399a013c015005e0084013800500be21d41a080970b56178402e402787fe015a00dc01b015618e40108051004602340138029005608ec12387fb035e1222014c021011a0194014806f1505019600d8639004602ac02885a9019a0e8a02ec0d7001e027a01cc03900ca219a01cc07708460ce4290831306b2017401c831280bb3484059403986b2148401c89448093011c7a4403980ca18ec170838700722d145964039824218ec00a804901be00e406284d50105012602480ca8073005406f8039067a004c07640398dc20cf406f805d0dc2037c2428121066618ec2af8dfd1cc60ce40ba826301f202c401c40ed8192049405c4049864a01246d640c5897e15842ae8cf1138a062205ec07b1d2601e205ac5c3044502a629380a90de1009606480250029022604b80b5002a02f404480c9004a10942348242817b1c9405ac00300f2015406d80a9068d005e238801681630f4400b40a989be005a036c56b00d901462d38050811f023c18d4097812e16ac054802110e902b60f98002812f02c400280ad005e025c05b40b18b0a02a2056c60f01b5025e04b86308153000c01780b70b4e01c402a80a9108a02ca054c021000600bc05b85a700e200b40578055119e3c7a050c25501b5025e1ac89b5068202ca031c0770191017e01083368027004c07c4059814a13ac1ce810c80a7032411580ce806701dc006402180a60084030835900ee00bc016843f1a4e024a010c06100b2169c0108a6d06de0bd41aa81a70066224416f8ae50b360ff40018057887e146a019c05900ae0084536805f046a042417a835506de23b4031402180b2015c01785a7094a03142068033004200045824057805e03e402b82251d0e0052029c0590b4e014c37f407388de005a029c05300c20d6400a80f90aca08942ba80a1151a000a029c07700b201840398a831dda006c1a485db00a501ce00a801700060184017807301f1015e2d382d900ae077a039c3590aca15c41d780970fd101a603987e880b3000c13c80a900ee0054030802f000a099c1ac806900160162034ca7300d102a6030801704f20d2c1ac8a8300ee000c017800d002a025c02a87e901fa0ebc3404097802a24b4039c0f71a461cea034c0b506f202fa031c90304b601ca02cc0bd1df9014e57d80fb0dcd00be31c85a700c500b621f80ed000a0054005800d06e610fc2b38017005e137c016402f9df6031a016c54b106602d2006c005002a002c00d802d0b4e10fc2998029005e02a44d78dc908d201a40298031006a025c0064053969612dc26a854901d900be2d3843d005e1dc2005c5a7005a002c0558533005221b401780b100b1002e005801500a602b406480e9801e034a056c0530016005405680db001e0372056c005000610fc6de4053815a001400a80bf0ace3bec00b400b800a00542b38053000610fc24a8ce9101a361c0058d7880a7001406382f5000610fc0748ecf0602146a002c01500ee05b400286a7134a183c08080610e2603d4319800f06b220e478f81a700a504061028d7b01ff250c00a40fd99c623f200acce300290176671805c8113338c044407399c6))) (q (q (ReplayFast.packedGroup 4 0x1400881a7008624dc2d9841705020074011873b00121fa400780691c8e08041b08041018233ea011c01b0042003417a834f04ce005400f80050022069c02189370b66159c2c8840105021cd42dc85310c5a03841bb803d06f1007604d80d68037008400682f5069e099c00881a7002a007c002800b05020b4405f89370b6216cc03b809700362264016401b817602e400e80d510f606fc0e18309009607d40fe8d64801b01dc006400f8e7603dc37c87e8801b00440d38015003e00140058097001a003c00d804300ba1494438401b8ace1b74672801a801b025c00a801f000a159c44c800d005200b40494011803e00140108015048e3c7c1a9809704ce004444c800d004d004600580150042091c78f809706a20b8c182800f8022003c075401f804222f4005827910ea393c17e8023003e030c02285a705b61d1a00fc875117a007c572402384f201d46f1401f84f20d3c17e8353018606ca00ec0d5025a02e2003c04f0951000602c800b002a001c000801d000601dc011802b029a0cfc072801e8057053400a822b00a601542928073010d008e00580770046000c003806700b20054028802f0062015c2ba822b005500c6011805100ee000401b801501e20ec402680be8047002c003805a803f14640d38afc803b03e40038001006e) (ReplayFast.packedGroup 3 0x1e405b80a901b50036007800c800f001c056803e800f00541bc80071a4607e406f80ad149601dc282826b01b5003600a80111286003404c401180ee003406d400f800a0022006c0b101f1002e4a18098800b021401c80f9000a18342d6843f0c5d001e000800b000e01dc006834302ad0036003800d0016003c1a1850b00322db40798d2f01dd003e03b800b000e0d0c1ef400d8072001a005ce63000f00340058077001e036c2488006801f0054000800b00ee020411580090075002e005800d801201dc05280ff015d002e02380148013000c004801b0086007c01940098036008400682f5069e099c0058015003e)) (q (ReplayFast.packedGroup 2 0xd7c0688efd1dea1ab2006c0ff000a002400580150026033a001c0050032002c05f809300fe0184001400b801a001402180030016024c37581468017003c000800b003610e2005c00f00ee004402180150016006c054810c803701dc07f80108033000c072800d000a024c3758e348023010c000800500aa) (ReplayFast.packedGroup 1 0x1dc00280090002002c0018015001a01e406d80e30192009403d80890c1e02f429087490882005c003862f06c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25368 : (runProg 6 (evenMask 217) (s25368,get4 s25368 0) p25368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h93 h94 h100 h107 h109 h110 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u56 := (R u120 Z2878 120)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25368 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5220 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,Z6602,Z774,Z774⟩,⟨Z1885,(R Z7400 u80 80),Z1885,Z1885⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z189 u100 100),(R Z5413 u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1076,(R Z6786 u80 80),Z1076,Z1076⟩,⟨(R u120 Z2059 120),Z7614,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3428⟩,⟨⟨(R u1 Z392 1),(R (R Z5691 u100 100) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1296,Z6882,Z1296,Z1296⟩,Z2267,(R Z4003 u100 100)⟩,⟨⟨Z551,Z5974,Z551,Z551⟩,⟨(R Z1654 u94 94),Z7106,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R Z2634 u52 52) u179 179),(R Z4836 u124 124)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5288 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z6714,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z7445 u28 28) u80 80),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z288,(R (R Z5486 u109 109) u124 124),Z288,Z288⟩,⟨(R Z1128 u94 94),Z6810,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,Z7714,Z2136,Z2136⟩,Z3524⟩,⟨⟨Z440,(R Z5754 u107 107),Z440,Z440⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6933 u80 80),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,Z2401,(R Z4470 u100 100)⟩,⟨⟨(R Z595 u80 80),Z6086,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u65 Z1704 65),Z7158,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2806 126),(R (R Z4874 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5344 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R Z6738 u28 28),Z932,Z932⟩,⟨(R u7 Z1981 7),(R Z7475 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3321⟩,⟨⟨(R u71 Z319 71),(R Z5618 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z6832,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,Z7771,Z2194,Z2194⟩,Z3649⟩,⟨⟨Z477,(R (R Z5789 u107 107) u109 109),Z477,Z477⟩,⟨(R u84 Z1434 84),(R Z6998 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2459,(R Z4594 u107 107)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z6322 u80 80),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7243,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u120 (R u116 Z2905 116) 120),Z4962⟩⟩,⟨⟨⟨Z88,Z5378,Z88,Z88⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6761,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2021 71),(R Z7568 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3380⟩,⟨⟨(R u7 Z337 7),(R (R Z5663 u100 100) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z6853,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,Z2248,Z3821⟩,⟨⟨Z500,(R (R Z5821 u109 109) u124 124),Z500,Z500⟩,⟨(R u63 Z1563 63),(R Z7069 u80 80),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R (R Z2506 u80 80) u110 110),Z4738⟩,⟨⟨(R u7 Z720 7),Z6502,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z7287,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,(R u57 Z2940 57),(R Z5025 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5251 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z782,Z6618,Z782,Z782⟩,⟨Z1900,(R Z7406 u80 80),Z1900,Z1900⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5452 u100 100) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z6790 u80 80),Z1088,Z1088⟩,⟨(R u120 Z2072 120),Z7627,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3446⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6890,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2290 u100 100) u107 107),(R Z4042 u124 124)⟩,⟨⟨Z559,(R Z5990 u28 28),Z559,Z559⟩,⟨Z1659,Z7123,Z1659,Z1659⟩,Z2735,(R (R Z4843 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5299 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z6720,Z873,Z873⟩,⟨Z1954,(R (R Z7450 u28 28) u80 80),Z1954,Z1954⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z292,(R (R Z5497 u114 114) u124 124),Z292,Z292⟩,⟨(R u7 Z1137 7),Z6814,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7741 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3550⟩,⟨⟨Z456,(R Z5761 u109 109),Z456,Z456⟩,⟨Z1388,(R Z6939 u80 80),Z1388,Z1388⟩,(R u63 Z2409 63),(R Z4487 u100 100)⟩,⟨⟨Z603,Z6138,Z603,Z603⟩,⟨Z1718,Z7167,Z1718,Z1718⟩,(R u126 Z2818 126),(R Z4883 u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5350 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z944 84),Z6743,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1990 7),(R Z7487 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3328⟩,⟨⟨(R u71 Z324 71),(R (R Z5626 u109 109) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1184,(R Z6839 u28 28),Z1184,Z1184⟩,⟨Z2204,Z7799,Z2204,Z2204⟩,Z3670⟩,⟨⟨Z482,(R (R Z5796 u107 107) u114 114),Z482,Z482⟩,⟨(R u93 Z1485 93),Z7028,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4635 u109 109)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z6362 u28 28),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1767,(R Z7253 u28 28),Z1767,Z1767⟩,(R u120 (R u116 Z2910 116) 120),(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5386 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1024,Z6771,Z1024,Z1024⟩,⟨Z2030,(R Z7589 u28 28),Z2030,Z2030⟩,Z3386⟩,⟨⟨(R u7 Z341 7),(R Z5668 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1250 57),Z6859,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2252,Z3866⟩,⟨⟨Z518,(R (R Z5833 u109 109) u124 124),Z518,Z518⟩,⟨(R u93 Z1581 93),(R Z7075 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u57 Z2518 57),(R Z4749 u124 124)⟩,⟨⟨(R u71 Z745 71),Z6522,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R Z7304 u80 80),Z1823,Z1823⟩,(R u57 Z2947 57),(R Z5032 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5268 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),Z6638,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u109 109),(R Z7415 u80 80),(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5466,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z6796 u28 28),Z1105,Z1105⟩,⟨(R u57 Z2086 57),(R Z7689 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3472⟩,⟨⟨(R u65 Z421 65),(R (R Z5730 u109 109) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1339 u94 94),Z6896,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R Z2294 u100 100) u124 124),Z4107⟩,⟨⟨Z574,Z6006,Z574,Z574⟩,⟨(R u65 Z1689 65),Z7145,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4859 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z6725,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1962,(R Z7463 u80 80),Z1962,Z1962⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z296,(R Z5591 u100 100),Z296,Z296⟩,⟨(R u7 Z1145 7),Z6821,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,(R Z7749 u28 28),Z2166,Z2166⟩,Z3633⟩,⟨⟨Z462,(R Z5768 u114 114),Z462,Z462⟩,⟨Z1393,Z6954,Z1393,Z1393⟩,(R u63 Z2417 63),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u93 Z631 93),(R Z6194 u28 28),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1729,(R Z7197 u80 80),Z1729,Z1729⟩,(R u63 Z2839 63),(R (R Z4896 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5359 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z6749 u80 80),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1996 7),(R Z7525 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3355⟩,⟨⟨(R u71 Z329 71),Z5634,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z6844 u28 28),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2210 u171 171),Z7812,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3692⟩,⟨⟨Z486,(R (R (R Z5802 u107 107) u114 114) u115 115),Z486,Z486⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z7042,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2485,(R (R Z4644 u109 109) u124 124)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z6390,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1773,Z7268,Z1773,Z1773⟩,(R u120 Z2914 120),(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5393 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1051 93),Z6776,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2043,(R Z7593 u28 28),Z2043,Z2043⟩,Z3413⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),Z6866,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2256,Z3923⟩,⟨⟨(R Z541 u107 107),(R (R Z5845 u115 115) u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1604 u127 127),Z7082,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z4792⟩,⟨⟨(R u71 Z751 71),(R Z6542 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,(R Z7355 u28 28),Z1831,Z1831⟩,(R u121 Z2953 121),(R Z5040 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5278 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z6674,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,(R (R Z7434 u28 28) u80 80),Z1925,Z1925⟩,(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127)⟩,⟨⟨Z269,(R (R Z5473 u107 107) u109 109),Z269,Z269⟩,⟨(R Z1123 u94 94),Z6806,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2100 57),Z7707,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3505⟩,⟨⟨(R u65 Z428 65),(R (R Z5741 u114 114) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1361,Z6913,Z1361,Z1361⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4291 u114 114)⟩,⟨⟨Z587,Z6026,Z587,Z587⟩,⟨(R u65 Z1698 65),Z7153,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2767 u125 125),(R Z4866 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5323,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z904 84),Z6731,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1971 u110 110),(R Z7469 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u7 Z315 7),(R Z5609 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),Z6826,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2185 u110 110),(R Z7755 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3642⟩,⟨⟨Z470,(R (R Z5777 u114 114) u124 124),Z470,Z470⟩,⟨(R u84 Z1425 84),Z6968,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R Z2451 u109 109) u127 127),(R Z4566 u114 114)⟩,⟨⟨Z654,Z6222,Z654,Z654⟩,⟨Z1743,(R Z7217 u28 28),Z1743,Z1743⟩,(R Z2848 u56 56),Z4948⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5373 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6756,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2012 71),Z7548,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3373⟩,⟨⟨(R u71 Z333 71),(R (R Z5645 u115 115) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1220 84),Z6849,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2244,Z7843,Z2244,Z2244⟩,Z3727⟩,⟨⟨Z490,(R (R Z5812 u107 107) u124 124),Z490,Z490⟩,⟨Z1553,Z7048,Z1553,Z1553⟩,(R Z2501 u110 110),(R Z4667 u124 124)⟩,⟨⟨(R u7 Z713 7),Z6438,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,Z7275,Z1791,Z1791⟩,(R u120 (R u116 Z2923 116) 120),Z5017⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5401 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1058 93),(R Z6782 u80 80),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2053 u56 56),Z7607,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3422⟩,⟨⟨(R u71 Z367 71),(R (R Z5680 u100 100) u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),Z6873,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2260,Z3947⟩,⟨⟨Z546,Z5954,Z546,Z546⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7097 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2629,(R Z4811 u124 124)⟩,⟨⟨Z770,(R Z6566 u28 28),Z770,Z770⟩,⟨(R (R Z1843 u52 52) u164 164),Z7379,(R (R Z1843 u52 52) u164 164),(R (R Z1843 u52 52) u164 164)⟩,(R u121 Z2962 121),(R Z5206 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5245 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z777,Z6606,Z777,Z777⟩,⟨Z1893,(R Z7402 u80 80),Z1893,Z1893⟩,Z3018⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5437 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z6787 u80 80),Z1077,Z1077⟩,⟨(R u120 Z2064 120),Z7615,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3441⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5693 u100 100) u114 114) u115 115),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6884,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2268,(R Z4014 u107 107)⟩,⟨⟨Z553,Z5978,Z553,Z553⟩,⟨(R (R Z1655 u80 80) u94 94),Z7120,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R (R Z2635 u52 52) u179 179),(R Z4839 u100 100)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z5290 u109 109) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z859,Z6715,Z859,Z859⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z7446 u28 28) u80 80),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 Z3200 126)⟩,⟨⟨Z289,(R Z5488 u114 114),Z289,Z289⟩,⟨Z1129,Z6811,Z1129,Z1129⟩,⟨Z2140,Z7715,Z2140,Z2140⟩,Z3525⟩,⟨⟨Z446,(R (R Z5755 u107 107) u114 114),Z446,Z446⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z6935 u80 80),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,Z2402,(R Z4473 u100 100)⟩,⟨⟨(R Z597 u80 80),Z6090,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1706,Z7163,Z1706,Z1706⟩,(R u126 Z2807 126),(R Z4876 u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5345,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,Z6740,Z935,Z935⟩,⟨(R u7 Z1984 7),(R Z7479 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3322⟩,⟨⟨(R u71 Z320 71),(R (R Z5619 u107 107) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z6833,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,Z7777,Z2196,Z2196⟩,Z3651⟩,⟨⟨Z478,(R (R (R Z5790 u107 107) u109 109) u114 114),Z478,Z478⟩,⟨(R u84 Z1437 84),Z7017,(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2461,(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z6330 u80 80),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7249 u28 28),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u120 Z2907 120),(R Z4964 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5380 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z6764 u80 80),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2022 71),(R Z7578 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3382⟩,⟨⟨(R u7 Z338 7),(R Z5665 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z6856,Z1235,Z1235⟩,Z2249,Z3823⟩,⟨⟨Z503,(R (R Z5824 u109 109) u114 114),Z503,Z503⟩,⟨(R u63 Z1571 63),(R Z7071 u80 80),(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2507,(R Z4743 u109 109)⟩,⟨⟨(R u7 Z722 7),Z6506,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R Z7293 u80 80),Z1819,Z1819⟩,(R u57 Z2941 57),(R (R Z5027 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5256 u100 100) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z783,Z6626,Z783,Z783⟩,⟨Z1903,(R Z7408 u80 80),Z1903,Z1903⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5462 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6792 u80 80),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u120 Z2076 120),Z7636,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3469⟩,⟨⟨(R u1 Z402 1),(R (R Z5703 u100 100) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1328,(R Z6891 u28 28),Z1328,Z1328⟩,(R (R Z2291 u107 107) u124 124),(R Z4076 u100 100)⟩,⟨⟨Z561,Z5994,Z561,Z561⟩,⟨(R u1 Z1663 1),(R Z7130 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4845 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5301 u114 114) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,(R Z6721 u28 28),Z882,Z882⟩,⟨Z1956,(R Z7454 u80 80),Z1956,Z1956⟩,(R u63 Z3228 63)⟩,⟨⟨Z293,(R (R Z5501 u115 115) u124 124),Z293,Z293⟩,⟨(R u7 Z1139 7),Z6815,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7743 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3551⟩,⟨⟨Z457,(R (R Z5762 u109 109) u114 114),Z457,Z457⟩,⟨Z1389,(R Z6940 u80 80),Z1389,Z1389⟩,(R u63 Z2411 63),(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R Z620 u29 29),Z6142,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1723,Z7181,Z1723,Z1723⟩,Z2825,Z4885⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5354 u100 100) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),Z6744,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1992 7),(R Z7491 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3351⟩,⟨⟨(R u71 Z325 71),(R Z5628 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,(R Z6840 u28 28),Z1196,Z1196⟩,⟨Z2207,Z7800,Z2207,Z2207⟩,Z3689⟩,⟨⟨Z483,(R (R Z5797 u107 107) u115 115),Z483,Z483⟩,⟨(R u93 Z1487 93),(R Z7038 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z4641 u109 109) u124 124)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z6370,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1768,(R Z7254 u28 28),Z1768,Z1768⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4996 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5388 u107 107) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1044 u29 29),Z6772,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2032,(R Z7590 u28 28),Z2032,Z2032⟩,Z3388⟩,⟨⟨(R u7 Z342 7),(R (R Z5670 u100 100) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1251 57),Z6860,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2253,Z3868⟩,⟨⟨Z519,(R (R Z5838 u114 114) u115 115),Z519,Z519⟩,⟨(R u93 Z1582 93),(R Z7077 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u121 Z2550 121),Z4777⟩,⟨⟨(R u71 Z746 71),Z6530,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R Z7322 u28 28),Z1825,Z1825⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5034 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5270,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z6642,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u109 109),(R Z7416 u80 80),(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u57 Z3032 57)⟩,⟨⟨Z247,(R Z5467 u114 114),Z247,Z247⟩,⟨Z1108,Z6797,Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z7690 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3475⟩,⟨⟨(R u65 Z422 65),Z5734,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1340 u94 94),(R Z6907 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2310,(R Z4218 u107 107)⟩,⟨⟨Z576,Z6010,Z576,Z576⟩,⟨(R u65 Z1692 65),Z7147,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2761,(R Z4860 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5319 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z6726,Z895,Z895⟩,⟨Z1963,(R Z7464 u80 80),Z1963,Z1963⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z297,(R Z5594 u100 100),Z297,Z297⟩,⟨(R u7 Z1146 7),Z6822,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R Z7750 u28 28),Z2171,Z2171⟩,Z3635⟩,⟨⟨Z464,Z5770,Z464,Z464⟩,⟨Z1421,(R Z6961 u28 28),Z1421,Z1421⟩,(R (R (R Z2448 u107 107) u109 109) u127 127),Z4514⟩,⟨⟨(R Z647 u109 109),Z6202,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1734,(R Z7198 u80 80),Z1734,Z1734⟩,(R u63 Z2840 63),(R Z4899 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5361 u100 100) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6750,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1997 7),(R Z7530 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3357⟩,⟨⟨(R u71 Z330 71),(R Z5636 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1209 84),(R Z6845 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2212 u171 171),Z7823,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3694⟩,⟨⟨Z487,(R (R Z5803 u107 107) u114 114),Z487,Z487⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z7043 u28 28),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2486,(R Z4654 u115 115)⟩,⟨⟨Z705,(R Z6410 u28 28),Z705,Z705⟩,⟨Z1787,Z7269,Z1787,Z1787⟩,(R u120 (R u116 Z2916 116) 120),(R Z5012 u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z5395 u109 109) u124 124),Z141,Z141⟩,⟨Z1053,(R Z6779 u80 80),Z1053,Z1053⟩,⟨Z2045,(R Z7594 u28 28),Z2045,Z2045⟩,Z3415⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5675 u100 100) u107 107) u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),Z6869,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2257,Z3931⟩,⟨⟨(R Z543 u107 107),(R Z5848 u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1606,Z7084,Z1606,Z1606⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4797 u124 124)⟩,⟨⟨(R Z754 u80 80),(R Z6550 u28 28),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1833,Z7370,Z1833,Z1833⟩,(R u121 Z2956 121),(R Z5043 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5281 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z6690,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,(R Z7436 u80 80),Z1928,Z1928⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z270,(R Z5474 u107 107),Z270,Z270⟩,⟨(R Z1124 u94 94),Z6807,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2117 121),Z7708,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3517⟩,⟨⟨(R u65 Z430 65),(R Z5743 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z6922 u28 28),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4299⟩,⟨⟨Z588,(R Z6062 u28 28),Z588,Z588⟩,⟨(R u65 Z1700 65),Z7154,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2769 u125 125),(R (R Z4868 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5325 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,(R Z6733 u80 80),Z907,Z907⟩,⟨(R Z1974 u110 110),(R Z7470 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z316 7),(R Z5611 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R Z6829 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2186,(R Z7759 u28 28),Z2186,Z2186⟩,Z3644⟩,⟨⟨Z472,(R Z5779 u115 115),Z472,Z472⟩,⟨(R u84 Z1428 84),Z6984,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R Z2452 u107 107) u127 127),(R Z4567 u114 114)⟩,⟨⟨Z657,Z6266,Z657,Z657⟩,⟨Z1756,Z7220,Z1756,Z1756⟩,(R u120 Z2854 120),(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5374 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6757,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2016 71),Z7549,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3375⟩,⟨⟨Z334,(R Z5648 u124 124),Z334,Z334⟩,⟨(R u120 (R u84 Z1221 84) 120),Z6850,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2245,Z7850,Z2245,Z2245⟩,Z3729⟩,⟨⟨Z491,(R (R Z5817 u109 109) u114 114),Z491,Z491⟩,⟨Z1558,Z7049,Z1558,Z1558⟩,(R (R Z2502 u80 80) u110 110),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨(R u7 Z714 7),Z6446,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7278,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u120 Z2924 120),(R Z5019 u124 124)⟩⟩,⟨⟨⟨Z163,(R (R Z5403 u114 114) u115 115),Z163,Z163⟩,⟨(R u93 Z1064 93),(R (R Z6783 u28 28) u80 80),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2054 u56 56),Z7609,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3424⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5685 u100 100) u109 109) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6874,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2261,Z3974⟩,⟨⟨Z547,Z5958,Z547,Z547⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z7099,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2630,Z4828⟩,⟨⟨Z771,Z6574,Z771,Z771⟩,⟨(R (R Z1844 u52 52) u164 164),Z7380,(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,(R u121 Z2963 121),(R Z5213 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5248 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,Z6610,Z779,Z779⟩,⟨Z1894,(R Z7403 u80 80),Z1894,Z1894⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5444 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z6788 u80 80),Z1079,Z1079⟩,⟨(R u120 Z2070 120),Z7623,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3443⟩,⟨⟨(R u1 Z396 1),(R (R Z5694 u100 100) u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6886 u80 80),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2281,Z4022⟩,⟨⟨Z555,Z5982,Z555,Z555⟩,⟨(R (R Z1656 u80 80) u94 94),Z7121,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,Z2719,(R (R Z4840 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5294,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z6716 u80 80),Z864,Z864⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z7448 u28 28) u80 80),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 Z3201 126)⟩,⟨⟨Z290,Z5490,Z290,Z290⟩,⟨(R u7 Z1132 7),Z6812,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,Z7718,Z2145,Z2145⟩,Z3545⟩,⟨⟨Z452,(R Z5757 u107 107),Z452,Z452⟩,⟨Z1379,(R (R Z6936 u28 28) u80 80),Z1379,Z1379⟩,(R u63 Z2404 63),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R Z598 u80 80),(R Z6110 u80 80),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1712,Z7164,Z1712,Z1712⟩,(R u126 (R u120 Z2812 120) 126),(R Z4879 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5346 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),Z6741,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1986 7),(R Z7480 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3323⟩,⟨⟨(R u71 Z321 71),(R Z5621 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z6834,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,Z7778,Z2198,Z2198⟩,Z3661⟩,⟨⟨Z479,(R (R Z5792 u107 107) u109 109),Z479,Z479⟩,⟨(R Z1443 u124 124),Z7018,(R Z1443 u124 124),(R Z1443 u124 124)⟩,Z2463,(R (R Z4615 u107 107) u124 124)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z6334 u80 80),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7250 u28 28),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u120 Z2908 120),Z4987⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5383 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1017 84),Z6766,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2023 71),Z7580,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3384⟩,⟨⟨(R u7 Z339 7),(R (R Z5666 u100 100) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),Z6857,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2250,Z3825⟩,⟨⟨Z514,(R (R (R Z5826 u109 109) u114 114) u124 124),Z514,Z514⟩,⟨(R u63 Z1572 63),(R (R Z7072 u28 28) u80 80),(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u57 Z2509 57),(R Z4745 u114 114)⟩,⟨⟨(R u7 Z723 7),Z6514,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R (R Z7297 u28 28) u80 80),Z1820,Z1820⟩,(R u57 Z2945 57),(R Z5029 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5264,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,Z6630,Z811,Z811⟩,⟨(R Z1919 u109 109),(R Z7412 u80 80),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5464 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6794,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2078 u100 100),(R Z7644 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3470⟩,⟨⟨(R u65 Z415 65),(R Z5715 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1336 u94 94),Z6894,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R (R Z2292 u100 100) u107 107) u124 124),(R Z4098 u114 114)⟩,⟨⟨Z564,Z5998,Z564,Z564⟩,⟨(R u1 Z1666 1),(R Z7132 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4847 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5305 u115 115) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z884,Z6723,Z884,Z884⟩,⟨Z1957,(R Z7458 u80 80),Z1957,Z1957⟩,(R u63 Z3231 63)⟩,⟨⟨Z294,(R Z5504 u124 124),Z294,Z294⟩,⟨(R u7 Z1141 7),Z6817,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7747 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3613⟩,⟨⟨Z459,(R Z5764 u109 109),Z459,Z459⟩,⟨Z1391,(R Z6941 u80 80),Z1391,Z1391⟩,(R u63 Z2413 63),(R (R Z4505 u100 100) u124 124)⟩,⟨⟨Z621,Z6150,Z621,Z621⟩,⟨Z1724,(R (R Z7192 u28 28) u80 80),Z1724,Z1724⟩,(R u63 Z2836 63),(R Z4887 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5356 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u115 115),Z6745,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1993 7),(R Z7502 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3352⟩,⟨⟨(R u71 Z327 71),(R (R Z5630 u109 109) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u20 20),(R Z6841 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2208,Z7808,Z2208,Z2208⟩,Z3690⟩,⟨⟨Z484,(R Z5798 u107 107),Z484,Z484⟩,⟨(R u93 Z1490 93),Z7039,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z4642 u109 109) u124 124)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z6374,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1770,Z7265,Z1770,Z1770⟩,(R u120 Z2912 120),(R Z4998 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5390 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z6773,Z1046,Z1046⟩,⟨Z2035,(R Z7591 u28 28),Z2035,Z2035⟩,Z3390⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5672 u100 100) u107 107) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),Z6864,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2254,Z3895⟩,⟨⟨Z522,(R Z5839 u114 114),Z522,Z522⟩,⟨(R u93 Z1590 93),(R Z7078 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u121 Z2551 121),(R Z4782 u124 124)⟩,⟨⟨(R u71 Z748 71),(R Z6534 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,Z7325,Z1827,Z1827⟩,(R u121 Z2949 121),(R Z5036 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5273,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),Z6654,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1923 u109 109),(R Z7418 u80 80),(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u57 Z3033 57)⟩,⟨⟨Z267,Z5469,Z267,Z267⟩,⟨Z1114,Z6801,Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z7698,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3498⟩,⟨⟨(R u65 Z424 65),(R Z5736 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,Z6910,Z1341,Z1341⟩,Z2313,(R Z4246 u124 124)⟩,⟨⟨Z581,Z6014,Z581,Z581⟩,⟨(R u65 Z1694 65),Z7149,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2764,Z4861⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5320,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),Z6728,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1966,(R Z7465 u80 80),Z1966,Z1966⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z306 7),(R (R Z5596 u100 100) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z6823,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,(R Z7751 u28 28),Z2177,Z2177⟩,Z3637⟩,⟨⟨Z467,(R Z5772 u124 124),Z467,Z467⟩,⟨(R u84 Z1422 84),Z6963,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2449 u107 107) u109 109),(R Z4530 u114 114)⟩,⟨⟨Z652,Z6206,Z652,Z652⟩,⟨Z1735,(R Z7205 u28 28),Z1735,Z1735⟩,(R u63 Z2842 63),(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5366,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),Z6753,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2007 71),Z7541,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3359⟩,⟨⟨(R u71 Z331 71),(R Z5639 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1212 120),(R Z6847 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2242,Z7827,Z2242,Z2242⟩,Z3696⟩,⟨⟨Z488,(R (R (R Z5805 u107 107) u114 114) u124 124),Z488,Z488⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z7045,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2488,(R Z4665 u124 124)⟩,⟨⟨(R u7 Z707 7),Z6418,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,Z7273,Z1788,Z1788⟩,(R u120 Z2920 120),Z5014⟩⟩,⟨⟨⟨Z156,(R Z5397 u114 114),Z156,Z156⟩,⟨(R u93 Z1054 93),(R Z6780 u80 80),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2048,(R Z7596 u28 28),Z2048,Z2048⟩,Z3417⟩,⟨⟨(R u71 Z364 71),(R (R Z5676 u100 100) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6870,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2258,Z3935⟩,⟨⟨(R Z544 u107 107),(R (R (R Z5855 u114 114) u115 115) u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1614,Z7090,Z1614,Z1614⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4803⟩,⟨⟨Z761,(R Z6554 u28 28),Z761,Z761⟩,⟨Z1836,Z7377,Z1836,Z1836⟩,(R u121 Z2957 121),(R (R Z5045 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5283 u107 107) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z6706,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R Z7437 u80 80),Z1931,Z1931⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z271,(R Z5477 u107 107),Z271,Z271⟩,⟨(R Z1126 u94 94),(R Z6808 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),Z7709,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3519⟩,⟨⟨(R u65 Z431 65),(R Z5748 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6925,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4305 u124 124)⟩,⟨⟨(R Z593 u80 80),Z6074,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u65 Z1701 65),Z7155,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2770 u125 125),(R Z4869 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5342,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z915 u114 114),Z6735,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1975 u110 110),(R Z7471 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3317⟩,⟨⟨(R u7 Z317 7),Z5613,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z6830,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2187 u110 110),(R Z7763 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3645⟩,⟨⟨Z473,(R (R Z5781 u115 115) u124 124),Z473,Z473⟩,⟨(R u84 Z1431 84),Z6989,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),Z4575⟩,⟨⟨Z663,(R (R Z6310 u28 28) u80 80),Z663,Z663⟩,⟨(R (R Z1759 u100 100) u114 114),Z7222,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u120 Z2855 120),(R Z4958 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5375,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6759,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2018 71),Z7557,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3376⟩,⟨⟨(R u7 Z335 7),(R Z5656 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1223 120),Z6851,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2246,Z3756⟩,⟨⟨Z492,(R (R Z5818 u109 109) u115 115),Z492,Z492⟩,⟨(R u63 Z1560 63),(R Z7058 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R Z2503 u80 80) u110 110),(R Z4713 u124 124)⟩,⟨⟨(R u7 Z716 7),Z6474,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1814 u100 100) u115 115),Z7283,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R u120 Z2928 120),(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5406 u114 114) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1067 93),(R Z6784 u80 80),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2055 u56 56),Z7611,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3425⟩,⟨⟨(R Z386 u80 80),(R (R Z5687 u100 100) u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6875,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2262,Z3982⟩,⟨⟨Z548,Z5962,Z548,Z548⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7100,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2632,Z4831⟩,⟨⟨Z772,Z6582,Z772,Z772⟩,⟨Z1871,(R Z7398 u80 80),Z1871,Z1871⟩,(R (R u121 Z2964 121) u125 125),Z5215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5249 u100 100) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z780,Z6614,Z780,Z780⟩,⟨Z1898,(R Z7404 u80 80),Z1898,Z1898⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5447 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z6789 u80 80),Z1082,Z1082⟩,⟨Z2071,Z7624,Z2071,Z2071⟩,Z3445⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6888,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),(R Z4030 u115 115)⟩,⟨⟨Z557,Z5986,Z557,Z557⟩,⟨(R (R Z1658 u80 80) u94 94),Z7122,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,Z2731,(R Z4842 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5296 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z869,Z6718,Z869,Z869⟩,⟨Z1951,(R (R Z7449 u28 28) u80 80),Z1951,Z1951⟩,(R u126 Z3204 126)⟩,⟨⟨Z291,(R Z5492 u124 124),Z291,Z291⟩,⟨(R u7 Z1135 7),Z6813,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,Z7723,Z2151,Z2151⟩,Z3546⟩,⟨⟨Z453,(R (R Z5759 u107 107) u124 124),Z453,Z453⟩,⟨Z1386,(R Z6938 u80 80),Z1386,Z1386⟩,(R u63 Z2407 63),(R Z4486 u100 100)⟩,⟨⟨Z599,(R Z6130 u28 28),Z599,Z599⟩,⟨Z1714,Z7166,Z1714,Z1714⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4881 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5348,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z6742,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1987 7),(R Z7483 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3326⟩,⟨⟨(R u71 Z322 71),(R (R Z5623 u107 107) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z6835,Z1182,Z1182⟩,⟨Z2202,Z7798,Z2202,Z2202⟩,Z3663⟩,⟨⟨Z481,(R (R (R Z5794 u107 107) u109 109) u124 124),Z481,Z481⟩,⟨(R u93 Z1484 93),Z7019,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2472,(R Z4622 u109 109)⟩,⟨⟨Z683,(R Z6338 u80 80),Z683,Z683⟩,⟨Z1765,(R Z7252 u28 28),Z1765,Z1765⟩,(R u120 (R u116 Z2909 116) 120),(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5384 u107 107) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z6769 u28 28),Z1023,Z1023⟩,⟨Z2024,(R Z7588 u28 28),Z2024,Z2024⟩,Z3385⟩,⟨⟨(R u7 Z340 7),(R (R Z5667 u100 100) u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),Z6858,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2251,Z3854⟩,⟨⟨Z515,(R (R (R Z5830 u109 109) u115 115) u124 124),Z515,Z515⟩,⟨(R u93 Z1580 93),(R Z7074 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u57 Z2512 57),Z4747⟩,⟨⟨(R u71 Z742 71),Z6518,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R Z7300 u80 80),Z1822,Z1822⟩,(R u57 Z2946 57),(R (R Z5030 u109 109) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5266 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z6634,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1920,(R (R Z7413 u28 28) u80 80),Z1920,Z1920⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5465 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6795,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2083,Z7668,Z2083,Z2083⟩,Z3471⟩,⟨⟨(R u65 Z418 65),(R (R Z5723 u107 107) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1337 u94 94),Z6895,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R (R Z2293 u100 100) u107 107) u124 124),(R Z4099 u114 114)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z6002,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u1 Z1672 1),Z7140,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5308 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z891 84),Z6724,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1960,(R Z7461 u80 80),Z1960,Z1960⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z295,(R (R Z5589 u100 100) u107 107),Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z6819 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7748 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3632⟩,⟨⟨Z461,(R (R Z5766 u109 109) u124 124),Z461,Z461⟩,⟨Z1392,(R Z6943 u80 80),Z1392,Z1392⟩,(R u63 Z2415 63),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u93 Z628 93),Z6154,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1726,(R Z7195 u80 80),Z1726,Z1726⟩,Z2838,(R (R Z4892 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5358 u100 100) u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6747,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1995 7),Z7517,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3353⟩,⟨⟨(R u71 Z328 71),(R Z5632 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6843 u28 28),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2209,Z7809,Z2209,Z2209⟩,Z3691⟩,⟨⟨Z485,(R (R Z5800 u107 107) u124 124),Z485,Z485⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z7040,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z4643 u109 109) u124 124)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6382,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1771,Z7267,Z1771,Z1771⟩,(R u120 Z2913 120),(R (R Z5000 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5391 u109 109) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1047 u29 29),Z6774,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2041,(R Z7592 u28 28),Z2041,Z2041⟩,Z3412⟩,⟨⟨(R u7 Z344 7),(R (R Z5673 u100 100) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6865,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2255,Z3898⟩,⟨⟨Z540,(R (R Z5841 u114 114) u124 124),Z540,Z540⟩,⟨(R u93 Z1591 93),(R Z7079 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2556 u114 114) u115 115),(R Z4790 u107 107)⟩,⟨⟨(R u71 Z749 71),(R Z6538 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,Z7346,Z1829,Z1829⟩,(R u121 Z2951 121),Z5038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5275 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),Z6662,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1924,(R Z7427 u80 80),Z1924,Z1924⟩,(R u57 Z3034 57)⟩,⟨⟨Z268,(R Z5471 u124 124),Z268,Z268⟩,⟨Z1121,Z6802,Z1121,Z1121⟩,⟨(R u57 Z2099 57),Z7705,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3501⟩,⟨⟨(R u65 Z427 65),(R Z5739 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,Z6912,Z1358,Z1358⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4266 u100 100)⟩,⟨⟨Z582,Z6018,Z582,Z582⟩,⟨(R u65 Z1695 65),Z7152,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2766 u125 125),Z4864⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5321 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z902 84),Z6730,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1969,(R Z7468 u80 80),Z1969,Z1969⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u7 Z314 7),(R Z5606 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),Z6824,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2183 u110 110),(R Z7753 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3641⟩,⟨⟨Z469,(R (R Z5774 u114 114) u115 115),Z469,Z469⟩,⟨Z1423,Z6965,Z1423,Z1423⟩,(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z4545 u124 124)⟩,⟨⟨Z653,Z6214,Z653,Z653⟩,⟨Z1738,Z7210,Z1738,Z1738⟩,(R u63 Z2843 63),(R Z4944 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5371 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R Z6754 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2010 71),Z7547,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3372⟩,⟨⟨(R u71 Z332 71),(R (R Z5641 u114 114) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),Z6848,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2243,Z7837,Z2243,Z2243⟩,Z3725⟩,⟨⟨Z489,(R (R (R Z5809 u107 107) u115 115) u124 124),Z489,Z489⟩,⟨(R (R u93 Z1499 93) u125 125),Z7046,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2497,(R Z4666 u124 124)⟩,⟨⟨(R u7 Z710 7),Z6422,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1790,Z7274,Z1790,Z1790⟩,(R u120 (R u116 Z2921 116) 120),(R Z5015 u114 114)⟩⟩,⟨⟨⟨Z159,Z5399,Z159,Z159⟩,⟨Z1056,(R Z6781 u80 80),Z1056,Z1056⟩,⟨Z2052,Z7605,Z2052,Z2052⟩,Z3420⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),Z6871,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2259,(R Z3939 u107 107)⟩,⟨⟨(R Z545 u107 107),(R (R Z5858 u114 114) u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7096,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z4804 u107 107)⟩,⟨⟨Z762,(R Z6558 u28 28),Z762,Z762⟩,⟨(R (R Z1839 u52 52) u164 164),Z7378,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,(R u121 Z2961 121),(R Z5052 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5285 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z6713,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,(R Z7439 u80 80),Z1937,Z1937⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z287,(R (R Z5479 u107 107) u124 124),Z287,Z287⟩,⟨(R Z1127 u94 94),Z6809,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2131 u107 107) u109 109),Z7713,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3521⟩,⟨⟨Z436,(R (R Z5753 u107 107) u109 109),Z436,Z436⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6932 u80 80),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R (R Z2321 u61 61) u173 173),(R Z4423 u100 100)⟩,⟨⟨(R Z594 u80 80),Z6082,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u65 Z1703 65),Z7157,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 (R u120 Z2800 120) 126),(R (R Z4870 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5343 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,Z6737,Z928,Z928⟩,⟨(R Z1976 u110 110),(R Z7474 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3319⟩,⟨⟨(R u71 Z318 71),(R Z5615 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z6831,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2188 u110 110),Z7769,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3647⟩,⟨⟨Z476,(R Z5784 u124 124),Z476,Z476⟩,⟨Z1432,(R Z6994 u28 28),Z1432,Z1432⟩,Z2454,(R Z4581 u124 124)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z6318 u80 80),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1760 u100 100),Z7241,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2877 u115 115) u127 127),(R Z4960 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5376 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6760,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2019 71),Z7561,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3378⟩,⟨⟨(R u7 Z336 7),(R (R Z5661 u100 100) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1224 120),Z6852,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2247,Z3818⟩,⟨⟨Z493,(R Z5819 u109 109),Z493,Z493⟩,⟨(R u63 Z1562 63),(R Z7068 u80 80),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R (R Z2504 u80 80) u110 110),(R Z4716 u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z6494 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z7284,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,(R u57 Z2939 57),(R (R Z5023 u107 107) u114 114)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5410 u115 115) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1072,(R Z6785 u80 80),Z1072,Z1072⟩,⟨Z2058,Z7613,Z2058,Z2058⟩,Z3427⟩,⟨⟨(R u1 Z389 1),(R Z5689 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,Z6878,Z1288,Z1288⟩,Z2264,(R Z4002 u100 100)⟩,⟨⟨Z550,(R Z5970 u80 80),Z550,Z550⟩,⟨(R (R Z1653 u80 80) u94 94),Z7102,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,Z2633,Z4834⟩,⟨⟨Z773,Z6586,Z773,Z773⟩,⟨Z1879,(R Z7399 u80 80),Z1879,Z1879⟩,(R u126 (R u121 Z2997 121) 126),Z5218⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25368 ok25368)
